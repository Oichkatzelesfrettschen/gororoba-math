#!/bin/sh
# main_gate.sh: hold a pull request while the full gate on main reads red.
#
# The Lean half of the full gate runs on the compute workstation, and its
# result reaches GitHub as the commit status lean-full-gate on the commit it
# checked; a dispatched lean workflow run gives a verdict too. A Lean verdict
# is a completed lean run (a cancelled or skipped run is no verdict) or the
# newest non-pending lean-full-gate status of a commit, and the newest verdict
# by time decides. On main the verdicts of the last 30 commits count, runs and
# statuses alike, and main with none passes the Lean half, since no scheduled
# run produces one. The nightly lean run compiles the changed modules and
# replays nothing, so it counts apart: it never clears a red full verdict, and
# a red one holds until a later nightly run is green or the newest full verdict
# is green on a later commit of main, a proper descendant of the nightly run's. The
# order is that of the commits, since a rerun gives an old commit a new time.
# The Rocq half is the newest completed rocq run of main
# with a verdict. A red run whose failed jobs all ended without a runner and
# without a step was never started by GitHub, as under an account lock, and is
# no verdict. A pull request whose own head is green in both halves
# passes, so the repair of a red main can merge.
#
# Usage: REPOSITORY=OWNER/NAME HEAD_SHA=SHA sh main_gate.sh
#        sh main_gate.sh --self-test
# MAIN_GATE_GH names the gh command (the self-test sets a stub).
# Exit: 0 the pull request may merge; 1 main is red or a read failed; 2 a
# usage error.
set -eu

context="lean-full-gate"
REPOSITORY=${REPOSITORY-}
HEAD_SHA=${HEAD_SHA-}
skip='select(.conclusion != "cancelled" and .conclusion != "skipped")'

# gh_call reads MAIN_GATE_GH at each call, so the self-test can set a stub.
gh_call() {
	"${MAIN_GATE_GH:-gh}" "$@"
}

# newest_status prints TIME STATE of the newest non-pending lean-full-gate
# status of a commit, or nothing.
newest_status() {
	gh_call api "repos/$REPOSITORY/commits/$1/statuses" --jq "map(select(.context == \"$context\" and .state != \"pending\")) | .[0] // empty | \"\\(.updated_at) \\(.state)\""
}

# The jq filter of unstarted reads the jobs of a run: "unstarted" when each
# job that neither passed nor was skipped failed with runner 0 and an empty
# step list, as GitHub reports a job it never started. Any other answer, and a
# list cut off before total_count, reads "started".
never_started='[.jobs[] | select(.conclusion != "success" and .conclusion != "skipped")] as $left
| if .total_count == (.jobs | length) and ($left | length) > 0
  and all($left[]; .conclusion == "failure" and .runner_id == 0 and .steps == [])
  then "unstarted" else "started" end'

# unstarted URL succeeds when GitHub never started that run.
unstarted() {
	id=${1##*/}
	case $id in
	"" | *[!0-9]*) return 1 ;;
	esac
	answer=$(gh_call api "repos/$REPOSITORY/actions/runs/$id/jobs?per_page=100" --jq "$never_started") || return 1
	[ "$answer" = unstarted ]
}

# verdicts LINES prints the lines, each a run, that hold a verdict: a red run
# counts unless GitHub never started it.
verdicts() {
	while read -r line; do
		case " $line " in
		*" failure "*)
			url=https${line#*https}
			# A failed read leaves the run standing as red.
			if unstarted "${url%% *}" </dev/null; then continue; fi
			;;
		esac
		[ -z "$line" ] || printf '%s\n' "$line"
	done <<EOF
$1
EOF
}

# first_verdict LINES prints the first of them that holds a verdict.
first_verdict() {
	kept=$(verdicts "$1") || return 1
	printf '%s\n' "$kept" | sed -n 1p
}

# newest prints the newest line of its input, which holds TIME STATE SOURCE
# lines with ISO 8601 UTC times, so the lexical order is the time order; at
# one time a red state (error, failure) sorts before success.
newest() {
	sed '/^$/d' | LC_ALL=C sort -k1,1r -k2,2 | sed -n 1p
}

# main_lean_verdict prints the newest Lean verdict of main, or nothing.
main_lean_verdict() {
	shas=$(gh_call api "repos/$REPOSITORY/commits?sha=main&per_page=30" --jq '.[].sha') || return 1
	[ -n "$shas" ] || {
		echo "main-gate: the commit list of main is empty" >&2
		return 1
	}
	runs=$(gh_call run list --repo "$REPOSITORY" --workflow lean.yml --branch main --status completed --limit 100 --json conclusion,event,updatedAt,url,headSha --jq ".[] | select(.event != \"schedule\") | $skip | \"\\(.updatedAt) \\(.conclusion) \\(.headSha) \\(.url)\"") || return 1
	runs=$(verdicts "$runs") || return 1
	window=" $(printf '%s' "$shas" | tr '\n' ' ') "
	verdicts=
	while read -r time state sha url; do
		case $window in
		*" $sha "*) verdicts="$verdicts$time $state run $url at $sha
" ;;
		esac
	done <<EOF
$runs
EOF
	for sha in $shas; do
		line=$(newest_status "$sha") || return 1
		[ -z "$line" ] || verdicts="$verdicts$line status of $sha
"
	done
	printf '%s' "$verdicts" | newest
}

# head_lean_green succeeds when the newest Lean verdict of HEAD_SHA is green.
head_lean_green() {
	runs=$(gh_call run list --repo "$REPOSITORY" --workflow lean.yml --commit "$HEAD_SHA" --status completed --json conclusion,updatedAt,url --jq ".[] | $skip | \"\\(.updatedAt) \\(.conclusion) \\(.url)\"") || return 1
	line=$(newest_status "$HEAD_SHA") || return 1
	verdict=$(printf '%s\n%s\n' "$runs" "$line" | newest)
	case $verdict in
	*" success" | *" success "*) return 0 ;;
	esac
	return 1
}

# head_rocq_green succeeds when the newest completed rocq run of HEAD_SHA
# with a verdict is green.
head_rocq_green() {
	conclusion=$(gh_call run list --repo "$REPOSITORY" --workflow rocq.yml --commit "$HEAD_SHA" --status completed --json conclusion --jq "map($skip) | .[0].conclusion // empty") || return 1
	[ "$conclusion" = success ]
}

gate() {
	status=0
	lean=$(main_lean_verdict) || {
		echo "main-gate: the Lean verdicts of main could not be read" >&2
		return 1
	}
	echo "lean on main: ${lean:-no verdict on the last 30 commits}"
	case $lean in
	"" | *" success "*) ;;
	*) status=1 ;;
	esac
	nightly=$(gh_call run list --repo "$REPOSITORY" --workflow lean.yml --event schedule --branch main --status completed --limit 30 --json conclusion,headSha,url --jq ".[] | $skip | \"\\(.conclusion) \\(.url) at \\(.headSha)\"") && nightly=$(first_verdict "$nightly") || {
		echo "main-gate: the nightly lean runs of main could not be read" >&2
		return 1
	}
	echo "nightly lean build on main: ${nightly:-no verdict}"
	case $nightly in
	"" | "success "*) ;;
	*)
		# Both lines end in the commit of their verdict.
		case $lean in
		*" success "*)
			relation=$(gh_call api "repos/$REPOSITORY/compare/${nightly##* }...${lean##* }" --jq .status) || {
				echo "main-gate: the order of the full and the nightly commit could not be read" >&2
				return 1
			}
			if [ "$relation" = ahead ]; then
				echo "main-gate: the full Lean gate is green on a later commit of main, which clears the nightly build"
			else
				status=1
			fi
			;;
		*) status=1 ;;
		esac
		;;
	esac
	rocq=$(gh_call run list --repo "$REPOSITORY" --workflow rocq.yml --branch main --status completed --limit 30 --json conclusion,url --jq ".[] | $skip | \"\\(.conclusion) \\(.url)\"") && rocq=$(first_verdict "$rocq") || {
		echo "main-gate: the rocq runs of main could not be read" >&2
		return 1
	}
	echo "rocq.yml on main: $rocq"
	case $rocq in
	"success "*) ;;
	*) status=1 ;;
	esac
	[ "$status" -ne 0 ] || return 0
	if head_lean_green && head_rocq_green; then
		echo "main-gate: main is red and both halves are green on this head; the pull request may repair it"
		return 0
	fi
	echo "main-gate: the latest full gate on main with a verdict is not a success; main is repaired before another merge" >&2
	return 1
}

# The self-test runs this script ($1) under a stub gh against each case.
# The stub answers from the files of the case directory CASE; a missing file
# answers nothing, and the file fail-KEY makes the call of that key fail.
self_test() {
	self=$1
	tmp=$(mktemp -d)
	trap 'rm -rf -- "$tmp" </dev/null' EXIT
	trap 'exit 130' INT
	trap 'exit 143' TERM
	cat >"$tmp/gh" <<'STUB'
#!/bin/sh
set -eu
case "$*" in
*"--workflow lean.yml --event schedule"*) key=nightly-runs ;;
*"--workflow lean.yml --branch main"*) key=lean-runs ;;
*"--workflow rocq.yml --branch main"*) key=rocq-runs ;;
*"--workflow lean.yml --commit"*) key=lean-head ;;
*"--workflow rocq.yml --commit"*) key=rocq-head ;;
*"commits?sha=main"*) key=main-shas ;;
*"/compare/"*)
	key=compare-${2#*/compare/}
	;;
*"/actions/runs/"*"/jobs"*)
	key=${2#*/runs/}
	key=jobs-${key%%/*}
	;;
*"/statuses"*)
	key=${2#*/commits/}
	key=status-${key%%/*}
	;;
*) exit 9 ;;
esac
[ ! -e "$CASE/fail-$key" ] || exit 1
[ ! -e "$CASE/$key" ] || cat "$CASE/$key"
STUB
	chmod +x "$tmp/gh"
	failures=0
	# expect EXIT NAME: runs the gate on case NAME and compares its exit.
	expect() {
		rc=0
		CASE="$tmp/$2" MAIN_GATE_GH="$tmp/gh" REPOSITORY=o/r HEAD_SHA=h \
			sh "$self" >/dev/null 2>&1 || rc=$?
		if [ "$rc" -ne "$1" ]; then
			echo "main-gate: self-test FAIL, case $2 returned $rc, expected $1"
			failures=$((failures + 1))
		fi
	}
	# mkcase NAME: main holds commits a and b, and rocq is green on main.
	mkcase() {
		mkdir -p "$tmp/$1"
		printf 'a\nb\n' >"$tmp/$1/main-shas"
		echo "success https://x/rocq" >"$tmp/$1/rocq-runs"
	}
	# A green status posted after a red run clears main.
	mkcase cleared
	echo "2026-12-17T22:39:18Z failure a https://x/lean" >"$tmp/cleared/lean-runs"
	echo "2026-12-18T03:04:21Z success" >"$tmp/cleared/status-a"
	expect 0 cleared
	# A red run after a green status holds.
	mkcase red-run-newer
	echo "2026-12-19T00:00:00Z failure b https://x/lean" >"$tmp/red-run-newer/lean-runs"
	echo "2026-12-18T03:04:21Z success" >"$tmp/red-run-newer/status-a"
	expect 1 red-run-newer
	# A red run on a commit outside the 30-commit window is no verdict.
	mkcase run-outside-window
	echo "2026-12-19T00:00:00Z failure z https://x/lean" >"$tmp/run-outside-window/lean-runs"
	echo "2026-12-18T03:04:21Z success" >"$tmp/run-outside-window/status-a"
	expect 0 run-outside-window
	# A red status on an older commit, posted last, holds.
	mkcase red-status-newer
	echo "2026-12-18T00:00:00Z success a https://x/lean" >"$tmp/red-status-newer/lean-runs"
	echo "2026-12-18T05:00:00Z success" >"$tmp/red-status-newer/status-a"
	echo "2026-12-18T06:00:00Z failure" >"$tmp/red-status-newer/status-b"
	expect 1 red-status-newer
	# An error status counts as red.
	mkcase error-status
	echo "2026-12-18T06:00:00Z error" >"$tmp/error-status/status-a"
	expect 1 error-status
	# Main with no Lean verdict passes the Lean half.
	mkcase no-verdict
	expect 0 no-verdict
	# A red rocq run holds.
	mkcase rocq-red
	echo "failure https://x/rocq" >"$tmp/rocq-red/rocq-runs"
	expect 1 rocq-red
	# A red run that GitHub never started is no verdict, in each of the three
	# lists; the run before it decides.
	mkcase unstarted-rocq
	printf 'failure https://x/7\nsuccess https://x/6\n' >"$tmp/unstarted-rocq/rocq-runs"
	echo unstarted >"$tmp/unstarted-rocq/jobs-7"
	expect 0 unstarted-rocq
	printf 'failure https://x/7\nfailure https://x/6\n' >"$tmp/unstarted-rocq/rocq-runs"
	expect 1 unstarted-rocq
	mkcase unstarted-lean
	echo "2026-12-19T00:00:00Z failure b https://x/7" >"$tmp/unstarted-lean/lean-runs"
	echo unstarted >"$tmp/unstarted-lean/jobs-7"
	expect 0 unstarted-lean
	mkcase unstarted-nightly
	printf 'failure https://x/7 at b\nsuccess https://x/6 at a\n' >"$tmp/unstarted-nightly/nightly-runs"
	echo unstarted >"$tmp/unstarted-nightly/jobs-7"
	expect 0 unstarted-nightly
	# A run whose jobs cannot be read holds, and so does one that started.
	: >"$tmp/unstarted-nightly/fail-jobs-7"
	expect 1 unstarted-nightly
	mkcase started-rocq
	printf 'failure https://x/7\nsuccess https://x/6\n' >"$tmp/started-rocq/rocq-runs"
	echo started >"$tmp/started-rocq/jobs-7"
	expect 1 started-rocq
	# An address without a run number is never looked up.
	mkcase unstarted-no-number
	printf 'failure https://x/run\nsuccess https://x/6\n' >"$tmp/unstarted-no-number/rocq-runs"
	echo unstarted >"$tmp/unstarted-no-number/jobs-run"
	expect 1 unstarted-no-number
	# The filter itself, on answers in the form GitHub gives.
	job='"conclusion":"failure","runner_id":0,"steps":[]'
	while IFS='|' read -r want answer; do
		got=$(printf '%s' "$answer" | jq -r "$never_started" 2>/dev/null) || got=error
		[ "$got" = "$want" ] || {
			echo "main-gate: self-test FAIL, the filter read $got, expected $want: $answer"
			failures=$((failures + 1))
		}
	done <<JOBS
unstarted|{"total_count":1,"jobs":[{$job}]}
unstarted|{"total_count":2,"jobs":[{$job},{"conclusion":"skipped","runner_id":0,"steps":[]}]}
started|{"total_count":2,"jobs":[{$job},{"conclusion":"cancelled","runner_id":0,"steps":[]}]}
started|{"total_count":1,"jobs":[{"conclusion":"failure","runner_id":7,"steps":[{"name":"build"}]}]}
started|{"total_count":1,"jobs":[{"conclusion":"failure","runner_id":0,"steps":[{"name":"build"}]}]}
started|{"total_count":1,"jobs":[{"conclusion":"failure","runner_id":7,"steps":[]}]}
started|{"total_count":101,"jobs":[{$job}]}
started|{"total_count":1,"jobs":[{"conclusion":"failure"}]}
started|{"total_count":1,"jobs":[{"conclusion":"failure","runner_id":null,"steps":null}]}
started|{"total_count":0,"jobs":[]}
JOBS
	# Main whose rocq runs all lack a verdict holds.
	mkcase unstarted-alone
	echo "failure https://x/7" >"$tmp/unstarted-alone/rocq-runs"
	echo unstarted >"$tmp/unstarted-alone/jobs-7"
	expect 1 unstarted-alone
	# A red nightly build holds without a full verdict.
	mkcase nightly-red
	echo "failure https://x/nightly at b" >"$tmp/nightly-red/nightly-runs"
	expect 1 nightly-red
	# A full gate green on a later commit, by status or by run, clears it.
	mkcase nightly-cleared
	echo "failure https://x/nightly at b" >"$tmp/nightly-cleared/nightly-runs"
	echo "2026-12-19T00:00:00Z success" >"$tmp/nightly-cleared/status-a"
	echo ahead >"$tmp/nightly-cleared/compare-b...a"
	expect 0 nightly-cleared
	mkcase nightly-cleared-by-run
	echo "failure https://x/nightly at b" >"$tmp/nightly-cleared-by-run/nightly-runs"
	echo "2026-12-19T00:00:00Z success a https://x/lean" >"$tmp/nightly-cleared-by-run/lean-runs"
	echo ahead >"$tmp/nightly-cleared-by-run/compare-b...a"
	expect 0 nightly-cleared-by-run
	# A full gate green on the same, an older or an unrelated commit does not.
	for relation in identical behind diverged; do
		mkcase "nightly-$relation"
		echo "failure https://x/nightly at b" >"$tmp/nightly-$relation/nightly-runs"
		echo "2026-12-19T00:00:00Z success" >"$tmp/nightly-$relation/status-a"
		echo "$relation" >"$tmp/nightly-$relation/compare-b...a"
		expect 1 "nightly-$relation"
	done
	# A full gate red on a later commit does not clear it, nor does a green
	# verdict that a newer red one follows.
	mkcase nightly-full-red
	echo "failure https://x/nightly at b" >"$tmp/nightly-full-red/nightly-runs"
	echo "2026-12-19T00:00:00Z success a https://x/lean" >"$tmp/nightly-full-red/lean-runs"
	echo "2026-12-19T01:00:00Z failure" >"$tmp/nightly-full-red/status-a"
	echo ahead >"$tmp/nightly-full-red/compare-b...a"
	expect 1 nightly-full-red
	# A cleared nightly build leaves a red rocq run red.
	mkcase nightly-cleared-rocq-red
	echo "failure https://x/nightly at b" >"$tmp/nightly-cleared-rocq-red/nightly-runs"
	echo "2026-12-19T00:00:00Z success" >"$tmp/nightly-cleared-rocq-red/status-a"
	echo ahead >"$tmp/nightly-cleared-rocq-red/compare-b...a"
	echo "failure https://x/rocq" >"$tmp/nightly-cleared-rocq-red/rocq-runs"
	expect 1 nightly-cleared-rocq-red
	# A head green in both halves repairs a nightly build that no later full
	# gate clears.
	mkcase nightly-behind-repair
	echo "failure https://x/nightly at b" >"$tmp/nightly-behind-repair/nightly-runs"
	echo "2026-12-19T00:00:00Z success" >"$tmp/nightly-behind-repair/status-a"
	echo behind >"$tmp/nightly-behind-repair/compare-b...a"
	echo "2026-12-19T00:00:00Z success" >"$tmp/nightly-behind-repair/status-h"
	echo success >"$tmp/nightly-behind-repair/rocq-head"
	expect 0 nightly-behind-repair
	# A failed read of the commit order holds, also for a green head.
	mkcase nightly-compare-unread
	echo "failure https://x/nightly at b" >"$tmp/nightly-compare-unread/nightly-runs"
	echo "2026-12-19T00:00:00Z success" >"$tmp/nightly-compare-unread/status-a"
	echo ahead >"$tmp/nightly-compare-unread/compare-b...a"
	echo "2026-12-19T00:00:00Z success" >"$tmp/nightly-compare-unread/status-h"
	echo success >"$tmp/nightly-compare-unread/rocq-head"
	: >"$tmp/nightly-compare-unread/fail-compare-b...a"
	expect 1 nightly-compare-unread
	# A green nightly build does not clear a red full gate.
	mkcase nightly-green
	echo "success https://x/nightly at b" >"$tmp/nightly-green/nightly-runs"
	expect 0 nightly-green
	echo "2026-12-18T06:00:00Z failure" >"$tmp/nightly-green/status-a"
	expect 1 nightly-green
	# A head green in both halves repairs a red nightly build.
	mkcase nightly-repair
	echo "failure https://x/nightly at b" >"$tmp/nightly-repair/nightly-runs"
	echo "2026-12-18T07:00:00Z success" >"$tmp/nightly-repair/status-h"
	echo success >"$tmp/nightly-repair/rocq-head"
	expect 0 nightly-repair
	# A head green in both halves repairs a red main.
	mkcase repair
	echo "2026-12-18T06:00:00Z failure" >"$tmp/repair/status-a"
	echo "2026-12-18T07:00:00Z success" >"$tmp/repair/status-h"
	echo success >"$tmp/repair/rocq-head"
	expect 0 repair
	# A head green by a lean run alone repairs too.
	mkcase repair-by-run
	echo "2026-12-18T06:00:00Z failure" >"$tmp/repair-by-run/status-a"
	echo "2026-12-18T07:00:00Z success https://x/lean" >"$tmp/repair-by-run/lean-head"
	echo success >"$tmp/repair-by-run/rocq-head"
	expect 0 repair-by-run
	# A head whose green lean run precedes a red status does not repair.
	mkcase head-status-newer-red
	echo "2026-12-18T06:00:00Z failure" >"$tmp/head-status-newer-red/status-a"
	echo "2026-12-18T07:00:00Z success https://x/lean" >"$tmp/head-status-newer-red/lean-head"
	echo "2026-12-18T08:00:00Z failure" >"$tmp/head-status-newer-red/status-h"
	echo success >"$tmp/head-status-newer-red/rocq-head"
	expect 1 head-status-newer-red
	# A head green in Lean alone does not repair.
	mkcase repair-lean-only
	echo "2026-12-18T06:00:00Z failure" >"$tmp/repair-lean-only/status-a"
	echo "2026-12-18T07:00:00Z success" >"$tmp/repair-lean-only/status-h"
	echo failure >"$tmp/repair-lean-only/rocq-head"
	expect 1 repair-lean-only
	# A head with no rocq verdict does not repair.
	mkcase rocq-head-none
	echo "2026-12-18T06:00:00Z failure" >"$tmp/rocq-head-none/status-a"
	echo "2026-12-18T07:00:00Z success" >"$tmp/rocq-head-none/status-h"
	expect 1 rocq-head-none
	# A red and a green verdict at one time read red.
	mkcase same-second
	echo "2026-12-18T06:00:00Z success a https://x/lean" >"$tmp/same-second/lean-runs"
	echo "2026-12-18T06:00:00Z failure" >"$tmp/same-second/status-b"
	expect 1 same-second
	# Failed reads hold the merge.
	for key in lean-runs nightly-runs main-shas status-a rocq-runs; do
		mkcase "fail-read-$key"
		: >"$tmp/fail-read-$key/fail-$key"
		expect 1 "fail-read-$key"
	done
	for key in lean-head status-h rocq-head; do
		mkcase "fail-head-$key"
		echo "2026-12-18T06:00:00Z failure" >"$tmp/fail-head-$key/status-a"
		echo "2026-12-18T07:00:00Z success https://x/lean" >"$tmp/fail-head-$key/lean-head"
		echo "2026-12-18T07:00:00Z success" >"$tmp/fail-head-$key/status-h"
		echo success >"$tmp/fail-head-$key/rocq-head"
		: >"$tmp/fail-head-$key/fail-$key"
		expect 1 "fail-head-$key"
	done
	mkcase empty-main
	: >"$tmp/empty-main/main-shas"
	expect 1 empty-main
	[ "$failures" -eq 0 ] || exit 1
	echo "main-gate: self-test ok"
}

case ${1-} in
--self-test)
	self_test "$0"
	exit 0
	;;
"") ;;
*)
	echo "usage: main_gate.sh [--self-test]" >&2
	exit 2
	;;
esac
[ -n "$REPOSITORY" ] && [ -n "$HEAD_SHA" ] || {
	echo "main_gate.sh: REPOSITORY and HEAD_SHA name the repository and the pull-request head" >&2
	exit 2
}
gate
