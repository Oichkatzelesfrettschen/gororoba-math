#!/bin/sh
# main_gate.sh: hold a pull request while the full gate on main reads red.
#
# The Lean half of the full gate runs on the compute workstation, and its
# result reaches GitHub as the commit status lean-full-gate on the commit it
# checked; a dispatched lean workflow run on main gives a verdict too. The
# newest Lean verdict of either kind decides: the completed lean runs of main
# (a cancelled or skipped run is no verdict) and the newest non-pending
# lean-full-gate status of each of the last 30 commits of main. Main with no
# Lean verdict passes the Lean half, since no scheduled run produces one. The
# Rocq half is the newest completed rocq run of main with a verdict. A pull
# request whose own head is green in both halves passes, so the repair of a
# red main can merge.
#
# Usage: REPOSITORY=OWNER/NAME HEAD_SHA=SHA sh main_gate.sh
#        sh main_gate.sh --self-test
# MAIN_GATE_GH names the gh command (the self-test sets a stub).
# Exit: 0 the pull request may merge; 1 main is red or a read failed; 2 a
# usage error.
set -eu

context="lean-full-gate"

# gh_call reads MAIN_GATE_GH at each call, so the self-test can set a stub.
gh_call() {
	"${MAIN_GATE_GH:-gh}" "$@"
}

# lean_verdict prints the newest Lean verdict of main as TIME STATE SOURCE,
# or nothing when main has none.
lean_verdict() {
	runs=$(gh_call run list --repo "$REPOSITORY" --workflow lean.yml --branch main --status completed --limit 30 --json conclusion,updatedAt,url --jq '.[] | select(.conclusion != "cancelled" and .conclusion != "skipped") | "\(.updatedAt) \(.conclusion) \(.url)"') || return 1
	shas=$(gh_call api "repos/$REPOSITORY/commits?sha=main&per_page=30" --jq '.[].sha') || return 1
	[ -n "$shas" ] || {
		echo "main-gate: the commit list of main is empty" >&2
		return 1
	}
	statuses=
	for sha in $shas; do
		line=$(newest_status "$sha") || return 1
		[ -z "$line" ] || statuses="$statuses$line status of $sha
"
	done
	printf '%s\n%s' "$runs" "$statuses" | sed '/^$/d' | LC_ALL=C sort -r | sed -n 1p
}

# newest_status prints TIME STATE of the newest non-pending lean-full-gate
# status of a commit, or nothing.
newest_status() {
	gh_call api "repos/$REPOSITORY/commits/$1/statuses" --jq "map(select(.context == \"$context\" and .state != \"pending\")) | .[0] // empty | \"\\(.updated_at) \\(.state)\""
}

green_run_on_head() {
	count=$(gh_call run list --repo "$REPOSITORY" --workflow "$1" --commit "$HEAD_SHA" --status completed --json conclusion --jq 'map(select(.conclusion == "success")) | length') || return 1
	case $count in
	"" | 0) return 1 ;;
	esac
}

lean_green_on_head() {
	green_run_on_head lean.yml && return 0
	line=$(newest_status "$HEAD_SHA") || return 1
	case $line in
	*" success") return 0 ;;
	esac
	return 1
}

gate() {
	status=0
	lean=$(lean_verdict) || {
		echo "main-gate: the Lean verdicts of main could not be read" >&2
		return 1
	}
	echo "lean on main: ${lean:-no verdict on the last 30 commits}"
	case $lean in
	"" | *" success "*) ;;
	*) status=1 ;;
	esac
	rocq=$(gh_call run list --repo "$REPOSITORY" --workflow rocq.yml --branch main --status completed --limit 30 --json conclusion,url --jq 'map(select(.conclusion != "cancelled" and .conclusion != "skipped")) | .[0] | "\(.conclusion) \(.url)"') || {
		echo "main-gate: the rocq runs of main could not be read" >&2
		return 1
	}
	echo "rocq.yml on main: $rocq"
	case $rocq in
	"success "*) ;;
	*) status=1 ;;
	esac
	[ "$status" -ne 0 ] || return 0
	if lean_green_on_head && green_run_on_head rocq.yml; then
		echo "main-gate: main is red and both halves are green on this head; the pull request may repair it"
		return 0
	fi
	echo "main-gate: the latest full gate on main with a verdict is not a success; main is repaired before another merge" >&2
	return 1
}

# The stub answers from the files of the case directory CASE; a missing file
# answers nothing, and the file fail-ARG makes the call with that first
# selector fail.
self_test() {
	tmp=$(mktemp -d)
	trap 'rm -rf -- "$tmp" </dev/null' EXIT
	trap 'exit 130' INT
	trap 'exit 143' TERM
	cat >"$tmp/gh" <<'STUB'
#!/bin/sh
set -eu
case "$*" in
*"--workflow lean.yml --branch main"*) key=lean-runs ;;
*"--workflow rocq.yml --branch main"*) key=rocq-runs ;;
*"--workflow lean.yml --commit"*) key=lean-head ;;
*"--workflow rocq.yml --commit"*) key=rocq-head ;;
*"commits?sha=main"*) key=main-shas ;;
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
		(CASE="$tmp/$2" MAIN_GATE_GH="$tmp/gh" REPOSITORY=o/r HEAD_SHA=h gate) >/dev/null 2>&1 || rc=$?
		if [ "$rc" -ne "$1" ]; then
			echo "main-gate: self-test FAIL, case $2 returned $rc, expected $1"
			failures=$((failures + 1))
		fi
	}
	mkcase() {
		mkdir -p "$tmp/$1"
		printf 'a\nb\n' >"$tmp/$1/main-shas"
		echo "success https://x/rocq" >"$tmp/$1/rocq-runs"
	}
	# A green status posted after a red run clears main.
	mkcase cleared
	echo "2026-12-17T22:39:18Z failure https://x/lean" >"$tmp/cleared/lean-runs"
	echo "2026-12-18T03:04:21Z success" >"$tmp/cleared/status-a"
	expect 0 cleared
	# A red run after a green status holds.
	mkcase red-run-newer
	echo "2026-12-19T00:00:00Z failure https://x/lean" >"$tmp/red-run-newer/lean-runs"
	echo "2026-12-18T03:04:21Z success" >"$tmp/red-run-newer/status-b"
	expect 1 red-run-newer
	# A red status on an older commit, posted last, holds.
	mkcase red-status-newer
	echo "2026-12-18T00:00:00Z success https://x/lean" >"$tmp/red-status-newer/lean-runs"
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
	# A head green in both halves repairs a red main.
	mkcase repair
	echo "2026-12-18T06:00:00Z failure" >"$tmp/repair/status-a"
	echo "2026-12-18T07:00:00Z success" >"$tmp/repair/status-h"
	echo 1 >"$tmp/repair/rocq-head"
	expect 0 repair
	# A head green in Lean alone does not.
	mkcase repair-lean-only
	echo "2026-12-18T06:00:00Z failure" >"$tmp/repair-lean-only/status-a"
	echo "2026-12-18T07:00:00Z success" >"$tmp/repair-lean-only/status-h"
	echo 0 >"$tmp/repair-lean-only/rocq-head"
	expect 1 repair-lean-only
	# Failed reads hold the merge.
	for key in lean-runs main-shas status-a rocq-runs; do
		mkcase "fail-read-$key"
		: >"$tmp/fail-read-$key/fail-$key"
		expect 1 "fail-read-$key"
	done
	mkcase empty-main
	: >"$tmp/empty-main/main-shas"
	expect 1 empty-main
	[ "$failures" -eq 0 ] || exit 1
	echo "main-gate: self-test ok"
}

case ${1-} in
--self-test)
	self_test
	exit 0
	;;
"") ;;
*)
	echo "usage: main_gate.sh [--self-test]" >&2
	exit 2
	;;
esac
: "${REPOSITORY:?main_gate.sh: REPOSITORY is unset}" "${HEAD_SHA:?main_gate.sh: HEAD_SHA is unset}"
gate
