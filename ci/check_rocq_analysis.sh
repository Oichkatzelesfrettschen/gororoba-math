#!/bin/sh
# Usage: ROCQ_ANALYSIS_BUILD_DIR=DIR sh ci/check_rocq_analysis.sh
# Compiles and kernel-checks the sources of rocq/analysis, which import
# rocq-mathcomp-analysis 1.20.0. The switch that ci/install_rocq.sh builds
# lacks that library, so ci/rocq_inventory.sh holds these sources uncompiled
# and no workflow runs this check; it runs on demand on an opam switch
# rocq-9.3 that holds the library (on the workstation, under the heavy-job
# lease).
# DIR is a directory that does not exist yet, outside the checkout. The check
# copies rocq/analysis there, requires modules.order to list every source,
# compiles the modules in that order under the logical root GororobaAnalysis
# with -w all,+default, and fails on a printed warning. It rejects a source
# that admits a goal, declares an assumption or switches a kernel check off
# (a textual scan; rocq check stays the authority), re-checks every module
# with rocq check -silent -o, and requires the axioms that check reports to
# equal the lines of rocq/analysis/kernel-assumptions.txt. Before the verdict
# counts, the scan must reject a planted copy of the first module that admits
# a goal, and the axiom comparison must reject the ledger without its first
# line.
# Exit status: 0 every check passes, 1 a check fails, 2 a tool, the switch or
# the library is missing, or DIR exists or lies inside the checkout. Writes
# only under DIR.
set -eu

switch=rocq-9.3
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
root=$(CDPATH='' cd -- "$here/.." && pwd)

: "${ROCQ_ANALYSIS_BUILD_DIR:?check_rocq_analysis: ROCQ_ANALYSIS_BUILD_DIR names a new directory outside the checkout}"
command -v opam >/dev/null || {
  echo "check_rocq_analysis: opam is not on PATH" >&2
  exit 2
}
version=$(opam list --switch="$switch" --installed --columns=version --short rocq-mathcomp-analysis 2>/dev/null || true)
[ "$version" = 1.20.0 ] || {
  echo "check_rocq_analysis: the switch $switch lacks rocq-mathcomp-analysis 1.20.0 (found: ${version:-none})" >&2
  exit 2
}
[ ! -e "$ROCQ_ANALYSIS_BUILD_DIR" ] || {
  echo "check_rocq_analysis: $ROCQ_ANALYSIS_BUILD_DIR exists" >&2
  exit 2
}
parent=$(CDPATH='' cd -- "$(dirname -- "$ROCQ_ANALYSIS_BUILD_DIR")" && pwd) || {
  echo "check_rocq_analysis: the parent of $ROCQ_ANALYSIS_BUILD_DIR does not exist" >&2
  exit 2
}
work=$parent/$(basename -- "$ROCQ_ANALYSIS_BUILD_DIR")
case $work/ in
"$root"/*)
  echo "check_rocq_analysis: $work lies inside the checkout" >&2
  exit 2
  ;;
esac
mkdir "$work"

fail() {
  echo "check_rocq_analysis: $*" >&2
  exit 1
}

# Prints each line of the sources $@ that admits a goal, declares an
# assumption or switches a kernel check off; fails when none does.
# grep exits 2 on an unreadable file; that status ends the run here, so
# a caller's if reads only a match (0) or no match (1).
unchecked_lines() {
  rc=0
  grep -n -E '(^|[^A-Za-z0-9_])(Admitted|admit|Axioms?|Parameters?|Conjectures?|bypass_check)([^A-Za-z0-9_]|$)|Unset (Guard|Positivity|Universe) Checking' "$@" || rc=$?
  [ "$rc" -le 1 ] || fail "cannot read $*"
  return "$rc"
}

# Fails unless the rocq check log $1 reports a predicative Set, no rewrite
# rules, no constant relying on type-in-type, on an unsafe fixpoint or on
# assumed positivity, and axioms that are exactly the lines of the ledger
# $2; prints the difference.
kernel_context_matches() {
  for line in '* Theory: Set is predicative' \
    '* Theory: Rewrite rules are not allowed' \
    '* Constants/Inductives relying on type-in-type: <none>' \
    '* Constants/Inductives relying on unsafe (co)fixpoints: <none>' \
    '* Inductives whose positivity is assumed: <none>'; do
    grep -q -x -F "$line" "$1" || {
      echo "the context summary lacks the line: $line"
      return 1
    }
  done
  awk '/^\* Axioms:/ { inside = 1; next } /^\* / { inside = 0 } inside && NF { sub(/^[ \t]+/, ""); print }' "$1" |
    LC_ALL=C sort -u >"$1.axioms"
  diff "$2" "$1.axioms"
}

cp -R "$root/rocq/analysis" "$work/analysis"
cd "$work/analysis"
modules=$(grep -v -x -e '' modules.order || true)
[ -n "$modules" ] || fail "rocq/analysis/modules.order names no module"
for module in $modules; do
  [ -f "$module.v" ] || fail "modules.order names $module, which has no source"
done
for source in ./*.v; do
  name=${source#./}
  grep -q -x -F "${name%.v}" modules.order || fail "$name is not a line of modules.order"
done

first=$(printf '%s\n' "$modules" | sed -n 1p)
mkdir "$work/planted"
{
  cat "$first.v"
  printf 'Lemma planted : False.\nProof.\nAdmitted.\n'
} >"$work/planted/$first.v"
unchecked_lines "$work/planted/$first.v" >/dev/null ||
  fail "calibration: the scan accepted a copy of $first.v that admits a goal"
if unchecked_lines ./*.v >&2; then
  fail "a source admits a goal, declares an assumption or switches a kernel check off (lines above)"
fi

for module in $modules; do
  log="$work/$module.compile.log"
  opam exec --switch="$switch" -- rocq compile -w all,+default -Q . GororobaAnalysis "$module.v" >"$log" 2>&1 || {
    cat "$log" >&2
    fail "$module.v does not compile"
  }
  rc=0
  grep -n '[Ww]arning' "$log" >&2 || rc=$?
  case $rc in
  0) fail "$module.v prints a warning (lines above)" ;;
  1) ;;
  *) fail "cannot read $log" ;;
  esac
done

set --
for module in $modules; do
  set -- "$@" "GororobaAnalysis.$module"
done
opam exec --switch="$switch" -- rocq check -silent -o -Q . GororobaAnalysis "$@" >"$work/check.log" 2>&1 || {
  tail -n 40 "$work/check.log" >&2
  fail "rocq check rejects a module"
}
sed 1d kernel-assumptions.txt >"$work/ledger-planted.txt"
if kernel_context_matches "$work/check.log" "$work/ledger-planted.txt" >/dev/null; then
  fail "calibration: the axiom comparison accepted the ledger without its first line"
fi
kernel_context_matches "$work/check.log" kernel-assumptions.txt >&2 ||
  fail "the kernel check differs from rocq/analysis/kernel-assumptions.txt (< ledger, > checked)"
echo "check_rocq_analysis: $(printf '%s\n' "$modules" | grep -c .) modules compile with no warning and pass rocq check; axioms match the ledger ($(grep -c . kernel-assumptions.txt) lines)"
