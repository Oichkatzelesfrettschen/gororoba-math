#!/bin/sh
# Usage: sh ci/check_iso_lift_columns.sh
# The gate of rocq/iso-lift-columns, the 16 rendered modules that certify
# columns 2 to 17 of the Iso -> N- lift over Q(i) (IsoLiftColumns.order lists
# them). It runs twice a week, once with the checker's own reduction, and on
# dispatch (the iso-lift-columns workflow) and is no part of ci/check_rocq.sh:
# the 16 modules hold 9.6 MB of source, compile in 19.5 to 40.5 s and 1.33
# to 2.00 GB each, and one kernel check with the checker's own reduction
# takes 147 s and 3.0 GB (column 16, measured 2026-12-04, Rocq 9.3.0, a
# 32-thread x86-64 host). From an export of HEAD outside the checkout, under
# the opam switch of ci/install_rocq.sh:
#   0. inventory: the files of the tree, at any depth, are the sources that
#      IsoLiftColumns.order lists, that file, kernel-assumptions.txt and
#      README.md; no source holds an admission, a declared assumption or a
#      switched-off kernel check (a textual scan, calibrated on planted
#      lines; step 3 is the authority).
#   1. closure: rocq/quantum compiles IsoLiftData and what it imports, under
#      the options of its _RocqProject.
#   2. compile: each module compiles with -w all,+default; the names of the
#      warning tags printed are exactly the two of allowed_warnings below,
#      both rows of ci/rocq-warnings/causes.tsv; the build prints three
#      lines "Closed under the global context" a module (the membership, the
#      evaluation identity and the instance over F_5) and no "Axioms:" line,
#      and the reader of those lines is calibrated on a module that prints
#      an axiom. A copy of the first module with one cofactor coefficient
#      raised by 1 must fail at the unification of its check with true.
#   3. kernel: rocq check -silent -o -norec re-checks each module in a
#      process of its own. -norec admits what the module imports: the
#      rocq/quantum and Stdlib modules that ci/check_rocq.sh checks. Every
#      context summary reports nothing relying on type-in-type, an unsafe
#      fixpoint or assumed positivity, and the axioms of all summaries are
#      exactly the lines of rocq/iso-lift-columns/kernel-assumptions.txt: 26
#      fields of Stdlib and Corelib modules, which -norec lists because it
#      admits those modules. Calibrated on a module that declares an axiom.
#   4. drift: when GOROROBA_QUANTUM names a gororoba-quantum checkout,
#      ci/quantum-sources/iso_lift_columns.py --check renders the tree again
#      from the pinned certificate files and requires it equal, and rejects
#      a copy with one changed coefficient. Without it the step reports skip.
# Environment: ROCQ_CHECK_VM (0, the default, or 1: the checker converts with
# the bytecode machine), ROCQ_JOBS (compile jobs, default 1: one compile
# peaks at 2.00 GB), ROCQ_BUILD_DIR (parent of the scratch directory, default
# $TMPDIR or /tmp; the objects take about 130 MB), GOROROBA_QUANTUM.
# Needs git, opam, tar, make and python3 (or PYTHON) on PATH; the drift step
# needs python-flint and sympy under it.
# Exit status: 0 every check passed, 1 a check failed, 2 a tool or the switch
# is missing.
set -eu
PYTHON=${PYTHON:-python3}
export PYTHON
allowed_warnings='deprecated-transitive-library-file-since-Stdlib-9.0
disj-pattern-notation'
closed_line='Closed under the global context'
closed_per_module=3

for tool in git opam tar make "$PYTHON"; do
  command -v "$tool" >/dev/null || {
    echo "check_iso_lift_columns: $tool is not on PATH (README.md, Toolchain)" >&2
    exit 2
  }
done
switch=rocq-9.3
check_machine=
case ${ROCQ_CHECK_VM:-0} in
0) ;;
1) check_machine='-bytecode-compiler yes' ;;
*)
  echo "check_iso_lift_columns: ROCQ_CHECK_VM is ${ROCQ_CHECK_VM}; it takes 0 or 1" >&2
  exit 2
  ;;
esac
jobs=${ROCQ_JOBS:-1}
opam switch list --short | grep -q -x -F "$switch" || {
  echo "check_iso_lift_columns: opam switch $switch does not exist; run sh ci/install_rocq.sh" >&2
  exit 2
}

# A relative GOROROBA_QUANTUM is read from the caller's directory, which the
# script leaves below; the checkout is required before any build starts.
quantum=
if [ -n "${GOROROBA_QUANTUM:-}" ]; then
  [ -f "$GOROROBA_QUANTUM/gororoba_quantum/cd_core.py" ] || {
    echo "check_iso_lift_columns: GOROROBA_QUANTUM names no gororoba-quantum checkout: $GOROROBA_QUANTUM" >&2
    exit 1
  }
  quantum=$(CDPATH='' cd -- "$GOROROBA_QUANTUM" && pwd)
fi
root=$(git -C "$(dirname "$0")" rev-parse --show-toplevel)
work=$(mktemp -d "${ROCQ_BUILD_DIR:-${TMPDIR:-/tmp}}/gororoba-math-iso.XXXXXXXX")
trap 'rm -r "$work" </dev/null' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
git -C "$root" archive HEAD rocq/quantum rocq/iso-lift-columns ci/quantum-sources ci/rocq-warnings/causes.tsv | tar -x -C "$work"
tree="$work/rocq/iso-lift-columns"
order="$tree/IsoLiftColumns.order"

fail() {
  echo "check_iso_lift_columns: $*" >&2
  exit 1
}
# run_logged LOG COMMAND...: runs the command with its output in LOG and, on
# failure, prints the end of LOG and fails.
run_logged() {
  log=$1
  shift
  "$@" >"$log" 2>&1 || {
    tail -n 40 "$log" >&2
    fail "failed: $* (log above)"
  }
}
# Prints the lines of the source files named as arguments that declare an
# admission, an assumption or a kernel-check switch. Status 0 with lines, 1
# without, 2 when grep could not read a file.
forbidden_lines() {
  grep -n -E '(^|[^A-Za-z0-9_])(Admitted|Admit|admit|Axioms?|Parameters?|Conjectures?|Hypothes[ie]s|Variables?|Context|bypass_check|Unset)([^A-Za-z0-9_]|$)' "$@"
}
# Prints the warning names of the build log $1: the first field of a
# bracketed tag that ends a line.
warning_names() {
  sed -n 's/^.*\[\([A-Za-z0-9._-]*\)\(,[A-Za-z0-9._,-]*\)\{0,1\}\]$/\1/p' "$1" | LC_ALL=C sort -u
}
# Succeeds when the build log $1 holds no line that opens a list of axioms
# and, in the output block of each module of the order file (from its
# "ROCQ compile MODULE.v" line, which --output-sync=target keeps beside its
# output), exactly $2 lines that report a closed statement; a closed line
# outside every listed module's block fails.
statements_closed() {
  ! grep -q '^Axioms:' "$1" || return 1
  awk -v line="$closed_line" -v want="$2" '
    FNR == NR { listed[$0] = 1; next }
    /^ROCQ compile / { current = $3; sub(/\.v$/, "", current); next }
    $0 == line { count[current]++ }
    END {
      bad = 0
      for (module in listed) if (count[module] + 0 != want) bad = 1
      for (module in count) if (!(module in listed)) bad = 1
      exit bad
    }' "$order" "$1"
}
# Prints a build log whose blocks follow the order file, with $1 closed lines
# in the first block, $2 in the second and $3 in every later one.
closed_log() {
  awk -v line="$closed_line" -v first="$1" -v second="$2" -v rest="$3" '
    { n = (NR == 1) ? first : (NR == 2) ? second : rest
      print "ROCQ compile " $0 ".v"
      for (i = 0; i < n; i++) print line }' "$order"
}
# Prints, sorted, the axiom names of the context summary in the log $1.
checked_axioms() {
  awk '/^\* Axioms:/ { inside = 1; next } /^\* / { inside = 0 } inside && NF { sub(/^[ \t]+/, ""); print }' "$1" | LC_ALL=C sort -u
}
# Succeeds when the context summary in the log $1 holds its Axioms section and
# reports nothing relying on type-in-type, an unsafe fixpoint or assumed
# positivity.
context_is_closed() {
  grep -q '^\* Axioms:' "$1" || return 1
  for line in '* Constants/Inductives relying on type-in-type: <none>' \
    '* Constants/Inductives relying on unsafe (co)fixpoints: <none>' \
    '* Inductives whose positivity is assumed: <none>'; do
    grep -q -x -F "$line" "$1" || return 1
  done
}
# Raises by 1 the real coefficient of the last cofactor term of the module $1.
raise_last_coefficient() {
  "$PYTHON" -I - "$1" <<'PY'
import re
import sys

path = sys.argv[1]
with open(path, encoding="utf-8") as handle:
    text = handle.read()
# The last sparse term (word%N, real, imaginary) of the file belongs to the cofactor table.
last = list(re.finditer(r"\((\d+)%N, (-?\d+), (-?\d+)\)", text))[-1]
changed = str(int(last.group(2)) + 1)
with open(path, "w", encoding="utf-8") as handle:
    handle.write(text[: last.start(2)] + changed + text[last.end(2) :])
PY
}

# 0. Inventory and the textual scan.
[ -s "$order" ] || fail "rocq/iso-lift-columns/IsoLiftColumns.order is absent or empty"
(cd "$tree" && find . ! -type d | sed 's|^\./||' | LC_ALL=C sort) >"$work/files.txt"
{
  sed 's/$/.v/' "$order"
  printf 'IsoLiftColumns.order\nREADME.md\nkernel-assumptions.txt\n'
} | LC_ALL=C sort >"$work/files-expected.txt"
diff "$work/files-expected.txt" "$work/files.txt" >"$work/inventory.diff" || {
  cat "$work/inventory.diff" >&2
  fail "the files of rocq/iso-lift-columns differ from IsoLiftColumns.order and the three named files (< expected, > tracked)"
}
modules=$(awk 'END { print NR }' "$order")
scan_status=0
(cd "$tree" && forbidden_lines ./*.v) >"$work/forbidden.txt" || scan_status=$?
case $scan_status in
0)
  head -n 20 "$work/forbidden.txt" >&2
  fail "a source of rocq/iso-lift-columns holds an admission, a declared assumption or a kernel-check switch"
  ;;
1) ;;
*) fail "the textual scan could not read the sources of rocq/iso-lift-columns (grep status $scan_status)" ;;
esac
mkdir "$work/mutant"
for planted in 'Axiom planted : False.' 'Admit Obligations.' 'Context (h : False).' 'Proof. Admitted.' 'Unset Guard Checking.'; do
  printf '%s\n' "$planted" >"$work/mutant/planted-line.v"
  forbidden_lines "$work/mutant/planted-line.v" >/dev/null || fail "calibration: the textual scan accepted the line: $planted"
done
printf 'Axiom planted : False.\nLemma uses_planted : False.\nProof. exact planted. Qed.\nPrint Assumptions uses_planted.\n' >"$work/mutant/PlantedAxiom.v"
echo "check_iso_lift_columns: $modules modules and three named files tracked; no admission, declared assumption or kernel-check switch"

# 1. The closure in rocq/quantum.
cd "$work/rocq/quantum"
run_logged "$work/quantum-makefile.log" opam exec --switch="$switch" -- rocq makefile --no-rocq-package-warning -f _RocqProject -o Makefile.rocq
run_logged "$work/quantum-closure.log" opam exec --switch="$switch" -- make -f Makefile.rocq --jobs="$jobs" IsoLiftData.vo
echo "check_iso_lift_columns: rocq/quantum compiled IsoLiftData and its imports"

# 2. The compile of the tree.
cd "$tree"
{
  printf -- '-Q . ""\n-Q ../quantum ""\n-arg -w\n-arg all,+default\n'
  sed 's/$/.v/' "$order"
} >_RocqProject
run_logged "$work/iso-makefile.log" opam exec --switch="$switch" -- rocq makefile --no-rocq-package-warning -f _RocqProject -o Makefile.rocq
run_logged "$work/iso-build.log" opam exec --switch="$switch" -- make --keep-going --output-sync=target -f Makefile.rocq --jobs="$jobs"
while IFS= read -r module; do
  [ -f "$module.vo" ] || fail "$module has no compiled object"
done <"$order"
printf 'Warning: one line [cal-one,cal,default]\nWarning: two lines\n[cal-two,cal]\nWarning: no category [cal-three]\n' >"$work/warning-calibration.log"
[ "$(warning_names "$work/warning-calibration.log" | tr '\n' ' ')" = 'cal-one cal-three cal-two ' ] || fail "calibration: the warning reader missed a tag shape"
warning_names "$work/iso-build.log" >"$work/warning-names.txt"
printf '%s\n' "$allowed_warnings" | LC_ALL=C sort >"$work/warning-allowed.txt"
diff "$work/warning-allowed.txt" "$work/warning-names.txt" >"$work/warnings.diff" || {
  cat "$work/warnings.diff" >&2
  fail "the warning names of the compile differ from allowed_warnings (< allowed, > printed); a fixed warning leaves the list in the same commit"
}
while IFS= read -r name; do
  cut -f 1 "$work/ci/rocq-warnings/causes.tsv" | grep -q -x -F "$name" || fail "ci/rocq-warnings/causes.tsv lacks the warning $name"
done <"$work/warning-allowed.txt"
statements_closed "$work/iso-build.log" "$closed_per_module" || fail "the build log lacks $closed_per_module closed statements in the block of some module, or lists an axiom"
closed_log "$closed_per_module" "$closed_per_module" "$closed_per_module" >"$work/closed-even.log"
statements_closed "$work/closed-even.log" "$closed_per_module" || fail "calibration: the reader of the closed statements rejected a log with $closed_per_module in every block"
closed_log $((closed_per_module + 1)) $((closed_per_module - 1)) "$closed_per_module" >"$work/closed-skew.log"
if statements_closed "$work/closed-skew.log" "$closed_per_module"; then
  fail "calibration: the reader of the closed statements accepted one block with a line more and the next with a line less"
fi
(cd "$work/mutant" && run_logged "$work/planted-compile.log" opam exec --switch="$switch" -- rocq compile -q -Q . "" PlantedAxiom.v)
cat "$work/iso-build.log" "$work/planted-compile.log" >"$work/closed-calibration.log"
if statements_closed "$work/closed-calibration.log" "$closed_per_module"; then
  fail "calibration: the reader of the closed statements accepted a log that lists an axiom"
fi
grep -v -x -F "$closed_line" "$work/iso-build.log" >"$work/closed-calibration.log" || true
if statements_closed "$work/closed-calibration.log" "$closed_per_module"; then
  fail "calibration: the reader of the closed statements accepted a log without them"
fi
first_module=$(sed -n 1p "$order")
cp "$tree/$first_module.v" "$work/mutant/$first_module.v"
raise_last_coefficient "$work/mutant/$first_module.v"
if cmp -s "$tree/$first_module.v" "$work/mutant/$first_module.v"; then
  fail "calibration: the mutant equals its source"
fi
if (cd "$work/mutant" && opam exec --switch="$switch" -- rocq compile -q -w all,+default -Q . "" -Q "$work/rocq/quantum" "" "$first_module.v") >"$work/mutant.log" 2>&1; then
  fail "calibration: $first_module compiled with one changed coefficient"
fi
grep -q 'Unable to unify' "$work/mutant.log" || {
  tail -n 20 "$work/mutant.log" >&2
  fail "calibration: the mutant of $first_module failed elsewhere than at the value of its check"
}
echo "check_iso_lift_columns: $modules modules compiled, $closed_per_module closed statements each; a copy of $first_module with one changed coefficient is rejected"

# 3. The kernel check, one process per module.
# shellcheck disable=SC2086 # check_machine holds two words or none
(cd "$work/mutant" && opam exec --switch="$switch" -- rocq check -silent -o $check_machine -Q . "" -norec PlantedAxiom) >"$work/planted-kernel.log" 2>&1 || true
checked_axioms "$work/planted-kernel.log" | grep -q -x -F 'PlantedAxiom.planted' || fail "calibration: the context summary of a module that declares an axiom omits it"
context_is_closed "$work/planted-kernel.log" || fail "calibration: the context reader rejected a summary with every section"
grep -v -F 'relying on type-in-type' "$work/planted-kernel.log" >"$work/context-partial.log" || true
if context_is_closed "$work/context-partial.log"; then
  fail "calibration: the context reader accepted a summary without its type-in-type line"
fi
: >"$work/context-empty.log"
if context_is_closed "$work/context-empty.log"; then
  fail "calibration: the context reader accepted an empty log"
fi
: >"$work/axioms-all.txt"
while IFS= read -r module; do
  # shellcheck disable=SC2086 # check_machine holds two words or none
  run_logged "$work/kernel-$module.log" opam exec --switch="$switch" -- rocq check -silent -o $check_machine -Q . "" -Q ../quantum "" -norec "$module"
  context_is_closed "$work/kernel-$module.log" || {
    cat "$work/kernel-$module.log" >&2
    fail "the context summary of $module lacks a section or reports an unchecked construct"
  }
  checked_axioms "$work/kernel-$module.log" >>"$work/axioms-all.txt"
done <"$order"
LC_ALL=C sort -u "$work/axioms-all.txt" >"$work/axioms.txt"
diff "$tree/kernel-assumptions.txt" "$work/axioms.txt" >"$work/axioms.diff" || {
  cat "$work/axioms.diff" >&2
  fail "the kernel checks differ from rocq/iso-lift-columns/kernel-assumptions.txt (< ledger, > checked)"
}
{
  cat "$work/axioms.txt"
  echo PlantedAxiom.planted
} | LC_ALL=C sort -u >"$work/axioms-planted.txt"
if diff "$tree/kernel-assumptions.txt" "$work/axioms-planted.txt" >/dev/null; then
  fail "calibration: the ledger comparison accepted a declared axiom"
fi
echo "check_iso_lift_columns: kernel check passed on $modules modules, one process each (${check_machine:-default conversion}); axioms match the ledger ($(grep -c . "$tree/kernel-assumptions.txt"))"

# 4. Drift against the pinned certificate files.
if [ -n "$quantum" ]; then
  mkdir "$work/drift-good" "$work/drift-mutant"
  for name in "$tree"/IsoLiftColumn*.v "$order"; do
    cp "$name" "$work/drift-good/"
    cp "$name" "$work/drift-mutant/"
  done
  GOROROBA_QUANTUM="$quantum" ISO_LIFT_COLUMNS_ROCQ="$work/drift-good" run_logged "$work/drift.log" "$PYTHON" -B -W error "$work/ci/quantum-sources/iso_lift_columns.py" --check
  cp "$work/mutant/$first_module.v" "$work/drift-mutant/$first_module.v"
  rc=0
  GOROROBA_QUANTUM="$quantum" ISO_LIFT_COLUMNS_ROCQ="$work/drift-mutant" "$PYTHON" -B -W error "$work/ci/quantum-sources/iso_lift_columns.py" --check >"$work/drift-mutant.log" 2>&1 || rc=$?
  [ "$rc" -eq 1 ] || {
    tail -n 10 "$work/drift-mutant.log" >&2
    fail "calibration: --check exited $rc, not 1, on a tree with one changed coefficient"
  }
  ln "$tree/$first_module.v" "$work/hard-link-calibration.v"
  rc=0
  GOROROBA_QUANTUM="$quantum" "$PYTHON" -B -W error "$work/ci/quantum-sources/iso_lift_columns.py" --write >"$work/hard-link.log" 2>&1 || rc=$?
  [ "$rc" -eq 2 ] && grep -q 'second hard link' "$work/hard-link.log" || {
    tail -n 10 "$work/hard-link.log" >&2
    fail "calibration: --write exited $rc on a tree whose $first_module.v has a second hard link"
  }
  echo "check_iso_lift_columns: the tree equals the rendering of the pinned certificate files; a changed coefficient and a write through a second hard link are rejected"
else
  echo "check_iso_lift_columns: skip drift: GOROROBA_QUANTUM names no gororoba-quantum checkout"
fi
echo "check_iso_lift_columns: passed"
