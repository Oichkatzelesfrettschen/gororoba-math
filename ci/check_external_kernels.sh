#!/bin/sh
# Usage: sh ci/check_external_kernels.sh
# Checks every Lean row of ci/headline-results.tsv with the external checkers
# that the Lean toolchain of lean/lean-toolchain bundles in its bin directory.
# For each solution module, leanexport writes the module's headline theorems
# together with every declaration they depend on, Mathlib and Lean core
# included, and up to three checkers read that file:
#   - con-leche --verified, a checker written in Lean whose main theorem
#     states that a file declaring a theorem of type False is never accepted
#     in this mode (ConLeche.no_False_declaration);
#   - con-ron --verified, a Rust checker with the same statement proved about
#     its pipeline on an Aeneas model;
#   - nanoda_bin, a type checker for Lean written independently in Rust, with
#     propext, Classical.choice and Quot.sound as the only permitted axioms.
#     Lean 4.38.0-rc2 ships without it: upstream PR 16903 stops bundling it
#     until it follows the kernel changes of PR 14977. On that toolchain, and
#     on no other, the script runs two checkers and says so in its verdict.
# The soundness statements above are those of each tool's --help text; con-ron
# states that its proofs still assume, as hypotheses, that the driver runs the
# extracted stages in the order it does on the file's bytes.
# ci/external_kernel_export.py first requires each requested theorem to be
# declared as a theorem in the export and the export to declare no axiom
# beyond those three, so the axiom rule does not rest on any one checker
# (con-leche and con-ron decline a non-standard axiom with status 2, and nanoda
# exits 1 under its hard-error rule; measured on AuditFixture.declaredAxiom).
# nanoda reports a verdict only through its exit status and log, and one status
# covers several outcomes, so nanoda_verdict reads both: 0 is an accept; 1 with
# "Error: export file declares unpermitted axiom" is a rejection, and so is 101
# with a panic in the type checker (src/tc.rs, src/inductive.rs, src/quot.rs)
# carrying one of its verdict messages (a failed definitional-equality
# assertion, a term that is not a sort or a function type, a non-positive
# occurrence); every other outcome is an error, among them 1 on an unreadable
# export ("Failed to open export file"), 101 on a missing declaration
# ("declaration not found in infer_const"), from the parser on a malformed
# export (src/parser.rs) or on an unreadable configuration (src/util.rs), and a
# signal (measured with the nanoda_bin of Lean 4.35.0, 2026-11-24).
# Calibration comes first: every checker must reject ReplayFixture.bogus of
# lean/ReplayFixture.lean (type False, added with the kernel switched off),
# and con-leche and con-ron must name it; nanoda_verdict must read a missing
# export and an unreadable configuration as errors, the export of
# AuditFixture.usesDeclaredAxiom as a rejection under the strict configuration
# and as an error once the axiom rule is relaxed (nanoda then panics on the
# missing axiom); the export check must refuse
# AuditFixture.usesDeclaredAxiom of lean/AuditFixture.lean; and every checker
# must accept CayleyDickson.Tower.e_mul_e.
# Runs on demand, outside ci/check.sh. The largest closure, that of
# CayleyDickson.HalfFold, ran to 3.2 million export lines (measured 2026-11-20,
# Lean 4.35.0, docs/archive/measurements/external-kernels.md).
# Needs git, lake (elan, with the toolchain of lean/lean-toolchain) and Python 3
# (PYTHON, default python3). Exit status: 0 every theorem accepted by every
# checker, 1 a checker rejected a theorem, 2 calibration failed, a tool is
# missing, an export does not match its request, or a checker failed to run.
# Writes only under a temporary directory it removes, besides Lake's build
# outputs.
set -eu

PYTHON=${PYTHON:-python3}
for tool in git lake "$PYTHON"; do
  command -v "$tool" >/dev/null || {
    echo "check_external_kernels: $tool is not on PATH" >&2
    exit 2
  }
done
root=$(git rev-parse --show-toplevel) || exit 2

work=''
trap 'status=$?; [ -z "$work" ] || rm -r "$work" </dev/null || :; exit "$status"' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
work=$(mktemp -d) || exit 2

cd "$root/lean" || exit 2
prefix=$(lake env lean --print-prefix) || exit 2
bin=$prefix/bin
nanoda=yes
checkers=3
if [ "$(cat lean-toolchain)" = leanprover/lean4:v4.38.0-rc2 ] && [ ! -e "$bin/nanoda_bin" ]; then
  nanoda=no
  checkers=2
  echo "check_external_kernels: nanoda: not run, this toolchain bundles none"
fi
set -- leanexport con-leche con-ron
[ "$nanoda" = no ] || set -- "$@" nanoda_bin
for tool in "$@"; do
  [ -x "$bin/$tool" ] || {
    echo "check_external_kernels: $bin/$tool is missing; the toolchain of lean/lean-toolchain bundles no external checkers" >&2
    exit 2
  }
done
lake build GororobaMath ReplayFixture AuditFixture >"$work/build.log" 2>&1 || {
  echo "check_external_kernels: lake build failed (log follows)" >&2
  tail -20 "$work/build.log" >&2
  exit 2
}

# nanoda_verdict STATUS LOG: prints accept, reject or error for one nanoda_bin
# run that exited with STATUS and wrote LOG. A rejection needs a verdict
# message the type checker prints (the strings below occur in the bundled
# binary) and no message of a failure outside the type check; the log is read
# line by line, not by position, since the checking threads write to it
# concurrently.
nanoda_verdict() {
  case $1 in
    0) echo accept ;;
    1)
      if grep -q '^Error: export file declares unpermitted axiom ' "$2"; then
        echo reject
      else
        echo error
      fi
      ;;
    101)
      if grep -q -F -e 'declaration not found' -e 'was not found in the environment' \
        -e 'failed to spawn' -e 'stack_size_bytes' -e 'memory allocation of' \
        -e 'has overflowed its stack' -e 'failed to open' \
        -e 'panicked at src/parser.rs' -e 'panicked at src/util.rs' "$2"; then
        echo error
      elif grep -q -E 'src/(tc|inductive|quot)[.]rs:' "$2" \
        && grep -q -F -e 'assertion failed: self.def_eq(' \
          -e 'could not produce a sort' -e 'could not produce a pi' \
          -e 'could not infer a sort' -e 'expected a sort' \
          -e 'non-positive occurrence' \
          -e 'Constructor argument was too large for the corresponding inductive type' "$2"; then
        echo reject
      else
        echo error
      fi
      ;;
    *) echo error ;;
  esac
}

# check MODULE THEOREM...: prints accepted, rejected or error, and returns
# 0, 1 or 2; the checkers' output stays in $work for the caller.
check() {
  module=$1
  shift
  lake env "$bin/leanexport" "$module" -- "$@" >"$work/export.ndjson" 2>"$work/export.err" || {
    echo error
    return 2
  }
  "$PYTHON" -I "$root/ci/external_kernel_export.py" "$work/export.ndjson" "$@" >"$work/export.txt" 2>>"$work/export.err" || {
    echo error
    return 2
  }
  printf '{"export_file_path": "%s", "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": true, "nat_extension": true, "string_extension": true, "num_threads": 8}\n' "$work/export.ndjson" >"$work/nanoda.json" || {
    echo error
    return 2
  }
  rejected=0
  : >"$work/verdicts.txt"
  if "$bin/con-leche" --verified --jobs=8 "$work/export.ndjson" >"$work/con-leche.log" 2>&1; then
    echo "con-leche accept" >>"$work/verdicts.txt"
  elif grep -q '^con-leche: invalid: ' "$work/con-leche.log"; then
    rejected=1
    echo "con-leche reject" >>"$work/verdicts.txt"
  else
    echo error
    return 2
  fi
  if "$bin/con-ron" --verified --jobs=8 "$work/export.ndjson" >"$work/con-ron.log" 2>&1; then
    echo "con-ron accept" >>"$work/verdicts.txt"
  elif grep -q '^con-ron: rejected: ' "$work/con-ron.log"; then
    rejected=1
    echo "con-ron reject" >>"$work/verdicts.txt"
  else
    echo error
    return 2
  fi
  if [ "$nanoda" = yes ]; then
    status=0
    "$bin/nanoda_bin" "$work/nanoda.json" >"$work/nanoda.log" 2>&1 || status=$?
    case $(nanoda_verdict "$status" "$work/nanoda.log") in
      accept) echo "nanoda accept" >>"$work/verdicts.txt" ;;
      reject)
        rejected=1
        echo "nanoda reject" >>"$work/verdicts.txt"
        ;;
      *)
        echo "nanoda error (status $status)" >>"$work/verdicts.txt"
        echo error
        return 2
        ;;
    esac
  fi
  if [ "$rejected" = 1 ]; then
    echo rejected
    return 1
  fi
  echo accepted
}

show_logs() {
  for log in export.err con-leche.log con-ron.log nanoda.log; do
    [ -s "$work/$log" ] && { echo "--- $log" >&2; tail -5 "$work/$log" >&2; }
  done
  return 0
}

verdict=$(check ReplayFixture ReplayFixture.bogus) || :
named=$(grep -l 'ReplayFixture.bogus' "$work/con-leche.log" "$work/con-ron.log" | wc -l) || :
rejects=$(grep -c ' reject$' "$work/verdicts.txt") || :
if [ "$verdict" != rejected ] || [ "$rejects" != "$checkers" ] || [ "$named" != 2 ]; then
  echo "check_external_kernels: calibration: ReplayFixture.bogus was $verdict ($(tr '\n' ' ' <"$work/verdicts.txt")), named by $named of con-leche and con-ron; expected rejected by all $checkers and named by both" >&2
  show_logs
  exit 2
fi
# The error arm: an export path that does not exist (status 1) and a
# configuration that is not JSON (status 101 from src/util.rs).
for fixture in missing-export bad-config; do
  [ "$nanoda" = yes ] || break
  if [ "$fixture" = missing-export ]; then
    printf '{"export_file_path": "%s", "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": true, "num_threads": 1}\n' "$work/missing.ndjson" >"$work/nanoda-cal.json"
  else
    printf 'not json\n' >"$work/nanoda-cal.json"
  fi
  status=0
  "$bin/nanoda_bin" "$work/nanoda-cal.json" >"$work/nanoda-cal.log" 2>&1 || status=$?
  reading=$(nanoda_verdict "$status" "$work/nanoda-cal.log")
  [ "$reading" = error ] || {
    echo "check_external_kernels: calibration: nanoda on $fixture exited $status and read as $reading; expected error" >&2
    tail -5 "$work/nanoda-cal.log" >&2
    exit 2
  }
done
verdict=$(check AuditFixture AuditFixture.usesDeclaredAxiom) || :
grep -q 'axioms outside the allow list: AuditFixture.declaredAxiom' "$work/export.err" || {
  echo "check_external_kernels: calibration: the export check did not refuse AuditFixture.declaredAxiom (verdict $verdict)" >&2
  show_logs
  exit 2
}
# The same export, given to nanoda directly: its strict axiom rule must reject
# it (status 1), and with the rule relaxed its missing-declaration panic in
# src/tc.rs must read as an error, not as a rejection.
for hard in true false; do
  [ "$nanoda" = yes ] || break
  printf '{"export_file_path": "%s", "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": %s, "nat_extension": true, "string_extension": true, "num_threads": 8}\n' "$work/export.ndjson" "$hard" >"$work/nanoda-cal.json"
  status=0
  "$bin/nanoda_bin" "$work/nanoda-cal.json" >"$work/nanoda-cal.log" 2>&1 || status=$?
  reading=$(nanoda_verdict "$status" "$work/nanoda-cal.log")
  if [ "$hard" = true ]; then expected=reject; else expected=error; fi
  [ "$reading" = "$expected" ] || {
    echo "check_external_kernels: calibration: nanoda on AuditFixture.usesDeclaredAxiom with unpermitted_axiom_hard_error $hard exited $status and read as $reading; expected $expected" >&2
    tail -5 "$work/nanoda-cal.log" >&2
    exit 2
  }
done
verdict=$(check GororobaMath.CayleyDickson.Tower CayleyDickson.Tower.e_mul_e) || :
accepts=$(grep -c ' accept$' "$work/verdicts.txt") || :
[ "$verdict" = accepted ] && [ "$accepts" = "$checkers" ] || {
  echo "check_external_kernels: calibration: CayleyDickson.Tower.e_mul_e was $verdict ($(tr '\n' ' ' <"$work/verdicts.txt")), expected accepted by all $checkers" >&2
  show_logs
  exit 2
}

awk -F '\t' 'NR > 1 && $1 == "lean" { sub(/^lean\//, "", $2); sub(/\.lean$/, "", $2); gsub(/\//, ".", $2); print $2, $3 }' \
  "$root/ci/headline-results.tsv" >"$work/rows.txt" || exit 2
sort -o "$work/rows.txt" "$work/rows.txt" || exit 2
rows=$(wc -l <"$work/rows.txt")
[ "$rows" -gt 0 ] || {
  echo "check_external_kernels: ci/headline-results.tsv lists no Lean row" >&2
  exit 2
}
cut -d ' ' -f 1 "$work/rows.txt" | uniq >"$work/modules.txt" || exit 2
failed=0
checked=0
while IFS= read -r module; do
  theorems=$(awk -v m="$module" '$1 == m { print $2 }' "$work/rows.txt")
  count=$(printf '%s\n' "$theorems" | wc -l)
  # shellcheck disable=SC2086 # one argument per theorem name
  verdict=$(check "$module" $theorems) || :
  echo "check_external_kernels: $module ($count theorems): $verdict; $(cat "$work/export.txt" 2>/dev/null)"
  case $verdict in
    accepted) checked=$((checked + count)) ;;
    rejected) failed=1; checked=$((checked + count)); cat "$work/verdicts.txt" >&2; show_logs ;;
    *) show_logs; exit 2 ;;
  esac
done <"$work/modules.txt"
[ "$checked" = "$rows" ] || {
  echo "check_external_kernels: checked $checked of $rows theorems" >&2
  exit 2
}
[ "$failed" = 0 ] || exit 1
if [ "$nanoda" = yes ]; then
  echo "check_external_kernels: all $rows headline theorems accepted by con-leche, con-ron and nanoda"
else
  echo "check_external_kernels: all $rows headline theorems accepted by con-leche and con-ron; nanoda not run"
fi
