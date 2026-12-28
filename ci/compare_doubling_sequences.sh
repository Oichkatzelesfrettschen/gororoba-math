#!/bin/sh
# Usage: GOROROBA_QUANTUM=PATH sh ci/compare_doubling_sequences.sh
# Compares Tower.seqMul of lean/GororobaMath/CayleyDickson/DoublingSequences.lean, printed over the
# integers by lean/audit/DoublingSequenceTable.lean, with built of scripts/cd_doubling_formulas.py of
# the gororoba-quantum checkout at $GOROROBA_QUANTUM (ci/compare_doubling_sequences.py), on every
# sequence of the four formulas of length 1 to 3, 84 tables. The comparison must also report a
# difference against a Python table with one constant negated before any verdict counts. Runs on
# demand, outside ci/check.sh, because it reads another repository.
# Exit status: 0 every table identical, 1 a table differs or the mutant is accepted, 2 a tool or the
# checkout is missing or a table producer fails. Writes only under a temporary directory it removes.
set -eu

PYTHON=${PYTHON:-python3}
for tool in git lake cmp diff grep sha256sum "$PYTHON"; do
  command -v "$tool" >/dev/null || {
    echo "compare_doubling_sequences: $tool is not on PATH" >&2
    exit 2
  }
done
[ -n "${GOROROBA_QUANTUM:-}" ] && [ -f "$GOROROBA_QUANTUM/scripts/cd_doubling_formulas.py" ] || {
  echo "compare_doubling_sequences: set GOROROBA_QUANTUM to a gororoba-quantum checkout" >&2
  exit 2
}
root=$(git -C "$(dirname "$0")" rev-parse --show-toplevel)
work=$(mktemp -d)
trap 'rm -r "$work" </dev/null' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

seqs=""
for a in 0 1 2 3; do
  seqs="$seqs $a"
  for b in 0 1 2 3; do
    seqs="$seqs $a$b"
    for c in 0 1 2 3; do seqs="$seqs $a$b$c"; done
  done
done
# shellcheck disable=SC2086
(cd "$root/lean" && lake env lean --run audit/DoublingSequenceTable.lean $seqs) >"$work/lean.txt" || {
  echo "compare_doubling_sequences: the Lean table failed" >&2
  exit 2
}
# shellcheck disable=SC2086
"$PYTHON" "$root/ci/compare_doubling_sequences.py" $seqs >"$work/python.txt" || {
  echo "compare_doubling_sequences: the Python table failed" >&2
  exit 2
}
# shellcheck disable=SC2086
"$PYTHON" "$root/ci/compare_doubling_sequences.py" --mutate $seqs >"$work/mutant.txt" || exit 2
if cmp -s "$work/lean.txt" "$work/mutant.txt"; then
  echo "compare_doubling_sequences: the mutated table was accepted" >&2
  exit 1
fi
if cmp -s "$work/lean.txt" "$work/python.txt"; then
  echo "compare_doubling_sequences: 84 tables identical ($(grep -c -v '^seq' "$work/lean.txt") lines)"
  echo "gororoba-quantum $(git -C "$GOROROBA_QUANTUM" rev-parse --short HEAD 2>/dev/null || echo "(no git checkout)"), cd_doubling_formulas.py sha256 $(sha256sum "$GOROROBA_QUANTUM/scripts/cd_doubling_formulas.py" | cut -d' ' -f1)"
  exit 0
fi
echo "compare_doubling_sequences: the tables differ" >&2
diff "$work/lean.txt" "$work/python.txt" | head -5 >&2
exit 1
