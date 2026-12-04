#!/bin/sh
# Usage: GOROROBA_QUANTUM=PATH sh ci/compare_jordan_witness.sh
# Compares the Jordan witness of lean/GororobaMath/CayleyDickson/SedenionJordanWitness.lean with the retained
# record docs/evidence/cd-derivations-jordan/ of the gororoba-quantum checkout at $GOROROBA_QUANTUM
# (ci/compare_jordan_witness.py). Lean runs as a program under lake env lean --run and prints, with 16 integer
# coordinates per sedenion, the nine entries of each of witnessX, witnessY, symMul witnessX witnessX, the two sides
# of the identity, symMul (symMul (symMul X X) Y) X and symMul (symMul X X) (symMul Y X), and their difference.
# Python prints the same 54 entries from the functions hermitian and jordan of cd_derivations_jordan.py, which
# build the matrices and form the products; result.json stores no matrix, so the quantities come from those
# functions, and the units of the triple come from first_failure of its jordan_identity_H3 at D = 16. The
# reference first requires that the record's own scan of its family with identity_holds stops at that triple, so
# the Lean pair is the first failing member of the record's family. Before the verdict counts, the comparison must
# reject a reference whose last unit of the triple is raised by one, and a reference with one coordinate of the
# difference raised by one. Prints one summary line, then the gororoba-quantum commit and the sha256 of
# cd_derivations_jordan.py and result.json. Runs on demand, outside ci/check.sh, because it reads another
# repository and needs a built lean/.lake (the script runs lake build --no-build, which builds nothing).
# Exit status: 0 agreement, 1 a difference, an accepted mutant or a record that disagrees with itself, 2 not run:
# a tool, GOROROBA_QUANTUM or the record is missing (the message begins with skip) or the Lean module is stale.
# On a stale Lean module, Lake writes a .nobuild trace beside the module's trace in lean/.lake before the script
# exits 2; otherwise the script writes only under a temporary directory it removes.
set -eu

PYTHON=${PYTHON:-python3}
export PYTHON
for tool in git lake sha256sum "$PYTHON"; do
  command -v "$tool" >/dev/null || {
    echo "compare_jordan_witness: $tool is not on PATH" >&2
    exit 2
  }
done
[ -n "${GOROROBA_QUANTUM:-}" ] || {
  echo "compare_jordan_witness: skip: set GOROROBA_QUANTUM to a gororoba-quantum checkout" >&2
  exit 2
}
quantum=$GOROROBA_QUANTUM
record=docs/evidence/cd-derivations-jordan
for source in "$record/cd_derivations_jordan.py" "$record/result.json" gororoba_quantum/cd_core.py gororoba_quantum/parallel.py; do
  [ -f "$quantum/$source" ] || {
    echo "compare_jordan_witness: skip: $quantum/$source does not exist" >&2
    exit 2
  }
done
quantum=$(CDPATH='' cd -- "$quantum" && pwd)

here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
work=$(mktemp -d)
trap 'rm -r "$work" </dev/null' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

"$PYTHON" -I -B "$here/compare_jordan_witness.py" cases "$work/JordanWitness.lean"
cd "$root/lean"
lake build --no-build -q GororobaMath.CayleyDickson.SedenionJordanWitness >&2 || {
  echo "compare_jordan_witness: build the Lean library first (lake build in lean/)" >&2
  exit 2
}
lake env lean --run "$work/JordanWitness.lean" >"$work/lean.txt" || {
  echo "compare_jordan_witness: the Lean program failed" >&2
  exit 2
}
"$PYTHON" -I -B "$here/compare_jordan_witness.py" reference "$quantum" "$work/reference.txt"
for mutation in unit coordinate; do
  "$PYTHON" -I -B "$here/compare_jordan_witness.py" reference "$quantum" "$work/mutant-$mutation.txt" "$mutation" >/dev/null
  status=0
  "$PYTHON" -I -B "$here/compare_jordan_witness.py" compare "$work/lean.txt" "$work/mutant-$mutation.txt" \
    >/dev/null 2>"$work/mutant.err" || status=$?
  [ "$status" -eq 1 ] || {
    echo "compare_jordan_witness: the comparison did not reject the reference with the $mutation mutation (status $status)" >&2
    exit 1
  }
  echo "compare_jordan_witness: the $mutation mutation is rejected: $(sed -n '1s/^compare_jordan_witness: //p' "$work/mutant.err")"
done
"$PYTHON" -I -B "$here/compare_jordan_witness.py" compare "$work/lean.txt" "$work/reference.txt"
echo "compare_jordan_witness: gororoba-quantum $(git -C "$quantum" rev-parse HEAD)"
echo "compare_jordan_witness: cd_derivations_jordan.py sha256 $(sha256sum "$quantum/$record/cd_derivations_jordan.py" | cut -d' ' -f1)"
echo "compare_jordan_witness: result.json sha256 $(sha256sum "$quantum/$record/result.json" | cut -d' ' -f1)"
