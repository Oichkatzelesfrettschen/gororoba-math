#!/bin/sh
# Usage: GOROROBA_QUANTUM=PATH sh ci/compare_wheel_elimination.sh
# Compares WheelElimination.solve of
# lean/GororobaMath/LinearAlgebra/WheelElimination.lean over the rationals
# with gororoba_quantum/wheel_algebra.py in the gororoba-quantum checkout at
# $GOROROBA_QUANTUM: over the wheel with solve, each component as its value,
# infinity or bottom, and over the common meadow with meadow_solve, each
# component as its value or the error. The systems are every 2 x 2 matrix over
# {-1, 0, 1} and every 29th 3 x 3 one, each with every right side over
# {-1, 0, 1}, and fixed systems with other rational entries at sizes 1 to 4.
# The comparator must also reject three mutated references: a reciprocal of zero
# that is bottom in place of infinity, a meadow with 0^-1 = 0, and a loop whose
# elimination passes start one row late. Prints one
# summary line, then the gororoba-quantum commit and the sha256 of
# wheel_algebra.py. Runs on demand, outside ci/check.sh, because it reads
# another repository.
# Exit status: 0 agreement, 1 a difference or an accepted mutant, 2 a tool or
# the checkout is missing. Writes only under a temporary directory it removes.
set -eu

PYTHON=${PYTHON:-python3}
for tool in git lake sha256sum "$PYTHON"; do
  command -v "$tool" >/dev/null || {
    echo "compare_wheel_elimination: $tool is not on PATH" >&2
    exit 2
  }
done
quantum=${GOROROBA_QUANTUM:?compare_wheel_elimination: set GOROROBA_QUANTUM to a gororoba-quantum checkout}
source=gororoba_quantum/wheel_algebra.py
[ -f "$quantum/$source" ] || {
  echo "compare_wheel_elimination: $quantum/$source does not exist" >&2
  exit 2
}
quantum=$(CDPATH='' cd -- "$quantum" && pwd)

here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
work=
trap 'status=$?; [ -z "$work" ] || rm -r "$work" </dev/null || :; exit "$status"' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
work=$(mktemp -d)

"$PYTHON" -B "$here/compare_wheel_elimination.py" cases "$work/cases.txt" "$work/WheelCases.lean"
for kind in reference mutant-inverse mutant-meadow mutant-loop; do
  "$PYTHON" -B "$here/compare_wheel_elimination.py" "$kind" "$quantum" "$work/cases.txt" "$work/$kind.txt"
done
cd "$root/lean"
lake env lean --run "$work/WheelCases.lean" "$work/cases.txt" >"$work/lean.txt"
"$PYTHON" -B "$here/compare_wheel_elimination.py" compare "$work/reference.txt" "$work/lean.txt" || exit 1
for kind in mutant-inverse mutant-meadow mutant-loop; do
  status=0
  "$PYTHON" -B "$here/compare_wheel_elimination.py" compare "$work/$kind.txt" "$work/lean.txt" >/dev/null 2>&1 || status=$?
  [ "$status" -eq 3 ] || {
    echo "compare_wheel_elimination: the comparison with $kind ended with status $status, not 3" >&2
    exit 1
  }
done
echo "compare_wheel_elimination: gororoba-quantum $(git -C "$quantum" rev-parse HEAD), wheel_algebra.py sha256 $(sha256sum "$quantum/$source" | cut -d' ' -f1)"
