#!/bin/sh
# Usage: GOROROBA_QUANTUM=PATH sh ci/compare_three_plane.sh
# Compares the Lean digit split ThreePlane.split (ThreePlane.balance p v) of
# lean/GororobaMath/Algebra/ThreePlaneDigits.lean with three_plane_digits of
# gororoba_quantum/modular_echelon_gpu.py in the gororoba-quantum checkout at
# $GOROROBA_QUANTUM on every residue v of p = 2, 3, 251, 32497 and 32513,
# through ci/compare_three_plane.py, which also requires the comparison to
# reject a mutated reference (split threshold 126). Prints one summary line,
# then the gororoba-quantum commit and the sha256 of modular_echelon_gpu.py.
# Runs on demand, outside ci/check.sh, because it reads another repository and
# needs numpy under $PYTHON and a built GororobaMath.Algebra.ThreePlaneDigits.
# Exit status: 0 agreement, 1 a difference or an accepted mutant, 2 a tool
# or the checkout is missing. Writes only under a temporary directory it
# removes.
set -eu

PYTHON=${PYTHON:-python3}
for tool in git lake sha256sum "$PYTHON"; do
  command -v "$tool" >/dev/null || {
    echo "compare_three_plane: $tool is not on PATH" >&2
    exit 2
  }
done
"$PYTHON" -c 'import numpy' 2>/dev/null || {
  echo "compare_three_plane: numpy is not importable under $PYTHON" >&2
  exit 2
}
[ -n "${GOROROBA_QUANTUM:-}" ] || {
  echo "compare_three_plane: set GOROROBA_QUANTUM to a gororoba-quantum checkout" >&2
  exit 2
}
quantum=$GOROROBA_QUANTUM
source_file=gororoba_quantum/modular_echelon_gpu.py
[ -f "$quantum/$source_file" ] || {
  echo "compare_three_plane: $quantum/$source_file does not exist" >&2
  exit 2
}
quantum=$(CDPATH='' cd -- "$quantum" && pwd)

here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
work=$(mktemp -d)
trap 'rm -r "$work" </dev/null' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

moduli='2 3 251 32497 32513'
cat >"$work/ThreePlaneDump.lean" <<'EOF'
import GororobaMath.Algebra.ThreePlaneDigits

def main (args : List String) : IO Unit := do
  for a in args do
    let p : Int := a.toInt!
    for v in List.range p.toNat do
      let d := ThreePlane.split (ThreePlane.balance p (Int.ofNat v))
      IO.println s!"{p} {v} {d.1} {d.2.1} {d.2.2}"
EOF
cd "$root/lean"
# The moduli are separate arguments.
# shellcheck disable=SC2086
lake env lean --run "$work/ThreePlaneDump.lean" $moduli >"$work/lean.txt"
# shellcheck disable=SC2086
"$PYTHON" -B "$here/compare_three_plane.py" compare "$quantum/$source_file" "$work/lean.txt" $moduli
echo "compare_three_plane: gororoba-quantum $(git -C "$quantum" rev-parse HEAD), modular_echelon_gpu.py sha256 $(sha256sum "$quantum/$source_file" | cut -d' ' -f1)"
