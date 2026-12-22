#!/bin/sh
# Usage: GOROROBA_QUANTUM=PATH sh ci/compare_chain_volume.sh
# Compares Tower.chainAct of
# lean/GororobaMath/CayleyDickson/ChainVolumeElement.lean with the matrix that
# chain_volume_element of scripts/gpt_ada_crosswalk_checks.py composes in the
# gororoba-quantum checkout at $GOROROBA_QUANTUM, on all 128 basis indices
# (ci/compare_chain_volume.py). The function returns only a trace and two
# dimensions, so the reference records the units it passes to integer_left and
# multiplies those matrices in the same order. The comparison must also reject
# a reference whose first factor has column 5 negated. Runs on demand, outside
# ci/check.sh, because it reads another repository; $PYTHON needs numpy and
# sympy.
# Exit status: 0 agreement, 1 a difference or an accepted mutant, 2 a tool, the
# checkout or the Lean module is missing or stale. On a stale Lean module, Lake
# writes a .nobuild trace beside the module's trace in lean/.lake before the
# script exits 2; otherwise the script writes only under a temporary directory
# it removes.
set -eu

PYTHON=${PYTHON:-python3}
export PYTHON
for tool in git lake "$PYTHON"; do
  command -v "$tool" >/dev/null || {
    echo "compare_chain_volume: $tool is not on PATH" >&2
    exit 2
  }
done
[ -n "${GOROROBA_QUANTUM:-}" ] || {
  echo "compare_chain_volume: set GOROROBA_QUANTUM to a gororoba-quantum checkout" >&2
  exit 2
}
quantum=$GOROROBA_QUANTUM
[ -f "$quantum/scripts/gpt_ada_crosswalk_checks.py" ] || {
  echo "compare_chain_volume: $quantum holds no gpt_ada_crosswalk_checks.py" >&2
  exit 2
}
quantum=$(CDPATH='' cd -- "$quantum" && pwd)

here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
work=$(mktemp -d)
trap 'rm -r "$work" </dev/null' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

"$PYTHON" -I "$here/compare_chain_volume.py" cases "$work/Chain.lean"
cd "$root/lean"
lake build --no-build -q GororobaMath.CayleyDickson.ChainVolumeElement || {
  echo "compare_chain_volume: build the Lean library first (lake build in lean/)" >&2
  exit 2
}
lake env lean --run "$work/Chain.lean" >"$work/lean.txt"
"$PYTHON" -I "$here/compare_chain_volume.py" reference "$quantum" "$work/reference.txt"
"$PYTHON" -I "$here/compare_chain_volume.py" reference "$quantum" "$work/mutant.txt" mutate
"$PYTHON" -I "$here/compare_chain_volume.py" compare "$work/lean.txt" "$work/reference.txt"
status=0
"$PYTHON" -I "$here/compare_chain_volume.py" compare "$work/lean.txt" "$work/mutant.txt" >/dev/null 2>&1 || status=$?
[ "$status" -eq 1 ] || {
  echo "compare_chain_volume: the comparison did not reject the mutated reference (status $status)" >&2
  exit 1
}
echo "compare_chain_volume: the mutated reference is rejected"
echo "compare_chain_volume: gororoba-quantum $(git -C "$quantum" rev-parse HEAD)"
