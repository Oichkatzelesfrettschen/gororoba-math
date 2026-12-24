#!/bin/sh
# Usage: GOROROBA_QUANTUM=PATH sh ci/compare_twist_phase.sh
# Compares the phase-referenced twist readout of lean/GororobaMath/CayleyDickson/TwistPhaseReadout.lean
# (probeVec, probZero, probPlus, probMinus, twMul, idPureTwist, qindTwist) with scripts/a5_twist_phase_reference.py
# and scripts/a5_twist_moments.py in the gororoba-quantum checkout at $GOROROBA_QUANTUM
# (ci/compare_twist_phase.py). Lean runs as a program under lake env lean --run over the rationals and prints:
#   - all 31 recovered columns (961 entries each) of idPureTwist and qindTwist via probeVec and probZero/Plus/Minus,
#   - the unit Gram trace (divided by 4 to match the halved twisted product) on five pure basis units (1, 2, 10, 15, 31)
#     for both twists,
#   - all 32 coordinate intensities and the phase-referenced contrast (probPlus - probMinus) on column 10 (probe (1, 11))
#     for both twists.
# Python prints the same values from a5_twist_phase_reference.py. Before the verdict counts, the comparison must reject
# two mutated references: one with the probe sign negated on column 10 of qind, and one with coordinate 10 perturbed on
# column 10 of the identity twist. Runs on demand, outside ci/check.sh, because it reads another repository and needs a
# built lean/.lake (lake build --no-build builds nothing).
# Exit status: 0 agreement and both mutants rejected, 1 a difference or an accepted mutant, 2 not run (missing tool,
# missing GOROROBA_QUANTUM or stale Lean module). Writes only under a temporary directory it removes.
set -eu

PYTHON=${PYTHON:-python3}
export PYTHON
for tool in git lake sha256sum "$PYTHON"; do
  command -v "$tool" >/dev/null || {
    echo "compare_twist_phase: $tool is not on PATH" >&2
    exit 2
  }
done
[ -n "${GOROROBA_QUANTUM:-}" ] || {
  echo "compare_twist_phase: skip: set GOROROBA_QUANTUM to a gororoba-quantum checkout" >&2
  exit 2
}
quantum=$GOROROBA_QUANTUM
for source in scripts/a5_twist_phase_reference.py scripts/a5_twist_moments.py \
  gororoba_quantum/cd_core.py gororoba_quantum/parallel.py; do
  [ -f "$quantum/$source" ] || {
    echo "compare_twist_phase: skip: $quantum/$source does not exist" >&2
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

"$PYTHON" -I -B "$here/compare_twist_phase.py" cases "$work/TwistPhase.lean"
cd "$root/lean"
lake build --no-build -q GororobaMath.CayleyDickson.TwistPhaseReadout >&2 || {
  echo "compare_twist_phase: build the Lean library first (lake build in lean/)" >&2
  exit 2
}
lake env lean --run "$work/TwistPhase.lean" >"$work/lean.txt" || {
  echo "compare_twist_phase: the Lean program failed" >&2
  exit 2
}
"$PYTHON" -I -B "$here/compare_twist_phase.py" reference "$quantum" "$work/reference.txt"
for mutation in sign entry; do
  "$PYTHON" -I -B "$here/compare_twist_phase.py" reference "$quantum" "$work/mutant-$mutation.txt" "$mutation" \
    >/dev/null
  status=0
  "$PYTHON" -I -B "$here/compare_twist_phase.py" compare "$work/lean.txt" "$work/mutant-$mutation.txt" \
    >/dev/null 2>"$work/mutant.err" || status=$?
  [ "$status" -eq 1 ] || {
    echo "compare_twist_phase: the comparison did not reject the $mutation mutation (status $status)" >&2
    exit 1
  }
  echo "compare_twist_phase: the $mutation mutation is rejected: $(sed -n '1s/^compare_twist_phase: //p' "$work/mutant.err")"
done
"$PYTHON" -I -B "$here/compare_twist_phase.py" compare "$work/lean.txt" "$work/reference.txt"
echo "compare_twist_phase: gororoba-quantum $(git -C "$quantum" rev-parse HEAD)"
echo "compare_twist_phase: a5_twist_phase_reference.py sha256 $(sha256sum "$quantum/scripts/a5_twist_phase_reference.py" | cut -d' ' -f1)"
