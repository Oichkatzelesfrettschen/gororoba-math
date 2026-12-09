#!/bin/sh
# Usage: GOROROBA_QUANTUM=PATH sh ci/compare_qet_closed_forms.sh
# Compares QuantumEnergy.injected, QuantumEnergy.bobDrop, QuantumEnergy.noisyDrop and
# QuantumEnergy.hamiltonian of lean/GororobaMath/QuantumEnergy/TwoQubitTeleportation.lean
# with protocol and hamiltonians of scripts/qet_two_qubit_reference.py in the
# gororoba-quantum checkout at $GOROROBA_QUANTUM, at nine rational couplings
# (h, k) and five flip probabilities q (ci/compare_qet_closed_forms.py). The Lean
# definitions are noncomputable reals, so the comparison is a generated Lean file
# of statements |lean - reference| < 10^-9, one per value, proved from rational
# square-root bounds by norm_num, with exact equalities where the value is
# rational; it must compile with warnings as errors. The same file with one
# reference value shifted by 10^-6 must fail to compile. Prints the
# gororoba-quantum commit and the sha256 of the reference. Runs on demand,
# outside ci/check.sh, because it reads another repository and needs numpy
# under $PYTHON.
# Exit status: 0 agreement, 1 a difference or an accepted mutant, 2 a tool,
# the checkout or the reference is missing, or the Lean module is stale. On a
# stale Lean module, Lake writes a .nobuild trace beside the module's trace in
# lean/.lake before the script exits 2; otherwise the script writes only under
# a temporary directory it removes.
set -eu

PYTHON=${PYTHON:-python3}
for tool in git lake sha256sum "$PYTHON"; do
  command -v "$tool" >/dev/null || {
    echo "compare_qet_closed_forms: $tool is not on PATH" >&2
    exit 2
  }
done
quantum=${GOROROBA_QUANTUM:?compare_qet_closed_forms: set GOROROBA_QUANTUM to a gororoba-quantum checkout}
source=scripts/qet_two_qubit_reference.py
[ -f "$quantum/$source" ] || {
  echo "compare_qet_closed_forms: $quantum/$source does not exist" >&2
  exit 2
}
quantum=$(CDPATH='' cd -- "$quantum" && pwd)

here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
work=$(mktemp -d)
trap 'rm -r "$work" </dev/null' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

"$PYTHON" -I -B "$here/compare_qet_closed_forms.py" cases "$quantum" "$work/QetCases.lean" "$work/QetMutant.lean"
cd "$root/lean"
lake build --no-build -q GororobaMath.QuantumEnergy.TwoQubitTeleportation || {
  echo "compare_qet_closed_forms: build the Lean library first (lake build in lean/)" >&2
  exit 2
}
lake env lean -DwarningAsError=true "$work/QetCases.lean" >"$work/lean.txt" 2>&1 || {
  cat "$work/lean.txt" >&2
  echo "compare_qet_closed_forms: a Lean statement against the reference values fails" >&2
  exit 1
}
echo "compare_qet_closed_forms: $(grep -c '^example' "$work/QetCases.lean") statements hold"
if lake env lean -DwarningAsError=true "$work/QetMutant.lean" >"$work/mutant.txt" 2>&1; then
  echo "compare_qet_closed_forms: the comparison accepted a reference value shifted by 10^-6" >&2
  exit 1
fi
echo "compare_qet_closed_forms: the mutated reference is rejected"
echo "compare_qet_closed_forms: gororoba-quantum $(git -C "$quantum" rev-parse HEAD), $source sha256 $(sha256sum "$quantum/$source" | cut -d' ' -f1)"
