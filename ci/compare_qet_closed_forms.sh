#!/bin/sh
# Usage: GOROROBA_QUANTUM=PATH sh ci/compare_qet_closed_forms.sh
# Compares QuantumEnergy.injected, QuantumEnergy.bobDrop, QuantumEnergy.noisyDrop,
# QuantumEnergy.hamiltonian and QuantumEnergy.bobHamiltonian of
# lean/GororobaMath/QuantumEnergy/TwoQubitTeleportation.lean with protocol and both matrices of
# hamiltonians of scripts/qet_two_qubit_reference.py in the gororoba-quantum checkout at
# $GOROROBA_QUANTUM, at thirteen rational couplings (h, k), four of them with a negative h or k,
# and five flip probabilities q (ci/compare_qet_closed_forms.py). The Lean definitions are
# noncomputable reals, so the comparison is a generated Lean file: for each value, the statement
# |lean - reference| < 10^-9, or its negation where the reference lies outside, proved from
# rational square-root bounds by norm_num, with exact equalities where the value is rational. The
# generator decides each statement with exact rationals before Lean checks it, so every Lean
# failure is a tool error. A second file proves that the comparison rejects the reference value of
# bobDrop shifted by 10^-6: it states the negation for the shifted value and must compile. Prints
# the gororoba-quantum commit and the sha256 of the reference. Runs on demand, outside
# ci/check.sh, because it reads another repository and needs numpy under $PYTHON.
# Exit status: 0 agreement; 1 a reference value outside the tolerance (certified by the compiled
# negation), at the tolerance boundary or off an exact value, or a shifted value the comparison
# accepts; 2 a tool, the checkout or the reference is missing or fails, a generated Lean file fails
# to compile, or the Lean module is stale. On a stale Lean module, Lake writes a .nobuild trace
# beside the module's trace in lean/.lake before the script exits 2; otherwise the script writes
# only under a temporary directory it removes.
set -eu

PYTHON=${PYTHON:-python3}
for tool in git lake sha256sum "$PYTHON"; do
  command -v "$tool" >/dev/null || {
    echo "compare_qet_closed_forms: $tool is not on PATH" >&2
    exit 2
  }
done
if [ -z "${GOROROBA_QUANTUM:-}" ]; then
  echo "compare_qet_closed_forms: set GOROROBA_QUANTUM to a gororoba-quantum checkout" >&2
  exit 2
fi
quantum=$GOROROBA_QUANTUM
source=scripts/qet_two_qubit_reference.py
[ -f "$quantum/$source" ] || {
  echo "compare_qet_closed_forms: $quantum/$source does not exist" >&2
  exit 2
}
quantum=$(CDPATH='' cd -- "$quantum" && pwd)
commit=$(git -C "$quantum" rev-parse HEAD) || {
  echo "compare_qet_closed_forms: $quantum is not a git checkout" >&2
  exit 2
}

here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
work=$(mktemp -d)
trap 'rm -r "$work" </dev/null' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

status=0
"$PYTHON" -I -B "$here/compare_qet_closed_forms.py" cases "$quantum" "$work/QetCases.lean" "$work/QetMutant.lean" ||
  status=$?
case $status in
  0 | 1) ;;
  *)
    echo "compare_qet_closed_forms: the case generator exits $status" >&2
    exit 2
    ;;
esac
cd "$root/lean"
lake build --no-build -q GororobaMath.QuantumEnergy.TwoQubitTeleportation || {
  echo "compare_qet_closed_forms: build the Lean library first (lake build in lean/)" >&2
  exit 2
}
lake env lean -DwarningAsError=true "$work/QetCases.lean" >"$work/lean.txt" 2>&1 || {
  cat "$work/lean.txt" >&2
  echo "compare_qet_closed_forms: the generated Lean file fails to compile; the prelude no longer" \
    "restates the Lean definitions, or the generator or the toolchain is broken" >&2
  exit 2
}
if [ "$status" -eq 1 ]; then
  echo "compare_qet_closed_forms: the reference differs from the Lean definitions;" \
    "$(grep -c '^example : ¬' "$work/QetCases.lean") negated statements compile" >&2
  exit 1
fi
echo "compare_qet_closed_forms: $(grep -c '^example' "$work/QetCases.lean") statements hold"
lake env lean -DwarningAsError=true "$work/QetMutant.lean" >"$work/mutant.txt" 2>&1 || {
  cat "$work/mutant.txt" >&2
  echo "compare_qet_closed_forms: the rejection certificate of the shifted value fails to compile" >&2
  exit 2
}
echo "compare_qet_closed_forms: a reference value shifted by 10^-6 is proved outside the tolerance"
echo "compare_qet_closed_forms: gororoba-quantum $commit, $source sha256 $(sha256sum "$quantum/$source" | cut -d' ' -f1)"
