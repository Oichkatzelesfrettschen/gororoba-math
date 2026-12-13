#!/bin/sh
# Run on demand. Lean emits exact reference rows. Rocq checks each row
# and proves that reversing the first sign changes the transition.
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
command -v trash-put >/dev/null || { echo "Install trash-cli for temporary directory cleanup." >&2; exit 2; }
work=$(mktemp -d)
trap 'trash-put "$work"' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
cp "$root/rocq/quantum/GramWitnessTransfer.v" "$work/"
cd "$root/lean"
lake build --wfail GororobaMath.CayleyDickson.GramWitnessTransfer
lake env lean -DwarningAsError=true --run audit/WitnessTransfer.lean > "$work/Compare.v"
[ "$(grep -c '^Example state' "$work/Compare.v")" -eq 256 ]
grep -q '^Example initial ' "$work/Compare.v"
grep -q '^Example changed ' "$work/Compare.v"
cd "$work"
rocq compile GramWitnessTransfer.v
rocq compile Compare.v
echo "Gram witness transfer agrees on initialization, 256 readouts and 4096 edges. The reversed sign differs."
