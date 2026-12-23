#!/bin/sh
# Usage: PYTHON=PATH sh ci/compare_parameter_tower.sh
# Compares the product of CayleyDickson.ParamTower of
# lean/GororobaMath/CayleyDickson/ParameterTower.lean over the integers with
# ZT.mul of rocq/quantum/SplitDoublingTower.v on the same seeded parameter
# vectors and factors at levels 1 to 5 (ci/compare_parameter_tower.py, 1,116
# coordinates); ci/compare_split_tower.sh compares ZT.mul with
# cd_multiply_split of gororoba-open. Lean evaluates in a compiled program,
# Rocq with vm_compute after compiling the source from a copy of this checkout.
# Before the verdict counts, the comparison must reject a Rocq reference that
# reads each parameter vector in reverse order. Runs on demand, outside
# ci/check.sh, because it needs the Rocq switch of ci/install_rocq.sh beside
# the Lean toolchain.
# Exit status: 0 agreement, 1 a difference or an accepted mutant, 2 a tool or
# the switch is missing, a program fails or the Lean module is stale. On a stale
# Lean module, Lake writes a .nobuild trace beside the module's trace in
# lean/.lake before the script exits 2; otherwise the script writes only under
# a temporary directory it removes.
set -eu

PYTHON=${PYTHON:-python3}
export PYTHON
for tool in lake opam "$PYTHON"; do
  command -v "$tool" >/dev/null || {
    echo "compare_parameter_tower: $tool is not on PATH" >&2
    exit 2
  }
done
switch=rocq-9.3
opam switch list --short | grep -q -x -F "$switch" || {
  echo "compare_parameter_tower: opam switch $switch does not exist; run sh ci/install_rocq.sh" >&2
  exit 2
}

here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
root=$(CDPATH='' cd -- "$here/.." && pwd)
work=$(mktemp -d)
trap 'rm -r "$work" </dev/null' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

cp "$root/rocq/quantum/SplitDoublingTower.v" "$work/SplitDoublingTower.v"
"$PYTHON" -I -B "$here/compare_parameter_tower.py" cases "$work/ParameterTower.lean" \
  "$work/Reference.v" "$work/Mutant.v" || exit 2
(
  cd "$work"
  for source in SplitDoublingTower Reference Mutant; do
    opam exec --switch="$switch" -- rocq compile -q -Q . "" "$source.v" >"$work/$source.txt" 2>&1 || {
      echo "compare_parameter_tower: $source.v does not compile:" >&2
      tail -n 20 "$work/$source.txt" >&2
      exit 2
    }
  done
) || exit 2
cd "$root/lean"
lake build --no-build -q GororobaMath.CayleyDickson.ParameterTower || {
  echo "compare_parameter_tower: build the Lean library first (lake build in lean/)" >&2
  exit 2
}
lake env lean --run "$work/ParameterTower.lean" >"$work/lean.txt" || {
  echo "compare_parameter_tower: the Lean program failed" >&2
  exit 2
}
status=0
"$PYTHON" -I -B "$here/compare_parameter_tower.py" compare "$work/lean.txt" "$work/Mutant.txt" >/dev/null 2>&1 ||
  status=$?
[ "$status" -eq 1 ] || {
  echo "compare_parameter_tower: the comparison did not reject the mutated Rocq reference (status $status)" >&2
  exit 1
}
echo "compare_parameter_tower: the Rocq reference with reversed parameters is rejected"
"$PYTHON" -I -B "$here/compare_parameter_tower.py" compare "$work/lean.txt" "$work/Reference.txt" || exit $?
