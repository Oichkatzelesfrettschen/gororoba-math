#!/bin/sh
# Usage: PYTHON=PATH sh ci/compare_determinant.sh
# Compares the determinant and the adjugate over the integers in two implementations on the same
# inputs (ci/compare_determinant.py): Matrix.det and Matrix.adjugate of Mathlib at the leading n x n
# block of a matrix, and det M (seq 0 n) (seq 0 n) and adj n M i j of DeterminantTheory in
# rocq/quantum/Determinant.v instantiated at Z. A matrix is a function of two natural-number
# indices on both sides. The cases are one general, one upper triangular and one alternating integer
# matrix, the determinant at n = 0 to 6 and every adjugate entry at n = 1 to 6. Lean runs as a program under
# lake env lean --run, and Rocq evaluates with vm_compute after compiling the closure of
# Determinant.v from a copy of rocq/quantum of this checkout. Before the verdict counts, the
# comparison must reject two mutated copies of the Rocq definitions, one with the cofactor sign of
# det replaced by one and one with the removed row and column of adj exchanged. The Rocq sources
# are in this repository, so the script reads no other checkout. Runs on demand, outside
# ci/check.sh, because it needs the Rocq switch of ci/install_rocq.sh beside the Lean toolchain with
# the Mathlib cache in lean/.lake (the script runs lake build --no-build, which builds nothing).
# Exit status: 0 agreement, 1 a difference or an accepted mutant, 2 a tool or the switch is
# missing, a source does not compile or the Mathlib module is not built.
set -eu

PYTHON=${PYTHON:-python3}
export PYTHON
for tool in git lake opam "$PYTHON"; do
  command -v "$tool" >/dev/null || {
    echo "compare_determinant: $tool is not on PATH" >&2
    exit 2
  }
done
switch=rocq-9.3
opam switch list --short | grep -q -x -F "$switch" || {
  echo "compare_determinant: opam switch $switch does not exist; run sh ci/install_rocq.sh" >&2
  exit 2
}

here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
work=$(mktemp -d)
trap 'rm -r "$work" </dev/null' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

mkdir "$work/quantum"
git -C "$root" ls-files -z -- 'rocq/quantum/*.v' | (cd "$root" && xargs -0 cp -t "$work/quantum")
"$PYTHON" -I -B "$here/compare_determinant.py" cases "$work/CompareDeterminant.lean" "$work/quantum" || exit 2
(
  cd "$work/quantum"
  opam exec --switch="$switch" -- rocq dep -Q . "" ./*.v >"$work/dep.txt" 2>"$work/dep.log" || {
    echo "compare_determinant: rocq dep failed" >&2
    exit 2
  }
  "$PYTHON" -I -B "$here/compare_pfaffian.py" closure Determinant.v <"$work/dep.txt" >"$work/closure.txt" || exit 2
  echo "compare_determinant: compiling $(grep -c . "$work/closure.txt") sources"
  while IFS= read -r source; do
    opam exec --switch="$switch" -- rocq compile -q -Q . "" "$source" >>"$work/compile.log" 2>&1 || {
      echo "compare_determinant: $source does not compile" >&2
      tail -n 20 "$work/compile.log" >&2
      exit 2
    }
  done <"$work/closure.txt"
  for source in DeterminantSignMutant.v DeterminantAdjMutant.v CompareDeterminant.v \
    CompareDeterminantSignMutant.v CompareDeterminantAdjMutant.v; do
    opam exec --switch="$switch" -- rocq compile -q -Q . "" "$source" >"$work/${source%.v}.txt" 2>&1 || {
      echo "compare_determinant: $source does not compile" >&2
      tail -n 20 "$work/${source%.v}.txt" >&2
      exit 2
    }
  done
)
cd "$root/lean"
lake build --no-build -q Mathlib.LinearAlgebra.Matrix.Adjugate >&2 || {
  echo "compare_determinant: fetch the Mathlib cache first (lake exe cache get in lean/)" >&2
  exit 2
}
lake env lean --run "$work/CompareDeterminant.lean" >"$work/lean.txt" || {
  echo "compare_determinant: the Lean program failed" >&2
  exit 2
}
for mutant in SignMutant AdjMutant; do
  status=0
  "$PYTHON" -I -B "$here/compare_determinant.py" compare "$work/lean.txt" \
    "$work/CompareDeterminant$mutant.txt" >/dev/null 2>&1 || status=$?
  [ "$status" -eq 1 ] || {
    echo "compare_determinant: the comparison did not reject $mutant (status $status)" >&2
    exit 1
  }
  echo "compare_determinant: the Rocq reference $mutant is rejected"
done
"$PYTHON" -I -B "$here/compare_determinant.py" compare "$work/lean.txt" "$work/CompareDeterminant.txt" || exit $?
