#!/bin/sh
# Usage: PYTHON=PATH sh ci/compare_gramgap.sh
# Compares the orientation tables of GramGap in two implementations on the same inputs
# (ci/compare_gramgap.py): Local.dbl and Local.channels of lean/GororobaMath/CayleyDickson/GramGap.lean
# against Orientation.dbl and Orientation.pair of rocq/quantum/GramGap.v, on every orientation mask
# below 128, every pair of labels below 16 and the channel parameters 1, 8 and 9: 32768 doubled signs
# and 98304 channel pairs; and localCheck against local_check on every mask, and zeroSum and cubeTrace
# against zero_sum and trace_cube for t below 16. Lean runs as a program under lake env lean --run, and Rocq evaluates with
# vm_compute after compiling the closure of the Rocq source from a copy of rocq/quantum of this checkout.
# Before the verdict counts, the comparison must reject a copy of the Rocq dbl whose cross-copy branch
# with a nonzero low label keeps the sign of old. The Rocq sources are in this repository, so the
# script reads no other checkout. Runs on demand, outside ci/check.sh, because it needs the Rocq switch
# of ci/install_rocq.sh beside the Lean toolchain with a built lean/.lake (the script runs
# lake build --no-build, which builds nothing).
# Exit status: 0 agreement, 1 a difference or an accepted mutant, 2 a tool or the switch is missing,
# a source does not compile or the Lean module is stale. On a stale Lean module, Lake writes a .nobuild
# trace beside the module's trace in lean/.lake before the script exits 2; otherwise the script writes
# only under a temporary directory it removes.
set -eu

PYTHON=${PYTHON:-python3}
export PYTHON
for tool in git lake opam "$PYTHON"; do
  command -v "$tool" >/dev/null || {
    echo "compare_gramgap: $tool is not on PATH" >&2
    exit 2
  }
done
switch=rocq-9.3
opam switch list --short | grep -q -x -F "$switch" || {
  echo "compare_gramgap: opam switch $switch does not exist; run sh ci/install_rocq.sh" >&2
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
"$PYTHON" -I -B "$here/compare_gramgap.py" cases "$work/CompareGramGap.lean" "$work/quantum/CompareGramGap.v" \
  "$work/quantum/CompareGramGapMutant.v" || exit 2
(
  cd "$work/quantum"
  opam exec --switch="$switch" -- rocq dep -Q . "" ./*.v >"$work/dep.txt" 2>"$work/dep.log" || {
    echo "compare_gramgap: rocq dep failed" >&2
    exit 2
  }
  "$PYTHON" -I "$here/compare_gramgap.py" closure GramGap.v <"$work/dep.txt" >"$work/closure.txt" || exit 2
  echo "compare_gramgap: compiling $(grep -c . "$work/closure.txt") sources"
  while IFS= read -r source; do
    opam exec --switch="$switch" -- rocq compile -q -Q . "" "$source" >>"$work/compile.log" 2>&1 || {
      echo "compare_gramgap: $source does not compile" >&2
      exit 2
    }
  done <"$work/closure.txt"
  opam exec --switch="$switch" -- rocq compile -q -Q . "" CompareGramGap.v >"$work/rocq.txt" 2>&1 || {
    echo "compare_gramgap: the Rocq evaluation fails:" >&2
    tail -n 20 "$work/rocq.txt" >&2
    exit 2
  }
  opam exec --switch="$switch" -- rocq compile -q -Q . "" CompareGramGapMutant.v >"$work/mutant.txt" 2>&1 || {
    echo "compare_gramgap: the mutated Rocq evaluation fails:" >&2
    tail -n 20 "$work/mutant.txt" >&2
    exit 2
  }
)
cd "$root/lean"
lake build --no-build -q GororobaMath.CayleyDickson.GramGap >&2 || {
  echo "compare_gramgap: build the Lean library first (lake build in lean/)" >&2
  exit 2
}
lake env lean --run "$work/CompareGramGap.lean" >"$work/lean.txt" || {
  echo "compare_gramgap: the Lean program failed" >&2
  exit 2
}
status=0
"$PYTHON" -I -B "$here/compare_gramgap.py" compare "$work/lean.txt" "$work/mutant.txt" >/dev/null 2>&1 ||
  status=$?
[ "$status" -eq 1 ] || {
  echo "compare_gramgap: the comparison did not reject the mutated Rocq dbl (status $status)" >&2
  exit 1
}
echo "compare_gramgap: the Rocq dbl with an unnegated cross-copy branch is rejected"
"$PYTHON" -I -B "$here/compare_gramgap.py" compare "$work/lean.txt" "$work/rocq.txt" || exit $?
