#!/bin/sh
# Run with GOROROBA_QUANTUM set and the quantum Rocq project compiled.
set -eu
PYTHON=${PYTHON:-python3}
cd "$(dirname "$0")/../rocq/quantum"
test -s SignedXorGram.vo
test -s "${GOROROBA_QUANTUM:?use an absolute checkout path}/scripts/a5_twist_moments.py"
query=$(mktemp --suffix=.v)
trap 'trash-put "$query"' EXIT
"$PYTHON" -IB -W error - "$GOROROBA_QUANTUM" > "$query" <<'PY'
import sys

sys.path.insert(0, sys.argv[1] + "/scripts")
from a5_twist_moments import pairs, phi_row

print("From Stdlib Require Import ZArith. Require Import SignedXorGram.")
print("Definition entry (i j : nat) := "
      "if Nat.eqb (i*j) 0 then 0%Z else Z.of_nat (i*j + i + j).")
for n in (1, 2, 3, 4):
    dim = 1 << n
    coords = pairs(dim - 1)
    for c, d in coords:
        row = phi_row((dim, c, d, False))
        terms = [(coords[k], v) for k, v in row]
        value = sum((i*j + i + j)*v for (i, j), v in terms)
        expr = f"gram {n} entry {c} {d}"
        print(f"Goal {expr} = ({value})%Z. Proof. vm_compute. reflexivity. Qed.")
        if c != d:
            mutant = 2 * value
            if mutant != value:
                print(f"Goal {expr} = ({mutant})%Z. Proof. Fail (vm_compute; reflexivity). Abort.")
print('Goal True. Proof. exact I. Qed.')
PY
rocq repl -q -batch -l "$query"
