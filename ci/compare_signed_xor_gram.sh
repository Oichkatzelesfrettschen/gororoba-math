#!/bin/sh
# Run with GOROROBA_QUANTUM set to an absolute checkout path.
set -eu
PYTHON=${PYTHON:-python3}
cd "$(dirname "$0")/../rocq/quantum"
test -s "${GOROROBA_QUANTUM:?use an absolute checkout path}/scripts/a5_twist_moments.py"
scratch=$(mktemp -d)
trap 'trash-put "$scratch"' EXIT
cp CdImaginarySumConference.v CdTowerBasisSign.v SignedXorGram.v "$scratch/"
query=$scratch/SignedXorGramRows.v
"$PYTHON" -IB -W error - "$GOROROBA_QUANTUM" > "$query" <<'PY'
import sys

sys.path.insert(0, sys.argv[1] + "/scripts")
from a5_twist_moments import pairs, phi_row

print("From Stdlib Require Import ZArith. Require Import SignedXorGram.")
print("Definition entry (i j : nat) := "
      "if Nat.eqb (i*j) 0 then 0%Z else (8 ^ Z.of_nat (16*Nat.min i j + Nat.max i j))%Z.")
# Distinct exponents pack each unordered coordinate. At the first unequal
# digit the nonzero difference has magnitude at most four, hence survives mod 8.
for n in (1, 2, 3, 4):
    dim = 1 << n
    coords = pairs(dim - 1)
    if coords != [(i, j) for i in range(1, dim) for j in range(i, dim)]:
        raise ValueError("wrong pure symmetric coordinates")
    for c, d in coords:
        row = phi_row((dim, c, d, False))
        if any(not 0 <= k < len(coords) for k, _ in row):
            raise ValueError("column outside pure symmetric coordinates")
        terms = [(coords[k], v) for k, v in row]
        if len({k for k, _ in row}) != len(row) or any(abs(v) > 2 for _, v in row):
            raise ValueError("expected unique columns and coefficients bounded by two")
        value = sum(8**(16*i+j)*v for (i, j), v in terms)
        expr = f"gram {n} entry {c} {d}"
        print(f"Goal {expr} = ({value})%Z. Proof. vm_compute. reflexivity. Qed.")
        if c != d:
            mutant = 2 * value
            if mutant == value:
                raise ValueError("the singleton makes every mixed row nonzero")
            print(f"Goal {expr} <> ({mutant})%Z. Proof. vm_compute. discriminate. Qed.")
PY
(
    cd "$scratch"
    for source in CdImaginarySumConference.v CdTowerBasisSign.v SignedXorGram.v; do
        rocq compile -q -w +default "$source"
    done
    rocq compile -q -w +default ./SignedXorGramRows.v
)
