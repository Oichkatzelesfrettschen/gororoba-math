#!/bin/sh
# Requires trash-cli, the built Lean project, Rocq and GOROROBA_QUANTUM set to an absolute checkout path.
set -eu
PYTHON=${PYTHON:-python3}
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$(dirname "$0")/../rocq/quantum"
test -s "${GOROROBA_QUANTUM:?use an absolute checkout path}/scripts/a5_twist_moments.py"
command -v trash-put >/dev/null 2>&1 || { echo "Install trash-cli for scratch cleanup" >&2; exit 2; }
scratch=$(mktemp -d)
trap 'trash-put "$scratch"' EXIT
cp CdImaginarySumConference.v CdTowerBasisSign.v SignedXorGram.v "$scratch/"
query=$scratch/SignedXorGramRows.v
"$PYTHON" -IB -W error - "$GOROROBA_QUANTUM" "$scratch" > "$query" <<'PY'
import sys
from pathlib import Path

sys.path.insert(0, sys.argv[1] + "/scripts")
from a5_twist_moments import pairs, phi_row

print("From Stdlib Require Import ZArith. Require Import SignedXorGram.")
print("Definition entry (i j : nat) := "
      "if Nat.eqb (i*j) 0 then 0%Z else (8 ^ Z.of_nat (16*Nat.min i j + Nat.max i j))%Z.")
# Distinct exponents pack each unordered coordinate. At the first unequal
# digit the nonzero difference has magnitude at most four, hence survives mod 8.
expected = []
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
        expected.append(str(value))
        expr = f"gram {n} entry {c} {d}"
        print(f"Goal {expr} = ({value})%Z. Proof. vm_compute. reflexivity. Qed.")
        if c != d:
            mutant = 2 * value
            if mutant == value:
                raise ValueError("the singleton makes every mixed row nonzero")
            print(f"Goal {expr} <> ({mutant})%Z. Proof. vm_compute. discriminate. Qed.")
Path(sys.argv[2], "expected").write_text("\n".join(expected) + "\n", encoding="ascii")
PY
(
    cd "$scratch"
    for source in CdImaginarySumConference.v CdTowerBasisSign.v SignedXorGram.v; do
        rocq compile -q -w +default "$source"
    done
    rocq compile -q -w +default ./SignedXorGramRows.v
)
cat > "$scratch/Rows.lean" <<'LEAN'
import GororobaMath.CayleyDickson.SignedXorGram

def packed {k : Nat} (x y : BitVec k) : Int :=
  let i := x.toNat
  let j := y.toNat
  if i*j = 0 then 0 else 8 ^ (16 * min i j + max i j)

def main : IO Unit := do
  for k in [1, 2, 3, 4] do
    for i in [1:2^k] do
      for j in [i:2^k] do
        IO.println (CayleyDickson.Tower.signedGram packed (BitVec.ofNat k i) (BitVec.ofNat k j))
LEAN
cd "$root/lean"
lake build --no-build GororobaMath.CayleyDickson.SignedXorGram
lake env lean --run "$scratch/Rows.lean" > "$scratch/actual"
diff -u "$scratch/expected" "$scratch/actual"
