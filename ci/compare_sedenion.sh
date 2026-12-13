#!/bin/sh
# Usage: ROCQ_BUILD_TREE=PATH sh ci/compare_sedenion.sh
# Both kernels prove the same exact values at x_i = i+1, v = e0+e1-e9.
# The two control permutations preserve the norm and move a scalar into
# its adjacent imaginary block. Each must break the determinant equality.
set -eu

root=$(CDPATH='' cd -- "$(dirname -- "$0")/.." && pwd)
tree=$(CDPATH='' cd -- "${ROCQ_BUILD_TREE:?set ROCQ_BUILD_TREE to the built rocq directory}/quantum" && pwd)
for name in CdSedenionGram CdSedenionStationary; do
  cmp "$root/rocq/quantum/$name.v" "$tree/$name.v"
  if [ ! -f "$tree/$name.vo" ] || [ "$tree/$name.vo" -ot "$tree/$name.v" ]; then
    echo "compare_sedenion: rebuild $name.vo" >&2
    exit 2
  fi
done
work=$(mktemp -d)
trap 'trash-put "$work"' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

norm=1496
cross=483
det=12544
slope=6944
ratio='36209664 / 2238016'
cat >"$work/Compare.lean" <<LEAN
import GororobaMath.CayleyDickson.SedenionStationary
open CayleyDickson.Sedenion

def x : Point := ⟨1, 9, fun i => i.val + (2 : ℝ), fun i => i.val + (10 : ℝ)⟩
def v : Point := ⟨1, 0, fun i => if i.val = 0 then 1 else 0,
  fun i => if i.val = 0 then -1 else 0⟩
example : pair x x = $norm ∧ pair x v = -7 ∧ dot x.a x.b = $cross ∧
    area x = $det ∧ variation x v = -$slope ∧ moment x = $ratio := by
  norm_num [moment, pair, variation, area, x, v, dot, Fin.sum_univ_succ]
LEAN
cat >"$work/Compare.v" <<ROCQ
From Stdlib Require Import Reals Psatz.
Require Import CdSedenionGram CdSedenionStationary.
Import SedenionGram SedenionStationary.
Open Scope R_scope.

Definition x : vector := fun i =>
  match i with
  | O => 1 | 1%nat => 2 | 2%nat => 3 | 3%nat => 4
  | 4%nat => 5 | 5%nat => 6 | 6%nat => 7 | 7%nat => 8
  | 8%nat => 9 | 9%nat => 10 | 10%nat => 11 | 11%nat => 12
  | 12%nat => 13 | 13%nat => 14 | 14%nat => 15 | _ => 16
  end.
Definition v : vector := fun i =>
  match i with O | 1%nat => 1 | 9%nat => -1 | _ => 0 end.

Goal inner x x = $norm /\ inner x v = -7 /\ dot (leftIm x) (rightIm x) = $cross
     /\ area x = $det /\ change x v = -$slope /\ moment x = $ratio.
Proof.
  unfold moment. rewrite trace_identity.
  cbv [inner change area leftIm rightIm dot total x v Nat.add].
  repeat split; field.
Qed.

Definition swap (k : nat) : vector := fun i =>
  if Nat.eqb i k then x (S k) else if Nat.eqb i (S k) then x k else x i.
Goal area (swap 0%nat) <> $det /\ area (swap 8%nat) <> $det.
Proof.
  cbv [area leftIm rightIm dot total swap x Nat.add Nat.eqb].
  split; lra.
Qed.
ROCQ
cd "$root/lean"
lake build --no-build -q GororobaMath.CayleyDickson.SedenionStationary
lake env lean -DwarningAsError=true "$work/Compare.lean"
cd "$work"
opam exec --switch=rocq-9.3 -- rocq compile -q -Q "$tree" "" Compare.v
echo 'compare_sedenion: six exact values agree, both scalar swaps rejected'
