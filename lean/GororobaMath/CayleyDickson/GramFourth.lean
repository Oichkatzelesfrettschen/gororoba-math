/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramFourthData

/-!
# Signed walk for the irreducible fourth-order pairing
-/

@[expose] public section

open Filter Topology

namespace CayleyDickson.Tower.Projection.Fourth

def walk := edges false 1#5 word

/-- The 163 states cover 5216 transitions. The first kernel run takes 23.67 seconds. -/
theorem checked : table.all (Mask.valid walk keep table scale) = true := by
  decide +kernel


def dot (r : Fin 32) (a : BitVec 5) : Bool :=
  (a[0] && r.val.testBit 0) ^^ (a[1] && r.val.testBit 1) ^^
  (a[2] && r.val.testBit 2) ^^ (a[3] && r.val.testBit 3) ^^ (a[4] && r.val.testBit 4)

/-- The 1024 mask bits and the root checks add under four seconds to the 23.67 s replay. -/
theorem masks : ∀ r a, Mask.row keep r a = dot r a := by
  decide +kernel

theorem linear (i : Fin 32) (a b : BitVec 5) :
    dot i (a ^^^ b) = (dot i a ^^ dot i b) := by
  simp only [dot, BitVec.getElem_xor]
  generalize i.val.testBit 0 = x
  generalize i.val.testBit 1 = y
  generalize i.val.testBit 2 = z
  generalize i.val.testBit 3 = u
  generalize i.val.testBit 4 = v
  cases x <;> cases y <;> cases z <;> cases u <;> cases v <;>
    simp [Bool.xor_left_comm, Bool.xor_comm]

/-- Check 163 ordered keys and 32 root bits in the same 28 s module replay. -/
theorem start :
    table.ordered 0 (2^32) = true ∧
    table.find root = some (numerator, 12) ∧
    ∀ a : BitVec 5, Mask.bits root a =
      decide (a ∈ (walk.flatMap fun (a, b, c) => [a, b, c]).toFinset) := by
  decide +kernel

theorem walk_limit :
    Tendsto (rowMean dot (grow false 1#5 word (fun _ => 0#0))) atTop (𝓝 (23 / 155)) := by
  have h := Mask.limit walk keep table scale (by decide) checked root (by
    rw [start.2.1]
    rfl)
  have val : ((table.data root).1 : ℝ) / scale = 23 / 155 := by
    rw [Mask.Tree.data, start.2.1]
    norm_num [numerator, scale]
  rw [val, show (Mask.row keep : Fin 32 → BitVec 5 → Bool) = dot from funext
    (fun r => funext (masks r))] at h
  refine (tendsto_congr' (Eventually.of_forall fun n => ?_)).mpr h
  rw [mean_walk false 1#5 word (by decide) dot linear]
  have e := mean_replay walk dot n (walk.flatMap fun (a, b, c) => [a, b, c]).toFinset
    (Mask.bits root) 1 (fun a _ => start.2.2 a)
  simpa only [one_mul, walk] using e.symm

end CayleyDickson.Tower.Projection.Fourth
