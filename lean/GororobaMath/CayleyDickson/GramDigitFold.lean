/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramChildFold

/-!
# Three digits for the 256-row Gram scan

A successful child contributes one unit of presence, a biased signed
numerator and its population. The two radices exceed the largest possible
sums in the lower digits. Invalid children contribute zero to all three.
-/

@[expose] public section
namespace CayleyDickson.Tower.Projection.Digit
open Mask Packed

def radix (d : ℤ) : ℕ := 512 * d.toNat + 1

def charge (d : ℤ) (neg : Bool) (a : Option (ℤ × ℕ)) : ℕ :=
  match a with
  | none => 0
  | some (v,p) =>
    if |v| ≤ d then 1 + 257 * ((d + if neg then -v else v).toNat + radix d * p) else 0

def fee (d : ℤ) (neg : Bool) (t : Tree) (s : ℕ) : ℕ :=
  match s with
  | 0 => charge d neg (t.find 0)
  | k + 1 => charge d neg (t.find (k + 1))

def tally (z : ℕ) (keep : Fin 256 → ℕ) (t : Tree) (d : ℤ) (s : ℕ) :
    (k : ℕ) → k ≤ 256 → ℕ
  | 0, _ => 0
  | k + 1, h => Nat.add (tally z keep t d s k (Nat.le_of_succ_le h))
      (bif z.testBit k then fee d true t (s &&& keep ⟨k,h⟩) else fee d false t (s &&& keep ⟨k,h⟩))

def check (w : List (Edge (BitVec 8))) (keep : Fin 256 → ℕ) (col : BitVec 8 → ℕ)
    (t : Tree) (d : ℤ) (s : ℕ) : Bool :=
  let parent := t.data s
  let x := tally (signs col s w) keep t d s 256 le_rfl
  let y := x / 257 / (radix d)
  decide (0 < d ∧ |parent.1| ≤ d ∧ 2 * y ≤ 256 * parent.2 ∧
    x = 256 + 257 * ((d + parent.1).toNat * 256 + radix d * y) ∧
    |d - parent.1| ≤ 2 * (parent.2 : ℤ) * d)

private def Represents (d : ℤ) (k total : ℕ) (result : Option (ℤ × ℕ)) : Prop :=
  ∃ c a : ℕ, total = c + 257 * a ∧ c ≤ k ∧ (c = k →
    ∃ (v : ℤ) (p q : ℕ), result = some (v,p) ∧ a = q + radix d * p ∧
      q ≤ 2 * k * d.toNat ∧ (q : ℤ) = k * d + v)

private theorem step {d : ℤ} {k total : ℕ} {acc : Option (ℤ × ℕ)}
    (ih : Represents d k total acc) (neg : Bool) (child : Option (ℤ × ℕ)) :
    Represents d (k + 1) (total + charge d neg child) (combine neg child acc) := by
  obtain ⟨c,a,rfl,hc,full⟩ := ih
  by_cases hz : charge d neg child = 0
  · exact ⟨c,a,by rw [hz, Nat.add_zero],by omega,by omega⟩
  cases child with
  | none => exact (hz rfl).elim
  | some pair =>
    obtain ⟨x,y⟩ := pair
    simp only [charge] at hz ⊢
    split at hz <;> rename_i bound
    · rw [ite_eq_left bound]
      let u := if neg then -x else x
      refine ⟨c+1, a + ((d + u).toNat + radix d * y), ?_, by omega, ?_⟩
      · dsimp [u]
        ring
      intro h
      obtain ⟨v,p,q,eq,ea,hq,sq⟩ := full (by omega)
      have hu : -d ≤ u ∧ u ≤ d := by
        rw [abs_le] at bound
        dsimp [u]
        split <;> omega
      refine ⟨u+v,y+p,q+(d + u).toNat, by rw [eq]; rfl, ?_, ?_, ?_⟩
      · rw [ea]
        ring
      · rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
        omega
      · rw [Nat.cast_add, sq, Int.toNat_of_nonneg (by omega : 0 ≤ d + u)]
        push_cast
        ring
    · exact (hz rfl).elim

theorem fee_eq (d : ℤ) (neg : Bool) (t : Tree) (s : ℕ) :
    fee d neg t s = charge d neg (findKey t s) := by cases s <;> rfl

private theorem prefix_spec (z : ℕ) (keep : Fin 256 → ℕ) (t : Tree) (d : ℤ) (s k : ℕ)
    (h : k ≤ 256) :
    Represents d k (tally z keep t d s k h)
      (scan z (fun r => findKey t (s &&& keep r)) k h) := by
  induction k with
  | zero => exact ⟨0,0,rfl,le_rfl,fun _ => ⟨0,0,0,rfl,by simp,by simp,by simp⟩⟩
  | succ k ih =>
    rw [tally, scan]
    simp only [fee_eq]
    cases he : z.testBit k <;> exact step (ih _) _ _

theorem sound (w : List (Edge (BitVec 8))) (keep : Fin 256 → ℕ) (col : BitVec 8 → ℕ)
    (t : Tree) (d : ℤ) (s : ℕ) (h : check w keep col t d s = true) :
    fused w keep col t d s = true := by
  let z := signs col s w
  let x := tally z keep t d s 256 le_rfl
  let y := x / 257 / radix d
  let b := (t.data s).1
  simp only [check, decide_eq_true_eq] at h
  obtain ⟨hd,hb,hp,he,hr⟩ := h
  change x = 256 + 257 * ((d + b).toNat * 256 + radix d * y) at he
  obtain ⟨c,a,ht,hc,full⟩ := prefix_spec z keep t d s 256 le_rfl
  change x = c + 257 * a at ht
  have hca : c = 256 ∧ a = (d + b).toNat * 256 + radix d * y := by omega
  obtain ⟨v,p,q,eq,ea,hq,sq⟩ := full hca.1
  have hy : y = p := by
    have ha : x / 257 = a := by omega
    have hl : q < radix d := by unfold radix; omega
    unfold y
    rw [ha, ea, Nat.add_mul_div_left _ _ (by omega : 0 < radix d), Nat.div_eq_of_lt hl,
      Nat.zero_add]
  have hq' : q = (d + b).toNat * 256 := by
    rw [hy] at hca
    exact Nat.add_right_cancel (ea.symm.trans hca.2)
  have hv : v = b * 256 := by
    change |b| ≤ d at hb
    rw [abs_le] at hb
    rw [hq', Nat.cast_mul, Int.toNat_of_nonneg (by omega : 0 ≤ d + b)] at sq
    norm_num at sq
    omega
  rw [fused, eq]
  exact decide_eq_true ⟨hd,hy ▸ hp,hv,hr⟩

theorem all_sound (w : List (Edge (BitVec 8))) (keep : Fin 256 → ℕ) (col : BitVec 8 → ℕ)
    (t : Tree) (d : ℤ) (u : Tree) (h : u.all (check w keep col t d) = true) :
    u.all (fused w keep col t d) = true := by
  induction u with
  | empty => rfl
  | node l k v p r il ir =>
    simp only [Tree.all, Bool.and_eq_true] at h ⊢
    exact ⟨⟨sound _ _ _ _ _ _ h.1.1, il h.1.2⟩, ir h.2⟩

end CayleyDickson.Tower.Projection.Digit
