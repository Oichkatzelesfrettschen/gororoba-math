/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramPacked

/-!
# One child lookup for both signed value and population

The fold visits every row, even when opposite signs cancel at one child.
A missing child propagates through the option before either sum is compared.
-/

@[expose] public section
namespace CayleyDickson.Tower.Projection.Packed
open Mask

variable {m n : ℕ}

def combine (neg : Bool) (child acc : Option (ℤ × ℕ)) : Option (ℤ × ℕ) :=
  match child, acc with
  | some (v,p), some (x,y) => some ((if neg then -v else v) + x, p + y)
  | _, _ => none

def scan (z : ℕ) (child : Fin n → Option (ℤ × ℕ)) :
    (k : ℕ) → k ≤ n → Option (ℤ × ℕ)
  | 0, _ => some (0,0)
  | k+1, h => combine (z.testBit k) (child ⟨k,h⟩) (scan z child k (Nat.le_of_succ_le h))

theorem scan_spec (z : ℕ) (child : Fin n → Option (ℤ × ℕ)) (k : ℕ) (h : k ≤ n) :
    scan z child k h =
      if ∀ i : Fin k, (child (i.castLE h)).isSome = true then
        some (∑ i : Fin k, (if z.testBit i.val then -1 else 1 : ℤ) *
            ((child (i.castLE h)).getD (0,0)).1,
          ∑ i : Fin k, ((child (i.castLE h)).getD (0,0)).2)
      else none := by
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    rw [scan, ih, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.forall_fin_succ', Fin.castLE, Fin.val_castSucc, Fin.val_last]
    cases hc : child ⟨k,h⟩ with
    | none => simp [combine]
    | some v =>
      simp only [Option.isSome_some, and_true, Option.getD_some]
      split <;> simp [combine, add_comm, ite_mul]

/-- Expose the numeric intersection before tree descent. Repeated children
can share the same search term while the scan still visits every row. -/
def findKey (t : Tree) (s : ℕ) : Option (ℤ × ℕ) :=
  match s with
  | 0 => t.find 0
  | k + 1 => t.find (k + 1)

theorem findKey_eq (t : Tree) (s : ℕ) : findKey t s = t.find s := by
  cases s <;> rfl

def fused (w : List (Edge (BitVec m))) (keep : Fin n → ℕ) (col : BitVec m → ℕ)
    (t : Tree) (d : ℤ) (s : ℕ) : Bool :=
  let parent := t.data s
  match scan (signs col s w) (fun r => findKey t (s &&& keep r)) n le_rfl with
  | none => false
  | some (x,y) => decide (0 < d ∧ 2 * y ≤ n * parent.2 ∧ x = parent.1 * n ∧
      |d - parent.1| ≤ 2 * (parent.2 : ℤ) * d)

theorem fused_eq (w : List (Edge (BitVec m))) (keep : Fin n → ℕ) (col : BitVec m → ℕ)
    (t : Tree) (d : ℤ) : fused w keep col t d = test w keep col t d := by
  funext s
  rw [fused, scan_spec]
  simp only [Fin.castLE_refl, findKey_eq]
  split_ifs <;> rename_i h <;> simp [test, Tree.data, h]

theorem reindex {R : Type} [Fintype R] (e : Fin n ≃ R) (keep : R → ℕ)
    (w : List (Edge (BitVec m))) (t : Tree) (d : ℤ) :
    valid w (keep ∘ e) t d = valid w keep t d := by
  funext s
  have hs := Equiv.sum_comp e (fun r => Mask.sign w keep s r * (t.data (s &&& keep r)).1)
  have hp := Equiv.sum_comp e (fun r => (t.data (s &&& keep r)).2)
  have hc := e.forall_congr_right (q := fun r => (t.find (s &&& keep r)).isSome = true)
  have he (i : Fin n) : Mask.sign w (keep ∘ e) s i = Mask.sign w keep s (e i) := rfl
  apply Bool.eq_iff_iff.mpr
  simp only [valid, decide_eq_true_eq, he, Function.comp_apply, Fintype.card_congr e, hs, hp, hc]

theorem fused_valid {R : Type} [Fintype R] (e : Fin n ≃ R) (keep : R → ℕ)
    (masks : Fin n → ℕ) (col : BitVec m → ℕ)
    (hk : ∀ i, masks i = keep (e i))
    (hc : ∀ (i : Fin n) a, (col a).testBit i.val = row masks i a)
    (w : List (Edge (BitVec m))) (t : Tree) (d : ℤ) :
    fused w masks col t d = valid w keep t d := by
  rw [fused_eq, test_eq _ _ _ _ _ hc, show masks = keep ∘ e from funext hk, reindex]

end CayleyDickson.Tower.Projection.Packed
