/- SPDX-License-Identifier: Apache-2.0 -/
module
public import Mathlib.Data.ZMod.Basic
public import GororobaMath.CayleyDickson.GramWalsh

/-! # Orthogonality of the binary Walsh characters -/

@[expose] public section
namespace GramLimit
open Finset
noncomputable section

variable {n : ℕ}
def bitSign (a b : ZMod 2) : ℂ := if a = 0 ∨ b = 0 then 1 else -1

theorem bitCases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

theorem bitSign_add (a b c : ZMod 2) :
    bitSign a (b + c) = bitSign a b * bitSign a c := by
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  rcases bitCases a with rfl | rfl <;> rcases bitCases b with rfl | rfl <;>
    rcases bitCases c with rfl | rfl <;> simp [bitSign, h]

def binaryChar (a b : Fin n → ZMod 2) := ∏ i, bitSign (a i) (b i)

theorem binaryChar_add (a b c : Fin n → ZMod 2) :
    binaryChar a (b + c) = binaryChar a b * binaryChar a c := by
  simp [binaryChar, bitSign_add, prod_mul_distrib]

theorem binaryChar_orthogonal (a b : Fin n → ZMod 2) (hne : a ≠ b) :
    ∑ v, binaryChar a v * binaryChar b v = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  let e : Fin n → ZMod 2 := fun j => if j = i then 1 else 0
  have he (x : Fin n → ZMod 2) : binaryChar x e = bitSign (x i) 1 := by
    unfold binaryChar
    rw [prod_eq_single i]
    · simp [e]
    · intro j _ hj
      simp [e, hj, bitSign]
    · simp
  refine walshCancellation (fun v => binaryChar a v * binaryChar b v) ?_ e ?_
  · intro u v
    simp only [binaryChar_add]
    ring
  · rw [he, he]
    rcases bitCases (a i) with ha | ha <;> rcases bitCases (b i) with hb | hb <;>
      first | exact (hi (ha.trans hb.symm)).elim | norm_num [bitSign, ha, hb]

end
end GramLimit
