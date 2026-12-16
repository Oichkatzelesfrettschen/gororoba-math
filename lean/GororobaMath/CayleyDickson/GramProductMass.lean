/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramCellBounds
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # One-dimensional rounding budgets for product quadrature -/

@[expose] public section
noncomputable section
namespace GramLimit.Cells

theorem power_loss {p l : ℝ} (hl : 0 ≤ l) (hle : l ≤ p) (hp : p ≤ 1) (d : ℕ) :
    p ^ d - l ^ d ≤ d * (p - l) := by
  induction d with
  | zero => simp only [pow_zero, sub_self, Nat.cast_zero, zero_mul, le_refl]
  | succ d ih =>
    have h := mul_le_mul_of_nonneg_right (pow_le_one₀ (hl.trans hle) hp (n := d))
      (sub_nonneg.mpr hle)
    have g := mul_le_mul_of_nonneg_right (hle.trans hp)
      (sub_nonneg.mpr (pow_le_pow_left₀ hl hle d))
    rw [pow_succ, pow_succ, Nat.cast_succ]
    linarith

variable {B : Type*} [Fintype B]

theorem total_weight (p : B → ℝ) (d : ℕ) :
    (∑ x : Fin d → B, ∏ i, p (x i)) = (∑ j, p j) ^ d := by
  rw [← Fintype.prod_sum (κ := fun _ : Fin d => B) (fun _ j => p j),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- A normalized count may depend on every coordinate. Only the weights factor. -/
theorem product_loss (p l : B → ℝ) (hl : ∀ j, 0 ≤ l j) (hle : ∀ j, l j ≤ p j)
    (hp : ∑ j, p j ≤ 1) (d : ℕ) (f : (Fin d → B) → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    let loss := ∑ x : Fin d → B, ((∏ i, p (x i)) - ∏ i, l (x i)) * f x
    0 ≤ loss ∧ loss ≤ d * (∑ j, (p j - l j)) := by
  have gap (x : Fin d → B) : 0 ≤ (∏ i, p (x i)) - ∏ i, l (x i) :=
    sub_nonneg.mpr (Finset.prod_le_prod₀ (fun i _ => hl (x i)) (fun i _ => hle (x i)))
  constructor
  · exact Finset.sum_nonneg fun x _ => mul_nonneg (gap x) (hf x).1
  · refine le_trans (Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (gap x) (hf x).2) ?_
    rw [Finset.sum_sub_distrib, total_weight, total_weight, Finset.sum_sub_distrib]
    exact power_loss (Finset.sum_nonneg fun j _ => hl j)
      (Finset.sum_le_sum fun j _ => hle j) hp d

end GramLimit.Cells
