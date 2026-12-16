/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! # A contact minorant for a strict tail -/

@[expose] public section
noncomputable section
namespace GramLimit.Contact

/-- The logarithmic slope of a product of shifted factors at r. -/
def slope (r : ℝ) (roots : List ℝ) := (roots.map fun a => (r - a)⁻¹).sum

def weight (x : ℝ) (roots : List ℝ) := (roots.map fun a => x - a).prod

theorem slope_nonneg (r : ℝ) (l : List ℝ) (h : ∀ a ∈ l, a < r) :
    0 ≤ slope r l := by
  unfold slope
  exact List.sum_nonneg fun b hb => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact inv_nonneg.mpr (sub_nonneg.mpr (h a ha).le)

theorem weight_pos (x : ℝ) (l : List ℝ) (h : ∀ a ∈ l, a < x) :
    0 < weight x l := by
  unfold weight
  exact List.prod_pos fun b hb => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact sub_pos.mpr (h a ha)

/-- Tangent bound for the reciprocal, with denominators cleared. -/
theorem reciprocal (x r : ℝ) (l : List ℝ)
    (hx : ∀ a ∈ l, a < x) (hr : ∀ a ∈ l, a < r) :
    (1 - slope r l * (x - r)) * weight x l ≤ weight r l := by
  induction l with
  | nil => simp [slope, weight]
  | cons a l ih =>
    simp only [List.forall_mem_cons] at hx hr
    have ha := sub_pos.mpr hr.1
    have s := slope_nonneg r l hr.2
    have w := weight_pos x l hx.2
    have e : (1 - ((r - a)⁻¹ + slope r l) * (x - r)) * (x - a) =
        (r - a) * (1 - slope r l * (x - r)) - ((r - a)⁻¹ + slope r l) * (x - r) ^ 2 := by
      field_simp
      ring
    change (1 - ((r - a)⁻¹ + slope r l) * (x - r)) * ((x - a) * weight x l) ≤
      (r - a) * weight r l
    rw [← mul_assoc, e, sub_mul, mul_assoc]
    exact (sub_le_self _ (by positivity)).trans
      (mul_le_mul_of_nonneg_left (ih hx.2 hr.2) ha.le)

/-- Coefficients are scaled by r^i, so Bernoulli gives the tangent term by term. -/
theorem tangent {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (y : ℝ) (hy : 0 ≤ y) :
    (∑ i, c i) + (∑ i, c i * (i.val : ℝ)) * (y - 1) ≤ ∑ i, c i * y ^ i.val := by
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := mul_le_mul_of_nonneg_left (one_add_mul_le_pow
    (show -2 ≤ y - 1 by linarith) i.val) (hc i)
  rw [add_sub_cancel] at h
  linarith

/-- A positive contact height k with k times the logarithmic slope equal
to the polynomial slope yields a global majorant on the upper ray. -/
theorem contact {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (l : List ℝ) (r x k : ℝ) (hr : 0 < r) (hx : 0 ≤ x) (hk : 0 < k)
    (hl : ∀ a ∈ l, a < r) (hu : ∀ a ∈ l, a < x)
    (balance : k * slope r l * r = ∑ i, c i * (i.val : ℝ)) :
    ((∑ i, c i) + k - ∑ i, c i * (x / r) ^ i.val) * weight x l ≤ k * weight r l := by
  have d := tangent c hc (x / r) (by positivity)
  rw [← balance, show k * slope r l * r * (x / r - 1) = k * slope r l * (x - r) by
    field_simp] at d
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (reciprocal x r l hu hl) hk.le)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (weight_pos x l hu).le

/-- The fixed node is the strict cutoff. All other nodes occur twice. -/
theorem minorant {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (l : List ℝ) (r x k : ℝ) (hr : 4 < r) (hx : 0 ≤ x) (hk : 0 < k)
    (hl : ∀ a ∈ l, a ≤ 4)
    (balance : k * slope r (4 :: (l ++ l)) * r = ∑ i, c i * (i.val : ℝ)) :
    ((∑ i, c i) + k - ∑ i, c i * (x / r) ^ i.val) * weight x (4 :: (l ++ l)) ≤
      if 4 < x then k * weight r (4 :: (l ++ l)) else 0 := by
  have h (b : ℝ) (hb : 4 < b) : ∀ a ∈ 4 :: (l ++ l), a < b := by
    simp only [List.forall_mem_cons, List.mem_append, or_self]
    exact ⟨hb, fun a ha => (hl a ha).trans_lt hb⟩
  split
  · next h4 => exact contact c hc _ r x k (by linarith) hx hk (h r hr) (h x h4) balance
  · next h4 =>
    have hsum : (∑ i, c i * (x / r) ^ i.val) ≤ ∑ i, c i := by
      refine Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hc i) ?_
      have hr0 : 0 < r := by linarith
      exact pow_le_one₀ (by positivity) ((div_le_one hr0).mpr (by linarith))
    apply mul_nonpos_of_nonneg_of_nonpos (by linarith)
    simp only [weight, List.map_cons, List.prod_cons, List.map_append, List.prod_append]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_self_nonneg _)

open MeasureTheory

/-- A polynomial identity and a moment cap turn contact into a strict mass bound.
The measure may put positive mass at four. -/
theorem integrate {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (l : List ℝ) (r k : ℝ) (hr : 4 < r) (hk : 0 < k) (hl : ∀ a ∈ l, a ≤ 4)
    (balance : k * slope r (4 :: (l ++ l)) * r = ∑ i, c i * (i.val : ℝ))
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hs : ∀ᵐ x ∂μ, 0 ≤ x)
    (P : ℝ → ℝ) (hP : Integrable P μ)
    (h22 : Integrable (fun x : ℝ => x ^ 22) μ)
    (cap : (∫ x : ℝ, x ^ 22 ∂μ) ≤ (Nat.factorial 22 : ℝ))
    (identity : ∀ x : ℝ, P x - x ^ 22 =
      ((∑ i, c i) + k - ∑ i, c i * (x / r) ^ i.val) * weight x (4 :: (l ++ l))) :
    ((∫ x, P x ∂μ) - Nat.factorial 22) / (k * weight r (4 :: (l ++ l))) ≤
      μ.real (Set.Ioi 4) := by
  have hp := weight_pos r (4 :: (l ++ l)) (by
    simp only [List.forall_mem_cons, List.mem_append, or_self]
    exact ⟨hr, fun a ha => (hl a ha).trans_lt hr⟩)
  apply (div_le_iff₀ (mul_pos hk hp)).mpr
  refine (sub_le_sub_left cap _).trans ?_
  rw [← integral_sub hP h22, ← smul_eq_mul, ← setIntegral_const, ← integral_indicator measurableSet_Ioi]
  refine integral_mono_ae (hP.sub h22) ((integrable_const _).indicator measurableSet_Ioi) ?_
  filter_upwards [hs] with x hx
  simp only [Pi.sub_apply, identity, Set.indicator, Set.mem_Ioi]
  exact minorant c hc l r x k hr hx hk hl balance

end GramLimit.Contact
