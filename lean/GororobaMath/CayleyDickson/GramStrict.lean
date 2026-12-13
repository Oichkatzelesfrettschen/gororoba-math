/- SPDX-License-Identifier: Apache-2.0 -/
module
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Compression and series estimates for the strict tail

The dilation estimate and the two approximation errors are inputs.
For r = 2⁻ⁿ the singular radius is r³/2 and the Gram radius is r³.
The scalar integration uses Lebesgue measure with the unnormalized
Gaussian density in the integrand. -/

@[expose] public section

namespace GramLimit
open MeasureTheory Filter Topology Finset

noncomputable def radial (x : ℝ) := x * Real.exp (-x ^ 2 / 2)
noncomputable def centered (x : ℝ) := (x ^ 2 - 1) * Real.exp (-x ^ 2 / 2)

theorem radialDeriv (x : ℝ) : HasDerivAt radial (-centered x) x := by
  have h := (hasDerivAt_id' x).mul
    ((((hasDerivAt_id' x).pow 2).neg.div_const 2).exp)
  convert h using 1
  · rfl
  · simp only [centered, Pi.neg_apply, Pi.pow_apply, one_mul, Nat.cast_ofNat,
      Nat.add_one_sub_one, pow_one, mul_one]
    ring

theorem gaussianParts (f g : ℝ → ℝ) (hd : ∀ x, HasDerivAt f (g x) x)
    (h₁ : Integrable (radial * g)) (h₂ : Integrable (centered * f))
    (h₃ : Integrable (radial * f)) :
    (∫ x, radial x * g x) = ∫ x, centered x * f x := by
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := radial) (v := f) (u' := -centered) (v' := g)
    (fun x _ => radialDeriv x) (fun x _ => hd x) h₁ (by rw [neg_mul]; exact h₂.neg) h₃
  simpa [integral_neg] using h

theorem compressionEstimate (p r c : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r) (hu : r ≤ 1)
    (hs : c ^ 2 ≤ p * r ^ 2)
    (hd : (2 - r ^ 3 / 2) * p ≤ 4 * r ^ 2 + c) : p ≤ 9 / 2 * r ^ 2 := by
  have hc : c ≤ (p + r ^ 2) / 2 := by
    by_contra! h
    nlinarith [sq_nonneg (p - r ^ 2), mul_self_lt_mul_self (by positivity : 0 ≤ (p + r ^ 2) / 2) h]
  have he : r ^ 3 ≤ 1 := pow_le_one₀ hr hu
  linarith [mul_nonneg hp (sub_nonneg.mpr he)]

theorem atomFour (μ : Measure ℝ) [IsFiniteMeasure μ]
    (bound : ∀ n : ℕ, μ.real (Set.Ioo (4 - (1 / 8 : ℝ) ^ n) (4 + (1 / 8 : ℝ) ^ n)) ≤
      16 * (1 / 4 : ℝ) ^ n) : μ {4} = 0 := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 : ℝ) / 4 < 1)).const_mul 16
  have h : μ.real {4} ≤ 16 * 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
    filter_upwards with n
    refine le_trans (measureReal_mono ?_) (bound n)
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact ⟨sub_lt_self _ (by positivity), lt_add_of_pos_right _ (by positivity)⟩
  have he : μ.real {4} = 0 := le_antisymm (by simpa using h) measureReal_nonneg
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp he

theorem strictSeries (A J : ℕ → ℝ) (p : ℝ)
    (kernel : ∀ n, |p - J n| ≤ 1 / 2 * (1 / 8 : ℝ) ^ n + 48 * (1 / 4 : ℝ) ^ n)
    (taylor : ∀ n, |J n - A n| ≤ (1 / 4 : ℝ) ^ n) :
    (∀ n, |p - A n| ≤ 50 * (1 / 4 : ℝ) ^ n) ∧
    Summable (fun n => |A (n + 1) - A n|) ∧
    HasSum (fun n => A (n + 1) - A n) (p - A 0) := by
  have hb (n : ℕ) : |p - A n| ≤ 50 * (1 / 4 : ℝ) ^ n := by
    linarith [abs_sub_le p (J n) (A n), kernel n, taylor n,
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num : (1 : ℝ) / 8 ≤ 1 / 4) n,
      show (0 : ℝ) ≤ (1 / 4 : ℝ) ^ n by positivity]
  have hs : Summable (fun n => |A (n + 1) - A n|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 : ℝ) / 4 < 1)).mul_left 63)
    have h := abs_sub_le (A (n + 1)) p (A n)
    rw [abs_sub_comm _ p] at h
    have h' := hb (n + 1)
    rw [pow_succ] at h'
    linarith [hb n, show (0 : ℝ) ≤ (1 / 4 : ℝ) ^ n by positivity]
  refine ⟨hb, hs, (hasSum_iff_tendsto_nat_of_summable_norm (by simpa using hs)).mpr ?_⟩
  have ht : Tendsto A atTop (𝓝 p) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have he := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 : ℝ) / 4 < 1)).const_mul 50
    rw [mul_zero] at he
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by
      rw [Real.norm_eq_abs, abs_sub_comm]; exact hb n) he
  simp_rw [sum_range_sub]
  exact ht.sub_const _


theorem atomOfCompression (μ : Measure ℝ) [IsFiniteMeasure μ]
    (h : ∀ n : ℕ, let r := (1 / 2 : ℝ) ^ n
                  ∃ p c : ℝ, 0 ≤ p ∧ c ^ 2 ≤ p * r ^ 2 ∧
                    (2 - r ^ 3 / 2) * p ≤ 4 * r ^ 2 + c ∧
                    μ.real (Set.Ioo (4 - r ^ 3) (4 + r ^ 3)) ≤ p + 2 * r ^ 2) :
    μ {4} = 0 := by
  apply atomFour
  intro n
  let r := (1 / 2 : ℝ) ^ n
  obtain ⟨p, c, hp, hs, hd, hm⟩ := h n
  have hr : 0 ≤ r := by unfold r; positivity
  have hu : r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have he := compressionEstimate p r c hp hr hu hs hd
  have h₂ : (1 / 4 : ℝ) ^ n = r ^ 2 := by unfold r; rw [pow_right_comm]; norm_num
  have h₃ : (1 / 8 : ℝ) ^ n = r ^ 3 := by unfold r; rw [pow_right_comm]; norm_num
  rw [h₂, h₃]
  exact hm.trans (by linarith [sq_nonneg r])
end GramLimit
