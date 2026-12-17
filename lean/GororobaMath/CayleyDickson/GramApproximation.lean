/- SPDX-License-Identifier: Apache-2.0 -/
module
public import GororobaMath.CayleyDickson.GramStrict
public import GororobaMath.CayleyDickson.GramDeterminacy
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! # Integrating the strict-tail error envelopes -/

@[expose] public section
namespace GramLimit
open MeasureTheory Set Filter

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem layerBound (f : ℝ → ℝ) (hf : Integrable f μ)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) (c : ℝ)
    (tail : ∀ u : ℝ, 0 < u → μ.real {x | u < f x} ≤ c * u ^ (-(2/3) : ℝ)) :
    (∫ x, f x ∂μ) ≤ 3*c := by
  let g := fun u : ℝ => μ.real {x | u < f x}
  have hz (u : ℝ) (hu : u ∉ Iic (1 : ℝ)) : g u = 0 := by
    have he : {x | u < f x} = ∅ := eq_empty_of_forall_notMem fun x hx =>
      hu (le_trans (le_of_lt hx) (h1 x))
    simp [g, he]
  have hi : (∫ u in Ioc (0 : ℝ) 1, u ^ (-(2/3) : ℝ)) = 3 := by
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by norm_num))]
    norm_num [Real.zero_rpow]
  have hint : IntegrableOn (fun u : ℝ => u ^ (-(2/3) : ℝ)) (Ioc 0 1) := by
    by_contra hn
    rw [integral_undef hn] at hi
    norm_num at hi
  rw [hf.integral_eq_integral_meas_lt (Eventually.of_forall h0)]
  change (∫ u in Ioi (0 : ℝ), g u) ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic]
  calc
    _ ≤ ∫ u in Ioc (0 : ℝ) 1, c * u ^ (-(2/3) : ℝ) := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => measureReal_nonneg)
        (hint.const_mul c)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact tail u hu.1
    _ = _ := by rw [integral_const_mul, hi, mul_comm]

theorem smoothingWith (c : ℝ) (n : ℕ) (f : ℝ → ℝ) (hf : Integrable f μ)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    (hdecay : ∀ x, |2 - Real.sqrt x| * f x ≤ (1 / 8 : ℝ) ^ n)
    (mass : ∀ r : ℝ, 0 < r →
      μ.real {x | |2 - Real.sqrt x| ≤ r} ≤ c * r ^ (2/3 : ℝ)) :
    (∫ x, f x ∂μ) ≤ 3 * c * (1 / 4 : ℝ)^n := by
  rw [mul_assoc]
  apply layerBound f hf h0 h1
  intro u hu
  have he : ((1/8 : ℝ)^n / u) ^ (2/3 : ℝ) =
      (1/4 : ℝ)^n * u ^ (-(2/3) : ℝ) := by
    rw [Real.div_rpow (by positivity) hu.le, Real.rpow_neg hu.le, div_eq_mul_inv,
      ← Real.rpow_natCast_mul (by norm_num), mul_comm (n : ℝ),
      Real.rpow_mul_natCast (by norm_num)]
    have h : (1/8 : ℝ) ^ (2/3 : ℝ) = 1/4 := by
      rw [show (1/8 : ℝ) = (1/2 : ℝ)^3 by norm_num,
        ← Real.rpow_natCast_mul (by norm_num)]
      norm_num
    rw [h]
  refine (measureReal_mono ?_).trans ((mass ((1/8 : ℝ)^n / u) (by positivity)).trans ?_)
  · intro x hx
    exact (le_div_iff₀ hu).mpr ((mul_le_mul_of_nonneg_left (le_of_lt hx)
      (abs_nonneg _)).trans (hdecay x))
  · rw [he, mul_assoc]

theorem smoothing (n : ℕ) (f : ℝ → ℝ) (hf : Integrable f μ)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    (hdecay : ∀ x, |2 - Real.sqrt x| * f x ≤ (1 / 8 : ℝ) ^ n)
    (mass : ∀ r : ℝ, 0 < r →
      μ.real {x | |2 - Real.sqrt x| ≤ r} ≤ 16 * r ^ (2/3 : ℝ)) :
    (∫ x, f x ∂μ) ≤ 48 * (1 / 4 : ℝ)^n := by
  simpa only [show (3 : ℝ) * 16 = 48 by norm_num] using smoothingWith 16 n f hf h0 h1 hdecay mass

open Finset
noncomputable section

def sinePoly (k : ℕ) (x : ℝ) :=
  ∑ j ∈ range k, (-1 : ℝ)^j * x^(2*j+1) / ((2*j+1).factorial : ℝ)

theorem sineTerms (k : ℕ) (x : ℝ) :
    (∑ i ∈ range (2*k), ((i.factorial : ℝ)⁻¹ * x^i) * iteratedDeriv i Real.sin 0) =
      sinePoly k x := by
  unfold sinePoly
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ,
      Real.iteratedDeriv_even_sin, Real.iteratedDeriv_odd_sin]
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply, Real.sin_zero,
      Real.cos_zero]
    ring

theorem sineError (k : ℕ) (hk : 0 < k) (x : ℝ) :
    |Real.sin x - sinePoly k x| ≤ |x|^(2*k) / ((2*k).factorial : ℝ) := by
  by_cases hx : 0 = x
  · subst x
    simp only [Real.sin_zero, sinePoly, zero_pow (Nat.succ_ne_zero _), mul_zero, zero_div,
      sum_const_zero, sub_zero, abs_zero]
    positivity
  obtain ⟨w, _, hw⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 2*k-1) hx Real.contDiff_sin.contDiffOn
  rw [taylor_within_apply, show 2*k-1+1 = 2*k by omega, sub_zero] at hw
  have he (i : ℕ) : iteratedDerivWithin i Real.sin (uIcc 0 x) 0 =
      iteratedDeriv i Real.sin 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx)
      Real.contDiff_sin.contDiffAt left_mem_uIcc
  simp only [he, smul_eq_mul] at hw
  rw [sineTerms] at hw
  rw [hw, abs_div, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (2*k).factorial : (0 : ℝ) ≤ _)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_of_le_one_left (by positivity) (Real.abs_iteratedDeriv_sin_le_one _ _)

theorem fourPow (k : ℕ) (hk : 8 ≤ k) : 4^k ≤ 2*k.factorial := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ, Nat.factorial_succ]
    nlinarith [Nat.factorial_pos k]

theorem factorialRatio (k : ℕ) (hk : 8 ≤ k) (t : ℝ) (ht : 8 * t ^ 2 = k) :
    t^(2*k) * (2*4^k * (4^k + (k.factorial : ℝ))) /
      (((2*k).factorial : ℝ) * (2*k)) ≤ (1/2 : ℝ)^k := by
  have ha : (4 : ℝ)^k ≤ 2 * k.factorial := by exact_mod_cast fourPow k hk
  have hb : (k.factorial : ℝ) * (k : ℝ)^k ≤ (2*k).factorial := by
    have h := Nat.factorial_mul_pow_sub_le_factorial (n := k) (m := 2*k) (by omega)
    rw [show 2*k-k = k by omega] at h
    exact_mod_cast h
  have he : 2^k * (4 : ℝ)^k * t^(2*k) = (k : ℝ)^k := by
    rw [pow_mul, ← mul_pow, ← mul_pow, show 2 * 4 * t^2 = k by linarith]
  have hp : (8 : ℝ) ≤ k := by exact_mod_cast hk
  rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = (2^k * (4 : ℝ)^k * t^(2*k)) * (2 * (4^k + k.factorial)) := by ring
    _ ≤ (k : ℝ)^k * (6 * k.factorial) := by
      rw [he]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    _ = 6 * ((k.factorial : ℝ) * (k : ℝ)^k) := by ring
    _ ≤ 6 * ((2*k).factorial : ℝ) := by gcongr
    _ ≤ _ := by rw [one_mul, mul_comm]; gcongr; linarith

def remainder (k : ℕ) (t y : ℝ) :=
  ∫ u in Ioc (0 : ℝ) t, (1 - u/t) * (Real.sin (u*y) - sinePoly k (u*y)) / u

theorem remainderBound (k : ℕ) (hk : 0 < k) (t y : ℝ) (ht : 0 < t) :
    |remainder k t y| ≤ t^(2*k) * |y|^(2*k) / (((2*k).factorial : ℝ) * (2*k)) := by
  let a := |y|^(2*k) / ((2*k).factorial : ℝ)
  have hm (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) t) :
      |(1-u/t) * (Real.sin (u*y) - sinePoly k (u*y)) / u| ≤ a * u^(2*k-1) := by
    have hp := hu.1
    have hl : 0 ≤ 1-u/t := sub_nonneg.mpr ((div_le_one ht).mpr hu.2)
    have hh : 1-u/t ≤ 1 := sub_le_self _ (by positivity)
    rw [abs_div, abs_mul, abs_of_nonneg hl, abs_of_pos hp, div_le_iff₀ hp]
    refine (mul_le_of_le_one_left (abs_nonneg _) hh).trans ((sineError k hk (u*y)).trans ?_)
    rw [abs_mul, abs_of_pos hp, mul_pow, mul_assoc a, ← pow_succ, show 2*k-1+1=2*k by omega]
    unfold a
    exact le_of_eq (by ring)
  unfold remainder
  calc
    _ ≤ ∫ u in Ioc (0 : ℝ) t, |(1-u/t) * (Real.sin (u*y) - sinePoly k (u*y)) / u| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ u in Ioc (0 : ℝ) t, a * u^(2*k-1) := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
        ((continuous_const.mul (continuous_id.pow (2*k-1))).integrableOn_Icc.mono_set
          Ioc_subset_Icc_self)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact hm u hu
    _ = _ := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le ht.le, integral_pow,
        show 2*k-1+1=2*k by omega, zero_pow (by omega : 2*k ≠ 0), sub_zero,
        ← Nat.cast_add_one, show 2*k-1+1=2*k by omega, Nat.cast_mul, Nat.cast_ofNat]
      unfold a
      ring

theorem powerEnvelope (k : ℕ) (x y : ℝ) (hx : 0 ≤ x)
    (hy : |y| ≤ 2 + Real.sqrt x) :
    |y|^(2*k) ≤ 4^k * (4^k + x^k) := by
  have hs := Real.sq_sqrt hx
  rw [pow_mul]
  rcases le_total (Real.sqrt x) 2 with h | h
  · have hp : |y|^2 ≤ 4*4 := by nlinarith [abs_nonneg y]
    exact (pow_le_pow_left₀ (sq_nonneg _) hp k).trans (by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (pow_nonneg hx k)) (by positivity))
  · have hp : |y|^2 ≤ 4*x := by nlinarith [abs_nonneg y]
    exact (pow_le_pow_left₀ (sq_nonneg _) hp k).trans (by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
        (by positivity)) (by positivity))

def pairError (k : ℕ) (t x : ℝ) :=
  remainder k t (2 + Real.sqrt x) + remainder k t (2 - Real.sqrt x)

theorem meanTaylorBound (hsup : ∀ᵐ x ∂μ, 0 ≤ x)
    (hfin : ∀ k : ℕ, Integrable (fun x => x^k) μ)
    (b : ℝ) (k : ℕ) (hk : 8 ≤ k)
    (t : ℝ) (ht : 0 < t) (hb : (∫ x, x^k ∂μ) ≤ b) :
    Integrable (pairError k t) μ ∧ |∫ x, pairError k t x ∂μ| ≤
      t^(2*k) * (2*4^k * (4^k + b)) / (((2*k).factorial : ℝ) * (2*k)) := by
  let d : ℝ := ((2*k).factorial : ℝ) * (2*k)
  let c : ℝ := t^(2*k) * (2*4^k) / d
  have hd : 0 < d := by
    have : 0 < k := by omega
    unfold d
    positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have hi : Integrable (fun x : ℝ => (4 : ℝ)^k + x^k) μ :=
    (integrable_const _).add (hfin k)
  have bound : ∀ᵐ x ∂μ, |pairError k t x| ≤ c * (4^k + x^k) := by
    filter_upwards [hsup] with x hx
    have he (y : ℝ) (hy : |y| ≤ 2 + Real.sqrt x) :
        |remainder k t y| ≤ t^(2*k) * (4^k * (4^k + x^k)) / d :=
      (remainderBound k (by omega) t y ht).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (powerEnvelope k x y hx hy) (by positivity)) hd.le)
    refine (abs_add_le _ _).trans ((add_le_add
      (he (2 + Real.sqrt x) (le_of_eq (abs_of_nonneg (by positivity))))
      (he (2 - Real.sqrt x) ?_)).trans ?_)
    · rw [abs_le]
      constructor <;> linarith [Real.sqrt_nonneg x]
    · unfold c
      exact le_of_eq (by ring)
  constructor
  · have meas : Measurable (remainder k t) := by
      unfold remainder
      apply StronglyMeasurable.measurable
      apply StronglyMeasurable.integral_prod_right
      apply Measurable.stronglyMeasurable
      unfold Function.uncurry sinePoly
      fun_prop
    apply (hi.const_mul c).mono'
    · apply Measurable.aestronglyMeasurable
      unfold pairError
      fun_prop
    simpa only [Real.norm_eq_abs] using bound
  calc
    _ ≤ ∫ x, |pairError k t x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, c * (4^k + x^k) ∂μ := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (hi.const_mul c)
      exact bound
    _ = c * (4^k + ∫ x, x^k ∂μ) := by
      rw [integral_const_mul, integral_add (integrable_const _) (hfin k)]
      simp
    _ ≤ c * (4^k + b) :=
      mul_le_mul_of_nonneg_left (add_le_add_right (hb) _) hc
    _ = _ := by unfold c d; ring

theorem meanTaylor (hμ : FactorialLaw μ) (k : ℕ) (hk : 8 ≤ k)
    (t : ℝ) (ht : 0 < t) (hs : 8 * t ^ 2 = k) :
    Integrable (pairError k t) μ ∧ |∫ x, pairError k t x ∂μ| ≤ (1/2 : ℝ)^k :=
  let h := meanTaylorBound hμ.support hμ.finite _ k hk t ht (hμ.bound k)
  ⟨h.1, h.2.trans (factorialRatio k hk t hs)⟩

theorem orderRate (n : ℕ) :
    8 ≤ 8 * (8^n)^2 ∧ (1/2 : ℝ)^(8 * (8^n)^2 : ℕ) ≤ (1/4 : ℝ)^n := by
  have h : n + 1 ≤ (8^n)^2 := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ 8 n, mul_pow]; omega
  constructor
  · omega
  rw [show (1/4 : ℝ) = (1/2 : ℝ)^2 by norm_num, ← pow_mul (1/2 : ℝ) 2 n]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

theorem meanRate (hμ : FactorialLaw μ) (n : ℕ) :
    |∫ x, pairError (8*(8^n)^2) (8^n) x ∂μ| ≤ (1/4 : ℝ)^n := by
  exact (meanTaylor hμ _ (orderRate n).1 _ (by positivity) (by push_cast; rfl)).2.trans
    (orderRate n).2

def kernel (t y : ℝ) :=
  ∫ u in Ioc (0 : ℝ) t, (1 - u/t) * Real.sin (u*y) / u

def tapered (k : ℕ) (t y : ℝ) :=
  ∫ u in Ioc (0 : ℝ) t, (1 - u/t) * sinePoly k (u*y) / u
private theorem momentIntegral (m : ℕ) (t : ℝ) (ht : 0 < t) :
    (∫ u in Ioc (0 : ℝ) t, (1-u/t)*u^m) =
      t^(m+1) / (((m : ℝ)+1) * (m+2)) := by
  have hi (k : ℕ) : IntegrableOn (fun u : ℝ => u^k) (Ioc 0 t) :=
    (continuous_id.pow k).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h (u : ℝ) : (1-u/t)*u^m = u^m - u^(m+1)/t := by rw [pow_succ]; ring
  simp_rw [h]
  rw [integral_sub (hi m) ((hi (m+1)).div_const t), integral_div,
    ← intervalIntegral.integral_of_le ht.le, ← intervalIntegral.integral_of_le ht.le,
    integral_pow, integral_pow, zero_pow (Nat.succ_ne_zero _), zero_pow (Nat.succ_ne_zero _),
    sub_zero, sub_zero, pow_succ t (m+1), Nat.cast_add_one]
  field_simp
  ring

/-- The integrated odd sine polynomial. The paired values at 2+s and
2-s correspond to PairedTerms.evaluate in rocq/quantum/GramTaper.v
and coefficient in gororoba-quantum docs/evidence/cd-gram-tail/gram_tail_bounds.py. -/
theorem tapered_eq (k : ℕ) (t y : ℝ) (ht : 0 < t) :
    tapered k t y = ∑ j ∈ range k,
      (-1 : ℝ)^j * y^(2*j+1) / ((2*j+1).factorial : ℝ) *
        (t^(2*j+1) / ((((2*j : ℕ) : ℝ)+1) * (((2*j : ℕ) : ℝ)+2))) := by
  let b (j : ℕ) := (-1 : ℝ)^j * y^(2*j+1) / ((2*j+1).factorial : ℝ)
  let g (j : ℕ) (u : ℝ) := b j * ((1-u/t)*u^(2*j))
  have hi (j : ℕ) (_ : j ∈ range k) : IntegrableOn (g j) (Ioc 0 t) := by
    have hc : Continuous (g j) := by unfold g; fun_prop
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  calc
    _ = ∫ u in Ioc (0 : ℝ) t, ∑ j ∈ range k, g j u := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u hu
      dsimp only [sinePoly]
      rw [mul_sum, Finset.sum_div]
      apply sum_congr rfl
      intro j _
      unfold g b
      rw [mul_pow, pow_succ u]
      field_simp [hu.1.ne']
    _ = _ := by
      rw [integral_finsetSum _ hi]
      apply sum_congr rfl
      intro j _
      unfold g b
      rw [integral_const_mul, momentIntegral _ _ ht]

theorem splitRemainder (k : ℕ) (t y : ℝ) :
    remainder k t y = kernel t y - tapered k t y := by
  have hi : IntegrableOn (fun u : ℝ => (1-u/t) * Real.sin (u*y) / u) (Ioc 0 t) := by
    have hc : Continuous (fun u : ℝ => (1-u/t) * (Real.sinc (u*y) * y)) :=
      (continuous_const.sub (continuous_id.div_const _)).mul
        ((Real.continuous_sinc.comp (continuous_id.mul continuous_const)).mul continuous_const)
    apply (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    by_cases h : y = 0
    · simp [h]
    rw [Real.sinc_of_ne_zero (mul_ne_zero hu.1.ne' h)]
    field_simp [hu.1.ne', h]
  have hj : IntegrableOn (fun u : ℝ => (1-u/t) * sinePoly k (u*y) / u) (Ioc 0 t) := by
    let g (u : ℝ) := (1-u/t) *
      ∑ j ∈ range k, (-1 : ℝ)^j * ((u*y)^(2*j) * y) / ((2*j+1).factorial : ℝ)
    have hc : Continuous g := by unfold g; fun_prop
    apply (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    unfold g sinePoly
    rw [mul_div_assoc, Finset.sum_div]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [pow_succ]
    field_simp [hu.1.ne']
  unfold remainder kernel tapered
  rw [← integral_sub hi hj]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u _
  ring

def approx (g : ℝ → ℝ) (x : ℝ) :=
  1 - (g (2 + Real.sqrt x) + g (2 - Real.sqrt x)) / Real.pi

def partialMass (μ : Measure ℝ) (n : ℕ) :=
  ∫ x, approx (tapered (8*(8^n)^2) (8^n)) x ∂μ

def smoothMass (μ : Measure ℝ) (n : ℕ) :=
  ∫ x, approx (kernel (8^n)) x ∂μ

omit [IsProbabilityMeasure μ] in
theorem approxErrorOfRate (n : ℕ)
    (hr : |∫ x, pairError (8 * (8 ^ n) ^ 2) (8 ^ n) x ∂μ| ≤ (1 / 4 : ℝ) ^ n)
    (hi : Integrable (approx (kernel (8 ^ n))) μ)
    (hj : Integrable (approx (tapered (8 * (8 ^ n) ^ 2) (8 ^ n))) μ) :
    |smoothMass μ n - partialMass μ n| ≤ (1/4 : ℝ)^n := by
  have he : partialMass μ n - smoothMass μ n =
      (∫ x, pairError (8*(8^n)^2) (8^n) x ∂μ) / Real.pi := by
    unfold partialMass smoothMass
    rw [← integral_sub hj hi, ← integral_div]
    apply integral_congr_ae
    filter_upwards with x
    unfold pairError approx
    rw [splitRemainder, splitRemainder]
    ring
  rw [abs_sub_comm, he, abs_div, abs_of_pos Real.pi_pos]
  exact (div_le_self (abs_nonneg _) (by linarith [Real.two_le_pi])).trans
    hr

theorem approxError (hμ : FactorialLaw μ) (n : ℕ)
    (hi : Integrable (approx (kernel (8 ^ n))) μ)
    (hj : Integrable (approx (tapered (8 * (8 ^ n) ^ 2) (8 ^ n))) μ) :
    |smoothMass μ n - partialMass μ n| ≤ (1/4 : ℝ)^n :=
  approxErrorOfRate n (meanRate hμ n) hi hj

def envelope (n : ℕ) (x : ℝ) := (max 1 (8^n * |2 - Real.sqrt x|))⁻¹

theorem envelopeBounds (n : ℕ) (x : ℝ) :
    0 ≤ envelope n x ∧ envelope n x ≤ 1 ∧
    |2 - Real.sqrt x| * envelope n x ≤ (1/8 : ℝ)^n := by
  unfold envelope
  refine ⟨by positivity, inv_le_one_of_one_le₀ (le_max_left _ _), ?_⟩
  rw [← div_eq_mul_inv, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, mul_comm]
  exact le_max_right _ _

def halfSign (y : ℝ) := if y < 0 then -(1/2 : ℝ) else 1/2

def KernelEstimate : Prop :=
  ∀ (n : ℕ) (y : ℝ), |kernel (8^n) y / Real.pi - halfSign y| ≤
    (max 1 (8^n * |y|))⁻¹

theorem pointwiseError (h : KernelEstimate) (n : ℕ) (x : ℝ) :
    |(Ioi (4 : ℝ)).indicator (1 : ℝ → ℝ) x - approx (kernel (8^n)) x| ≤
      1/2 * (1/8 : ℝ)^n + envelope n x := by
  have hp : 0 < 2 + Real.sqrt x := by positivity
  have he : (Ioi (4 : ℝ)).indicator (1 : ℝ → ℝ) x =
      1 - (halfSign (2 + Real.sqrt x) + halfSign (2 - Real.sqrt x)) := by
    have hs : 2 - Real.sqrt x < 0 ↔ 4 < x := by
      rw [sub_neg, Real.lt_sqrt (by norm_num)]
      norm_num
    unfold halfSign
    simp only [ite_eq_right hp.not_gt, hs]
    by_cases hx : 4 < x
    · rw [indicator_of_mem (show x ∈ Ioi (4 : ℝ) from hx), ite_eq_left hx]
      norm_num
    · rw [indicator_of_notMem (show x ∉ Ioi (4 : ℝ) from hx), ite_eq_right hx]
      norm_num
  have hplus : (max 1 (8^n * |2 + Real.sqrt x|))⁻¹ ≤ 1/2 * (1/8 : ℝ)^n := by
    rw [one_div, one_div, inv_pow, ← mul_inv, abs_of_pos hp]
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    apply le_trans _ (le_max_right _ _)
    rw [mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.sqrt_nonneg x)) (by positivity)
  rw [he, approx, add_div, sub_sub_sub_cancel_left, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add ((h n _).trans hplus) (h n _))

theorem kernelIntegrable (h : KernelEstimate) (n : ℕ) :
    Integrable (approx (kernel (8^n))) μ := by
  have hm : Measurable (kernel (8^n)) := by
    unfold kernel
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    unfold Function.uncurry
    fun_prop
  have hb (y : ℝ) : |kernel (8^n) y / Real.pi| ≤ 1 + 1/2 := by
    have hw : |halfSign y| = 1/2 := by unfold halfSign; split <;> norm_num
    have h1 := (h n y).trans (inv_le_one_of_one_le₀ (le_max_left _ _))
    linarith [abs_sub_abs_le_abs_sub (kernel (8^n) y / Real.pi) (halfSign y)]
  apply (integrable_const (μ := μ) (4 : ℝ)).mono'
  · apply Measurable.aestronglyMeasurable
    unfold approx
    fun_prop
  filter_upwards with x
  rw [Real.norm_eq_abs, approx, add_div]
  exact (abs_sub _ _).trans (by
    rw [abs_one]
    linarith [abs_add_le (kernel (8^n) (2 + Real.sqrt x) / Real.pi)
      (kernel (8^n) (2 - Real.sqrt x) / Real.pi), hb (2 + Real.sqrt x), hb (2 - Real.sqrt x)])

theorem taperedOfError (h : KernelEstimate) (n : ℕ)
    (he : Integrable (pairError (8 * (8 ^ n) ^ 2) (8 ^ n)) μ) :
    Integrable (approx (tapered (8*(8^n)^2) (8^n))) μ := by
  apply ((kernelIntegrable (μ := μ) h n).add (he.div_const Real.pi)).congr
  filter_upwards with x
  simp only [Pi.add_apply, approx, pairError, splitRemainder]
  ring

theorem taperedIntegrable (hμ : FactorialLaw μ) (h : KernelEstimate) (n : ℕ) :
    Integrable (approx (tapered (8*(8^n)^2) (8^n))) μ :=
  taperedOfError h n (meanTaylor hμ _ (orderRate n).1 (8^n) (by positivity)
    (by push_cast; rfl)).1

/-- The window hypothesis concerns singular values. The measure itself
is the law of squared singular values. -/
def Window (μ : Measure ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → r ≤ 1/2 →
    μ.real {x | |2 - Real.sqrt x| ≤ r} ≤ 16 * r ^ (2/3 : ℝ)

theorem Window.all (h : Window μ) (r : ℝ) (hr : 0 < r) :
    μ.real {x | |2 - Real.sqrt x| ≤ r} ≤ 16 * r ^ (2/3 : ℝ) := by
  by_cases hu : r ≤ 1/2
  · exact h r hr hu
  have h1 : 1/2 ≤ r ^ (2/3 : ℝ) := by
    calc
      (1/2 : ℝ) = (1/2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1/2 : ℝ) ^ (2/3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  apply (measureReal_mono (subset_univ _)).trans
  rw [probReal_univ]
  linarith

theorem Window.noAtom (h : Window μ) : μ {4} = 0 := by
  apply atomFour
  intro n
  have hw := h.all ((1/8 : ℝ)^n) (by positivity)
  have hr : ((1/8 : ℝ)^n) ^ (2/3 : ℝ) = (1/4 : ℝ)^n := by
    rw [← Real.rpow_natCast_mul (by norm_num), mul_comm (n : ℝ),
      Real.rpow_mul_natCast (by norm_num)]
    congr 1
    rw [show (1/8 : ℝ) = (1/2 : ℝ)^3 by norm_num, ← Real.rpow_natCast_mul (by norm_num)]
    norm_num
  rw [hr] at hw
  refine (measureReal_mono ?_).trans hw
  intro x hx
  have hp : (1/8 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hx' : 0 ≤ x := by linarith [hx.1]
  have hs := Real.sq_sqrt hx'
  have hn := Real.sqrt_nonneg x
  have hg : |2 - Real.sqrt x| * (2 + Real.sqrt x) = |4 - x| := by
    rw [← abs_of_nonneg (show 0 ≤ 2 + Real.sqrt x by positivity), ← abs_mul]
    congr 1
    nlinarith
  change |2 - Real.sqrt x| ≤ _
  apply le_trans (le_mul_of_one_le_right (abs_nonneg _) (show 1 ≤ 2 + Real.sqrt x by linarith))
  rw [hg, abs_le]
  exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

theorem smooth_error (h : KernelEstimate) (c : ℝ)
    (mass : ∀ r : ℝ, 0 < r → μ.real {x | |2 - Real.sqrt x| ≤ r} ≤ c * r ^ (2/3 : ℝ))
    (n : ℕ) (hi : Integrable (approx (kernel (8 ^ n))) μ) :
    |μ.real (Ioi 4) - smoothMass μ n| ≤ 1/2 * (1/8 : ℝ)^n + 3*c*(1/4 : ℝ)^n := by
  have he : Integrable (envelope n) μ := by
    apply (integrable_const (μ := μ) (1 : ℝ)).mono'
    · unfold envelope
      exact (by fun_prop : Measurable _).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (envelopeBounds n x).1]
    exact (envelopeBounds n x).2.1
  have ha := smoothingWith c n _ he (fun x => (envelopeBounds n x).1)
    (fun x => (envelopeBounds n x).2.1) (fun x => (envelopeBounds n x).2.2) mass
  have hind : Integrable ((Ioi (4 : ℝ)).indicator (1 : ℝ → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
  unfold smoothMass
  rw [← integral_indicator_one measurableSet_Ioi, ← integral_sub hind hi]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    ((integrable_const (μ := μ) (1/2 * (1/8 : ℝ)^n)).add he)
    (Eventually.of_forall (pointwiseError h n))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) he, integral_const]
  simp only [probReal_univ, one_smul]
  exact add_le_add_right ha (1/2 * (1/8 : ℝ)^n)

theorem seriesOfError
    (he : ∀ n : ℕ, Integrable (pairError (8*(8^n)^2) (8^n)) μ ∧
      |∫ x, pairError (8*(8^n)^2) (8^n) x ∂μ| ≤ (1/4 : ℝ)^n)
    (h : KernelEstimate) (mass : Window μ) :
    (∀ n, |μ.real (Ioi 4) - partialMass μ n| ≤ 50 * (1/4 : ℝ)^n) ∧
    Summable (fun n => |partialMass μ (n+1) - partialMass μ n|) ∧
    HasSum (fun n => partialMass μ (n+1) - partialMass μ n)
      (μ.real (Ioi 4) - partialMass μ 0) := by
  have hi := kernelIntegrable (μ := μ) h
  have hj := fun n => taperedOfError h n (he n).1
  refine strictSeries _ (smoothMass μ) _ ?_ (fun n => approxErrorOfRate n (he n).2 (hi n) (hj n))
  intro n
  simpa only [show (3 : ℝ) * 16 = 48 by norm_num] using smooth_error h 16 mass.all n (hi n)

theorem strictTailSeries (hμ : FactorialLaw μ) (h : KernelEstimate) (mass : Window μ) :
    (∀ n, |μ.real (Ioi 4) - partialMass μ n| ≤ 50 * (1/4 : ℝ)^n) ∧
    Summable (fun n => |partialMass μ (n+1) - partialMass μ n|) ∧
    HasSum (fun n => partialMass μ (n+1) - partialMass μ n)
      (μ.real (Ioi 4) - partialMass μ 0) :=
  seriesOfError (fun n => ⟨(meanTaylor hμ _ (orderRate n).1 (8^n) (by positivity)
    (by push_cast; rfl)).1, meanRate hμ n⟩) h mass

/-- Pairing cancels odd powers of the singular value. For even m, its mth
power is the (m/2)th power of the Gram variable. -/
def pairWeight (d m : ℕ) : ℝ :=
  if Even m then 2 * (2:ℝ)^(d-m) * d.choose m else 0

theorem pairExpansion (d : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (2 + Real.sqrt x)^d + (2 - Real.sqrt x)^d =
    ∑ m ∈ range (d+1), pairWeight d m * x^(m/2) := by
  rw [add_comm (2:ℝ), sub_eq_add_neg, add_comm (2:ℝ), add_pow, add_pow, ← sum_add_distrib]
  apply sum_congr rfl
  intro m _
  unfold pairWeight
  rcases Nat.even_or_odd m with h|h
  · rw [ite_eq_left h, h.neg_pow]
    obtain ⟨i, rfl⟩ := h
    rw [show i+i = 2*i by omega, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      pow_mul, Real.sq_sqrt hx]
    ring
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr h), h.neg_pow]
    ring

def sineWeight (t : ℝ) (j : ℕ) : ℝ :=
  (-1 : ℝ)^j / ((2*j+1).factorial : ℝ) *
    (t^(2*j+1) / ((((2*j : ℕ) : ℝ)+1) * (((2*j : ℕ) : ℝ)+2)))

def seriesTerm (a : ℕ → ℝ) (t : ℝ) (j : ℕ) : ℝ :=
  sineWeight t j * ∑ m ∈ range (2*j+2), pairWeight (2*j+1) m * a (m/2)

theorem paired (k : ℕ) (t x : ℝ) (ht : 0 < t) (hx : 0 ≤ x) :
    tapered k t (2 + Real.sqrt x) + tapered k t (2 - Real.sqrt x) =
      ∑ j ∈ range k, seriesTerm (fun i => x^i) t j := by
  rw [tapered_eq _ _ _ ht, tapered_eq _ _ _ ht, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold seriesTerm sineWeight
  rw [← pairExpansion (2*j+1) x hx]
  ring


theorem readoutOfMoments (hsup : ∀ᵐ x ∂μ, 0 ≤ x)
    (hfin : ∀ k : ℕ, Integrable (fun x => x^k) μ)
    (k : ℕ) (t : ℝ) (ht : 0 < t) :
    (∫ x, approx (tapered k t) x ∂μ) =
    1 - (∑ j ∈ range k, seriesTerm (fun i => ∫ x, x^i ∂μ) t j) / Real.pi := by
  let F (j : ℕ) (x : ℝ) := seriesTerm (fun i => x^i) t j
  have hi (j m : ℕ) (_ : m ∈ range (2*j+2)) :
      Integrable (fun x => pairWeight (2*j+1) m * x^(m/2)) μ :=
    (hfin _).const_mul _
  have hj (j : ℕ) (_ : j ∈ range k) : Integrable (F j) μ :=
    (integrable_finsetSum _ (hi j)).const_mul _
  calc
    _ = ∫ x, 1 - (∑ j ∈ range k, F j x) / Real.pi ∂μ := by
      apply integral_congr_ae
      filter_upwards [hsup] with x hx
      simp only [approx, paired k t x ht hx, F]
    _ = _ := by
      rw [integral_sub (integrable_const _) ((integrable_finsetSum _ hj).div_const _),
        integral_const, probReal_univ, one_smul, integral_div, integral_finsetSum _ hj]
      congr 2
      apply sum_congr rfl
      intro j _
      unfold F seriesTerm
      rw [integral_const_mul, integral_finsetSum _ (hi j)]
      simp only [integral_const_mul]

theorem readout (h : FactorialLaw μ) (k : ℕ) (t : ℝ) (ht : 0 < t) :
    (∫ x, approx (tapered k t) x ∂μ) =
    1 - (∑ j ∈ range k, seriesTerm (fun i => ∫ x, x^i ∂μ) t j) / Real.pi :=
  readoutOfMoments h.support h.finite k t ht

def momentMass (a : ℕ → ℝ) (n : ℕ) :=
  1 - (∑ j ∈ range (8*(8^n)^2), seriesTerm a (8^n) j) / Real.pi

theorem partialMass_eq (h : FactorialLaw μ) (n : ℕ) :
    partialMass μ n = momentMass (fun i => ∫ x, x^i ∂μ) n :=
  readout h _ _ (by positivity)

theorem zeroLaw : FactorialLaw (Measure.dirac (0 : ℝ)) := by
  constructor
  · simp
  · intro n
    exact integrable_dirac (by simp)
  · intro n
    rw [integral_dirac]
    cases n
    · norm_num
    · rw [zero_pow (Nat.succ_ne_zero _)]
      positivity

theorem zeroWindow : Window (Measure.dirac (0 : ℝ)) := by
  intro r hr hu
  have hn : (0:ℝ) ∉ {x : ℝ | |2 - Real.sqrt x| ≤ r} := by
    simp only [Set.mem_ofPred_eq, Real.sqrt_zero, sub_zero, abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  rw [Measure.real, Measure.dirac_apply, Set.indicator_of_notMem hn, ENNReal.toReal_zero]
  positivity

end
end GramLimit
