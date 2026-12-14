/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoCoulomb

/-!
# Growing Coulomb columns on the positive ray

Three upward shifts put the negative exponent in the Euler integral
range. The lowering identities return both data and their absolute scale.
-/

@[expose] public section

open Complex Filter Topology
namespace GororobaMath.Cataldo

noncomputable section

open KummerSeries

private theorem invGamma_step (s : ℂ) : (Gamma s)⁻¹ = s * (Gamma (s + 1))⁻¹ := by
  by_cases hs : s = 0
  · simp [hs]
  rw [Gamma_add_one _ hs, mul_inv_rev]
  field_simp

private def coeff (a b : ℂ) (n : ℕ) := regularizedHGFunCoeff {a} {b} n

private theorem coeff_zero (a b : ℂ) :
    coeff a b 0 = b * ((b + 1) * coeff (a + 1) (b + 2) 0) := by
  simp only [coeff, regularizedHGFunCoeff, Multiset.map_singleton, Multiset.prod_singleton,
    Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, add_zero, one_mul, ascPochhammer_zero,
    Polynomial.eval_one, one_div]
  rw [invGamma_step b, invGamma_step (b + 1), show b + 1 + 1 = b + 2 by ring]

private theorem coeff_succ (a b : ℂ) (n : ℕ) :
    coeff a b (n + 1) = b * ((n + 1 : ℂ) + (b + 1)) * coeff (a + 1) (b + 2) (n + 1) +
      (a - b) * coeff (a + 1) (b + 2) n := by
  simp only [coeff, regularizedHGFunCoeff, Multiset.map_singleton, Multiset.prod_singleton,
    Nat.factorial_succ, Nat.cast_add, Nat.cast_one, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
  rw [ascPochhammer_succ_eval n (a + 1), ascPochhammer_succ_left,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, invGamma_step (b + (n + 1)),
    show b + (n + 1) + 1 = b + 2 + n by ring, invGamma_step (b + 2 + n),
    show b + 2 + n + 1 = b + 2 + (n + 1) by ring]
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp
  ring

private theorem all_series (a b : ℂ) :
    HasFPowerSeriesOnBall (regularizedHGFun {a} {b}) (regularizedHGFunSeries {a} {b}) 0 ⊤ := by
  have h : (regularizedHGFunSeries {a} {b}).radius = ⊤ :=
    radius_regularizedHGFunSeries_eq_top (by simp)
  rw [← h]
  exact FormalMultilinearSeries.hasFPowerSeriesOnBall _ (by rw [h]; simp)

private theorem kummer_lower (a b z : ℂ) :
    let F := regularizedHGFun {a + 1} {b + 2}
    regularizedHGFun {a} {b} z =
      b * (z * deriv F z + (b + 1) * F z) + (a - b) * z * F z := by
  have h := (sum_coeff (all_series a b) z).sub
    ((euler (all_series (a + 1) (b + 2)) z (b + 1)).mul_left b)
  simp only [regularizedHGFunSeries_coeff] at h
  have e := (hasSum_nat_add_iff' 1).mpr h
  rw [Finset.sum_range_one] at e
  change HasSum _ (_ - (z ^ 0 * coeff a b 0 -
    b * (z ^ 0 * ((↑(0 : ℕ) : ℂ) + (b + 1)) * coeff (a + 1) (b + 2) 0))) at e
  rw [coeff_zero, pow_zero, one_mul, Nat.cast_zero, zero_add, one_mul, sub_self, sub_zero] at e
  apply sub_eq_iff_eq_add'.mp
  apply e.unique
  have hr := (sum_coeff (all_series (a + 1) (b + 2)) z).mul_left ((a - b) * z)
  simp only [regularizedHGFunSeries_coeff] at hr
  convert hr using 1
  ext1 n
  simp only [Nat.cast_add, Nat.cast_one, pow_succ]
  have k := coeff_succ a b n
  unfold coeff at k
  rw [k]
  ring

theorem lower_unit (ν κ y : ℂ) (hr : (1 / 2 : ℂ) + ν ≠ 0)
    (hb : 1 + 2 * ν + 1 ≠ 0) :
    y * deriv (coulombUnit (ν + 1) κ) y +
      (1 + 2 * ν + 1 + whittakerShift κ / (1 / 2 + ν) * y) * coulombUnit (ν + 1) κ y =
      (1 + 2 * ν + 1) * coulombUnit ν κ y := by
  let b := 1 + 2 * ν
  let a := argW ν κ
  let F := regularizedHGFun {a + 1} {b + 2}
  have hn : b ≠ 0 := by
    unfold b
    rw [show 1 + 2 * ν = 2 * (1 / 2 + ν) by ring]
    exact mul_ne_zero two_ne_zero hr
  have hs : seriesW (ν + 1) κ = F := by
    unfold seriesW F b a
    rw [show argW (ν + 1) κ = argW ν κ + 1 by unfold argW; ring,
      show 1 + 2 * (ν + 1) = 1 + 2 * ν + 2 by ring]
  have hg : Gamma (1 + 2 * (ν + 1)) = (b + 1) * (b * Gamma b) := by
    rw [show 1 + 2 * (ν + 1) = b + 1 + 1 by unfold b; ring, Gamma_add_one _ hb,
      Gamma_add_one _ hn]
  have hf : AnalyticAt ℂ F (2 * y) := analyticAt_regularizedHGFun_of_card_le (by simp) _
  have hd := (((hasDerivAt_id' y).neg.cexp.mul_const (Gamma (1 + 2 * (ν + 1)))).mul
    (hf.differentiableAt.hasDerivAt.comp y ((hasDerivAt_id' y).const_mul 2)))
  have he : deriv (coulombUnit (ν + 1) κ) y = -exp (-y) * Gamma (1 + 2 * (ν + 1)) *
      F (2 * y) + exp (-y) * Gamma (1 + 2 * (ν + 1)) * (deriv F (2 * y) * 2) := by
    unfold coulombUnit
    rw [hs]
    simpa only [Function.comp_apply, mul_neg, mul_one, neg_mul] using! hd.deriv
  have hk : seriesW ν κ (2 * y) =
      b * (2 * y * deriv F (2 * y) + (b + 1) * F (2 * y)) + (a - b) * (2 * y) * F (2 * y) :=
    kummer_lower a b _
  rw [he]
  unfold coulombUnit
  rw [hs, hg, hk]
  have ht : whittakerShift κ / (1 / 2 + ν) = (2 * a - b) / b := by
    rw [div_eq_div_iff hr hn]
    unfold a b argW
    ring
  rw [ht]
  change _ + (b + 1 + _) * _ = (b + 1) * (exp (-y) * Gamma b * _)
  field_simp
  ring

theorem lower_column (ν κ : ℂ) {y : ℂ} (hy : y ∈ slitPlane)
    (hr : (1 / 2 : ℂ) + ν ≠ 0) (hb : 1 + 2 * ν + 1 ≠ 0) :
    deriv (coulombColumn (ν + 1) κ) y +
        ((1 / 2 + ν) / y + whittakerShift κ / (1 / 2 + ν)) * coulombColumn (ν + 1) κ y =
      (1 + 2 * ν + 1) * coulombColumn ν κ y := by
  let r := 1 / 2 + ν
  let f := coulombUnit (ν + 1) κ
  have hd : AnalyticAt ℂ f y := by
    have hs : AnalyticAt ℂ (seriesW (ν + 1) κ) (2 * y) :=
      analyticAt_regularizedHGFun_of_card_le (by simp) _
    exact (((analyticAt_id.neg).cexp).mul analyticAt_const).mul
      (hs.comp (analyticAt_const.mul analyticAt_id))
  have hp := ((hasDerivAt_id' y).cpow_const (c := r + 1) hy).mul hd.differentiableAt.hasDerivAt
  have hn := slitPlane_ne_zero hy
  unfold coulombColumn
  rw [show 1 / 2 + (ν + 1) = r + 1 by unfold r; ring]
  change deriv ((fun z => z ^ (r + 1)) * f) y + _ = _
  rw [hp.deriv, add_sub_cancel_right, cpow_add r 1 hn, cpow_one]
  have h := lower_unit ν κ y hr hb
  unfold f r
  rw [add_mul ((1 / 2 + ν) / y)]
  rw [show (1 / 2 + ν) / y * (y ^ (1 / 2 + ν) * y * coulombUnit (ν + 1) κ y) =
    (1 / 2 + ν) * y ^ (1 / 2 + ν) * coulombUnit (ν + 1) κ y by field_simp]
  linear_combination y ^ (1 / 2 + ν) * h

theorem lower_growing (ν κ : ℂ) (hr : (1 / 2 : ℂ) + ν ≠ 0) (hb : 1 + 2 * ν + 1 ≠ 0)
    (ha : argW ν κ ≠ 0) :
    (1 + whittakerShift κ / (1 / 2 + ν)) * growingCoeff (ν + 1) κ =
    (1 + 2 * ν + 1) * growingCoeff ν κ := by
  have hn : 1 + 2 * ν ≠ 0 := by
    rw [show 1 + 2 * ν = 2 * (1 / 2 + ν) by ring]
    exact mul_ne_zero two_ne_zero hr
  unfold growingCoeff
  rw [show 1 + 2 * (ν + 1) = 1 + 2 * ν + 1 + 1 by ring,
    Gamma_add_one _ hb, Gamma_add_one _ hn,
    show argW (ν + 1) κ = argW ν κ + 1 by unfold argW; ring,
    Gamma_add_one _ ha,
    show whittakerShift κ - (1 / 2 + (ν + 1)) = whittakerShift κ - (1 / 2 + ν) - 1 by ring,
    cpow_sub _ 1 two_ne_zero, cpow_one]
  have e : 1 + whittakerShift κ / (1 / 2 + ν) = 2 * argW ν κ / (1 + 2 * ν) := by
    nth_rw 1 [← div_self hr]
    rw [← add_div, div_eq_div_iff hr hn]
    unfold argW
    ring
  rw [e]
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp

theorem lower_deriv (ν κ : ℂ) {y : ℂ} (hy : y ∈ slitPlane)
    (hr : (1 / 2 : ℂ) + ν ≠ 0) (hb : 1 + 2 * ν + 1 ≠ 0) :
    (1 + 2 * ν + 1) * deriv (coulombColumn ν κ) y =
      (coulombPotential (ν + 1) κ y - (1 / 2 + ν) / y ^ 2) * coulombColumn (ν + 1) κ y +
      ((1 / 2 + ν) / y + whittakerShift κ / (1 / 2 + ν)) *
        deriv (coulombColumn (ν + 1) κ) y := by
  obtain ⟨hf, hg⟩ := column_derivs (ν + 1) κ hy
  have hd := (((hasDerivAt_const y (1 / 2 + ν)).div (hasDerivAt_id' y)
    (slitPlane_ne_zero hy)).add_const
    (whittakerShift κ / (1 / 2 + ν)))
  have h := (hg.add (hd.mul hf)).congr_of_eventuallyEq
    (f₁ := fun z => (1 + 2 * ν + 1) * coulombColumn ν κ z) (by
      filter_upwards [isOpen_slitPlane.mem_nhds hy] with z hz
      exact (lower_column ν κ hz hr hb).symm)
  rw [← ((column_derivs ν κ hy).1.const_mul (1 + 2 * ν + 1)).deriv, h.deriv]
  simp only [Pi.div_apply]
  ring
open MeasureTheory
private theorem gamma_nat {a : ℂ} (ha : 0 < a.re) (n : ℕ) :
    Gamma (a + n) = Gamma a * (ascPochhammer ℂ n).eval a := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 0 < (a + n).re := by simp only [add_re, natCast_re]; positivity
    rw [Nat.cast_succ, ← add_assoc, Gamma_add_one _ (ne_of_apply_ne re (ne_of_gt hp)),
      ih, ascPochhammer_succ_eval]
    ring

private theorem exp_beta {a c : ℂ} (ha : 0 < a.re) (hc : 0 < c.re) (z : ℂ) :
    HasSum (fun n : ℕ => z ^ n / n.factorial * betaIntegral (a + n) c)
      (∫ x : ℝ in Set.Ioc 0 1, exp (z * x) * ((x : ℂ) ^ (a - 1) * (1 - x : ℂ) ^ (c - 1))) := by
  let g := fun x : ℝ => (x : ℂ) ^ (a - 1) * (1 - x : ℂ) ^ (c - 1)
  have hg : IntegrableOn g (Set.Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (betaIntegral_convergent ha hc)
  let F := fun (n : ℕ) (x : ℝ) => (z * x) ^ n / n.factorial * g x
  have hs := (NormedSpace.expSeries_div_hasSum_exp ‖z‖).summable
  have he : HasSum (fun n => ∫ x : ℝ in Set.Ioc 0 1, F n x)
      (∫ x : ℝ in Set.Ioc 0 1, exp (z * x) * g x) := by
    apply hasSum_integral_of_dominated_convergence (F := F)
      (fun n x => ‖z‖ ^ n / n.factorial * ‖g x‖)
    · intro n
      exact (show Continuous (fun x : ℝ => (z * x) ^ n / n.factorial) by
        fun_prop).aestronglyMeasurable.mul hg.aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      simp only [F, norm_mul, norm_div, norm_pow, Complex.norm_natCast, norm_real, Real.norm_eq_abs,
        abs_of_pos hx.1]
      gcongr
      · exact mul_nonneg (norm_nonneg _) hx.1.le
      exact mul_le_of_le_one_right (norm_nonneg z) hx.2
    · exact Filter.Eventually.of_forall fun x => hs.mul_right _
    · simp_rw [tsum_mul_right]
      exact hg.norm.const_mul _
    · exact Filter.Eventually.of_forall fun x => by
        rw [Complex.exp_eq_exp_ℂ]
        exact (NormedSpace.expSeries_div_hasSum_exp (z * x)).mul_right _
  refine he.congr_fun ?_
  intro n
  rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  simp only [F, g, mul_pow, show a + n - 1 = a - 1 + n by ring,
    cpow_add _ _ (ofReal_ne_zero.mpr hx.1.ne'), cpow_natCast]
  ring

theorem kummer_integral {a c : ℂ} (ha : 0 < a.re) (hc : 0 < c.re) (z : ℂ) :
    (∫ x : ℝ in Set.Ioc 0 1, exp (z * x) * ((x : ℂ) ^ (a - 1) * (1 - x : ℂ) ^ (c - 1))) =
      Gamma a * Gamma c * regularizedHGFun {a} {a + c} z := by
  refine (exp_beta ha hc z).unique ?_
  refine ((sum_coeff (all_series a (a + c)) z).mul_left (Gamma a * Gamma c)).congr_fun ?_
  intro n
  have hp : 0 < (a + n).re := by simp only [add_re, natCast_re]; positivity
  have hn : Gamma (a + c + n) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by simp only [add_re, natCast_re]; positivity)
  have h := Gamma_mul_Gamma_eq_betaIntegral hp hc
  rw [gamma_nat ha, show a + n + c = a + c + n by ring] at h
  rw [(eq_div_iff hn).mpr (show betaIntegral (a + n) c * Gamma (a + c + n) =
    Gamma a * (ascPochhammer ℂ n).eval a * Gamma c by rw [mul_comm, ← h])]
  simp only [regularizedHGFunSeries_coeff, regularizedHGFunCoeff, Multiset.map_singleton,
    Multiset.prod_singleton, div_eq_mul_inv, mul_inv_rev]
  ring

def laplaceBeta (a c : ℂ) (R : ℝ) :=
  ∫ s : ℝ in Set.Ioc 0 R, (↑(1 - s / R : ℝ) : ℂ) ^ (a - 1) *
    (↑(Real.exp (-s)) * (s : ℂ) ^ (c - 1))

theorem laplaceBeta_limit {a c : ℂ} (ha : 1 < a.re) (hc : 0 < c.re) :
    Tendsto (laplaceBeta a c) atTop (𝓝 (Gamma c)) := by
  let g := fun s : ℝ => (↑(Real.exp (-s)) : ℂ) * (s : ℂ) ^ (c - 1)
  let F := fun R : ℝ => (Set.Iic R).indicator fun s : ℝ =>
    (↑(1 - s / R : ℝ) : ℂ) ^ (a - 1) * g s
  have hg : IntegrableOn g (Set.Ioi 0) := GammaIntegral_convergent hc
  have h : Tendsto (fun R => ∫ s : ℝ in Set.Ioi 0, F R s) atTop
      (𝓝 (∫ s : ℝ in Set.Ioi 0, g s)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun s => ‖g s‖)
    · filter_upwards with R
      unfold F
      apply AEStronglyMeasurable.indicator _ measurableSet_Iic
      exact (show Measurable (fun s : ℝ => (↑(1 - s / R : ℝ) : ℂ) ^ (a - 1)) by
        fun_prop).aestronglyMeasurable.mul hg.aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with R hR
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      change 0 < s at hs
      by_cases hle : s ≤ R
      · have hp := sub_nonneg.mpr ((div_le_one hR).mpr hle)
        rw [show F R s = _ from Set.indicator_of_mem (Set.mem_Iic.mpr hle) _, norm_mul,
          norm_cpow_eq_rpow_re_of_nonneg hp (by
             simp only [sub_re, one_re, ne_eq]; linarith)]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one hp
          (sub_le_self _ (by positivity))
          (by simp only [sub_re, one_re, sub_nonneg]; linarith))
      · simp [F, hle]
    · exact hg.norm
    · filter_upwards with s
      have hx := continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id.const_div_atTop s))
      have hx' : Tendsto (fun R : ℝ => (↑(1 - s / R : ℝ) : ℂ)) atTop (𝓝 1) := by
        simpa [Function.comp_def] using hx
      have ht := (hx'.cpow (tendsto_const_nhds (x := a - 1)) one_mem_slitPlane).mul
        (tendsto_const_nhds (x := g s))
      rw [one_cpow, one_mul] at ht
      apply ht.congr'
      filter_upwards [eventually_ge_atTop s] with R hR
      simp [F, hR]
  rw [Gamma_eq_integral hc]
  apply h.congr'
  filter_upwards with R
  unfold F
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Set.inter_comm, Set.Ioi_inter_Iic]
  rfl

theorem laplaceBeta_eq {a c : ℂ} (ha : 0 < a.re) (hc : 0 < c.re) {R : ℝ} (hR : 0 < R) :
    laplaceBeta a c R = exp (-(R : ℂ)) * (R : ℂ) ^ c *
      (Gamma a * Gamma c * regularizedHGFun {a} {a + c} R) := by
  let f := fun s : ℝ => (↑(1 - s / R : ℝ) : ℂ) ^ (a - 1) *
    (↑(Real.exp (-s)) * (s : ℂ) ^ (c - 1))
  have he : laplaceBeta a c R = (R : ℂ) * ∫ x : ℝ in (0 : ℝ)..1, f (x * R) := by
    rw [intervalIntegral.integral_comp_mul_right f hR.ne', zero_mul, one_mul,
      real_smul, ofReal_inv, ← mul_assoc, mul_inv_cancel₀ (ofReal_ne_zero.mpr hR.ne'),
      one_mul, intervalIntegral.integral_of_le hR.le]
    rfl
  let g := fun x : ℝ => exp ((R : ℂ) * x) * ((x : ℂ) ^ (a - 1) * (1 - x : ℂ) ^ (c - 1))
  have hs := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) g 1
  rw [sub_self, sub_zero] at hs
  rw [he, ← kummer_integral ha hc, ← intervalIntegral.integral_of_le zero_le_one, ← hs,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le zero_le_one] at hx
  simp only [f, g, mul_div_cancel_right₀ _ hR.ne', ofReal_exp, ofReal_neg, ofReal_mul,
    ofReal_sub, ofReal_one, sub_sub_cancel, mul_cpow_ofReal_nonneg hx.1 hR.le]
  rw [cpow_sub c 1 (ofReal_ne_zero.mpr hR.ne'), cpow_one,
    show -((x : ℂ) * R) = -(R : ℂ) + R * (1 - x : ℂ) by ring, exp_add]
  field_simp [ofReal_ne_zero.mpr hR.ne']

theorem kummer_limit {a c : ℂ} (ha : 1 < a.re) (hc : 0 < c.re) :
    Tendsto (fun R : ℝ => exp (-(R : ℂ)) * (R : ℂ) ^ c *
      regularizedHGFun {a} {a + c} R) atTop (𝓝 (Gamma a)⁻¹) := by
  have ha' := lt_trans zero_lt_one ha
  have h := (laplaceBeta_limit ha hc).div_const (Gamma a * Gamma c)
  have h1 := Gamma_ne_zero_of_re_pos ha'
  have h2 := Gamma_ne_zero_of_re_pos hc
  rw [show Gamma c / (Gamma a * Gamma c) = (Gamma a)⁻¹ by field_simp] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with R hR
  rw [laplaceBeta_eq ha' hc hR]
  field_simp

theorem kummer_deriv (a b z : ℂ) :
    deriv (regularizedHGFun {a} {b}) z = a * regularizedHGFun {a + 1} {b + 1} z := by
  refine (sum_coeff (advance (all_series a b)) z).unique ?_
  refine ((sum_coeff (all_series (a + 1) (b + 1)) z).mul_left a).congr_fun ?_
  intro n
  rw [next_coeff]
  simp only [regularizedHGFunSeries_coeff, regularizedHGFunCoeff, Multiset.map_singleton,
    Multiset.prod_singleton, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    show b + (n + 1) = b + 1 + n by ring]
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp

theorem kummer_deriv_limit {a c : ℂ} (ha : 1 < a.re) (hc : 0 < c.re) :
    Tendsto (fun R : ℝ => exp (-(R : ℂ)) * (R : ℂ) ^ c *
      deriv (regularizedHGFun {a} {a + c}) R) atTop (𝓝 (Gamma a)⁻¹) := by
  have h := (kummer_limit (a := a + 1) (by
    simp only [add_re, one_re, lt_add_iff_pos_left]
    linarith) hc).const_mul a
  rw [← invGamma_step] at h
  apply h.congr'
  filter_upwards with R
  rw [kummer_deriv, show a + c + 1 = a + 1 + c by ring]
  ring

def decay (κ : ℂ) (y : ℝ) := exp (-(y : ℂ)) * (y : ℂ) ^ (-whittakerShift κ)

def Grows (ν κ : ℂ) : Prop :=
  Tendsto (fun y : ℝ => decay κ y * coulombColumn ν κ y) atTop (𝓝 (growingCoeff ν κ)) ∧
  Tendsto (fun y : ℝ => decay κ y * deriv (coulombColumn ν κ) y) atTop (𝓝 (growingCoeff ν κ))

private theorem rescale (ν κ : ℂ) (f : ℂ → ℂ)
    (h : Tendsto (fun R : ℝ => exp (-(R : ℂ)) * (R : ℂ) ^ (1 / 2 + ν - whittakerShift κ) *
      f R) atTop (𝓝 (Gamma (argW ν κ))⁻¹)) :
    Tendsto (fun y : ℝ => decay κ y * ((y : ℂ) ^ (1 / 2 + ν) *
      (exp (-(y : ℂ)) * Gamma (1 + 2 * ν) * f (2 * y)))) atTop (𝓝 (growingCoeff ν κ)) := by
  have ht : Tendsto (fun y : ℝ => 2 * y) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  let c := 1 / 2 + ν - whittakerShift κ
  have he := (h.comp ht).const_mul ((2 : ℂ) ^ (-c) * Gamma (1 + 2 * ν))
  rw [show -c = whittakerShift κ - (1 / 2 + ν) by unfold c; ring] at he
  unfold growingCoeff
  rw [div_eq_mul_inv]
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with y hy
  simp only [Function.comp_apply, decay, ofReal_mul]
  rw [mul_cpow_ofReal_nonneg (by norm_num) hy.le, ofReal_ofNat,
    show -(2 * (y : ℂ)) = -y + -(y : ℂ) by ring, exp_add,
    show whittakerShift κ - (1 / 2 + ν) = -c by unfold c; ring, cpow_neg,
    show (y : ℂ) ^ (1 / 2 + ν - whittakerShift κ) =
      (y : ℂ) ^ (1 / 2 + ν) * (y : ℂ) ^ (-whittakerShift κ) by
        rw [sub_eq_add_neg, cpow_add _ _ (ofReal_ne_zero.mpr hy.ne')]]
  have hn : (2 : ℂ) ^ c ≠ 0 := cpow_ne_zero_iff.mpr (.inl two_ne_zero)
  change ((2 : ℂ) ^ c)⁻¹ * _ * (_ * ((2 : ℂ) ^ c * _) * _) = _
  field_simp

theorem inv_ray : Tendsto (fun y : ℝ => (y : ℂ)⁻¹) atTop (𝓝 0) := by
  simpa [Function.comp_def] using (continuous_ofReal.tendsto 0).comp
    (tendsto_inv_atTop_zero (𝕜 := ℝ))

theorem grows_positive (ν κ : ℂ) (ha : 1 < (argW ν κ).re)
    (hc : 0 < (1 / 2 + ν - whittakerShift κ).re) : Grows ν κ := by
  have h := kummer_limit ha hc
  have hd := kummer_deriv_limit ha hc
  rw [show argW ν κ + (1 / 2 + ν - whittakerShift κ) = 1 + 2 * ν by unfold argW; ring] at h hd
  have h₀ := rescale ν κ (seriesW ν κ) h
  have h₁ := rescale ν κ (deriv (seriesW ν κ)) hd
  refine ⟨h₀, ?_⟩
  have ht := ((((inv_ray.const_mul (1 / 2 + ν)).sub_const 1).mul h₀).add (h₁.const_mul 2))
  rw [show (1 / 2 + ν) * 0 - 1 = (-1 : ℂ) by ring, show (-1 : ℂ) * growingCoeff ν κ +
    2 * growingCoeff ν κ = growingCoeff ν κ by ring] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with y hy
  have hp := ofReal_mem_slitPlane.mpr hy
  have hs : AnalyticAt ℂ (seriesW ν κ) (2 * y) :=
    analyticAt_regularizedHGFun_of_card_le (by simp) _
  have hf := hs.differentiableAt.hasDerivAt.comp (y : ℂ)
    ((hasDerivAt_id' (y : ℂ)).const_mul 2)
  have he := ((hasDerivAt_id' (y : ℂ)).neg.cexp.mul_const (Gamma (1 + 2 * ν))).mul hf
  have hx := ((hasDerivAt_id' (y : ℂ)).cpow_const (c := 1 / 2 + ν) hp).mul he
  change _ = decay κ y * deriv (coulombColumn ν κ) y
  rw [show deriv (coulombColumn ν κ) y = _ from hx.deriv]
  simp only [Function.comp_apply, Pi.mul_apply, Pi.neg_apply,
    cpow_sub _ _ (slitPlane_ne_zero hp), cpow_one,
    div_eq_mul_inv]
  ring

theorem Grows.lower {ν κ : ℂ} (h : Grows (ν + 1) κ)
    (hr : 1 / 2 + ν ≠ 0) (hb : 1 + 2 * ν + 1 ≠ 0) (ha : argW ν κ ≠ 0) :
    Grows ν κ := by
  let r := 1 / 2 + ν
  let t := whittakerShift κ
  let b := 1 + 2 * ν + 1
  have hm := (inv_ray.const_mul r).add_const (t / r)
  rw [mul_zero, zero_add] at hm
  have hp := (((inv_ray.const_mul ((4 / 3 : ℂ) * κ)).const_add 1).add
    ((inv_ray.pow 2).const_mul ((ν + 1) ^ 2 - 1 / 4))).sub ((inv_ray.pow 2).const_mul r)
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, sub_zero] at hp
  have e : (growingCoeff (ν + 1) κ + t / r * growingCoeff (ν + 1) κ) / b =
      growingCoeff ν κ := by
    rw [div_eq_iff hb, mul_comm (growingCoeff ν κ), ← lower_growing ν κ hr hb ha]
    unfold t r
    ring
  constructor
  · have ht := (h.2.add (hm.mul h.1)).div_const b
    rw [e] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with y hy
    rw [div_eq_iff hb]
    have hl := lower_column ν κ (ofReal_mem_slitPlane.mpr hy) hr hb
    unfold t r
    simp only [div_eq_mul_inv] at hl ⊢
    linear_combination decay κ y * hl
  · have ht := ((hp.mul h.1).add (hm.mul h.2)).div_const b
    rw [one_mul, e] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with y hy
    rw [div_eq_iff hb]
    have hl := lower_deriv ν κ (ofReal_mem_slitPlane.mpr hy) hr hb
    unfold t r
    unfold coulombPotential at hl
    simp only [div_eq_mul_inv, inv_pow] at hl ⊢
    linear_combination -decay κ y * hl

theorem signed_growth {μ κ : ℂ} (lo : 4.90 ≤ 2 * μ.re) (hi : 2 * μ.re ≤ 4.91)
    (hk : ‖κ‖ < 0.03) : Grows μ κ ∧ Grows (-μ) κ := by
  have hk' := abs_lt.mp (lt_of_le_of_lt (abs_re_le_norm κ) hk)
  have ts : -0.02 < (whittakerShift κ).re ∧ (whittakerShift κ).re < 0.02 := by
    norm_num [whittakerShift, Complex.mul_re]
    constructor <;> linarith
  have nz {z : ℂ} (h : z.re ≠ 0) : z ≠ 0 := fun he => h (by rw [he]; rfl)
  constructor
  · apply grows_positive <;> norm_num [argW] <;> linarith
  · have h : Grows (-μ + 1 + 1 + 1) κ := by
      apply grows_positive <;> norm_num [argW] <;> linarith
    refine ((h.lower ?_ ?_ ?_).lower ?_ ?_ ?_).lower ?_ ?_ ?_
    all_goals apply nz; norm_num [argW, Complex.mul_re]; intro he; linarith

end
end GororobaMath.Cataldo
