/- SPDX-License-Identifier: Apache-2.0 -/
module
public import GororobaMath.CayleyDickson.GramApproximation
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # The tapered sine integral and its uniform error -/

@[expose] public section
namespace GramLimit
open MeasureTheory Set Real
noncomputable section

private def mix (t x : ℝ) := t * (exp (-t*x) * (1 - cos x))

private theorem mixRow (t : ℝ) (ht : 0 < t) :
    IntegrableOn (mix t) (Ioi 0) ∧ (∫ x in Ioi (0 : ℝ), mix t x) = (1+t^2)⁻¹ := by
  let a : ℂ := -t + Complex.I
  have ha : a.re < 0 := by simpa [a] using ht
  have hi := integrableOn_exp_mul_complex_Ioi ha 0
  have hj := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht) 0
  have he : mix t = fun x : ℝ => t * (exp (-t*x) - RCLike.re (Complex.exp (a*x))) := by
    funext x
    simp [mix, RCLike.re_to_complex, Complex.exp_re, a, mul_sub]
  rw [he]
  have hk := hi.integrable.re
  refine ⟨(hj.integrable.sub hk).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub hj hk, integral_re hi, integral_exp_mul_complex_Ioi ha,
      integral_exp_mul_Ioi (neg_lt_zero.mpr ht)]
  simp only [mul_zero, exp_zero, neg_div_neg_eq, one_div, Complex.ofReal_zero, Complex.exp_zero,
    RCLike.re_to_complex, Complex.div_re, Complex.neg_re, Complex.one_re, Complex.add_re,
    Complex.ofReal_re, Complex.I_re, add_zero, mul_neg, neg_mul, one_mul, neg_neg,
    Complex.normSq_apply, Complex.add_im, Complex.neg_im, Complex.ofReal_im, neg_zero,
    Complex.I_im, zero_add, mul_one, Complex.one_im, zero_div, a]
  field_simp
  ring

private theorem mixCol (x : ℝ) (hx : 0 < x) :
    (∫ t in Ioi (0 : ℝ), mix t x) = (1 - cos x) / x^2 := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hx
  rw [show (2:ℝ)-1 = 1 by norm_num, show (2:ℝ) = 1+1 by norm_num] at h
  rw [Gamma_add_one (by norm_num), Gamma_one, Real.rpow_add (by positivity)] at h
  simp only [Real.rpow_one, mul_one] at h
  unfold mix
  simp_rw [← mul_assoc, show ∀ t : ℝ, -t*x = -(x*t) from fun _ => by ring]
  rw [integral_mul_const, h]
  ring

private def density (x : ℝ) := (1 - cos x) / x^2

private theorem densityMass :
    (∫ x in Ioi (0 : ℝ), density x) = π / 2 := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hi : Integrable (Function.uncurry mix) (μ.prod μ) := by
    have hc : Continuous (Function.uncurry mix) := by unfold Function.uncurry mix; fun_prop
    apply (integrable_prod_iff hc.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      exact (mixRow t ht).1
    · refine (integrable_inv_one_add_sq.integrableOn (s := Ioi 0)).integrable.congr ?_
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      change (1+t^2)⁻¹ = ∫ x, ‖mix t x‖ ∂μ
      rw [← (mixRow t ht).2]
      apply integral_congr_ae
      filter_upwards with x
      have hp : 0 ≤ 1 - cos x := sub_nonneg.mpr (cos_le_one x)
      have ht' : 0 < t := ht
      exact (Real.norm_of_nonneg (show 0 ≤ mix t x by unfold mix; positivity)).symm
  calc
    _ = ∫ x, ∫ t, mix t x ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
      exact (mixCol x hx).symm
    _ = ∫ t, ∫ x, mix t x ∂μ ∂μ := (integral_integral_swap hi).symm
    _ = ∫ t, (1+t^2)⁻¹ ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      exact (mixRow t ht).2
    _ = _ := by rw [show μ = volume.restrict (Ioi 0) by rfl, integral_Ioi_inv_one_add_sq,
      arctan_zero, sub_zero]

private theorem densityInt : IntegrableOn density (Ioi 0) := by
  by_contra h
  have hn := densityMass
  rw [integral_undef h] at hn
  linarith [Real.pi_pos]

private theorem halfAngle (x : ℝ) :
    sin (x/2) * sinc (x/2) = (1 - cos x) / x := by
  by_cases h : x = 0
  · simp [h]
  have he := cos_two_mul' (x/2)
  rw [show 2*(x/2) = x by ring] at he
  rw [sinc_of_ne_zero (div_ne_zero h (by norm_num))]
  field_simp
  nlinarith [sin_sq_add_cos_sq (x/2)]

private theorem kernelUnit (z : ℝ) (hz : 0 < z) :
    kernel z 1 = ∫ x in Ioc 0 z, density x := by
  let g (x : ℝ) := (1 - x/z) * sin x / x
  let f (x : ℝ) := (1 - cos x) / x - (1 - cos x) / z
  have hc : Continuous f := by
    unfold f
    simp_rw [← halfAngle]
    exact ((continuous_sin.comp (continuous_id.div_const _)).mul
      (continuous_sinc.comp (continuous_id.div_const _))).sub
      ((continuous_const.sub continuous_cos).div_const _)
  have hg : IntegrableOn g (Ioc 0 z) := by
    have h := (continuous_const.sub (continuous_id.div_const z) :
      Continuous (fun x : ℝ => 1-x/z)).mul continuous_sinc
    apply (h.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    unfold g
    simp only [Pi.mul_apply, Pi.sub_apply]
    rw [sinc_of_ne_zero hx.1.ne', mul_div_assoc]
  have hd (x : ℝ) (hx : x ∈ Ioo 0 z) : HasDerivAt f (g x - density x) x := by
    have h := (hasDerivAt_cos x).const_sub 1
    convert ((h.div (hasDerivAt_id' x) hx.1.ne').sub (h.div_const z)) using 1
    unfold g density
    field_simp [hx.1.ne']
    ring
  have hj := densityInt.mono_set (show Ioc 0 z ⊆ Ioi 0 from fun _ hx => hx.1)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.le hc.continuousOn hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hz.le).mpr (hg.sub hj))
  rw [intervalIntegral.integral_of_le hz.le, integral_sub hg hj] at he
  have hf : f z = f 0 := by simp [f]
  rw [hf, sub_self] at he
  simpa only [kernel, mul_one, g] using sub_eq_zero.mp he

private theorem scaleKernel (t y : ℝ) (ht : 0 < t) (hy : 0 < y) :
    kernel t y = kernel (t*y) 1 := by
  let g (v : ℝ) := (1-v/(t*y)) * sin v / v
  have h := intervalIntegral.integral_comp_mul_right (a := 0) (b := t) g hy.ne'
  rw [intervalIntegral.integral_of_le ht.le, zero_mul,
    intervalIntegral.integral_of_le (mul_pos ht hy).le, smul_eq_mul] at h
  calc
    _ = ∫ u in Ioc (0 : ℝ) t, y * g (u*y) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u hu
      unfold g
      field_simp [hu.1.ne']
    _ = _ := by
      rw [integral_const_mul, h, mul_inv_cancel_left₀ hy.ne']
      simp only [kernel, g, mul_one]

private theorem positiveError (t y : ℝ) (ht : 0 < t) (hy : 0 < y) :
    |kernel t y / π - 1/2| ≤ (max 1 (t*y))⁻¹ := by
  rw [scaleKernel t y ht hy, kernelUnit _ (mul_pos ht hy)]
  let z := t*y
  have hz : 0 < z := mul_pos ht hy
  have hi := densityInt.mono_set (show Ioc 0 z ⊆ Ioi 0 from fun _ hx => hx.1)
  have hj := densityInt.mono_set (Ioi_subset_Ioi hz.le)
  have he := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi hj
  rw [Ioc_union_Ioi_eq_Ioi hz.le, densityMass] at he
  have hn (x : ℝ) : 0 ≤ density x := div_nonneg (sub_nonneg.mpr (cos_le_one x)) (sq_nonneg x)
  have hl : 0 ≤ ∫ x in Ioc 0 z, density x := integral_nonneg hn
  have hr : 0 ≤ ∫ x in Ioi z, density x := integral_nonneg hn
  have hp : 0 < π := pi_pos
  rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hp).mpr (by linarith)))]
  rcases le_total z 1 with hs|hs
  · rw [max_eq_left hs, inv_one]
    linarith [div_nonneg hl hp.le]
  rw [max_eq_right hs]
  have hb : (∫ x in Ioi z, density x) ≤ 2 / z := by
    have hlt : (-2:ℝ) < -1 := by norm_num
    calc
      _ ≤ ∫ x in Ioi z, 2 * x^(-2:ℝ) := by
        apply integral_mono_ae hj ((integrableOn_Ioi_rpow_of_lt hlt hz).const_mul _)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx' : 0 < x := hz.trans hx
        rw [Real.rpow_neg hx'.le, Real.rpow_two, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (by linarith [neg_one_le_cos x]) (sq_nonneg x)
      _ = _ := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt hlt hz, show (-2:ℝ)+1 = -1 by norm_num,
          Real.rpow_neg hz.le, Real.rpow_one]
        ring
  change -((∫ x in Ioc 0 z, density x) / π - 1/2) ≤ z⁻¹
  rw [neg_sub, sub_le_comm, le_div_iff₀ hp]
  linarith [mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ π by linarith [pi_gt_three])
    (inv_nonneg.mpr hz.le), show 2 / z = 2 * z⁻¹ by ring]

/-- The paired kernel never subtracts more than a half from either side. -/
theorem kernel_floor (t y : ℝ) (ht : 0 < t) : -(1/2 : ℝ) ≤ kernel t y / π := by
  have pos (z : ℝ) (hz : 0 < z) : 0 ≤ kernel t z ∧ kernel t z ≤ π / 2 := by
    rw [scaleKernel t z ht hz, kernelUnit _ (mul_pos ht hz)]
    have hn (x : ℝ) : 0 ≤ density x :=
      div_nonneg (sub_nonneg.mpr (cos_le_one x)) (sq_nonneg x)
    refine ⟨integral_nonneg hn, ?_⟩
    rw [← densityMass]
    exact setIntegral_mono_set densityInt (Filter.Eventually.of_forall hn)
      (Filter.Eventually.of_forall fun _ hx => hx.1)
  rw [le_div_iff₀ pi_pos]
  rcases lt_trichotomy y 0 with h|h|h
  · have ho : kernel t (-y) = -kernel t y := by
      simp only [kernel, mul_neg, sin_neg, neg_div, integral_neg]
    linarith [(pos _ (neg_pos.mpr h)).2]
  · subst y
    simp only [kernel, mul_zero, sin_zero, zero_div, integral_zero]
    linarith [pi_pos]
  · linarith [(pos y h).1, pi_pos]

theorem kernelEstimate : KernelEstimate := by
  intro n y
  have ht : 0 < (8:ℝ)^n := by positivity
  rcases lt_trichotomy y 0 with hy|hy|hy
  · have ho : kernel (8^n) (-y) = -kernel (8^n) y := by
      simp only [kernel, mul_neg, sin_neg, neg_div, integral_neg]
    have h := positiveError _ _ ht (neg_pos.mpr hy)
    rw [ho, neg_div, ← neg_add', abs_neg] at h
    rw [halfSign, ite_eq_left hy, sub_neg_eq_add, abs_of_neg hy]
    exact h
  · subst y
    norm_num [kernel, halfSign]
  · rw [halfSign, ite_eq_right (not_lt.mpr hy.le), abs_of_pos hy]
    exact positiveError _ _ ht hy

/-- The series needs only the factorial moments and singular window.
The paired coefficient sums use Gram moments rather than singular moments. -/
theorem momentTail {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : FactorialLaw μ) (w : Window μ) :
    let A := momentMass (fun i => ∫ x, x^i ∂μ)
    (∀ n, |μ.real (Ioi 4) - A n| ≤ 50 * (1/4 : ℝ)^n) ∧
    Summable (fun n => |A (n+1) - A n|) ∧
    HasSum (fun n => A (n+1) - A n) (μ.real (Ioi 4) - A 0) := by
  simpa only [partialMass_eq h] using strictTailSeries h kernelEstimate w

end
end GramLimit
