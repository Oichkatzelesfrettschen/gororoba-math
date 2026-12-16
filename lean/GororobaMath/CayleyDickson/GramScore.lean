/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramRadial

/-! # The centered squared radius of a Gaussian frequency pair -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace GramLimit

private abbrev normal := gaussianReal 0 1
private abbrev pdf := gaussianPDFReal 0 1

private theorem moment (n : ℕ) : Integrable (fun x : ℝ => x^n) normal := by
  have h : MemLp id (n : ENNReal) normal := memLp_id_gaussianReal' _ (by simp)
  exact (integrable_norm_iff (by fun_prop : AEStronglyMeasurable
    (fun x : ℝ => x^n) normal)).mp (by simpa only [norm_pow, id_eq] using
      h.integrable_norm_pow')

private theorem second : ∫ x : ℝ, x^2 ∂normal = 1 := by
  have h := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at h
  simpa [integral_id_gaussianReal] using h

private theorem weighted_power (n : ℕ) : Integrable (fun x => pdf x * x^n) := by
  have h := moment n
  unfold normal at h
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)] at h
  simpa [pdf, smul_eq_mul] using h

theorem fourth_standard : ∫ x : ℝ, x^4 ∂gaussianReal 0 1 = 3 := by
  have dp (x : ℝ) : HasDerivAt pdf (pdf x * -x) x := by
    have h : HasDerivAt (fun t : ℝ => -(t^2)/2) (-x) x := by
      convert (((hasDerivAt_id' x).pow 2).neg.div_const 2) using 1
      ring
    have e : pdf = fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t^2)/2) := by
      ext t
      simp [pdf, gaussianPDFReal]
    rw [e]
    convert h.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹ using 1
    ring
  have dc (x : ℝ) : HasDerivAt (fun t : ℝ => t^3) (3*x^2) x := by
    convert (hasDerivAt_id' x).pow 3 using 1
    norm_num
  have eq : (fun x => pdf x * -x) * (fun x : ℝ => x^3) = -(fun x => pdf x * x^4) := by
    ext x
    simp only [Pi.mul_apply, Pi.neg_apply]
    ring
  have he : pdf * (fun x : ℝ => 3*x^2) = fun x => 3 * (pdf x * x^2) := by
    ext x
    exact mul_left_comm _ _ _
  have r := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := pdf) (v := fun x : ℝ => x^3) (u' := fun x => pdf x * -x)
    (v' := fun x => 3*x^2) (fun x _ => dp x) (fun x _ => dc x)
    (by rw [he]; exact (weighted_power 2).const_mul 3)
    (by rw [eq]; exact (weighted_power 4).neg) (weighted_power 3)
  have h := second
  unfold normal at h
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at h ⊢
  simp only [smul_eq_mul] at h ⊢
  simp only [show ∀ x : ℝ, pdf x * (3*x^2) = 3 * (pdf x * x^2) from fun _ => mul_left_comm _ _ _,
    show ∀ x : ℝ, pdf x * -x * x^3 = -(pdf x * x^4) from fun _ => by ring,
    integral_neg, neg_neg, integral_const_mul, pdf] at r
  linarith

theorem square_variance : Var[fun x : ℝ => x^2; gaussianReal 0 1] = 2 := by
  have h : MemLp (fun x : ℝ => x^2) 2 normal := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    simpa only [← pow_mul] using moment 4
  rw [variance_eq_sub h, second]
  change (∫ x : ℝ, (x^2)^2 ∂gaussianReal 0 1) - (1 : ℝ)^2 = 2
  simp_rw [← pow_mul]
  rw [show (2:ℕ)*2 = 4 from rfl, fourth_standard]
  norm_num

variable {ι : Type*} [Fintype ι]

/-- Squared independent normal coordinates contribute two variance units each. -/
theorem score_second :
    ∫ z : ι → ℝ, ((∑ i, (z i)^2) - Fintype.card ι)^2
      ∂Measure.pi (fun _ : ι => gaussianReal 0 1) = 2 * Fintype.card ι := by
  let μ := fun _ : ι => gaussianReal 0 1
  have h : MemLp (fun x : ℝ => x^2) 2 normal := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    simpa only [← pow_mul] using moment 4
  have hi (i : ι) : Integrable (fun z : ι → ℝ => z i ^ 2) (Measure.pi μ) :=
    ((measurePreserving_eval μ i).integrable_comp (moment 2).aestronglyMeasurable).mpr
      (moment 2)
  have he (i : ι) : ∫ z : ι → ℝ, z i ^ 2 ∂Measure.pi μ = 1 := by
    have e := measurePreserving_eval μ i
    have hm := integral_map e.measurable.aemeasurable
      (f := fun x : ℝ => x^2) (by rw [e.map_eq]; exact (moment 2).aestronglyMeasurable)
    rw [e.map_eq] at hm
    exact hm.symm.trans second
  have v := variance_sum_pi (μ := μ) (X := fun _ x => x^2) (fun _ => h)
  rw [variance_eq_integral (by fun_prop)] at v
  simp only [Finset.sum_apply, integral_finsetSum _ (fun i _ => hi i), he] at v
  simpa [μ, square_variance, mul_comm] using v

/-- A common rank bound on the primitive difference pays for the whole
frequency pair. The square root enters after centering all coordinates. -/
theorem score_bound (F : (ι → ℝ) → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (bd : ∀ z, |F z| ≤ C) :
    |∫ z : ι → ℝ, ((∑ i, (z i)^2) - Fintype.card ι) * F z
      ∂Measure.pi (fun _ : ι => gaussianReal 0 1)| ≤
      Real.sqrt (2 * Fintype.card ι) * C := by
  let μ := Measure.pi (fun _ : ι => gaussianReal 0 1)
  let s := fun z : ι → ℝ => (∑ i, (z i)^2) - Fintype.card ι
  have hs : MemLp s 2 μ := by
    refine (memLp_finsetSum _ fun i _ => ?_).sub (memLp_const _)
    have h : MemLp (fun x : ℝ => x^2) 2 normal := by
      rw [memLp_two_iff_integrable_sq (by fun_prop)]
      simpa only [← pow_mul] using moment 4
    exact h.comp_measurePreserving (measurePreserving_eval (fun _ : ι => normal) i)
  have hl : (∫ z, |s z| ∂μ) ≤ Real.sqrt (2 * Fintype.card ι) := by
    have hv := variance_nonneg (fun z => |s z|) μ
    rw [variance_eq_sub (show MemLp (fun z => |s z|) 2 μ from hs.abs)] at hv
    simp only [Pi.pow_apply, sq_abs, s, μ, score_second] at hv
    exact Real.le_sqrt_of_sq_le (sub_nonneg.mp hv)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (((hs.integrable (by norm_num)).abs).mul_const C) (ae_of_all _ fun z => ?_)).trans ?_
  · change ‖s z * F z‖ ≤ |s z| * C
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (bd z) (abs_nonneg _)
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hl hc

end GramLimit
