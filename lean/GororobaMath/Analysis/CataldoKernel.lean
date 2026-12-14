/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoResidual
public import GororobaMath.Analysis.CataldoVolterra
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Compactified outgoing kernel

The distance u from the upper endpoint keeps the integration domain fixed.
The moving cutoff has one exceptional point of measure zero away from the
corner. At the corner only continuity along the zero row is needed.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace GororobaMath.Cataldo

noncomputable section

def lag (a : ℝ) (c : ℂ) (x t u : ℝ) : ℂ :=
  if a * t ≤ x * (a - t * u) then
    Complex.exp ((-2 : ℂ) * u + c * Real.log (a / (a - t * u)))
  else 0

theorem lag_bound {a : ℝ} {c : ℂ} (ha : 0 < a) (hc : c.re ≤ a)
    (x t : Icc (0 : ℝ) 1) (u : ℝ) (hu : 0 < u) :
    ‖lag a c x t u‖ ≤ Real.exp (-u) := by
  unfold lag
  split
  next h =>
    have hp : 0 < a - t.val * u := by
      rcases t.property.1.eq_or_lt with ht | ht
      · rw [← ht, zero_mul, sub_zero]
        exact ha
      · exact pos_of_mul_pos_right ((mul_pos ha ht).trans_le h) x.property.1
    have ht := h.trans (mul_le_of_le_one_left hp.le x.property.2)
    have hl := Real.log_nonneg ((one_le_div hp).mpr
      (sub_le_self a (mul_nonneg t.property.1 hu.le)))
    have hb : c.re * Real.log (a / (a - t.val * u)) ≤ u := by
      calc
        _ ≤ a * Real.log (a / (a - t.val * u)) := mul_le_mul_of_nonneg_right hc hl
        _ ≤ a * (a / (a - t.val * u) - 1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ha hp)) ha.le
        _ ≤ u := by
          field_simp
          nlinarith [mul_le_mul_of_nonneg_right ht hu.le]
    rw [Complex.norm_exp, Real.exp_le_exp]
    simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, mul_zero, sub_zero]
    linarith
  next => rw [norm_zero]; positivity

/-- The lag integral includes the removable endpoint value at t = 0. -/
def lagIntegral (a : ℝ) (c : ℂ) (x t : Icc (0 : ℝ) 1) :=
  ∫ u in Ioi (0 : ℝ), lag a c x t u

private theorem lag_cont {α : Type} [TopologicalSpace α] [FirstCountableTopology α]
    {a : ℝ} {c : ℂ} (ha : 0 < a) (hc : c.re ≤ a)
    (X T : α → Icc (0 : ℝ) 1) (p : α) (hx : ContinuousAt X p) (ht : ContinuousAt T p)
    (hor : 0 < (X p).val ∨ 0 < (T p).val) :
    ContinuousAt (fun z => lagIntegral a c (X z) (T z)) p := by
  unfold ContinuousAt lagIntegral
  apply tendsto_integral_filter_of_dominated_convergence (fun u => Real.exp (-u))
  · refine Eventually.of_forall fun z => Measurable.aestronglyMeasurable ?_
    unfold lag
    apply Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop))
    · fun_prop
    · exact measurable_const
  · exact Eventually.of_forall fun z =>
      (ae_restrict_mem measurableSet_Ioi).mono fun u hu => lag_bound ha hc (X z) (T z) u hu
  · exact integrableOn_exp_neg_Ioi 0
  · let x := (X p).val
    let t := (T p).val
    have he : ∀ᵐ u : ℝ ∂volume, u ≠ (x * a - a * t) / (x * t) := by
      simp [ae_iff]
    filter_upwards [ae_restrict_of_ae he] with u hu
    have hn : a * t ≠ x * (a - t * u) := by
      intro h
      rcases (X p).property.1.eq_or_lt with h₁ | h₁
      · have h₂ := hor.resolve_left (not_lt.mpr h₁.ge)
        exact (mul_pos ha h₂).ne (by
          rw [h, show x = 0 from h₁.symm, zero_mul])
      rcases (T p).property.1.eq_or_lt with h₂ | h₂
      · rw [show t = 0 from h₂.symm, mul_zero, zero_mul, sub_zero] at h
        exact (mul_pos h₁ ha).ne h
      exact hu ((eq_div_iff (mul_pos h₁ h₂).ne').mpr (by linarith))
    have hl : ContinuousAt (fun z => a * (T z).val) p := by fun_prop
    have hr : ContinuousAt (fun z => (X z).val * (a - (T z).val * u)) p := by fun_prop
    rcases hn.lt_or_gt with h | h
    · have hp := pos_of_mul_pos_right
        ((mul_nonneg ha.le (T p).property.1).trans_lt h) (X p).property.1
      have hd : a - (T p).val * u ≠ 0 := hp.ne'
      have hf : ContinuousAt (fun z => Complex.exp ((-2 : ℂ) * u +
          c * Real.log (a / (a - (T z).val * u)))) p := by
        fun_prop (disch := first | exact hd | exact (div_pos ha hp).ne')
      unfold lag
      rw [ite_eq_left h.le]
      exact hf.tendsto.congr' ((hl.eventually_lt hr h).mono fun z hz => (ite_eq_left hz.le).symm)
    · unfold lag
      rw [ite_eq_right h.not_ge]
      exact tendsto_const_nhds.congr'
        ((hr.eventually_lt hl h).mono fun z hz => (ite_eq_right hz.not_ge).symm)

theorem lag_endpoint (a : ℝ) (c : ℂ) (ha : 0 < a) (x : Icc (0 : ℝ) 1) :
    lagIntegral a c x ⟨0, le_rfl, zero_le_one⟩ = 1 / 2 := by
  have h : lag a c x 0 = fun u => (Real.exp (-2 * u) : ℂ) := by
    funext u
    simp [lag, ha.ne', mul_nonneg x.property.1 ha.le, Complex.ofReal_exp]
  unfold lagIntegral
  rw [h, integral_complex_ofReal, integral_exp_mul_Ioi (by norm_num)]
  norm_num

private theorem lag_zero {a : ℝ} (c : ℂ) (ha : 0 < a) (x t : Icc (0 : ℝ) 1)
    (h : x.val < t.val) : lagIntegral a c x t = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hp := mul_nonneg t.property.1 (show 0 ≤ u from le_of_lt hu)
  have hb := mul_le_mul_of_nonneg_left (sub_le_self a hp) x.property.1
  rw [lag, ite_eq_right (by linarith [mul_lt_mul_of_pos_left h ha] :
    ¬ a * t.val ≤ x.val * (a - t.val * u))]
  rfl

private theorem lag_eq {a : ℝ} (c : ℂ) (ha : 0 < a) (x t : Icc (0 : ℝ) 1)
    (ht : 0 < t.val) (h : t.val ≤ x.val) :
    lagIntegral a c x t =
      ∫ v in a / x.val..a / t.val, Complex.exp ((-2 : ℂ) * (a / t.val - v : ℝ) +
        c * Real.log (a / t.val / v)) := by
  have hx := ht.trans_le h
  let s := a / t.val
  let y := a / x.val
  let F := fun v : ℝ => Complex.exp ((-2 : ℂ) * (s - v : ℝ) + c * Real.log (s / v))
  have eq : lag a c x t = (Iic (s - y)).indicator (fun u => F (s - u)) := by
    funext u
    have cut : u ∈ Iic (s - y) ↔ a * t.val ≤ x.val * (a - t.val * u) := by
      simp only [mem_Iic, s, y]
      field_simp
      constructor <;> intro e <;> linarith
    have rat : s / (s - u) = a / (a - t.val * u) := by
      rw [show s - u = (a - t.val * u) / t.val by unfold s; field_simp]
      exact div_div_div_cancel_right₀ ht.ne' _ _
    simp only [lag, indicator, cut, F, sub_sub_cancel, rat]
  have le : y ≤ s := div_le_div_of_nonneg_left ha.le ht h
  unfold lagIntegral
  rw [eq, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
    ← intervalIntegral.integral_of_le (sub_nonneg.mpr le),
    intervalIntegral.integral_comp_sub_left F, sub_sub_cancel, sub_zero]

def carrierDensity (C h κ : ℂ) (a : ℝ) (t : Icc (0 : ℝ) 1) :=
  residualCore C h κ (κ * t.val / a) / a

private theorem density_cont (C h : ℂ) (a : ℝ) :
    ∀ᶠ κ : ℂ in 𝓝 0, Continuous (carrierDensity C h κ a) := by
  have reg (d : ℂ) : ∀ᶠ κ : ℂ in 𝓝 0,
      ∀ t : Icc (0 : ℝ) 1, 1 + d * (κ * t.val / a) ≠ 0 := by
    have hc : Continuous (fun κ : ℂ => ‖d * κ / a‖) := by fun_prop
    have hs : ∀ᶠ κ : ℂ in 𝓝 0, ‖d * κ / a‖ < 1 :=
      hc.continuousAt.eventually (gt_mem_nhds (by simp))
    filter_upwards [hs] with κ hk t he
    have eq : d * κ / a * t.val = -1 := by
      rw [show d * κ / a * t.val = d * (κ * t.val / a) by ring]
      exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans he)
    have hm := mul_le_of_le_one_right (norm_nonneg (d * κ / a))
      (show ‖(t.val : ℂ)‖ ≤ 1 by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.property.1]
        exact t.property.2)
    rw [← norm_mul, eq, norm_neg, norm_one] at hm
    exact hk.not_ge hm
  filter_upwards [reg h, reg (h + 1), reg (h + 4 / 3)] with κ h₀ h₁ h₂
  unfold carrierDensity residualCore translatedTail exteriorNumerator pole
  fun_prop (disch := first | apply h₀ | apply h₁ | apply h₂)

theorem density_eq (C h κ : ℂ) {a : ℝ} (ha : 0 < a)
    (t : Icc (0 : ℝ) 1) (ht : 0 < t.val) :
    carrierDensity C h κ a t = carrierResidual C h κ (a / t.val) * (↑(a / t.val ^ 2) : ℂ) := by
  unfold carrierDensity carrierResidual
  push_cast
  rw [show κ / (a / (t.val : ℂ)) = κ * t.val / a by field_simp]
  field_simp [Complex.ofReal_ne_zero.mpr ht.ne', Complex.ofReal_ne_zero.mpr ha.ne']

/-- The compactified physical kernel takes the zero row at x = 0.
Clamping t outside the unit interval supplies the solver's real domain. -/
def physicalKernel (C h κ : ℂ) (a : ℝ) (x : Icc (0 : ℝ) 1) : ℝ → ℂ :=
  IccExtend zero_le_one fun t =>
    if x.val = 0 then 0 else lagIntegral a (-(4 / 3) * κ) x t * carrierDensity C h κ a t

theorem physical_endpoint (C h κ : ℂ) {a : ℝ} (ha : 0 < a)
    (x : Icc (0 : ℝ) 1) (hx : 0 < x.val) :
    physicalKernel C h κ a x 0 = residualCore C h κ 0 / (2 * a) := by
  rw [physicalKernel, IccExtend_of_mem _ _ (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩),
    ite_eq_right hx.ne', lag_endpoint a _ ha]
  simp only [carrierDensity, Complex.ofReal_zero, mul_zero, zero_div]
  ring

theorem physical_kernel (C h : ℂ) (a : ℝ) (ha : 0 < a) :
    ∀ᶠ κ : ℂ in 𝓝 0,
      (∀ x, Continuous (physicalKernel C h κ a x)) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, Continuous (fun x => physicalKernel C h κ a x t)) ∧
      KernelSolution (physicalKernel C h κ a) ((‖indicialBase C‖ + 1) / a) 1 := by
  filter_upwards [physical_residual C h a ha, density_cont C h a] with κ hk hd
  have hr (x : Icc (0 : ℝ) 1) : Continuous (physicalKernel C h κ a x) := by
    apply continuous_IccExtend_iff.mpr
    by_cases hx : x.val = 0
    · simp only [ite_eq_left hx]
      exact continuous_const
    simp only [ite_eq_right hx]
    exact Continuous.mul (continuous_iff_continuousAt.mpr fun t =>
      lag_cont ha hk.1 (fun _ => x) id t continuousAt_const continuousAt_id
        (.inl (lt_of_le_of_ne x.property.1 (Ne.symm hx)))) hd
  have ev (x : Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      let b : Icc (0 : ℝ) 1 := ⟨t, ht.1.le, ht.2⟩
      physicalKernel C h κ a x t = lagIntegral a (-(4 / 3) * κ) x b * carrierDensity C h κ a b := by
    dsimp only
    rw [physicalKernel, IccExtend_of_mem _ _ (Ioc_subset_Icc_self ht)]
    split
    next he =>
      rw [lag_zero _ ha x ⟨t, ht.1.le, ht.2⟩ (he.trans_lt ht.1), zero_mul]
    next => rfl
  have hx (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      Continuous (fun x => physicalKernel C h κ a x t) := by
    simp_rw [fun x => ev x t ht]
    exact Continuous.mul (continuous_iff_continuousAt.mpr fun x =>
      lag_cont ha hk.1 id (fun _ => ⟨t, ht.1.le, ht.2⟩) x continuousAt_id continuousAt_const
        (.inr ht.1)) continuous_const
  refine ⟨hr, hx, solve_carrier a _ _ (carrierResidual C h κ) _ ha (by positivity)
    hk.1 (fun y hy => (hk.2 y hy).1) hr hx ?_⟩
  intro x t ht
  rw [ev x t ht]
  split
  next he =>
    rw [lag_eq _ ha _ _ ht.1 he, density_eq C h κ ha _ ht.1, mul_assoc]
  next he => rw [lag_zero _ ha _ _ (lt_of_not_ge he), zero_mul]

/-- The tail density in the original scaled coordinate. -/
def outgoingTerm (C h κ : ℂ) (g : ℝ → ℂ) (y s : ℝ) :=
  (∫ v in y..s, Complex.exp ((-2 : ℂ) * (s - v : ℝ) +
    (-(4 / 3) * κ) * Real.log (s / v))) * carrierResidual C h κ s * g s

private theorem invert_tail {a y : ℝ} (ha : 0 < a) (hy : a ≤ y)
    (G F : ℝ → ℂ) (hf : Continuous F)
    (he : ∀ t ∈ Ioc 0 (a / y), F t = (↑(a / t ^ 2) : ℂ) * G (a / t)) :
    IntegrableOn G (Ici y) ∧ (∫ s in Ici y, G s) = ∫ t in (0 : ℝ)..a / y, F t := by
  have hp := ha.trans_le hy
  let r := fun t => a / t
  have inv (t : ℝ) : r (r t) = t := by simp [r, ha.ne']
  have inj : InjOn r (Ioc 0 (a / y)) := fun t _ u _ e => by
    simpa only [inv] using congrArg r e
  have image : r '' Ioc 0 (a / y) = Ici y := by
    ext s
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact (le_div_iff₀ ht.1).mpr (by rw [mul_comm]; exact (le_div_iff₀ hp).mp ht.2)
    · intro hs
      have hs' := hp.trans_le (show y ≤ s from hs)
      exact ⟨r s, ⟨div_pos ha hs', div_le_div_of_nonneg_left ha.le hp hs⟩, inv s⟩
  have deriv : ∀ t ∈ Ioc 0 (a / y), HasDerivWithinAt r (-(a / t ^ 2)) (Ioc 0 (a / y)) t := by
    intro t ht
    apply HasDerivAt.hasDerivWithinAt
    simpa [r, neg_div] using! (hasDerivAt_const t a).div (hasDerivAt_id' t) ht.1.ne'
  have eq : (fun t : ℝ => |-(a / t ^ 2)| • G (r t)) =ᵐ[volume.restrict (Ioc 0 (a / y))] F := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [he t ht, abs_neg, abs_of_nonneg (div_nonneg ha.le (sq_nonneg _)), Complex.real_smul]
  rw [← image, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioc
    (f' := fun t => -(a / t ^ 2)) deriv inj, integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioc (f' := fun t => -(a / t ^ 2)) deriv inj,
    intervalIntegral.integral_of_le (div_pos ha hp).le]
  exact ⟨(hf.integrableOn_Ioc).congr eq.symm, integral_congr_ae eq⟩

/-- The compact row can act on an input distinct from the output.
This separation allows a change of density under the integral. -/
theorem row_ray (C h κ : ℂ) {a : ℝ} (ha : 0 < a) (f u : TailData)
    (hr : ∀ x, Continuous (physicalKernel C h κ a x))
    (hf : ∀ x, u x = 1 + ∫ t in (0 : ℝ)..x.val,
      physicalKernel C h κ a x t * IccExtend zero_le_one f t) :
    let g := fun y : ℝ => IccExtend zero_le_one f (a / y)
    let v := fun y : ℝ => IccExtend zero_le_one u (a / y)
    ContinuousOn g (Ici a) ∧ Tendsto v atTop (𝓝 1) ∧
      ∀ y ≥ a, IntegrableOn (outgoingTerm C h κ g y) (Ici y) ∧
        v y = 1 + ∫ s in Ici y, outgoingTerm C h κ g y s := by
  let F := IccExtend zero_le_one f
  have hc : Continuous F := continuous_IccExtend_iff.mpr f.continuous
  let g := fun y : ℝ => F (a / y)
  refine ⟨?_, ?_, fun y hy => ?_⟩
  · exact hc.comp_continuousOn (continuousOn_const.div continuousOn_id
      fun y hy => (ha.trans_le hy).ne')
  · let U := IccExtend zero_le_one u
    have hu : Continuous U := continuous_IccExtend_iff.mpr u.continuous
    have h₀ : U 0 = 1 := by
      rw [show U = IccExtend zero_le_one u from rfl, IccExtend_of_mem _ _
        (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩), hf]
      simp
    rw [← h₀]
    exact hu.continuousAt.tendsto.comp (tendsto_const_nhds.div_atTop tendsto_id)
  have hp := ha.trans_le hy
  have hx := div_pos ha hp
  let x : Icc (0 : ℝ) 1 := ⟨a / y, hx.le, (div_le_one hp).mpr hy⟩
  have he := invert_tail ha hy (outgoingTerm C h κ g y)
    (fun t => physicalKernel C h κ a x t * F t) ((hr x).mul hc) (by
      intro t ht
      let b : Icc (0 : ℝ) 1 := ⟨t, ht.1.le, ht.2.trans x.property.2⟩
      rw [physicalKernel, IccExtend_of_mem _ _ b.property, ite_eq_right hx.ne',
        lag_eq _ ha x b ht.1 ht.2, density_eq C h κ ha b ht.1]
      have hinv : a / x.val = y := by simp [x, ha.ne']
      have hi : g (a / t) = F t := by simp [g, ha.ne']
      rw [hinv, outgoingTerm, hi]
      change _ * (carrierResidual C h κ (a / t) * (↑(a / t ^ 2) : ℂ)) * F t = _
      ring)
  refine ⟨he.1, ?_⟩
  rw [he.2]
  change IccExtend zero_le_one u x.val = _
  rw [IccExtend_of_mem _ _ x.property]
  exact hf x

/-- The unique compact solution yields a normalized amplitude on the ray.
Integrability rules out the default value of a divergent Bochner integral. -/
theorem outgoing_ray (C h : ℂ) (a : ℝ) (ha : 0 < a) :
    ∀ᶠ κ : ℂ in 𝓝 0, ∃ T : TailData →L[ℂ] TailData,
      VolterraBound T ((‖indicialBase C‖ + 1) / a) ∧
      (∀ f x, T f x = ∫ t in (0 : ℝ)..x.val,
        physicalKernel C h κ a x t * IccExtend zero_le_one f t) ∧
      AnalyticAt ℂ (fun S : TailData →L[ℂ] TailData => Ring.inverse (1 - S) (1 : TailData)) T ∧
      let g := fun y : ℝ => IccExtend zero_le_one (Ring.inverse (1 - T) (1 : TailData)) (a / y)
      ContinuousOn g (Ici a) ∧ Tendsto g atTop (𝓝 1) ∧
      ∀ y ≥ a, IntegrableOn (outgoingTerm C h κ g y) (Ici y) ∧
        g y = 1 + ∫ s in Ici y, outgoingTerm C h κ g y s := by
  filter_upwards [physical_kernel C h a ha] with κ hκ
  obtain ⟨hr, _, T, hb, ht, han, eqv, _⟩ := hκ
  let f := Ring.inverse (1 - T) (1 : TailData)
  have hf := (eqv f).mpr rfl
  exact ⟨T, hb, ht, han, row_ray C h κ ha f f hr hf⟩

end

end GororobaMath.Cataldo
