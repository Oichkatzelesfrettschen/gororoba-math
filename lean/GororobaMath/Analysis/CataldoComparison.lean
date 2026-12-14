/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoCoulomb
public import GororobaMath.Analysis.CataldoFrequency

/-!
# First variation of the compact outgoing amplitude

Multiplication by the Coulomb density divided by the physical density
changes the potential inside each Volterra row. The multiplier is one
to first order in the uniform norm. The resolvent therefore has the same
first variation for both kernels.
-/

@[expose] public section

open Complex Filter Topology Set
namespace GororobaMath.Cataldo

noncomputable section

private def core (C : ℂ) (p : ℂ × ℂ) :=
  residualCore C (physicalShift C) p.1 p.2

private def ratio (C : ℂ) (p : ℂ × ℂ) := flatCore C p.1 / core C p

private theorem at_origin {C : ℂ} (hb : indicialBase C ≠ 0) :
    ratio C 0 = 1 ∧ ∀ᶠ p : ℂ × ℂ in 𝓝 0,
      core C p ≠ 0 ∧ AnalyticAt ℂ (ratio C) p ∧ ‖ratio C p‖ ≤ 2 := by
  have hf : AnalyticAt ℂ (fun p : ℂ × ℂ => p.1) 0 := analyticAt_fst
  have hs : AnalyticAt ℂ (fun p : ℂ × ℂ => p.2) 0 := analyticAt_snd
  have hc : AnalyticAt ℂ (core C) 0 := by
    unfold core residualCore translatedTail exteriorNumerator pole
    fun_prop (disch := simp)
  have hn : core C 0 ≠ 0 := by simpa [core, residualCore, translated_origin] using hb
  have hq : AnalyticAt ℂ (ratio C) 0 := by
    apply AnalyticAt.div _ hc hn
    unfold flatCore whittakerShift
    fun_prop
  have he : ratio C 0 = 1 := by
    simp [ratio, core, flatCore, residualCore, translated_origin, whittakerShift, hb]
  refine ⟨he, ?_⟩
  have hl : ‖ratio C 0‖ < 2 := by rw [he, norm_one]; norm_num
  filter_upwards [hc.continuousAt.eventually_ne hn, hq.eventually_analyticAt,
    hq.continuousAt.norm.eventually (gt_mem_nhds hl)] with p hp hq' ht
  exact ⟨hp, hq', ht.le⟩

private def coord (a : ℝ) (κ : ℂ) (t : Icc (0 : ℝ) 1) := (κ, κ * t.val / a)

private theorem uniform_core {C : ℂ} (hb : indicialBase C ≠ 0) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ κ : ℂ in 𝓝 0, ∀ t : Icc (0 : ℝ) 1, core C (coord a κ t) ≠ 0 ∧
      AnalyticAt ℂ (ratio C) (coord a κ t) ∧ ‖ratio C (coord a κ t)‖ ≤ 2 := by
  obtain ⟨δ, hd, e⟩ := Metric.eventually_nhds_iff.mp (at_origin hb).2
  have small (r : ℝ) (hr : 0 < r) : ∀ᶠ κ : ℂ in 𝓝 0, ‖κ‖ < r :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by simpa))
  filter_upwards [small δ hd, small (δ * a) (mul_pos hd ha)] with κ hk hl t
  apply e
  rw [dist_zero_right, Prod.norm_def, max_lt_iff]
  refine ⟨hk, ?_⟩
  simp only [coord, norm_div, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos ha,
    abs_of_nonneg t.property.1]
  exact (div_lt_iff₀ ha).mpr ((mul_le_of_le_one_right (norm_nonneg κ) t.property.2).trans_lt hl)

private theorem point_slope {C : ℂ} (hb : indicialBase C ≠ 0) {a : ℝ} (ha : 0 < a)
    (t : Icc (0 : ℝ) 1) : HasDerivAt (fun κ => ratio C (coord a κ t)) 0 0 := by
  have hf : DifferentiableAt ℂ (flatCore C) 0 := by unfold flatCore whittakerShift; fun_prop
  have hn : flatCore C 0 ≠ 0 := by simpa [flatCore, whittakerShift] using hb
  have he : HasDerivAt (fun κ => core C (coord a κ t) - flatCore C κ) 0 0 := by
    by_cases ht : t.val = 0
    · simpa [core, coord, ht, flatCore, whittakerShift, residualCore, translated_origin, pole]
        using (show HasDerivAt (fun κ : ℂ => -(4 / 3 : ℂ) * physicalShift C * κ ^ 2) 0 0 by
          simpa using (((hasDerivAt_id' (0 : ℂ)).pow 2).const_mul (-(4 / 3 : ℂ) * physicalShift C)))
    have ht' := lt_of_le_of_ne t.property.1 (Ne.symm ht)
    let y := a / t.val
    have hy : a ≤ y := (le_div_iff₀ ht').mpr (mul_le_of_le_one_right ha.le t.property.2)
    have h := ((tail_comparison hb ha).2 y hy).2.mul_const ((y : ℂ) ^ 2)
    rw [zero_mul] at h
    apply h.congr_of_eventuallyEq
    filter_upwards with κ
    unfold core coord tailDefect carrierResidual flatCore
    have hn' : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ha.trans_le hy).ne'
    rw [show κ / y = κ * t.val / a by unfold y; push_cast; field_simp]
    unfold residualCore whittakerShift
    field_simp
  have hc := he.add hf.hasDerivAt
  simp only [zero_add, Pi.add_def, sub_add_cancel] at hc
  have heq : core C (coord a 0 t) = flatCore C 0 := by
    simp [core, coord, residualCore, translated_origin, flatCore, whittakerShift]
  convert hf.hasDerivAt.div hc (by rwa [heq]) using 1
  · rfl
  rw [heq]
  ring

private theorem density_multiplier {C : ℂ} (hb : indicialBase C ≠ 0) {a : ℝ} (ha : 0 < a) :
    ∃ D : ℂ → TailData, AnalyticAt ℂ D 0 ∧ D 0 = 1 ∧ HasDerivAt D 0 0 ∧
      ∀ᶠ κ in 𝓝 0, ∀ t, D κ t = ratio C (coord a κ t) := by
  let P := fun (κ : ℂ) (d : TailData) => ∀ t, d t = ratio C (coord a κ t)
  let D := fun κ => Classical.epsilon (P κ)
  have he : ∀ᶠ κ in 𝓝 0, P κ (D κ) := by
    filter_upwards [uniform_core hb ha] with κ hk
    apply Classical.epsilon_spec
    refine ⟨⟨fun t => ratio C (coord a κ t), continuous_iff_continuousAt.mpr ?_⟩, fun _ => rfl⟩
    intro t
    exact (hk t).2.1.continuousAt.comp (show ContinuousAt (coord a κ) t by unfold coord; fun_prop)
  let L := fun t : Icc (0 : ℝ) 1 => ContinuousMap.evalCLM ℂ (M := ℂ) t
  have hd : AnalyticAt ℂ D 0 := by
    apply analytic_norming L (fun u _ hu h => (ContinuousMap.norm_le u hu).mpr h)
      (by norm_num : (0 : ℝ) ≤ 2)
    filter_upwards [uniform_core hb ha, eventually_eventually_nhds.mpr he] with κ hk hp t
    change DifferentiableAt ℂ (fun w => D w t) κ ∧ ‖D κ t‖ ≤ 2
    rw [hp.self_of_nhds t]
    refine ⟨?_, (hk t).2.2⟩
    exact ((hk t).2.1.differentiableAt.comp (g := ratio C) κ
      (show DifferentiableAt ℂ (fun w => coord a w t) κ by
        unfold coord
        fun_prop)).congr_of_eventuallyEq
        (hp.mono fun _ h => h t)
  refine ⟨D, hd, ?_, ?_, he⟩
  · ext t
    rw [he.self_of_nhds t, show coord a 0 t = 0 by ext <;> simp [coord]]
    exact (at_origin hb).1
  · have h := hd.differentiableAt.hasDerivAt
    suffices deriv D 0 = 0 by rwa [← this]
    ext t
    have e := (L t).hasFDerivAt.comp_hasDerivAt 0 h
    exact e.unique ((point_slope hb ha t).congr_of_eventuallyEq (he.mono fun _ h => h t))

def coulombKernel (C κ : ℂ) (a : ℝ) (x : Icc (0 : ℝ) 1) : ℝ → ℂ :=
  IccExtend zero_le_one fun t =>
    if x.val = 0 then 0 else lagIntegral a (-(4 / 3) * κ) x t * (flatCore C κ / a)

private theorem replace_density {C κ : ℂ} {a : ℝ} {T : RayOp} {d : TailData}
    (act : RowAction C (physicalShift C) a κ T)
    (hd : ∀ t, d t = ratio C (coord a κ t))
    (hn : ∀ t, core C (coord a κ t) ≠ 0) (f : TailData) (x : Icc (0 : ℝ) 1) :
    T (d * f) x = ∫ t in (0 : ℝ)..x.val,
      coulombKernel C κ a x t * IccExtend zero_le_one f t := by
  rw [act]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le x.property.1] at ht
  have h : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans x.property.2⟩
  simp only [physicalKernel, coulombKernel, IccExtend_of_mem _ _ h, ContinuousMap.mul_apply, hd]
  split
  · ring
  · let u : Icc (0 : ℝ) 1 := ⟨t, h⟩
    have he : carrierDensity C (physicalShift C) κ a u * ratio C (coord a κ u) =
        flatCore C κ / a := by
      change core C (coord a κ u) / a * (flatCore C κ / core C (coord a κ u)) = _
      field_simp [hn u]
    rw [← he]
    ring

/-- The compact Coulomb and physical resolvents agree in value and
first complex derivative, uniformly over the evaluation coordinate. -/
theorem amplitude_comparison {C : ℂ} (hb : indicialBase C ≠ 0) {a : ℝ} (ha : 0 < a) :
    ∃ T S : ℂ → RayOp, AnalyticAt ℂ T 0 ∧ AnalyticAt ℂ S 0 ∧
      (∀ᶠ κ in 𝓝 0, RowAction C (physicalShift C) (a / 2) κ (T κ) ∧
        (∀ f x, S κ f x = ∫ t in (0 : ℝ)..x.val,
          coulombKernel C κ (a / 2) x t * IccExtend zero_le_one f t) ∧
        IsUnit (1 - T κ) ∧ IsUnit (1 - S κ)) ∧
      T 0 = S 0 ∧ HasDerivAt S (deriv T 0) 0 ∧
      let G := fun U : RayOp => Ring.inverse (1 - U) (1 : TailData)
      AnalyticAt ℂ (G ∘ T) 0 ∧ AnalyticAt ℂ (G ∘ S) 0 ∧
      G (T 0) = G (S 0) ∧ HasDerivAt (G ∘ S) (deriv (G ∘ T) 0) 0 := by
  obtain ⟨T, ht, act, _, _, hv⟩ := outgoing_frequency C (physicalShift C) a ha
  obtain ⟨D, hd, h0, hd', he⟩ := density_multiplier hb (half_pos ha)
  let m := ContinuousLinearMap.mul ℂ TailData
  let S := fun κ => (T κ).comp (m (D κ))
  have hs : AnalyticAt ℂ S 0 := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [ht.eventually_analyticAt, hd.eventually_analyticAt] with κ h k
    exact (h.differentiableAt.hasDerivAt.clm_comp
      (m.hasFDerivAt.comp_hasDerivAt κ k.differentiableAt.hasDerivAt)).differentiableAt
  have hst : S 0 = T 0 := by
    ext f x
    simp [S, m, h0]
  have hs' : HasDerivAt S (deriv T 0) 0 := by
    convert ht.differentiableAt.hasDerivAt.clm_comp
      (m.hasFDerivAt.comp_hasDerivAt 0 hd') using 1
    · rfl
    ext f x
    simp [m, h0]
  have hm : 0 ≤ (‖indicialBase C‖ + 1) / (a / 2) := by positivity
  have hu := volterra_unit hm hv.self_of_nhds.1
  let G := fun U : RayOp => Ring.inverse (1 - U) (1 : TailData)
  have hg : AnalyticAt ℂ G (T 0) := (outgoing_solution hm hv.self_of_nhds.1 1).1
  have hg' : AnalyticAt ℂ G (S 0) := hst.symm ▸ hg
  refine ⟨T, S, ht, hs, ?_, hst.symm, hs', hg.comp ht, hg'.comp hs, congrArg G hst.symm, ?_⟩
  · have hu₀ : IsUnit (1 - S 0) := by rwa [hst]
    have hu' : ∀ᶠ κ in 𝓝 0, IsUnit (1 - S κ) := by
      exact (continuousAt_const.sub hs.continuousAt).preimage_mem_nhds
        ((Units.isOpen (R := RayOp)).mem_nhds (x := 1 - S 0) hu₀)
    filter_upwards [act, he, uniform_core hb (half_pos ha), hv, hu'] with κ h d e v u
    exact ⟨h, replace_density h d (fun t => (e t).1), volterra_unit hm v.1, u⟩
  · have h₁ := hg.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 ht.differentiableAt.hasDerivAt
    rw [h₁.deriv]
    exact (show HasFDerivAt G (fderiv ℂ G (T 0)) (S 0) by
      rw [hst]; exact hg.differentiableAt.hasFDerivAt).comp_hasDerivAt 0 hs'

open MeasureTheory

private def radialOutput (a : ℝ) (T : ℂ → RayOp) (f : ℂ → TailData) (y : ℝ) (κ : ℂ) :=
  deriv (rayValue a (1 + T κ (f κ))) y

private theorem row_data (C h : ℂ) {a : ℝ} (ha : 0 < a) {T : ℂ → RayOp}
    (act : ∀ᶠ κ in 𝓝 0, RowAction C h (a / 2) κ (T κ)) (f : ℂ → TailData) :
    ∀ᶠ κ in 𝓝 0, Tendsto (rayValue a (1 + T κ (f κ))) atTop (𝓝 1) ∧
      ∀ y ≥ a, IntegrableOn (fluxIntegrand C h a f κ) (Ici y) ∧
        HasDerivAt (rayValue a (1 + T κ (f κ)))
          (-(∫ s in Ici y, fluxIntegrand C h a f κ s) / carrierSquare (-(4 / 3) * κ) y) y ∧
        HasDerivAt (fun z => carrierSquare (-(4 / 3) * κ) z *
          deriv (rayValue a (1 + T κ (f κ))) z) (fluxIntegrand C h a f κ y) y := by
  filter_upwards [act, physical_kernel C h _ (half_pos ha),
    residual_cont C h (half_pos ha)] with κ ht hk hc
  obtain ⟨hg, hlim, he⟩ := row_ray C h κ (half_pos ha) (f κ) (1 + T κ (f κ)) hk.1
    (fun x => by rw [ContinuousMap.add_apply, ContinuousMap.one_apply, ht])
  refine ⟨hlim, fun y hy => ?_⟩
  have d := row_flux C h κ (rayValue a (f κ)) (rayValue a (1 + T κ (f κ)))
    (half_pos ha) hg hc he y ((half_lt_self ha).trans_le hy)
  exact d.2

private theorem output_analytic {C h : ℂ} {a y : ℝ} (ha : 0 < a) (hy : a ≤ y)
    {T : ℂ → RayOp} (act : ∀ᶠ κ in 𝓝 0, RowAction C h (a / 2) κ (T κ))
    {f : ℂ → TailData} (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (radialOutput a T f y) 0 := by
  have hrow := row_data C h ha act f
  have hi := flux_frequency C h ha hy hf (hrow.mono fun _ hκ => (hκ.2 y hy).1)
  have hw : AnalyticAt ℂ (fun κ => carrierSquare (-(4 / 3) * κ) y) 0 := by
    unfold carrierSquare
    fun_prop
  apply (hi.neg.div hw (exp_ne_zero _)).congr
  filter_upwards [hrow] with κ hk
  exact (hk.2 y hy).2.1.deriv.symm

private theorem quotient_analytic {f : ℂ → TailData} (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (dslope f 0) 0 := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt] at hf ⊢
  obtain ⟨s, hs, ho, hz⟩ := mem_nhds_iff.mp hf
  have hd := (Complex.differentiableOn_dslope (ho.mem_nhds hz)).mpr
    (show DifferentiableOn ℂ f s from fun _ h => (hs h).differentiableWithinAt)
  filter_upwards [ho.mem_nhds hz] with z h
  exact hd.differentiableAt (ho.mem_nhds h)

private theorem radial_variation {C h : ℂ} {a y : ℝ} (ha : 0 < a) (hy : a ≤ y)
    {T : ℂ → RayOp} (act : ∀ᶠ κ in 𝓝 0, RowAction C h (a / 2) κ (T κ))
    {f g : ℂ → TailData} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (h0 : g 0 = f 0) (h1 : HasDerivAt g (deriv f 0) 0) :
    HasDerivAt (radialOutput a T g y) (deriv (radialOutput a T f y) 0) 0 := by
  let q := dslope (g - f) 0
  have hq : AnalyticAt ℂ q 0 := quotient_analytic (hg.sub hf)
  have hz : q 0 = 0 := by
    rw [show q = dslope (g - f) 0 from rfl, dslope_same,
      (h1.sub hf.differentiableAt.hasDerivAt).deriv, sub_self]
  have hv : radialOutput a T q y 0 = 0 := by
    rw [radialOutput, ((row_data C h ha act q).self_of_nhds.2 y hy).2.1.deriv]
    simp [fluxIntegrand, hz, rayValue, IccExtend]
  have hp := (output_analytic ha hy act hf).differentiableAt.hasDerivAt
  have hk := hp.add ((hasDerivAt_id' (0 : ℂ)).mul
    (output_analytic ha hy act hq).differentiableAt.hasDerivAt)
  rw [hv, mul_zero, zero_mul, add_zero, add_zero] at hk
  apply hk.congr_of_eventuallyEq
  filter_upwards [row_data C h ha act f, row_data C h ha act g,
    row_data C h ha act q] with κ u v w
  have eq : g κ = f κ + κ • q κ := by
    have he := sub_smul_dslope (g - f) 0 κ
    simp only [Pi.sub_apply, h0, sub_self, sub_zero] at he
    exact (eq_add_of_sub_eq' he.symm)
  have hi : fluxIntegrand C h a g κ =
      fun t => fluxIntegrand C h a f κ t + κ * fluxIntegrand C h a q κ t := by
    funext t
    simp only [fluxIntegrand, eq, rayValue, IccExtend, Function.comp_apply, ContinuousMap.add_apply,
      ContinuousMap.smul_apply, smul_eq_mul]
    ring
  change radialOutput a T g y κ = radialOutput a T f y κ + κ * radialOutput a T q y κ
  unfold radialOutput
  rw [(v.2 y hy).2.1.deriv, (u.2 y hy).2.1.deriv, (w.2 y hy).2.1.deriv, hi,
    integral_add (u.2 y hy).1 ((w.2 y hy).1.const_mul κ), integral_const_mul]
  ring

def resolved (T : ℂ → RayOp) (κ : ℂ) := Ring.inverse (1 - T κ) (1 : TailData)

private theorem equation_of_unit {U : ℂ → RayOp} {κ : ℂ} (h : IsUnit (1 - U κ)) :
    resolved U κ = 1 + U κ (resolved U κ) := by
  have he : (1 - U κ) (resolved U κ) = 1 := by
    unfold resolved
    rw [← mul_apply_eq_comp, Ring.isUnit_iff_mul_inverse_cancel.mp h]
    rfl
  exact sub_eq_iff_eq_add.mp he

/-- Compare both entries of the normalized outgoing pair. The compact
coordinate uses a/2 so that the derivative at a is two-sided. -/
theorem outgoing_comparison {C : ℂ} (hb : indicialBase C ≠ 0) {a : ℝ} (ha : 0 < a) :
    ∃ T S : ℂ → RayOp,
      (∀ᶠ κ in 𝓝 0, RowAction C (physicalShift C) (a / 2) κ (T κ) ∧
        (∀ f x, S κ f x = ∫ t in (0 : ℝ)..x.val,
          coulombKernel C κ (a / 2) x t * IccExtend zero_le_one f t) ∧
        IsUnit (1 - T κ) ∧ IsUnit (1 - S κ)) ∧
      let u := fun κ => rayValue a (resolved T κ)
      let v := fun κ => rayValue a (resolved S κ)
      (∀ᶠ κ in 𝓝 0, Tendsto (u κ) atTop (𝓝 1) ∧ Tendsto (v κ) atTop (𝓝 1) ∧
        ∀ y ≥ a, HasDerivAt (v κ) (deriv (v κ) y) y ∧
          HasDerivAt (fun z => carrierSquare (-(4 / 3) * κ) z * deriv (v κ) z)
            (carrierSquare (-(4 / 3) * κ) y * (flatCore C κ / (y : ℂ) ^ 2) * v κ y) y) ∧
      u 0 = v 0 ∧ ∀ y ≥ a,
        AnalyticAt ℂ (fun κ => u κ y) 0 ∧ AnalyticAt ℂ (fun κ => v κ y) 0 ∧
        AnalyticAt ℂ (fun κ => deriv (u κ) y) 0 ∧ AnalyticAt ℂ (fun κ => deriv (v κ) y) 0 ∧
        HasDerivAt (fun κ => v κ y) (deriv (fun κ => u κ y) 0) 0 ∧
        HasDerivAt (fun κ => deriv (v κ) y) (deriv (fun κ => deriv (u κ) y) 0) 0 := by
  obtain ⟨T, S, _, _, he, _, _, hf, hg, h0, h1⟩ := amplitude_comparison hb ha
  change AnalyticAt ℂ (resolved T) 0 at hf
  change AnalyticAt ℂ (resolved S) 0 at hg
  change resolved T 0 = resolved S 0 at h0
  change HasDerivAt (resolved S) (deriv (resolved T) 0) 0 at h1
  obtain ⟨D, hd, hd0, hd', hm⟩ := density_multiplier hb (half_pos ha)
  have act := he.mono fun _ h => h.1
  let g := D * resolved S
  have hga : AnalyticAt ℂ g 0 := hd.mul hg
  have hg0 : g 0 = resolved T 0 := by simp [g, hd0, h0]
  have hg1 : HasDerivAt g (deriv (resolved T) 0) 0 := by
    simpa only [hd0, zero_mul, one_mul, zero_add] using hd'.mul h1
  have e : ∀ᶠ κ in 𝓝 0, resolved T κ = 1 + T κ (resolved T κ) ∧
      resolved S κ = 1 + T κ (g κ) := by
    filter_upwards [he, hm, uniform_core hb (half_pos ha)] with κ h m n
    refine ⟨equation_of_unit h.2.2.1, (equation_of_unit h.2.2.2).trans ?_⟩
    congr 1
    ext x
    exact (h.2.1 _ x).trans (replace_density h.1 m (fun t => (n t).1) _ x).symm
  refine ⟨T, S, he, ?_, congrArg (rayValue a) h0, fun y hy => ?_⟩
  · filter_upwards [e, row_data C _ ha act (resolved T), row_data C _ ha act g, hm,
      uniform_core hb (half_pos ha)] with κ eq f h m n
    refine ⟨by rw [eq.1]; exact f.1, by rw [eq.2]; exact h.1, fun y hy => ?_⟩
    have hp := ha.trans_le hy
    let t : Icc (0 : ℝ) 1 := ⟨a / 2 / y, by positivity, (div_le_one hp).mpr (by linarith)⟩
    have hc : coord (a / 2) κ t = (κ, κ / y) := by
      unfold coord t
      push_cast
      congr 1
      field_simp [ofReal_ne_zero.mpr ha.ne']
    have hn := (n t).1
    rw [hc] at hn
    have hd : fluxIntegrand C (physicalShift C) a g κ y =
        carrierSquare (-(4 / 3) * κ) y * (flatCore C κ / (y : ℂ) ^ 2) *
          rayValue a (resolved S κ) y := by
      unfold fluxIntegrand rayValue
      rw [IccExtend_of_mem _ _ t.property, IccExtend_of_mem _ _ t.property]
      change _ * (core C (κ, κ / y) / (y : ℂ) ^ 2) * (D κ t * resolved S κ t) = _
      rw [m, hc]
      unfold ratio
      dsimp only
      field_simp
    obtain ⟨_, h₁, h₂⟩ := h.2 y hy
    rw [← eq.2] at h₁ h₂
    rw [hd] at h₂
    exact ⟨h₁.differentiableAt.hasDerivAt, h₂⟩
  let L := ContinuousMap.evalCLM ℂ (M := ℂ) (projIcc 0 1 zero_le_one (a / 2 / y))
  have et : (fun κ => deriv (rayValue a (resolved T κ)) y) =ᶠ[𝓝 0]
      radialOutput a T (resolved T) y := e.mono fun _ h => by dsimp only; rw [h.1]; rfl
  have es : (fun κ => deriv (rayValue a (resolved S κ)) y) =ᶠ[𝓝 0]
      radialOutput a T g y := e.mono fun _ h => by dsimp only; rw [h.2]; rfl
  refine ⟨(L.analyticAt _).comp hf, (L.analyticAt _).comp hg,
    (output_analytic ha hy act hf).congr et.symm, (output_analytic ha hy act hga).congr es.symm,
    ?_, ?_⟩
  · change HasDerivAt (L ∘ resolved S) (deriv (L ∘ resolved T) 0) 0
    rw [(L.hasFDerivAt.comp_hasDerivAt 0 hf.differentiableAt.hasDerivAt).deriv]
    exact L.hasFDerivAt.comp_hasDerivAt 0 h1
  · rw [et.deriv_eq]
    exact (radial_variation ha hy act hf hga hg0 hg1).congr_of_eventuallyEq es

end
end GororobaMath.Cataldo
