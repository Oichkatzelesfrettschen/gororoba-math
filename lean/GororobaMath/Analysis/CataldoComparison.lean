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

def flatCore (C κ : ℂ) :=
  indicialBase C - (whittakerShift κ + whittakerShift κ ^ 2)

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
end
end GororobaMath.Cataldo
