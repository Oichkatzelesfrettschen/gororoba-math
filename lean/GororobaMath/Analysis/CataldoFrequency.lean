/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoSchwarz
public import GororobaMath.Analysis.CataldoRay

/-!
# Outgoing data as functions of complex frequency

The Volterra operator uses the cutoff a/2. Evaluation at a and the
negative flux integral use the same normalized solution. The derivative
inside the outgoing pair acts on the real radius. Analyticity acts on κ.
-/

@[expose] public section

open Filter Topology MeasureTheory Set Metric
namespace GororobaMath.Cataldo

private theorem lag_frequency {a : ℝ} (ha : 0 < a) :
    ∀ᶠ κ : ℂ in 𝓝 0, ∀ x t : Icc (0 : ℝ) 1,
      DifferentiableAt ℂ (fun w => lagIntegral a (-(4/3)*w) x t) κ ∧
        ‖lagIntegral a (-(4/3)*κ) x t‖ ≤ 1 := by
  have hc : ∀ᶠ w : ℂ in 𝓝 0, (-(4/3)*w).re < a :=
    (show ContinuousAt (fun w : ℂ => (-(4/3)*w).re) 0 by fun_prop).eventually
      (gt_mem_nhds (by simpa))
  filter_upwards [eventually_eventually_nhds.mpr hc] with κ hk x t
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp hk
  let F := fun (w : ℂ) (u : ℝ) => lag a (-(4/3)*w) x t u
  have hm (w : ℂ) : Measurable (F w) := by
    unfold F lag
    apply Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop))
    · fun_prop
    · exact measurable_const
  constructor
  · refine integral_diff (F := F) hr (integrableOn_exp_neg_Ioi 0)
      (fun w _ => (hm w).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu w hw
    refine ⟨?_, lag_bound ha (h hw).le x t u hu⟩
    unfold F lag
    split <;> fun_prop
  · have b : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), ‖F κ u‖ ≤ Real.exp (-u) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun u hu =>
        lag_bound ha hk.self_of_nhds.le x t u hu
    refine (norm_integral_le_of_norm_le (integrableOn_exp_neg_Ioi 0) b).trans ?_
    rw [integral_exp_neg_Ioi]
    simp

private theorem core_frequency (C h : ℂ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ κ : ℂ in 𝓝 0, ∀ y ≥ a,
      DifferentiableAt ℂ (fun w => carrierResidual C h w y) κ := by
  have reg (d : ℂ) : ∀ᶠ κ : ℂ in 𝓝 0, ∀ y ≥ a, 1 + d * (κ / (y : ℂ)) ≠ 0 := by
    have hh : ∀ᶠ κ : ℂ in 𝓝 0, ‖d * κ‖ < a :=
      (show ContinuousAt (fun κ : ℂ => ‖d * κ‖) 0 by fun_prop).eventually (gt_mem_nhds (by simpa))
    filter_upwards [hh] with κ hk y hy eq
    have hn : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha.trans_le hy).ne'
    have e : d * κ = -(y : ℂ) := by
      field_simp at eq
      linear_combination eq
    rw [e, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha.trans_le hy)] at hk
    exact hk.not_ge hy
  filter_upwards [reg h, reg (h+1), reg (h+4/3)] with κ h₀ h₁ h₂ y hy
  unfold carrierResidual residualCore translatedTail exteriorNumerator pole
  fun_prop (disch := first | exact h₀ y hy | exact h₁ y hy | exact h₂ y hy)

private theorem kernel_frequency (C h : ℂ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ κ : ℂ in 𝓝 0, ∀ x : Icc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
      DifferentiableAt ℂ (fun w => physicalKernel C h w a x t) κ ∧
        ‖physicalKernel C h κ a x t‖ ≤ (‖indicialBase C‖ + 1) / a := by
  filter_upwards [lag_frequency ha, core_frequency C h ha, residual_bound C h a ha]
    with κ hl hd hb x t ht
  have ht' : 0 < t := ht.1
  let b : Icc (0 : ℝ) 1 := ⟨t, ht'.le, ht.2⟩
  have le : a ≤ a / t := (le_div_iff₀ ht').mpr (mul_le_of_le_one_right ha.le ht.2)
  have den (w) : carrierDensity C h w a b = carrierResidual C h w (a/t) * (↑(a/t^2) : ℂ) :=
    density_eq C h w ha b ht'
  have val (w : ℂ) : physicalKernel C h w a x t = if x.val = 0 then 0 else
      lagIntegral a (-(4/3)*w) x b * carrierDensity C h w a b :=
    IccExtend_of_mem zero_le_one _ (show t ∈ Icc (0 : ℝ) 1 from b.property)
  simp only [val]
  by_cases hx : x.val = 0
  · simp only [ite_eq_left hx, norm_zero]
    exact ⟨differentiableAt_const _, by positivity⟩
  simp only [ite_eq_right hx, den]
  refine ⟨(hl x b).1.mul ((hd _ le).mul_const _), ?_⟩
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  apply (mul_le_of_le_one_left (by positivity) (hl x b).2).trans
  refine (mul_le_mul_of_nonneg_right (hb.2 _ le) (by positivity)).trans ?_
  exact le_of_eq (by field_simp)

abbrev RayOp := TailData →L[ℂ] TailData

def RowAction (C h : ℂ) (a : ℝ) (κ : ℂ) (T : RayOp) : Prop :=
  ∀ f x, T f x = ∫ t in (0 : ℝ)..x.val,
    physicalKernel C h κ a x t * IccExtend zero_le_one f t

theorem operator_frequency (C h : ℂ) {a : ℝ} (ha : 0 < a) (T : ℂ → RayOp)
    (act : ∀ᶠ κ in 𝓝 0, RowAction C h a κ (T κ)) : AnalyticAt ℂ T 0 := by
  let M := (‖indicialBase C‖ + 1) / a
  have hm : 0 ≤ M := by unfold M; positivity
  apply analytic_operator hm
  have e := act.and ((kernel_frequency C h ha).and (physical_kernel C h a ha))
  filter_upwards [eventually_eventually_nhds.mpr e] with κ hk f x
  obtain ⟨r, hr, hs⟩ := Metric.eventually_nhds_iff.mp hk
  let F := fun w t => physicalKernel C h w a x t * IccExtend zero_le_one f t
  have eq : (fun w => T w f x) =ᶠ[𝓝 κ] fun w => ∫ t in Ioc (0 : ℝ) x.val, F w t := by
    filter_upwards [hk] with w hw
    rw [hw.1 f x, intervalIntegral.integral_of_le x.property.1]
  have b : IntegrableOn (fun _ => M * ‖f‖) (Ioc (0 : ℝ) x.val) :=
    integrableOn_const (by simp)
  have he : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) x.val), ∀ w ∈ ball κ r,
      DifferentiableAt ℂ (fun z => F z t) w ∧ ‖F w t‖ ≤ M * ‖f‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht w hw
    have ht' : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans x.property.2⟩
    obtain ⟨d, l⟩ := (hs hw).2.1 x t ht'
    refine ⟨d.mul_const _, ?_⟩
    unfold F
    rw [norm_mul, IccExtend_of_mem _ _ (Ioc_subset_Icc_self ht')]
    exact mul_le_mul l (f.norm_coe_le_norm _) (norm_nonneg _) hm
  constructor
  · apply DifferentiableAt.congr_of_eventuallyEq _ eq
    apply integral_diff hr b _ he
    intro w hw
    exact (((hs hw).2.2.1 x).mul (continuous_IccExtend_iff.mpr f.continuous)).aestronglyMeasurable
  · have ev := eq.self_of_nhds
    dsimp only at ev
    rw [ev]
    refine (norm_integral_le_of_norm_le b
      (he.mono fun _ ht => (ht κ (mem_ball_self hr)).2)).trans ?_
    rw [setIntegral_const, Real.volume_real_Ioc_of_le x.property.1, sub_zero, smul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) x.property.2

private theorem square_bound {a y : ℝ} (ha : 0 < a) (hy : a ≤ y) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    ‖carrierSquare c y‖ ≤ Real.exp (-y) * Real.exp |Real.log a| := by
  rw [carrierSquare, Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp]
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.re_ofNat, mul_zero, sub_zero]
  have hp := ha.trans_le hy
  have l : |Real.log y| ≤ y + |Real.log a| := by
    apply abs_le.mpr
    constructor
    · linarith [Real.log_le_log ha hy, neg_le_abs (Real.log a)]
    · linarith [Real.log_le_sub_one_of_pos hp, abs_nonneg (Real.log a)]
  have e : c.re * Real.log y ≤ |Real.log y| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ((Complex.abs_re_le_norm c).trans hc)
  linarith

/-- The matching radius is a. The operator starts at a/2 so that real
derivatives at a use two sides. Its compact argument at a equals 1/2. -/
noncomputable def rayValue (a : ℝ) (g : TailData) (y : ℝ) := IccExtend zero_le_one g (a/2/y)

noncomputable def fluxIntegrand (C h : ℂ) (a : ℝ) (g : ℂ → TailData) (κ : ℂ) (y : ℝ) :=
  carrierSquare (-(4/3)*κ) y * carrierResidual C h κ y * rayValue a (g κ) y

private theorem eval_ray {g : ℂ → TailData} {κ : ℂ} (hg : DifferentiableAt ℂ g κ)
    {a y : ℝ} (ha : 0 < a) (hy : a ≤ y) :
    DifferentiableAt ℂ (fun w => rayValue a (g w) y) κ ∧ ‖rayValue a (g κ) y‖ ≤ ‖g κ‖ := by
  have hp := ha.trans_le hy
  have mem : a/2/y ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hp).mpr (by linarith)⟩
  simp only [rayValue, IccExtend_of_mem zero_le_one _ mem]
  let L : TailData →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ ⟨_, mem⟩
  exact ⟨(L.analyticAt (g κ)).differentiableAt.comp κ hg, (g κ).norm_coe_le_norm _⟩

private theorem flux_frequency (C h : ℂ) {a : ℝ} (ha : 0 < a) {g : ℂ → TailData}
    {b : ℝ} (hab : a ≤ b) (hg : AnalyticAt ℂ g 0)
    (hint : ∀ᶠ κ in 𝓝 0, IntegrableOn (fluxIntegrand C h a g κ) (Ici b)) :
    AnalyticAt ℂ (fun κ => ∫ y in Ici b, fluxIntegrand C h a g κ y) 0 := by
  let N := ‖g 0‖ + 1
  let M := (‖indicialBase C‖ + 1) / a^2
  let B := fun y => Real.exp (-y) * Real.exp |Real.log a| * M * N
  have hb : IntegrableOn B (Ici b) := by
    apply (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
    exact (((integrableOn_exp_neg_Ioi b).mul_const _).mul_const _).mul_const _
  have l : ∀ᶠ κ : ℂ in 𝓝 0, ‖-(4/3)*κ‖ < 1 :=
    (show ContinuousAt (fun κ : ℂ => ‖-(4/3)*κ‖) 0 by fun_prop).eventually
      (gt_mem_nhds (by norm_num))
  have n : ∀ᶠ κ in 𝓝 0, ‖g κ‖ < N :=
    hg.continuousAt.norm.eventually (gt_mem_nhds (by unfold N; linarith))
  have e : ∀ᶠ κ in 𝓝 0, ∀ y ≥ a,
      DifferentiableAt ℂ (fun w => fluxIntegrand C h a g w y) κ ∧
        ‖fluxIntegrand C h a g κ y‖ ≤ B y := by
    filter_upwards [l, n, core_frequency C h ha, residual_bound C h a ha,
      hg.eventually_analyticAt] with w hw hn hd hr hgw y hy
    obtain ⟨d, b⟩ := eval_ray hgw.differentiableAt ha hy
    have hy' := ha.trans_le hy
    have hh : ‖carrierResidual C h w y‖ ≤ M :=
      (hr.2 _ hy).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by gcongr))
    have dw : DifferentiableAt ℂ (fun z => carrierSquare (-(4/3)*z) y) w := by
      unfold carrierSquare
      fun_prop
    refine ⟨(dw.mul (hd _ hy)).mul d, ?_⟩
    unfold fluxIntegrand B
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (square_bound ha hy hw.le) hh (norm_nonneg _)
      (by positivity)) (b.trans hn.le) (norm_nonneg _) (by unfold M; positivity)
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [eventually_eventually_nhds.mpr (hint.and e)] with κ hk
  obtain ⟨r, hr, hs⟩ := Metric.eventually_nhds_iff.mp hk
  refine integral_diff hr hb (fun _ hw => (hs hw).1.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy w hw
  exact (hs hw).2 y (hab.trans hy)

private theorem select_operator {P : ℂ → RayOp → Prop} (hp : ∀ᶠ κ in 𝓝 0, ∃ T, P κ T) :
    ∃ T : ℂ → RayOp, ∀ᶠ κ in 𝓝 0, P κ (T κ) :=
  ⟨fun κ => Classical.epsilon (P κ), hp.mono fun _ h => Classical.epsilon_spec h⟩

theorem outgoing_frequency (C h : ℂ) (a : ℝ) (ha : 0 < a) :
    ∃ T : ℂ → RayOp, AnalyticAt ℂ T 0 ∧
      (∀ᶠ κ in 𝓝 0, RowAction C h (a/2) κ (T κ)) ∧
      let G := fun κ => Ring.inverse (1 - T κ) (1 : TailData)
      let g := fun κ => rayValue a (G κ)
      AnalyticAt ℂ G 0 ∧
      (∀ y ≥ a, AnalyticAt ℂ (fun κ => g κ y) 0 ∧
        AnalyticAt ℂ (fun κ => deriv (g κ) y) 0) ∧
      ∀ᶠ κ in 𝓝 0,
        VolterraBound (T κ) ((‖indicialBase C‖ + 1) / (a / 2)) ∧
        let W := carrierSquare (-(4/3)*κ)
        let H := fluxIntegrand C h a G κ
        Tendsto (g κ) atTop (𝓝 1) ∧ (∀ᶠ y in atTop, g κ y ≠ 0) ∧
        Tendsto (fun z => W z * deriv (g κ) z) atTop (𝓝 0) ∧
        ∀ y ≥ a, IntegrableOn (outgoingTerm C h κ (g κ) y) (Ici y) ∧
          g κ y = 1 + (∫ s in Ici y, outgoingTerm C h κ (g κ) y s) ∧
          W y ≠ 0 ∧ (g κ y, deriv (g κ) y) ≠ 0 ∧ IntegrableOn H (Ici y) ∧
          HasDerivAt (g κ) (-(∫ s in Ici y, H s) / W y) y ∧
          HasDerivAt (fun z => W z * deriv (g κ) z) (H y) y := by
  obtain ⟨T, ht⟩ := select_operator (outgoing_data C h a ha)
  have act : ∀ᶠ κ in 𝓝 0, RowAction C h (a/2) κ (T κ) := ht.mono fun _ e => e.1
  have hT := operator_frequency C h (half_pos ha) T act
  let G := fun κ => Ring.inverse (1 - T κ) (1 : TailData)
  have hG : AnalyticAt ℂ G 0 := ht.self_of_nhds.2.2.1.fun_comp hT
  refine ⟨T, hT, act, hG, ?_, ?_⟩
  · intro y hy
    have hf := flux_frequency C h ha hy hG (ht.mono fun _ e =>
      (e.2.2.2.2.2.2 y hy).2.2.2.2.1)
    constructor
    · rw [Complex.analyticAt_iff_eventually_differentiableAt]
      exact hG.eventually_analyticAt.mono fun _ e =>
        (eval_ray e.differentiableAt ha hy).1
    · have hw : AnalyticAt ℂ (fun κ => carrierSquare (-(4/3)*κ) y) 0 := by
        rw [Complex.analyticAt_iff_eventually_differentiableAt]
        exact Eventually.of_forall fun κ => by unfold carrierSquare; fun_prop
      have q := hf.neg.div hw (Complex.exp_ne_zero _)
      apply q.congr
      filter_upwards [ht] with κ e
      exact (e.2.2.2.2.2.2 y hy).2.2.2.2.2.1.deriv.symm
  · filter_upwards [ht] with κ e
    exact ⟨e.2.1, e.2.2.2⟩

end GororobaMath.Cataldo
