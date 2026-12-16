/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoUnscaled

/-!
# The exterior kernel at physical radius

On a neighborhood with Re k > d > 0 the delay factor is bounded
by exp(−d u). The logarithm of the radius ratio is nonnegative,
so the Coulomb power only improves this bound. The residual density
extends continuously to inverse radius zero.
-/

@[expose] public section
open Filter Topology MeasureTheory Set Metric
namespace GororobaMath.Cataldo.Physical
noncomputable section

abbrev UnitPoint := Icc (0 : ℝ) 1

def lag (a : ℝ) (k : ℂ) (x t u : ℝ) : ℂ :=
  if a * t ≤ x * (a - t * u) then
    Complex.exp ((-2 : ℂ) * k * u - (4/3) * k * Real.log (a / (a - t * u)))
  else 0

theorem lag_bound {a d : ℝ} {k : ℂ} (ha : 0 < a) (hd : 0 < d) (hk : d ≤ k.re)
    (x t : UnitPoint) (u : ℝ) (hu : 0 < u) :
    ‖lag a k x t u‖ ≤ Real.exp (-d * u) := by
  unfold lag
  split
  next h =>
    have hp : 0 < a - t.val * u := by
      rcases t.property.1.eq_or_lt with ht | ht
      · rw [← ht, zero_mul, sub_zero]
        exact ha
      · exact pos_of_mul_pos_right ((mul_pos ha ht).trans_le h) x.property.1
    have hl := Real.log_nonneg ((one_le_div hp).mpr
      (sub_le_self a (mul_nonneg t.property.1 hu.le)))
    rw [Complex.norm_exp, Real.exp_le_exp]
    simp only [show (4/3 : ℂ) = ((4/3 : ℝ) : ℂ) by norm_num]
    norm_num [Complex.mul_re, Complex.mul_im]
    nlinarith [mul_nonneg (hd.le.trans hk) hl]
  next => rw [norm_zero]; positivity

def lagIntegral (a : ℝ) (k : ℂ) (x t : UnitPoint) :=
  ∫ u in Ioi (0 : ℝ), lag a k x t u

private theorem lag_cont {α : Type} [TopologicalSpace α] [FirstCountableTopology α]
    {a : ℝ} {c : ℂ} (ha : 0 < a) (hc : 0 < c.re)
    (X T : α → UnitPoint) (p : α) (hx : ContinuousAt X p) (ht : ContinuousAt T p)
    (hor : 0 < (X p).val ∨ 0 < (T p).val) :
    ContinuousAt (fun z => lagIntegral a c (X z) (T z)) p := by
  unfold ContinuousAt lagIntegral
  apply tendsto_integral_filter_of_dominated_convergence (fun u => Real.exp (-c.re * u))
  · refine Eventually.of_forall fun z => Measurable.aestronglyMeasurable ?_
    unfold lag
    apply Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop))
    · fun_prop
    · exact measurable_const
  · exact Eventually.of_forall fun z =>
      (ae_restrict_mem measurableSet_Ioi).mono fun u hu => lag_bound ha hc le_rfl (X z) (T z) u hu
  · exact integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) 0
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
      have hf : ContinuousAt (fun z => Complex.exp ((-2 : ℂ) * c * u -
          (4/3) * c * Real.log (a / (a - (T z).val * u)))) p := by
        fun_prop (disch := first | exact hd | exact (div_pos ha hp).ne')
      unfold lag
      rw [ite_eq_left h.le]
      exact hf.tendsto.congr' ((hl.eventually_lt hr h).mono fun z hz => (ite_eq_left hz.le).symm)
    · unfold lag
      rw [ite_eq_right h.not_ge]
      exact tendsto_const_nhds.congr'
        ((hr.eventually_lt hl h).mono fun z hz => (ite_eq_right hz.not_ge).symm)

private theorem lag_zero {a : ℝ} (c : ℂ) (ha : 0 < a) (x t : UnitPoint)
    (h : x.val < t.val) : lagIntegral a c x t = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hp := mul_nonneg t.property.1 (show 0 ≤ u from le_of_lt hu)
  have hb := mul_le_mul_of_nonneg_left (sub_le_self a hp) x.property.1
  rw [lag, ite_eq_right (by linarith [mul_lt_mul_of_pos_left h ha] :
    ¬ a * t.val ≤ x.val * (a - t.val * u))]
  rfl

private theorem lag_eq {a : ℝ} (c : ℂ) (ha : 0 < a) (x t : UnitPoint)
    (ht : 0 < t.val) (h : t.val ≤ x.val) :
    lagIntegral a c x t =
      ∫ v in a / x.val..a / t.val, Complex.exp ((-2 : ℂ) * c * (a / t.val - v : ℝ) -
        (4/3) * c * Real.log (a / t.val / v)) := by
  have hx := ht.trans_le h
  let s := a / t.val
  let y := a / x.val
  let F := fun v : ℝ => Complex.exp ((-2 : ℂ) * c * (s - v : ℝ) - (4/3) * c * Real.log (s / v))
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

theorem lag_frequency {a d : ℝ} {k : ℂ} (ha : 0 < a) (hd : 0 < d) (hk : d < k.re)
    (x t : UnitPoint) :
    DifferentiableAt ℂ (fun w => lagIntegral a w x t) k ∧ ‖lagIntegral a k x t‖ ≤ 1 / d := by
  have hs : ∀ᶠ w : ℂ in 𝓝 k, d < w.re := Complex.continuous_re.continuousAt.eventually
    (lt_mem_nhds hk)
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp hs
  have hb := integrableOn_exp_mul_Ioi (neg_neg_of_pos hd) 0
  constructor
  · refine integral_diff (F := fun w u => lag a w x t u) hr hb ?_ ?_
    · intro w _
      apply Measurable.aestronglyMeasurable
      unfold lag
      exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop))
        (by fun_prop) measurable_const
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu w hw
    refine ⟨?_, lag_bound ha hd (h hw).le x t u hu⟩
    unfold lag
    split <;> fun_prop
  · refine (norm_integral_le_of_norm_le hb
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu =>
        lag_bound ha hd hk.le x t u hu)).trans ?_
    rw [integral_exp_mul_Ioi (neg_neg_of_pos hd)]
    simp

def Regular (C : ℂ) (a : ℝ) :=
  0 < a ∧ ‖physicalShift C‖ < a ∧ ‖physicalShift C + 1‖ < a ∧
    ‖physicalShift C + 4/3‖ < a

theorem large_radius (C : ℂ) : ∀ᶠ r : ℝ in atTop, Regular C (r / 2) := by
  let h := physicalShift C
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (2 * ‖h‖),
    eventually_gt_atTop (2 * ‖h + 1‖), eventually_gt_atTop (2 * ‖h + 4/3‖)]
    with r hr h₀ h₁ h₂
  unfold Regular
  dsimp only [h] at *
  constructor
  · exact half_pos hr
  exact ⟨by linarith, by linarith, by linarith⟩

def density (C : ℂ) (a : ℝ) (k : ℂ) (t : UnitPoint) :=
  residualCore C (physicalShift C) k (t.val / (a : ℂ)) / a

private theorem pole_ne {d : ℂ} {a : ℝ} (hd : ‖d‖ < a) (t : UnitPoint) :
    1 + d * (t.val / (a : ℂ)) ≠ 0 := by
  have ha := (norm_nonneg _).trans_lt hd
  have hn := Complex.ofReal_ne_zero.mpr ha.ne'
  intro e
  have eq : d * t.val = -(a : ℂ) := by
    field_simp at e
    linear_combination e
  have h := mul_le_of_le_one_right (norm_nonneg d)
    (show ‖(t.val : ℂ)‖ ≤ 1 by simpa [abs_of_nonneg t.property.1] using t.property.2)
  rw [← norm_mul, eq, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] at h
  exact hd.not_ge h

private theorem density_cont {C : ℂ} {a : ℝ} (ha : Regular C a) :
    Continuous (fun p : ℂ × UnitPoint => density C a p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  unfold density residualCore translatedTail exteriorNumerator pole
  fun_prop (disch := first
    | exact pole_ne ha.2.1 p.2 | exact pole_ne ha.2.2.1 p.2
    | exact pole_ne ha.2.2.2 p.2 | exact Complex.ofReal_ne_zero.mpr ha.1.ne')

private theorem density_eq (C k : ℂ) {a : ℝ} (ha : 0 < a) (t : UnitPoint) (ht : 0 < t.val) :
    density C a k t = unscaledResidual C k (a / t.val) * (↑(a / t.val ^ 2) : ℂ) := by
  unfold density unscaledResidual
  push_cast
  rw [show (1 : ℂ) / (a / (t.val : ℂ)) = t.val / (a : ℂ) by rw [one_div, inv_div]]
  field_simp [Complex.ofReal_ne_zero.mpr ht.ne', Complex.ofReal_ne_zero.mpr ha.ne']

def kernel (C : ℂ) (a : ℝ) (k : ℂ) (x : UnitPoint) : ℝ → ℂ :=
  IccExtend zero_le_one fun t =>
    if x.val = 0 then 0 else lagIntegral a k x t * density C a k t

private theorem kernel_val (C k : ℂ) {a : ℝ} (ha : 0 < a)
    (x : UnitPoint) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
    let b : UnitPoint := ⟨t, ht.1.le, ht.2⟩
    kernel C a k x t = lagIntegral a k x b * density C a k b := by
  dsimp only
  rw [kernel, IccExtend_of_mem _ _ (Ioc_subset_Icc_self ht)]
  split
  next he =>
    rw [lag_zero _ ha x ⟨t, ht.1.le, ht.2⟩ (he.trans_lt ht.1), zero_mul]
  next => rfl

private theorem row_cont {C k : ℂ} {a : ℝ} (ha : Regular C a) (hk : 0 < k.re)
    (x : UnitPoint) : Continuous (kernel C a k x) := by
  have hd : Continuous (density C a k) := by
    have e := (density_cont ha).comp (show Continuous (fun t : UnitPoint => (k, t)) by fun_prop)
    simpa only [Function.comp_def] using e
  unfold kernel
  apply continuous_IccExtend_iff.mpr
  by_cases hx : x.val = 0
  · simp only [ite_eq_left hx]
    exact continuous_const
  simp only [ite_eq_right hx]
  exact Continuous.mul (continuous_iff_continuousAt.mpr fun t =>
    lag_cont ha.1 hk (fun _ => x) id t continuousAt_const continuousAt_id
      (.inl (lt_of_le_of_ne x.property.1 (Ne.symm hx))))
    hd

private theorem local_bound {C k : ℂ} {a : ℝ} (ha : Regular C a) (hk : 0 < k.re) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ w in 𝓝 k, 0 < w.re ∧
      ∀ x : UnitPoint, ∀ t ∈ Ioc (0 : ℝ) 1,
        DifferentiableAt ℂ (fun z => kernel C a z x t) w ∧ ‖kernel C a w x t‖ ≤ M := by
  let d := k.re / 2
  have hd := half_pos hk
  obtain ⟨B, hb⟩ := ((isCompact_closedBall k 1).prod
    (isCompact_univ (X := UnitPoint))).exists_bound_of_continuousOn
      (density_cont ha).continuousOn
  refine ⟨1 / d * |B|, by unfold d; positivity, ?_⟩
  filter_upwards [closedBall_mem_nhds k (by norm_num : (0 : ℝ) < 1),
    Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (half_lt_self hk))]
    with w hw h
  refine ⟨hd.trans h, fun x t ht => ?_⟩
  let b : UnitPoint := ⟨t, ht.1.le, ht.2⟩
  simp_rw [fun z => kernel_val C z ha.1 x t ht]
  obtain ⟨e, f⟩ := lag_frequency ha.1 hd h x b
  refine ⟨e.mul ?_, ?_⟩
  · unfold density residualCore translatedTail exteriorNumerator pole
    fun_prop
  · rw [norm_mul]
    exact mul_le_mul f ((hb (w,b) ⟨hw, mem_univ _⟩).trans (le_abs_self _))
      (norm_nonneg _) (by positivity)

theorem kernel_solution {C k : ℂ} {a : ℝ} (ha : Regular C a) (hk : 0 < k.re) :
    ∃ M, KernelSolution (kernel C a k) M 1 := by
  obtain ⟨M, hm, e⟩ := local_bound ha hk
  refine ⟨M, solve_kernel _ _ hm (row_cont ha hk) ?_
    (fun x t ht => (e.self_of_nhds.2 x t ht).2) ?_⟩
  · intro t ht
    simp_rw [fun x => kernel_val C k ha.1 x t ht]
    exact Continuous.mul (continuous_iff_continuousAt.mpr fun x =>
      lag_cont ha.1 hk id (fun _ => ⟨t, ht.1.le, ht.2⟩) x continuousAt_id continuousAt_const
        (.inr ht.1)) continuous_const
  · intro x t ht
    have h : t ∈ Ioc (0 : ℝ) 1 := ⟨x.property.1.trans_lt ht.1, ht.2⟩
    rw [kernel_val C k ha.1 x t h]
    exact mul_eq_zero_of_left (lag_zero _ ha.1 _ _ ht.1) _

def Action (C : ℂ) (a : ℝ) (k : ℂ) (T : RayOp) : Prop :=
  ∀ f x, T f x = ∫ t in (0 : ℝ)..x.val, kernel C a k x t * IccExtend zero_le_one f t

theorem operators {C : ℂ} {a : ℝ} (ha : Regular C a) :
    ∃ T : ℂ → RayOp, ∀ k : ℂ, 0 < k.re → Action C a k (T k) ∧
      AnalyticAt ℂ T k ∧ AnalyticAt ℂ (resolved T) k ∧
      resolved T k = 1 + T k (resolved T k) := by
  have choose (k : ℂ) : ∃ S : RayOp, 0 < k.re → Action C a k S ∧
      AnalyticAt ℂ (fun R : RayOp => Ring.inverse (1 - R) (1 : TailData)) S ∧
      Ring.inverse (1 - S) (1 : TailData) = 1 + S (Ring.inverse (1 - S) (1 : TailData)) := by
    by_cases hk : 0 < k.re
    · obtain ⟨_, S, _, act, an, sol, _⟩ := kernel_solution ha hk
      refine ⟨S, fun _ => ⟨act, an, ?_⟩⟩
      ext x
      rw [ContinuousMap.add_apply, act]
      exact (sol _).mpr rfl x
    exact ⟨0, fun h => (hk h).elim⟩
  choose T ht using choose
  refine ⟨T, fun k hk => ?_⟩
  obtain ⟨M, hm, h⟩ := local_bound ha hk
  have an : AnalyticAt ℂ T k := by
    apply analytic_operator hm
    filter_upwards [eventually_eventually_nhds.mpr h] with κ hκ f x
    obtain ⟨r, hr, hs⟩ := Metric.eventually_nhds_iff.mp hκ
    let F := fun w t => kernel C a w x t * IccExtend zero_le_one f t
    have eq : (fun w => T w f x) =ᶠ[𝓝 κ] fun w => ∫ t in Ioc (0 : ℝ) x.val, F w t := by
      filter_upwards [hκ] with w hw
      rw [(ht w hw.1).1 f x, intervalIntegral.integral_of_le x.property.1]
    have b : IntegrableOn (fun _ => M * ‖f‖) (Ioc (0 : ℝ) x.val) :=
      integrableOn_const (by simp)
    have he : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) x.val), ∀ w ∈ ball κ r,
        DifferentiableAt ℂ (fun z => F z t) w ∧ ‖F w t‖ ≤ M * ‖f‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht w hw
      have ht' : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans x.property.2⟩
      obtain ⟨d, l⟩ := (hs hw).2 x t ht'
      refine ⟨d.mul_const _, ?_⟩
      unfold F
      rw [norm_mul, IccExtend_of_mem _ _ (Ioc_subset_Icc_self ht')]
      exact mul_le_mul l (f.norm_coe_le_norm _) (norm_nonneg _) hm
    constructor
    · apply DifferentiableAt.congr_of_eventuallyEq _ eq
      apply integral_diff hr b _ he
      intro w hw
      exact ((row_cont ha (hs hw).1 x).mul
        (continuous_IccExtend_iff.mpr f.continuous)).aestronglyMeasurable
    · have ev := eq.self_of_nhds
      dsimp only at ev
      rw [ev]
      refine (norm_integral_le_of_norm_le b
        (he.mono fun _ ht => (ht κ (mem_ball_self hr)).2)).trans ?_
      rw [setIntegral_const, Real.volume_real_Ioc_of_le x.property.1, sub_zero, smul_eq_mul]
      exact mul_le_of_le_one_left (by positivity) x.property.2
  exact ⟨(ht k hk).1, an, (ht k hk).2.1.fun_comp an, (ht k hk).2.2⟩

def weight (k : ℂ) (y : ℝ) := unscaledCarrier k y ^ 2

private theorem weight_ne (k : ℂ) (y : ℝ) : weight k y ≠ 0 :=
  pow_ne_zero _ (Complex.exp_ne_zero _)

private def prim (k : ℂ) (a y : ℝ) := ∫ v in a..y, (weight k v)⁻¹

private theorem inverse_cont (k : ℂ) : ContinuousOn (fun v => (weight k v)⁻¹) (Ioi 0) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.inv₀ _ (weight_ne k x)
  unfold weight unscaledCarrier
  fun_prop (disch := exact (show 0 < x from hx).ne')

private theorem prim_deriv (k : ℂ) {a y : ℝ} (ha : 0 < a) (hy : a < y) :
    HasDerivAt (prim k a) (weight k y)⁻¹ y := by
  have hc := inverse_cont k
  have hp := ha.trans hy
  exact intervalIntegral.integral_hasDerivAt_right
    (ContinuousOn.intervalIntegrable_of_Icc hy.le (hc.mono fun _ h => ha.trans_le h.1))
    (hc.stronglyMeasurableAtFilter isOpen_Ioi y hp) (hc.continuousAt (Ioi_mem_nhds hp))

private theorem factor (k : ℂ) {a y s : ℝ} (ha : 0 < a) (hy : a < y) (hs : y ≤ s) :
    (∫ v in y..s, Complex.exp ((-2 : ℂ) * k * (s - v : ℝ) -
      (4/3) * k * Real.log (s / v))) = weight k s * (prim k a s - prim k a y) := by
  have hp := ha.trans hy
  have hsp := hp.trans_le hs
  have hi {u v : ℝ} (hu : 0 < u) (hv : u ≤ v) :
      IntervalIntegrable (fun t => (weight k t)⁻¹) volume u v :=
    ContinuousOn.intervalIntegrable_of_Icc hv ((inverse_cont k).mono fun _ h => hu.trans_le h.1)
  unfold prim
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi ha hy.le) (hi hp hs),
    add_sub_cancel_left, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le hs] at hv
  dsimp only
  unfold weight unscaledCarrier whittakerShift
  rw [Real.log_div hsp.ne' (hp.trans_le hv.1).ne', sq, sq, ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.exp_neg, ← Complex.exp_add]
  push_cast
  congr 1
  ring

def flux (C k : ℂ) (u : ℝ → ℂ) (y : ℝ) :=
  weight k y * unscaledResidual C k y * u y

private theorem radial_data {C k : ℂ} {a : ℝ} (ha : Regular C a) (hk : 0 < k.re)
    (f : TailData) (hf : ∀ x, f x = 1 + ∫ t in (0 : ℝ)..x.val,
      kernel C a k x t * IccExtend zero_le_one f t) :
    let u := fun y => IccExtend zero_le_one f (a / y)
    Tendsto u atTop (𝓝 1) ∧ ∀ y > a, IntegrableOn (flux C k u) (Ici y) ∧
      HasDerivAt u (-(∫ s in Ici y, flux C k u s) / weight k y) y ∧
      HasDerivAt (fun z => weight k z * deriv u z) (flux C k u y) y := by
  intro u
  have pos := ha.1
  let F := IccExtend zero_le_one f
  have hc : Continuous F := continuous_IccExtend_iff.mpr f.continuous
  have lim : Tendsto u atTop (𝓝 1) := by
    have h₀ : F 0 = 1 := by
      unfold F
      rw [IccExtend_of_mem _ _ (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩), hf]
      simp
    rw [← h₀]
    exact hc.continuousAt.tendsto.comp (tendsto_const_nhds.div_atTop tendsto_id)
  have cont : ContinuousOn (flux C k u) (Ioi a) := by
    intro x hx
    have hp := pos.trans (show a < x from hx)
    have hn := Complex.ofReal_ne_zero.mpr hp.ne'
    have pn (d : ℂ) (hd : ‖d‖ < a) : 1 + d * (1 / (x : ℂ)) ≠ 0 := by
      intro e
      have de : d = -(x : ℂ) := by field_simp at e; linear_combination e
      rw [de, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp] at hd
      exact hd.not_ge (le_of_lt hx)
    apply ContinuousAt.continuousWithinAt
    have cu : ContinuousAt u x := hc.continuousAt.comp
      (continuousAt_const.div continuousAt_id hp.ne')
    unfold flux weight unscaledCarrier unscaledResidual residualCore translatedTail
      exteriorNumerator pole
    fun_prop (disch := first
      | exact hp.ne' | exact hn | exact pow_ne_zero _ hn
      | exact pn _ ha.2.1 | exact pn _ ha.2.2.1 | exact pn _ ha.2.2.2)
  have aux := split_tail (prim k a) (flux C k u) u a (by
    intro y hy
    rw [(prim_deriv k pos hy).deriv]
    exact ⟨prim_deriv k pos hy, inv_ne_zero (weight_ne k y)⟩) cont (by
      intro y hy
      have hp := pos.trans hy
      have hx := div_pos pos hp
      let x : UnitPoint := ⟨a / y, hx.le, (div_le_one hp).mpr hy.le⟩
      have he := invert_tail pos hy.le (fun s => (prim k a s - prim k a y) * flux C k u s)
        (fun t => kernel C a k x t * F t) ((row_cont ha hk x).mul hc) (by
          intro t ht
          let b : UnitPoint := ⟨t, ht.1.le, ht.2.trans x.property.2⟩
          have hinv : a / x.val = y := by simp [x, pos.ne']
          have hi : u (a / t) = F t := by simp [u, F, pos.ne']
          have le : y ≤ a / t := (le_div_iff₀ ht.1).mpr (by
            rw [mul_comm]; exact (le_div_iff₀ hp).mp ht.2)
          rw [kernel, IccExtend_of_mem _ _ b.property, ite_eq_right hx.ne',
            lag_eq _ pos x b ht.1 ht.2, density_eq C k pos b ht.1, hinv]
          dsimp only [b, flux]
          rw [factor k pos hy le, hi]
          ring)
      refine ⟨he.1, ?_⟩
      rw [he.2]
      change IccExtend zero_le_one f x.val = _
      rw [IccExtend_of_mem _ _ x.property]
      exact hf x)
  have hd (y : ℝ) (hy : a < y) :
      HasDerivAt u (-(∫ s in Ici y, flux C k u s) / weight k y) y := by
    rw [div_eq_mul_inv, neg_mul, mul_comm, ← neg_mul, ← (prim_deriv k pos hy).deriv]
    exact (aux y hy).2.1
  refine ⟨lim, fun y hy => ⟨(aux y hy).1, hd y hy, ?_⟩⟩
  apply (aux y hy).2.2.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hy] with z hz
  rw [(hd z hz).deriv, mul_div_cancel₀ _ (weight_ne k z)]

private theorem weight_bound {y d : ℝ} {k : ℂ} (hy : 1 ≤ y) (hd : 0 < d) (hk : d ≤ k.re) :
    ‖weight k y‖ ≤ Real.exp (-d * y) := by
  unfold weight unscaledCarrier whittakerShift
  rw [sq, ← Complex.exp_add, Complex.norm_exp, Real.exp_le_exp]
  norm_num [Complex.mul_re, Complex.mul_im]
  nlinarith [mul_nonneg (hd.le.trans hk) (Real.log_nonneg hy)]

private theorem flux_analytic {C k : ℂ} {a : ℝ} (ha : Regular C a) (h₁ : 1 ≤ a)
    (hk : 0 < k.re) (g : ℂ → TailData) (hg : AnalyticAt ℂ g k)
    (hint : ∀ᶠ w in 𝓝 k, IntegrableOn (flux C w (rayValue a (g w))) (Ici a)) :
    AnalyticAt ℂ (fun w => ∫ y in Ici a, flux C w (rayValue a (g w)) y) k := by
  have pos := ha.1
  let d := k.re / 2
  have hd : 0 < d := half_pos hk
  have reg : Regular C a := ha
  obtain ⟨M, hM⟩ := ((isCompact_closedBall k 1).prod
    (isCompact_univ (X := UnitPoint))).exists_bound_of_continuousOn
      (density_cont reg).continuousOn
  let N := ‖g k‖ + 1
  let B := fun y => Real.exp (-d * y) * (|M| / a) * N
  have hb : IntegrableOn B (Ici a) := by
    apply (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
    exact ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hd) a).mul_const _).mul_const _
  have e : ∀ᶠ w in 𝓝 k, ∀ y ≥ a,
      DifferentiableAt ℂ (fun z => flux C z (rayValue a (g z)) y) w ∧
      ‖flux C w (rayValue a (g w)) y‖ ≤ B y := by
    filter_upwards [closedBall_mem_nhds k (by norm_num : (0 : ℝ) < 1),
      Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (half_lt_self hk)),
      hg.eventually_analyticAt, hg.continuousAt.norm.eventually
        (gt_mem_nhds (show ‖g k‖ < N by unfold N; linarith))] with w hw h dw hn y hy
    have yp := pos.trans_le hy
    let t : UnitPoint := ⟨a / y, (div_pos pos yp).le, (div_le_one yp).mpr hy⟩
    have ht : 0 < t.val := div_pos pos yp
    have b := (hM (w,t) ⟨hw, mem_univ _⟩).trans (le_abs_self _)
    change ‖density C a w t‖ ≤ |M| at b
    have res : ‖unscaledResidual C w y‖ ≤ |M| / a := by
      rw [density_eq C w pos t ht, show a / t.val = y by simp [t, pos.ne'],
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at b
      apply (le_div_iff₀ pos).mpr
      exact (mul_le_mul_of_nonneg_left (le_div_iff₀ (sq_pos_of_pos ht) |>.mpr
        (mul_le_of_le_one_right pos.le (pow_le_one₀ t.property.1 t.property.2)))
        (norm_nonneg _)).trans b
    have mem : a / 2 / y ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one yp).mpr (by linarith)⟩
    let L : TailData →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ ⟨_, mem⟩
    have du : DifferentiableAt ℂ (fun z => rayValue a (g z) y) w := by
      simp only [rayValue, IccExtend_of_mem zero_le_one _ mem]
      exact (L.analyticAt (g w)).differentiableAt.comp w dw.differentiableAt
    have bu : ‖rayValue a (g w) y‖ ≤ N := by
      rw [rayValue, IccExtend_of_mem _ _ mem]
      exact ((g w).norm_coe_le_norm _).trans hn.le
    refine ⟨?_, ?_⟩
    · unfold flux weight unscaledCarrier whittakerShift unscaledResidual residualCore
      fun_prop
    · unfold flux B
      rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul (weight_bound (h₁.trans hy) hd h.le) res
        (norm_nonneg _) (by positivity)) bu (norm_nonneg _) (by positivity)
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [eventually_eventually_nhds.mpr (hint.and e)] with w hw
  obtain ⟨r, hr, hs⟩ := Metric.eventually_nhds_iff.mp hw
  refine integral_diff hr hb (fun _ hz => (hs hz).1.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy z hz
  exact (hs hz).2 y hy

theorem outgoing (C : ℂ) :
    ∀ᶠ r : ℝ in atTop, ∃ u : ℂ → ℝ → ℂ, ∀ k : ℂ, 0 < k.re →
      NormalizedRay C k r (u k) ∧ AnalyticAt ℂ (fun z => u z r) k ∧
      AnalyticAt ℂ (fun z => deriv (u z) r) k ∧
      Tendsto (fun x => weight k x * deriv (u k) x) atTop (𝓝 0) := by
  filter_upwards [large_radius C, eventually_gt_atTop 1] with r ha h₁
  have hr : 0 < r := by linarith
  have reg : Regular C r := by
    obtain ⟨_, p, q, s⟩ := ha
    exact ⟨hr, by linarith, by linarith, by linarith⟩
  obtain ⟨T, ht⟩ := operators ha
  let u := fun k => rayValue r (resolved T k)
  have data (k : ℂ) (hk : 0 < k.re) :
      Tendsto (u k) atTop (𝓝 1) ∧ ∀ y > r / 2, IntegrableOn (flux C k (u k)) (Ici y) ∧
        HasDerivAt (u k) (-(∫ s in Ici y, flux C k (u k) s) / weight k y) y ∧
        HasDerivAt (fun z => weight k z * deriv (u k) z) (flux C k (u k) y) y := by
    obtain ⟨act, _, _, fix⟩ := ht k hk
    apply radial_data ha hk (resolved T k)
    intro x
    have e := congrArg (fun w : TailData => w x) fix
    rw [ContinuousMap.add_apply, ContinuousMap.one_apply, act _ x] at e
    exact e
  refine ⟨u, fun k hk => ?_⟩
  have d := data k hk
  have an := (ht k hk).2.2.1
  refine ⟨⟨d.1, fun x hx => ⟨(d.2 x hx).2.1.differentiableAt, (d.2 x hx).2.2⟩⟩, ?_, ?_, ?_⟩
  · have mem : r/2/r ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hr).mpr (half_lt_self hr).le⟩
    simp only [u, rayValue, IccExtend_of_mem zero_le_one _ mem]
    exact ((ContinuousMap.evalCLM ℂ (M := ℂ) ⟨_, mem⟩).analyticAt _).comp an
  · have pos : ∀ᶠ w : ℂ in 𝓝 k, 0 < w.re :=
      Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hk)
    have h := flux_analytic reg h₁.le hk _ an
      (pos.mono fun w hw => ((data w hw).2 r (half_lt_self hr)).1)
    have hw : AnalyticAt ℂ (fun w => weight w r) k := by
      unfold weight unscaledCarrier whittakerShift
      fun_prop
    apply (h.neg.div hw (weight_ne k r)).congr
    filter_upwards [pos] with w hpos
    exact ((data w hpos).2 r (half_lt_self hr)).2.1.deriv.symm
  · have h : Tendsto (fun x => ∫ s in Ici x, flux C k (u k) s) atTop (𝓝 0) :=
      tendsto_integral_Ici_zero tendsto_id
    have e := h.neg
    rw [neg_zero] at e
    apply e.congr'
    filter_upwards [eventually_gt_atTop (r / 2)] with x hx
    rw [(d.2 x hx).2.1.deriv, mul_div_cancel₀ _ (weight_ne k x)]

theorem normalized_unique {a : ℝ} {A B u v p q : ℝ → ℂ}
    (ha : ContinuousOn A (Ioi a)) (hb : ContinuousOn B (Ioi a))
    (du : ∀ t > a, HasDerivAt u (A t * p t) t ∧ HasDerivAt p (B t * u t) t)
    (dv : ∀ t > a, HasDerivAt v (A t * q t) t ∧ HasDerivAt q (B t * v t) t)
    (hu : Tendsto u atTop (𝓝 1)) (hv : Tendsto v atTop (𝓝 1))
    (hp : Tendsto p atTop (𝓝 0)) (hq : Tendsto q atTop (𝓝 0))
    {x : ℝ} (hx : a < x) : u x = v x := by
  let W := fun t => u t * q t - p t * v t
  have dw (t : ℝ) (ht : a < t) : HasDerivAt W 0 t := by
    convert (((du t ht).1.mul (dv t ht).2).sub ((du t ht).2.mul (dv t ht).1)) using 1
    ring
  have lim : Tendsto W atTop (𝓝 0) := by
    simpa using (hu.mul hq).sub (hp.mul hv)
  have zero : W x = 0 := by
    apply tendsto_nhds_unique _ lim
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop a] with t ht
    exact isOpen_Ioi.is_const_of_deriv_eq_zero (f := W) isPreconnected_Ioi
      (fun y hy => (dw y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (dw y hy).deriv) hx ht
  by_contra he
  let c := u x / (u x - v x)
  let d := -v x / (u x - v x)
  let g := fun t => c * v t + d * u t
  let j := fun t => c * q t + d * p t
  have nz := sub_ne_zero.mpr he
  have hg : Tendsto g atTop (𝓝 1) := by
    have e := (hv.const_mul c).add (hu.const_mul d)
    rw [mul_one, mul_one, show c + d = 1 by unfold c d; field_simp; ring] at e
    exact e
  have hd (t : ℝ) (ht : a < t) :
      HasDerivAt g (A t * j t) t ∧ HasDerivAt j (B t * g t) t := by
    constructor
    · convert ((dv t ht).1.const_mul c).add ((du t ht).1.const_mul d) using 1
      unfold j
      ring
    · convert ((dv t ht).2.const_mul c).add ((du t ht).2.const_mul d) using 1
      unfold g
      ring
  apply flux_pair_ne A B g j ha hb hd hg hx
  apply Prod.ext
  · change c * v x + d * u x = 0
    unfold c d
    ring
  · change c * q x + d * p x = 0
    unfold c d
    unfold W at zero
    field_simp
    linear_combination zero


theorem common_tail {C k : ℂ} {r s : ℝ} {u v : ℝ → ℂ} (ha : Regular C (r / 2))
    (hu : NormalizedRay C k r u) (hv : NormalizedRay C k s v)
    (hp : Tendsto (fun t => weight k t * deriv u t) atTop (𝓝 0))
    (hq : Tendsto (fun t => weight k t * deriv v t) atTop (𝓝 0))
    {x : ℝ} (hx : max (r / 2) (s / 2) < x) : u x = v x := by
  let a := r / 2
  have pos : 0 < a := ha.1
  let B := fun t => weight k t * unscaledResidual C k t
  have hb : ContinuousOn B (Ioi a) := by
    unfold B
    intro x hx
    have hp := pos.trans (show a < x from hx)
    have hn := Complex.ofReal_ne_zero.mpr hp.ne'
    have pn (d : ℂ) (hd : ‖d‖ < a) : 1 + d * (1 / (x : ℂ)) ≠ 0 := by
      intro e
      have de : d = -(x : ℂ) := by field_simp at e; linear_combination e
      rw [de, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp] at hd
      exact hd.not_ge (le_of_lt hx)
    apply ContinuousAt.continuousWithinAt
    unfold weight unscaledCarrier unscaledResidual residualCore translatedTail
      exteriorNumerator pole
    fun_prop (disch := first
      | exact hp.ne' | exact hn | exact pow_ne_zero _ hn
      | exact pn _ ha.2.1 | exact pn _ ha.2.2.1 | exact pn _ ha.2.2.2)
  have hd {b : ℝ} {w : ℝ → ℂ} (h : NormalizedRay C k b w) :
      ∀ t > b / 2, HasDerivAt w ((weight k t)⁻¹ * (weight k t * deriv w t)) t ∧
        HasDerivAt (fun y => weight k y * deriv w y) (B t * w t) t := by
    intro t ht
    rw [inv_mul_cancel_left₀ (weight_ne k t)]
    exact ⟨(h.2 t ht).1.hasDerivAt, (h.2 t ht).2⟩
  exact normalized_unique ((inverse_cont k).mono
    (Ioi_subset_Ioi (pos.le.trans (le_max_left _ _))))
    (hb.mono (Ioi_subset_Ioi (le_max_left _ _)))
    (fun t ht => hd hu t (lt_of_le_of_lt (le_max_left _ _) ht))
    (fun t ht => hd hv t (lt_of_le_of_lt (le_max_right _ _) ht)) hu.1 hv.1 hp hq hx

end
end GororobaMath.Cataldo.Physical

namespace GororobaMath.Cataldo.Physical

theorem unscaled_ray (C : ℂ) {a : ℝ} (ha : 0 < a) (S : ℂ → RayOp) :
    ∀ᶠ r : ℝ in atTop, ∃ u : ℂ → ℝ → ℂ,
      (∀ k : ℂ, 0 < k.re → NormalizedRay C k r (u k) ∧
        AnalyticAt ℂ (fun z => u z r) k ∧ AnalyticAt ℂ (fun z => deriv (u z) r) k) ∧
      ∀ᶠ k : ℝ in 𝓝[>] 0, RowAction C (physicalShift C) (a / 2) k (S k) →
        IsUnit (1 - S k) → ∀ x ≥ a / k,
          let v := rayValue a (resolved S k)
          u k x = v (k * x) ∧ deriv (u k) x = (k : ℂ) * deriv v (k * x) := by
  filter_upwards [outgoing C, large_radius C] with r out reg
  obtain ⟨u, hu⟩ := out
  refine ⟨u, fun k hk => ⟨(hu k hk).1, (hu k hk).2.1, (hu k hk).2.2.1⟩, ?_⟩
  have hr := reg.1
  filter_upwards [positive_overlap C ha S, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos ha hr))] with k overlap hk small
  intro act unit x hx v
  have pos : 0 < k := hk
  have h := hu k (by simpa using pos)
  obtain ⟨ray, lim, data⟩ := overlap act unit
  have cut : r / 2 < a / k := (lt_div_iff₀ pos).mpr ((lt_div_iff₀' hr).mp small)
  have bound := (max_lt cut (half_lt_self (div_pos ha pos))).trans_le hx
  have eq : u k =ᶠ[𝓝 x] fun t => v (k * t) := by
    filter_upwards [lt_mem_nhds bound] with t ht
    exact common_tail reg h.1 ray h.2.2.2 lim ht
  exact ⟨eq.eq_of_nhds, eq.deriv_eq.trans (data x hx).1⟩

theorem transport_match {a b : ℝ} {u p v q V : ℝ → ℂ} (hab : a ≤ b)
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (p t) t ∧ HasDerivAt p (V t * u t) t)
    (hv : ∀ t ∈ Icc a b, HasDerivAt v (q t) t ∧ HasDerivAt q (V t * v t) t)
    (hb : u b * q b = p b * v b) : u a * q a = p a * v a := by
  let W := fun x => u x * q x - p x * v x
  have h (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt W 0 t := by
    convert ((hu t ht).1.mul (hv t ht).2).sub ((hu t ht).2.mul (hv t ht).1) using 1
    ring
  rcases hab.eq_or_lt with e | lt
  · exact e.symm ▸ hb
  have e := (convex_Icc a b).is_const_of_fderivWithin_eq_zero
    (f := W) (fun t ht => (h t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(h t ht).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc lt t ht)]
      simp)
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  exact sub_eq_zero.mp (e.trans (sub_eq_zero.mpr hb))

noncomputable def rotated (k : ℝ) : ℂ := Complex.I * (k / (Real.sqrt 3 : ℝ) : ℝ)

theorem rotated_square (k : ℝ) : rotated k ^ 2 = ((-(k ^ 2 / 3) : ℝ) : ℂ) := by
  rw [rotated, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Complex.ofReal_neg, neg_one_mul]

theorem rotated_phase {ν μ : ℝ → ℝ} {R : ℝ → ℂ} {γ : ℝ}
    (hR : Tendsto (fun k => 2 * R k) (𝓝[>] 0) (𝓝 (γ : ℂ)))
    (he : ∀ᶠ k : ℝ in 𝓝[>] 0, ((ν k - μ k : ℝ) : ℂ) = rotated k ^ 2 * R k) :
    Tendsto (fun k => carrierLog ν μ k / logScale k) (𝓝[>] 0) (𝓝 (-γ / 3)) := by
  apply physical_phase
  have h := (Complex.continuous_re.tendsto _).comp hR
  rw [Complex.ofReal_re] at h
  apply h.congr'
  filter_upwards [he, self_mem_nhdsWithin] with k e hk
  rw [rotated_square] at e
  have eq := congrArg Complex.re e
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at eq
  have pos : 0 < k := hk
  simp only [Function.comp_apply, two_mul, Complex.add_re, eq]
  field_simp
  ring


noncomputable def normalization (μ ρ : ℂ) (H D G E : Bidisk) (a : ℝ) (S : ℂ → RayOp) (k : ℂ) :=
  Complex.exp (whittakerShift k * Complex.log k) *
    (signedMinor μ ρ H D a S k / signedWronskian μ ρ H D G E a k)

open Complex in
theorem moving_window {C μ : ℝ} (lo : 327 / 100 ≤ C) (hi : C ≤ 105 / 32)
    (hm : 2 < μ) (eq : μ ^ 2 = 6 + (C - 4) ^ 2 / 64) :
    ∀ᶠ ρ : ℂ in 𝓝[≠] 0, ∃ u H D G E : Bidisk, ∃ R : ℂ → ℂ,
      ContinuousAt R 0 ∧ R 0 = D (2, 2) / ρ^4 ∧
      (let b := -121 / 9 + 2 * C / 9 - C ^ 2 / 32
       let c := 2014 / 81 - 43 * C / 216 + 3 * C ^ 2 / 64
       2 * R 0 = ((-c / (2 * μ * (μ ^ 2 - 1)) - 2 * (4/3) * b / (μ * (4 * μ ^ 2 - 1)) +
        3 * b ^ 2 / (2 * μ * (μ ^ 2 - 1) * (4 * μ ^ 2 - 1)) : ℝ) : ℂ)) ∧
      PhysicalSeries C ρ u ∧ ColumnAt (2*μ) u H D ∧ ColumnAt (-(2*μ)) u G E ∧
      SelectedColumn (2*μ) C ρ H D ∧ SelectedColumn (-(2*μ)) C ρ G E ∧
      ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ S : ℂ → RayOp,
        AnalyticAt ℂ (fun k => signedMinor μ ρ H D a S k / signedWronskian μ ρ H D G E a k) 0 ∧
        AnalyticAt ℂ (connectionRatio μ ρ H D G E a S) 0 ∧
        connectionRatio μ ρ H D G E a S 0 = 2 ^ (-2 * (μ : ℂ)) * Gamma (-↑μ) / Gamma μ ∧
        HasDerivAt (connectionRatio μ ρ H D G E a S)
          (whittakerRatio μ 0 * (2 / 3 * Real.pi * tan (Real.pi * (μ : ℂ)))) 0 ∧
        ∀ᶠ r : ℝ in atTop, ∃ w : ℂ → ℝ → ℂ,
          (∀ k : ℂ, 0 < k.re → NormalizedRay C k r (w k) ∧
            AnalyticAt ℂ (fun z => w z r) k ∧ AnalyticAt ℂ (fun z => deriv (w z) r) k) ∧
          (∀ᶠ k : ℂ in 𝓝 0,
            let p := ((r : ℂ)⁻¹ / ρ, k * r / ρ)
            normalization μ ρ H D G E a S k ≠ 0 ∧
            readSeries p D = k^2 * R k ∧ readSeries p D = -readSeries p E ∧
            ∃ A B : ℂ, HasDerivAt (logColumn (-(2*μ)) G E p) A 0 ∧
              HasDerivAt (logColumn (2*μ) H D p) B 0 ∧
              ∀ c : ℂ, (logColumn (-(2*μ)) G E p 0 + c * logColumn (2*μ) H D p 0,
                (r : ℂ)⁻¹ * (A + logColumn (-(2*μ)) G E p 0 / 2) +
                c * ((r : ℂ)⁻¹ * (B + logColumn (2*μ) H D p 0 / 2))) ≠ (0, 0)) ∧
          ∀ᶠ k : ℝ in 𝓝[>] 0,
            let l := signedColumn (-↑μ) ρ G E k
            let h := signedColumn μ ρ H D k
            let g := connectionRatio μ ρ H D G E a S k
            let F := fun t => unscaledCarrier k t * w k t
            ∃ b : ℂ, b = normalization μ ρ H D G E a S k ∧ b ≠ 0 ∧ F (a / k) = b * (l a + g * h a) ∧
              HasDerivAt F (b * k * (deriv l a + g * deriv h a)) (a / k) := by
  filter_upwards [shared_vectors lo hi hm eq] with ρ data
  obtain ⟨u,H,D,G,E,Q,T,R,cr,rz,coef,hu,hp,hn,posCol,negCol,win⟩ := data
  refine ⟨u,H,D,G,E,R,cr,rz,coef,hu,hp,hn,posCol,negCol,?_⟩
  filter_upwards [self_mem_nhdsWithin, win] with a ha fam
  obtain ⟨S, scale, an, val, slope, disk⟩ := fam
  refine ⟨S, scale, an, val, slope, ?_⟩
  filter_upwards [disk, unscaled_ray C ha S, eventually_gt_atTop 0] with r rad out hr
  obtain ⟨δ, hδ, sub⟩ := rad
  obtain ⟨w, hw, over⟩ := out
  refine ⟨w, hw, ?_, ?_⟩
  · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with k hk
    obtain ⟨_,_,_,_,_,wr,mi,_,d,e,_,l,j,ne⟩ := sub k (by simpa using hk)
    exact ⟨mul_ne_zero (exp_ne_zero _) (div_ne_zero mi wr), d,
      by rw [d, e, neg_neg], _, _, l, j, ne⟩
  have pos : 0 < a := ha
  filter_upwards [self_mem_nhdsWithin, over,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos pos hr))] with k hk hy small cut
  have kp : 0 < k := hk
  have d := sub k (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos kp]; exact small)
  obtain ⟨act, unit, _, _, _, _, _, ⟨b, eb, nb, val', slope'⟩, _⟩ := d
  have bound : r < a / k := (lt_div_iff₀ kp).mpr ((lt_div_iff₀' hr).mp cut)
  have h := hw k (by simpa using kp)
  have localRay : NormalizedRay C k (a / k) (w k) :=
    ⟨h.1.1, fun t ht => h.1.2 t (by linarith)⟩
  obtain ⟨valw, dw⟩ := hy act unit (a / k) le_rfl
  obtain ⟨ec, _, _, dragc⟩ := overlap_coefficients C kp (div_pos pos kp)
  have diff := restored_derivative (div_pos pos kp) localRay
  rw [dw, valw, ec, dragc, mul_div_cancel₀ _ kp.ne'] at diff
  rw [mul_div_cancel₀ _ kp.ne'] at valw ec
  refine ⟨conversion k * b, ?_, mul_ne_zero (exp_ne_zero _) nb, ?_, ?_⟩
  · rw [normalization, ← Complex.ofReal_log kp.le, ← eb]
    rfl
  · dsimp only
    rw [ec, valw, mul_assoc, val', mul_assoc]
  · convert diff using 1
    linear_combination -(conversion k * k) * slope'

open Complex in
theorem moving_match {C μ : ℝ} (lo : 327 / 100 ≤ C) (hi : C ≤ 105 / 32)
    (hm : 2 < μ) (eq : μ ^ 2 = 6 + (C - 4) ^ 2 / 64) :
    ∀ᶠ ρ : ℂ in 𝓝[≠] 0, ∃ u H D G E : Bidisk,
      PhysicalSeries C ρ u ∧ ColumnAt (2*μ) u H D ∧ ColumnAt (-(2*μ)) u G E ∧
      ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ S : ℂ → RayOp,
        AnalyticAt ℂ (connectionRatio μ ρ H D G E a S) 0 ∧
        connectionRatio μ ρ H D G E a S 0 = 2 ^ (-2 * (μ : ℂ)) * Gamma (-↑μ) / Gamma μ ∧
        HasDerivAt (connectionRatio μ ρ H D G E a S)
          (whittakerRatio μ 0 * (2 / 3 * Real.pi * tan (Real.pi * (μ : ℂ)))) 0 ∧
        ∀ᶠ r : ℝ in atTop, ∃ w : ℂ → ℝ → ℂ,
          (∀ k : ℂ, 0 < k.re → NormalizedRay C k r (w k) ∧
            AnalyticAt ℂ (fun z => w z r) k ∧ AnalyticAt ℂ (fun z => deriv (w z) r) k) ∧
          ∀ᶠ k : ℝ in 𝓝[>] 0,
            let l := signedColumn (-↑μ) ρ G E k
            let h := signedColumn μ ρ H D k
            let g := connectionRatio μ ρ H D G E a S k
            let F := fun t => unscaledCarrier k t * w k t
            ∃ b : ℂ, b ≠ 0 ∧ F (a / k) = b * (l a + g * h a) ∧
              HasDerivAt F (b * k * (deriv l a + g * deriv h a)) (a / k) := by
  filter_upwards [moving_window lo hi hm eq] with ρ data
  obtain ⟨u,H,D,G,E,_,_,_,_,hu,hp,hn,_,_,win⟩ := data
  refine ⟨u,H,D,G,E,hu,hp,hn,?_⟩
  filter_upwards [win] with a fam
  obtain ⟨S,_,an,val,ds,disk⟩ := fam
  refine ⟨S,an,val,ds,?_⟩
  filter_upwards [disk] with r out
  obtain ⟨w,hw,_,m⟩ := out
  refine ⟨w,hw,?_⟩
  filter_upwards [m] with k h
  obtain ⟨b,_,t⟩ := h
  exact ⟨b,t⟩

end GororobaMath.Cataldo.Physical
