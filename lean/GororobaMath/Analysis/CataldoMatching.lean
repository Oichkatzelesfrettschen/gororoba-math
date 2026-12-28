/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoHalfPlane

/-!
# Outgoing matching at fixed physical radius

The signed columns use the logarithm of κx on the open right half-plane.
The Wronskian transports their line of initial data without a quotient.
-/

@[expose] public section
open Complex Filter Topology Set Metric
namespace GororobaMath.Cataldo.Physical
noncomputable section

def restored (k : ℂ) (v : ℝ → ℂ) (x : ℝ) := unscaledCarrier k x * v x

def slope (k : ℂ) (v : ℝ → ℂ) (x : ℝ) :=
  unscaledCarrier k x * (deriv v x - (k + whittakerShift k / x) * v x)

private theorem potential (C k : ℂ) {x : ℂ} (hx : x ≠ 0)
    (h₀ : x + physicalShift C ≠ 0) (h₁ : x + physicalShift C + 1 ≠ 0)
    (h₂ : 3 * (x + physicalShift C) + 4 ≠ 0) :
    residualCore C (physicalShift C) k (1/x) / x^2 + (k + whittakerShift k / x)^2 +
      whittakerShift k / x^2 = radialPotential C (physicalShift C) k x := by
  let h := physicalShift C
  have hp : pole h (1/x) = x / (x+h) := by
    unfold pole
    rw [show 1 + h * (1/x) = (x+h)/x by field_simp, inv_div]
  unfold residualCore radialPotential whittakerShift
  dsimp only
  rw [translated_equation C h (1/x) 0 (x+h) (by simp [hx])
    (by field_simp) h₀ h₁ h₂, hp]
  simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero]
  unfold h
  generalize exteriorNumerator C 1 (x + physicalShift C) = N
  generalize ey : x + physicalShift C = y at h₀ h₁ h₂ ⊢
  rw [show physicalShift C = y - x by rw [← ey]; ring]
  generalize 3 * y + 4 = z at h₂ ⊢
  field_simp
  ring

theorem restored_system {C k : ℂ} {r x : ℝ} {v : ℝ → ℂ}
    (h : NormalizedRay C k r v) (hr : 0 < r) (hx : r ≤ x)
    (h₀ : (x : ℂ) + physicalShift C ≠ 0) (h₁ : (x : ℂ) + physicalShift C + 1 ≠ 0)
    (h₂ : 3 * ((x : ℂ) + physicalShift C) + 4 ≠ 0) :
    HasDerivAt (restored k v) (slope k v x) x ∧
    HasDerivAt (slope k v) (radialPotential C (physicalShift C) k x * restored k v x) x := by
  have xp := hr.trans_le hx
  have xn := ofReal_ne_zero.mpr xp.ne'
  have hv : NormalizedRay C k x v := ⟨h.1, fun t ht => h.2 t (by linarith)⟩
  have d := restored_derivative xp hv
  refine ⟨d, ?_⟩
  let c := unscaledCarrier k
  have nc (t : ℝ) : c t ≠ 0 := exp_ne_zero _
  have dc : HasDerivAt c (-(k + whittakerShift k / x) * c x) x := by
    have e := (((hasDerivAt_id' x).ofReal_comp.const_mul (-k)).sub
      ((Real.hasDerivAt_log xp.ne').ofReal_comp.const_mul (whittakerShift k))).cexp
    simp only [Pi.sub_apply, ofReal_one, ofReal_inv] at e
    convert e using 1 <;> try rfl
    unfold c unscaledCarrier
    ring
  have db := (((hasDerivAt_const x (whittakerShift k)).div
    (hasDerivAt_id' x).ofReal_comp xn).const_add k)
  have dp := (h.2 x ((half_lt_self hr).trans_le hx)).2
  have e := (dp.div dc (nc x)).sub (db.mul d)
  apply HasDerivAt.congr_of_eventuallyEq (f := fun t =>
    c t ^ 2 * deriv v t / c t - (k + whittakerShift k / t) * (c t * v t))
  · rw [← potential C k xn h₀ h₁ h₂]
    simp only [Pi.div_apply, ofReal_one] at e
    convert e using 1
    unfold restored unscaledResidual
    have cn := nc x
    unfold c at *
    field_simp
    ring
  · filter_upwards with t
    unfold slope c
    have cn := nc t
    unfold c at cn
    field_simp

def point (ρ k x : ℂ) := (x⁻¹ / ρ, k*x / ρ)

def base (ρ k : ℂ) := (k / ρ, 1 / ρ)

def branchLog (k x : ℂ) := log (k*x)

def mode (μ ρ : ℂ) (H D : Bidisk) (k x : ℂ) :=
  exp (branchLog k x / 2) * logColumn (2*μ) H D (base ρ k) (branchLog k x)

def modeSlope (μ ρ : ℂ) (H D Q : Bidisk) (k x : ℂ) :=
  exp (branchLog k x / 2) / x *
    (logSlope (2*μ) H D Q (base ρ k) (branchLog k x) +
      logColumn (2*μ) H D (base ρ k) (branchLog k x) / 2)

private theorem coordinates {ρ k x : ℂ} (hk : k ≠ 0) (hx : x ≠ 0) :
    orbit (base ρ k) (branchLog k x) = point ρ k x := by
  simp only [orbit, base, branchLog, exp_neg, exp_log (mul_ne_zero hk hx), point]
  ext1
  · rw [mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    field_simp
  · ring

theorem mode_eq {ρ k x : ℂ} (hk : k ≠ 0) (hx : x ≠ 0) (μ : ℂ) (H D : Bidisk) :
    mode μ ρ H D k x = signedColumn μ ρ H D k (k*x) := by
  have eq : k / (k*x*ρ) = x⁻¹ / ρ := by
    rw [← div_div, ← div_div, div_self hk, one_div]
  unfold mode logColumn along
  rw [coordinates hk hx]
  simp only [signedColumn, eq, point,
    cpow_def_of_ne_zero (mul_ne_zero hk hx), ← mul_assoc, ← exp_add, branchLog]
  congr 2
  ring


def Safe (C x : ℂ) :=
  x ≠ 0 ∧ x + physicalShift C ≠ 0 ∧ x + physicalShift C + 1 ≠ 0 ∧
    3 * (x + physicalShift C) + 4 ≠ 0

private theorem safe_tail (C : ℂ) : ∀ᶠ r : ℝ in atTop, ∀ x ≥ r, Safe C x := by
  filter_upwards [large_radius C] with r h x hx
  obtain ⟨hr,h₀,h₁,h₂⟩ := h
  have xp : 0 < x := by linarith
  have ne (d : ℂ) (hd : ‖d‖ < r / 2) : (x : ℂ) + d ≠ 0 := by
    intro e
    rw [show d = -(x : ℂ) by linear_combination e, norm_neg, norm_real,
      Real.norm_eq_abs, abs_of_pos xp] at hd
    linarith
  refine ⟨ofReal_ne_zero.mpr xp.ne', ne _ h₀, by rw [add_assoc]; exact ne _ h₁, ?_⟩
  intro e
  apply ne _ h₂
  linear_combination e / 3

def ModeData (C μ ρ : ℂ) (H D Q : Bidisk) (k x : ℂ) :=
  HasDerivAt (mode μ ρ H D k) (modeSlope μ ρ H D Q k x) x ∧
  HasDerivAt (modeSlope μ ρ H D Q k)
    (radialPotential C (physicalShift C) k x * mode μ ρ H D k x) x

theorem chart {C μ ρ : ℂ} {u H D : Bidisk} (hr : ρ ≠ 0)
    (hg : ∀ n : ℤ, (n : ℂ) + 2 * μ ≠ 0)
    (hi : μ ^ 2 = 6 + (C - 4) ^ 2 / 64) (hu : PhysicalSeries C ρ u)
    (hc : ColumnAt (2 * μ) u H D) :
    ∃ Q : Bidisk, ∀ᶠ q in 𝓝 (0 : ℂ × ℂ), ∀ k x : ℂ, Safe C x →
      k*x ∈ slitPlane → point ρ k x = q → ModeData C μ ρ H D Q k x := by
  obtain ⟨Q, h⟩ := radial_column hg (by linear_combination hi) hc hu
  refine ⟨Q, ?_⟩
  filter_upwards [h] with q hq k x safe cut eq
  obtain ⟨hx,h₀,h₁,h₂⟩ := safe
  have hk := left_ne_zero_of_mul (slitPlane_ne_zero cut)
  have d : HasDerivAt (branchLog k) x⁻¹ x := by
    convert ((hasDerivAt_id' x).const_mul k).clog cut using 1
    · rfl
    field_simp
  subst q
  exact hq (base ρ k) (branchLog k) x k hx h₀ h₁ h₂ d (coordinates hk hx)
    (mul_div_cancel₀ _ hr) (mul_div_cancel₀ _ hr)

private theorem slope_eq {μ ρ k x : ℂ} {H D Q : Bidisk}
    (hk : k ≠ 0) (hx : x ≠ 0)
    (hd : HasDerivAt (mode μ ρ H D k) (modeSlope μ ρ H D Q k x) x) :
    modeSlope μ ρ H D Q k x = k * deriv (signedColumn μ ρ H D k) (k*x) := by
  have hd' : HasDerivAt (mode μ ρ H D k) (modeSlope μ ρ H D Q k x) (k*x/k) := by
    rwa [mul_div_cancel_left₀ _ hk]
  have e := hd'.comp (k*x) ((hasDerivAt_id' (k*x)).div_const k)
  have d : HasDerivAt (signedColumn μ ρ H D k)
      (modeSlope μ ρ H D Q k x * (1 / k)) (k*x) := by
    apply e.congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds (mul_ne_zero hk hx)] with y hy
    simp only [Function.comp_apply, mode_eq hk (div_ne_zero hy hk), mul_div_cancel₀ _ hk]
  rw [d.deriv]
  field_simp

private theorem mode_analytic {k x ρ : ℂ} (μ : ℂ) (H D Q : Bidisk)
    (cut : k * x ∈ slitPlane) (ha : AnalyticAt ℂ readSeries (point ρ k x)) :
    AnalyticAt ℂ (fun z => mode μ ρ H D z x) k ∧
    AnalyticAt ℂ (fun z => modeSlope μ ρ H D Q z x) k := by
  have hl : AnalyticAt ℂ log (k*x) := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [isOpen_slitPlane.eventually_mem cut] with z hz using differentiableAt_log hz
  have bl : AnalyticAt ℂ (fun z => branchLog z x) k :=
    hl.comp (f := fun z => z*x) (analyticAt_id.mul analyticAt_const)
  have ev (u : Bidisk) :
      AnalyticAt ℂ (fun z => along (base ρ z) u (branchLog z x)) k := by
    have hp : AnalyticAt ℂ (fun z => point ρ z x) k :=
      analyticAt_const.prod ((analyticAt_id.mul analyticAt_const).div_const)
    apply (((ContinuousLinearMap.apply ℂ ℂ u).analyticAt _).comp
      (ha.comp (f := fun z => point ρ z x) hp)).congr
    obtain ⟨hk,hx⟩ := mul_ne_zero_iff.mp (slitPlane_ne_zero cut)
    filter_upwards [isOpen_ne.mem_nhds hk] with z hz
    simp only [along, coordinates hz hx, Function.comp_apply]
    rfl
  have nu := (analyticAt_const (v := 2*μ/2)).add (ev D)
  have ex := (nu.mul bl).cexp
  have amp := (analyticAt_const (v := (1 : ℂ))).add (ev H)
  have v := ex.mul amp
  have w := ex.mul ((nu.mul amp).add (ev Q))
  exact ⟨(bl.div_const.cexp).mul v, (bl.div_const.cexp.div_const).mul (w.add v.div_const)⟩

private theorem segment {ρ : ℂ} {P : ℂ × ℂ → Prop} (h : ∀ᶠ q in 𝓝 0, P q) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in atTop,
      (∀ k : ℝ, 0 < k → ∀ x ∈ Icc r (a / k), P (point ρ k x)) ∧
      ∀ᶠ k : ℂ in 𝓝 0, P (point ρ k r) := by
  obtain ⟨ε, hp, sub⟩ := Metric.eventually_nhds_iff.mp h
  have t : Tendsto (fun a : ℝ => (a : ℂ) / ρ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))).div_const ρ
  have inv : Tendsto (fun r : ℝ => (r : ℂ)⁻¹ / ρ) atTop (𝓝 0) := by
    simpa using (continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero (𝕜 := ℝ))).div_const ρ
  filter_upwards [t.eventually (Metric.ball_mem_nhds _ hp)] with a ha
  obtain ⟨R, hi⟩ := eventually_atTop.1 (inv.eventually (Metric.ball_mem_nhds _ hp))
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop R]
    with r hr big
  have pair (k : ℂ) (x : ℝ) (hx : r ≤ x) (hk : ‖k*x / ρ‖ < ε) :
      P (point ρ k x) := by
    apply sub
    rw [dist_zero_right, point, Prod.norm_def, max_lt_iff]
    exact ⟨by simpa [Metric.mem_ball] using hi x (big.trans hx), hk⟩
  constructor
  · intro k hk x hx
    apply pair k x hx.1
    simp only [dist_zero_right, norm_div, norm_real, Real.norm_eq_abs] at ha
    rw [norm_div, ← ofReal_mul, norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos hk (hr.trans_le hx.1))]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (((le_div_iff₀' hk).mp hx.2).trans (le_abs_self _)) (norm_nonneg ρ)) ha
  · have l : Tendsto (fun k : ℂ => k*r / ρ) (𝓝 0) (𝓝 0) := by
      simpa using ((show Tendsto (fun z : ℂ => z) (𝓝 0) (𝓝 0) from
        tendsto_id).mul_const (r : ℂ)).div_const ρ
    filter_upwards [l.eventually (Metric.ball_mem_nhds _ hp)] with k hk
    exact pair _ r le_rfl (by simpa [Metric.mem_ball] using hk)


def halfDisk (δ : ℝ) := {k : ℂ | 0 < k.re ∧ ‖k‖ < δ}

theorem extend_interval {δ : ℝ} (hd : 0 < δ) {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (halfDisk δ)) (hg : AnalyticOnNhd ℂ g (halfDisk δ))
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, f t = g t) : EqOn f g (halfDisk δ) := by
  have hc : Convex ℝ (halfDisk δ) := by
    have e : halfDisk δ = {z : ℂ | 0 < reCLM z} ∩ ball 0 δ := by
      ext z
      simp [halfDisk]
    rw [e]
    exact (convex_halfSpace_gt reCLM.isLinear 0).inter (convex_ball _ _)
  obtain ⟨t, ht, hδ, near⟩ := (show ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 < t ∧ t < δ ∧ ∀ᶠ y : ℝ in 𝓝 t, f y = g y from by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd),
      eventually_eventually_nhdsWithin.mpr h] with t ht hδ e
    exact ⟨ht, hδ, by rwa [nhdsWithin_eq_nhds.mpr (isOpen_Ioi.mem_nhds ht)] at e⟩).exists
  have mem : (t : ℂ) ∈ halfDisk δ :=
    ⟨ht, by simpa [norm_real, Real.norm_eq_abs, abs_of_pos ht] using hδ⟩
  apply hf.eqOn_of_preconnected_of_frequently_eq hg hc.isPreconnected mem
  have lim : Tendsto (fun y : ℝ => (y : ℂ)) (𝓝[>] t) (𝓝[≠] (t : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨continuous_ofReal.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact ofReal_injective.ne (ne_of_gt hy)
  exact lim.frequently ((near.filter_mono nhdsWithin_le_nhds).frequently)

def leftData (μ ρ : ℂ) (H D G E : Bidisk) (g : ℂ → ℂ) (k x : ℂ) :=
  mode (-μ) ρ G E k x + g k * mode μ ρ H D k x

def rightData (μ ρ : ℂ) (H D G E Q T : Bidisk) (g : ℂ → ℂ) (k x : ℂ) :=
  modeSlope (-μ) ρ G E T k x + g k * modeSlope μ ρ H D Q k x

theorem transport_pair {a b : ℝ} {u p f q V : ℝ → ℂ} (hab : a ≤ b)
    (hc : ContinuousOn V (Icc a b))
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (p t) t ∧ HasDerivAt p (V t * u t) t)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (q t) t ∧ HasDerivAt q (V t * f t) t)
    (hb : (u b, p b) = (f b, q b)) : u a = f a ∧ p a = q a := by
  obtain ⟨K, hk⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_const (c := (1 : ℂ))).prodMk hc)
  let L : NNReal := ⟨K, (norm_nonneg _).trans (hk a ⟨le_rfl, hab⟩)⟩
  let v := fun t (z : ℂ × ℂ) => ((1 : ℂ) * z.2, V t * z.1)
  have lip (t : ℝ) (ht : t ∈ Ioc a b) : LipschitzOnWith L (v t) univ := by
    have h := hk t ⟨ht.1.le, ht.2⟩
    rw [Prod.norm_def, max_le_iff] at h
    apply LipschitzWith.lipschitzOnWith
    apply LipschitzWith.of_dist_le_mul
    intro z w
    rw [dist_eq_norm, dist_eq_norm, Prod.norm_def, Prod.norm_def]
    simp only [v, Prod.fst_sub, Prod.snd_sub, ← mul_sub, norm_mul]
    exact max_le (mul_le_mul h.1 (le_max_right _ _) (norm_nonneg _) L.val_nonneg)
      (mul_le_mul h.2 (le_max_left _ _) (norm_nonneg _) L.val_nonneg)
  have pair (F P : ℝ → ℂ)
      (h : ∀ t ∈ Icc a b, HasDerivAt F (P t) t ∧ HasDerivAt P (V t * F t) t)
      (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun x => (F x, P x)) (v t (F t, P t)) t := by
    simp only [v, one_mul]
    exact (h t ht).1.prodMk (h t ht).2
  have e := ODE_solution_unique_of_mem_Icc_left
    (f := fun x => (u x, p x)) (g := fun x => (f x, q x)) lip
    (fun t h => (pair u p hu t h).continuousAt.continuousWithinAt)
    (fun t h => (pair u p hu t ⟨h.1.le,h.2⟩).hasDerivWithinAt) (fun _ _ => mem_univ _)
    (fun t h => (pair f q hf t h).continuousAt.continuousWithinAt)
    (fun t h => (pair f q hf t ⟨h.1.le,h.2⟩).hasDerivWithinAt) (fun _ _ => mem_univ _) hb
  exact Prod.mk.inj (e (left_mem_Icc.mpr hab))

theorem fixed_pair {C μ ρ : ℂ} {H D G E Q T : Bidisk} {g : ℂ → ℂ}
    {a k r : ℝ} (hk : 0 < k) (hr : 0 < r) (cut : r ≤ a / k)
    (reg : ∀ x ≥ r, Safe C x) {v : ℝ → ℂ} (hv : NormalizedRay C k r v)
    (jets : ∀ x ∈ Icc r (a / k), ModeData C μ ρ H D Q k x ∧ ModeData C (-μ) ρ G E T k x)
    {b : ℂ} (matchAt :
      restored k v (a / k) = b * (signedColumn (-μ) ρ G E k a +
        g k * signedColumn μ ρ H D k a) ∧
      HasDerivAt (restored k v) (b * k * (deriv (signedColumn (-μ) ρ G E k) a +
        g k * deriv (signedColumn μ ρ H D k) a)) (a / k)) :
    restored k v r = b * leftData μ ρ H D G E g k r ∧
      slope k v r = b * rightData μ ρ H D G E Q T g k r := by
  have sys (x : ℝ) (hx : x ∈ Icc r (a / k)) :=
    restored_system hv hr hx.1 (reg x hx.1).2.1 (reg x hx.1).2.2.1 (reg x hx.1).2.2.2
  refine transport_pair (u := restored k v) (p := slope k v)
    (f := fun x => b * leftData μ ρ H D G E g k x)
    (q := fun x => b * rightData μ ρ H D G E Q T g k x)
    (V := fun x => radialPotential C (physicalShift C) k x) cut ?_ sys ?_ ?_
  · intro x hx
    obtain ⟨_,h₀,h₁,h₂⟩ := reg x hx.1
    apply ContinuousAt.continuousWithinAt
    unfold radialPotential exteriorNumerator
    fun_prop (disch := first | exact h₀ | exact h₁ | exact h₂ | positivity |
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ h₁))
        (pow_ne_zero _ h₂)) (pow_ne_zero _ h₀))
  · intro x hx
    obtain ⟨p,n⟩ := jets x hx
    refine ⟨(n.1.comp_ofReal.add (p.1.comp_ofReal.const_mul (g k))).const_mul b, ?_⟩
    convert (n.2.comp_ofReal.add (p.2.comp_ofReal.const_mul (g k))).const_mul b using 1
    · rfl
    unfold leftData
    ring
  · obtain ⟨ev,ed⟩ := matchAt
    have h := right_mem_Icc.mpr cut
    obtain ⟨p,n⟩ := jets _ h
    have kn := ofReal_ne_zero.mpr hk.ne'
    have xn := ofReal_ne_zero.mpr (hr.trans_le cut).ne'
    have eq : (k : ℂ) * ((a / k : ℝ) : ℂ) = a := by
      rw [ofReal_div, mul_div_cancel₀ _ kn]
    unfold leftData rightData
    rw [ev, (sys _ h).1.unique ed, slope_eq kn xn n.1, slope_eq kn xn p.1,
      mode_eq kn xn, mode_eq kn xn, eq]
    congr 1
    ring

theorem fixed_real {C μ ρ : ℂ} {H D G E Q T : Bidisk} {g : ℂ → ℂ}
    {a k r : ℝ} (hk : 0 < k) (hr : 0 < r) (cut : r ≤ a / k)
    (reg : ∀ x ≥ r, Safe C x) {v : ℝ → ℂ} (hv : NormalizedRay C k r v)
    (jets : ∀ x ∈ Icc r (a / k), ModeData C μ ρ H D Q k x ∧ ModeData C (-μ) ρ G E T k x)
    (matchAt : ∃ b : ℂ, b ≠ 0 ∧
      restored k v (a / k) = b * (signedColumn (-μ) ρ G E k a +
        g k * signedColumn μ ρ H D k a) ∧
      HasDerivAt (restored k v) (b * k * (deriv (signedColumn (-μ) ρ G E k) a +
        g k * deriv (signedColumn μ ρ H D k) a)) (a / k)) :
    restored k v r * rightData μ ρ H D G E Q T g k r =
      slope k v r * leftData μ ρ H D G E g k r := by
  have sys (x : ℝ) (hx : x ∈ Icc r (a / k)) :=
    restored_system hv hr hx.1 (reg x hx.1).2.1 (reg x hx.1).2.2.1 (reg x hx.1).2.2.2
  apply transport_match (u := restored k v) (p := slope k v)
    (v := fun x => leftData μ ρ H D G E g k x)
    (q := fun x => rightData μ ρ H D G E Q T g k x)
    (V := fun x => radialPotential C (physicalShift C) k x) cut sys
  · intro x hx
    obtain ⟨p,n⟩ := jets x hx
    refine ⟨n.1.comp_ofReal.add (p.1.comp_ofReal.const_mul (g k)), ?_⟩
    convert n.2.comp_ofReal.add (p.2.comp_ofReal.const_mul (g k)) using 1
    · rfl
    unfold leftData
    ring
  · obtain ⟨b,_,ev,ed⟩ := matchAt
    have h := right_mem_Icc.mpr cut
    obtain ⟨p,n⟩ := jets _ h
    have kn := ofReal_ne_zero.mpr hk.ne'
    have xn := ofReal_ne_zero.mpr (hr.trans_le cut).ne'
    have eq : (k : ℂ) * ((a / k : ℝ) : ℂ) = a := by
      rw [ofReal_div, mul_div_cancel₀ _ kn]
    unfold leftData rightData
    rw [ev, (sys _ h).1.unique ed, slope_eq kn xn n.1, slope_eq kn xn p.1,
      mode_eq kn xn, mode_eq kn xn, eq]
    ring

def matched (μ ρ : ℂ) (H D G E : Bidisk) (g : ℂ → ℂ) (k x : ℂ) :=
  signedColumn (-μ) ρ G E k (k*x) + g k * signedColumn μ ρ H D k (k*x)

def matchedSlope (μ ρ : ℂ) (H D G E : Bidisk) (g : ℂ → ℂ) (k x : ℂ) :=
  k * (deriv (signedColumn (-μ) ρ G E k) (k*x) + g k * deriv (signedColumn μ ρ H D k) (k*x))


def factor (μ ρ k x : ℂ) (D : Bidisk) :=
  exp ((1/2 + μ + readSeries (point ρ k x) D) * branchLog k x)

private theorem centered {C μ ρ k x : ℂ} {H D Q : Bidisk} {A : ℂ}
    (cut : k * x ∈ slitPlane) (jet : ModeData C μ ρ H D Q k x)
    (dd : HasDerivAt (along (point ρ k x) D) 0 0)
    (da : HasDerivAt (logColumn (2 * μ) H D (point ρ k x)) A 0) :
    let v := logColumn (2*μ) H D (point ρ k x) 0
    mode μ ρ H D k x = factor μ ρ k x D * v ∧
    modeSlope μ ρ H D Q k x = factor μ ρ k x D * (x⁻¹ * (A + v/2)) := by
  intro v
  obtain ⟨hk,hx⟩ := mul_ne_zero_iff.mp (slitPlane_ne_zero cut)
  let p := point ρ k x
  let z := branchLog k x
  let L := fun t => branchLog k t - z
  have zero : L x = 0 := sub_self _
  have dl : HasDerivAt L x⁻¹ x := by
    have b : HasDerivAt (branchLog k) x⁻¹ x := by
      convert ((hasDerivAt_id' x).const_mul k).clog cut using 1
      · rfl
      field_simp
    exact b.sub_const z
  let B := fun t => exp ((1/2 + μ + along p D t) * z)
  have db : HasDerivAt B 0 0 := by
    simpa [B] using ((dd.const_add (1/2 + μ)).mul_const z).cexp
  let W := fun t => B t * exp (t/2) * logColumn (2*μ) H D p t
  have dw : HasDerivAt W (factor μ ρ k x D * (A + v/2)) (L x) := by
    rw [zero]
    have d := (db.mul ((hasDerivAt_id' (0 : ℂ)).div_const 2).cexp).mul da
    convert d using 1
    simp only [B, v, factor, p, z, along, Pi.mul_apply, orbit, neg_zero,
      exp_zero, mul_one, zero_div]
    ring
  have e : mode μ ρ H D k =ᶠ[𝓝 x] W ∘ L := by
    filter_upwards with t
    have shift (J : Bidisk) : along (base ρ k) J (branchLog k t) = along p J (L t) := by
      unfold along p L z
      rw [← coordinates hk hx]
      simp only [orbit, mul_assoc, ← exp_add]
      ring_nf
    simp only [Function.comp_apply, mode, W, B, logColumn, shift, ← mul_assoc, ← exp_add]
    unfold L z
    congr 2
    ring
  refine ⟨?_, ?_⟩
  · rw [e.eq_of_nhds, Function.comp_apply, zero]
    simp [W, B, factor, v, p, z, along, orbit]
  · rw [jet.1.unique ((dw.comp x dl).congr_of_eventuallyEq e)]
    ring
def coefficient (μ ρ k x g : ℂ) (D : Bidisk) :=
  k ^ (2 * (μ + readSeries (point ρ k x) D)) * g

def ratioAt (μ ρ k x g : ℂ) (D : Bidisk) :=
  coefficient μ ρ k x g D * x ^ (2 * (μ + readSeries (point ρ k x) D))

theorem factor_ratio {μ ρ k : ℂ} {x : ℝ} {D E : Bidisk} (g : ℂ)
    (hk : 0 < k.re) (hx : 0 < x)
    (opp : readSeries (point ρ k x) D = -readSeries (point ρ k x) E) :
    g * factor μ ρ k x D = factor (-μ) ρ k x E * ratioAt μ ρ k x g D := by
  have kn : k ≠ 0 := by intro e; simp [e] at hk
  have xn := ofReal_ne_zero.mpr hx.ne'
  have logeq : branchLog k x = log k + log x := by
    unfold branchLog
    rw [mul_comm, log_ofReal_mul hx kn, add_comm, ofReal_log hx.le]
  unfold ratioAt coefficient factor
  rw [cpow_def_of_ne_zero kn, cpow_def_of_ne_zero xn, logeq, opp]
  rw [mul_comm _ g, mul_assoc g, mul_left_comm _ g, ← exp_add, ← exp_add]
  congr 2
  ring

def CenterMatch (μ ρ k x g F P : ℂ) (H D G E : Bidisk) :=
  let p := point ρ k x
  let l := logColumn (-(2*μ)) G E p
  let u := logColumn (2*μ) H D p
  let c := ratioAt μ ρ k x g D
  let V := l 0 + c * u 0
  let W := x⁻¹ * (deriv l 0 + l 0 / 2) + c * (x⁻¹ * (deriv u 0 + u 0 / 2))
  (V,W) ≠ (0,0) ∧ F * W = P * V

def BoundaryProducts (μ ρ : ℂ) (H D G E : Bidisk) (g N : ℂ → ℂ)
    (w : ℂ → ℝ → ℂ) (r δ : ℝ) :=
  ∀ t : ℝ, 0 < t → ‖rotated t‖ < δ →
    let k := rotated t
    let L := matched μ ρ H D G E g k r
    let U := matchedSlope μ ρ H D G E g k r
    let lim := 𝓝[halfDisk δ] k
    N k ≠ 0 ∧
    Tendsto (fun z => restored z (w z) r) lim (𝓝 (N k * L)) ∧
    Tendsto (fun z => slope z (w z) r) lim (𝓝 (N k * U)) ∧
    Tendsto (fun z => restored z (w z) r * matchedSlope μ ρ H D G E g z r)
      lim (𝓝 (N k * L * U)) ∧
    Tendsto (fun z => slope z (w z) r * matched μ ρ H D G E g z r)
      lim (𝓝 (N k * L * U))

theorem axis_limits {μ ρ : ℂ} {H D G E : Bidisk} {g N : ℂ → ℂ}
    {w : ℂ → ℝ → ℂ} {r δ t : ℝ} (h : BoundaryProducts μ ρ H D G E g N w r δ)
    (ht : 0 < t) (small : ‖rotated t‖ < δ) :
    let k := rotated t
    let L := matched μ ρ H D G E g k r
    let U := matchedSlope μ ρ H D G E g k r
    let lim := 𝓝[halfDisk δ] k
    lim.NeBot ∧ N k ≠ 0 ∧
    Tendsto (fun z => restored z (w z) r) lim (𝓝 (N k * L)) ∧
    Tendsto (fun z => slope z (w z) r) lim (𝓝 (N k * U)) ∧
    Tendsto (fun z => restored z (w z) r * matchedSlope μ ρ H D G E g z r)
      lim (𝓝 (N k * L * U)) ∧
    Tendsto (fun z => slope z (w z) r * matched μ ρ H D G E g z r)
      lim (𝓝 (N k * L * U)) := by
  refine ⟨mem_closure_iff_nhdsWithin_neBot.mp ?_, h t ht small⟩
  have path : Tendsto (fun x : ℝ => (x : ℂ) + rotated t) (𝓝[>] 0) (𝓝 (rotated t)) := by
    simpa using ((continuous_ofReal.tendsto 0).add_const (rotated t)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  apply mem_closure_of_tendsto path
  filter_upwards [self_mem_nhdsWithin, path.norm.eventually (gt_mem_nhds small)] with x hx hδ
  refine ⟨?_, hδ⟩
  simpa [rotated] using (show 0 < x from hx)

private theorem normalized_analytic {μ ρ k : ℂ} {H D G E : Bidisk} {a : ℝ} {S : ℂ → RayOp}
    (h : AnalyticAt ℂ (fun z => signedMinor μ ρ H D a S z / signedWronskian μ ρ H D G E a z) k)
    (c : k ∈ slitPlane) : AnalyticAt ℂ (normalization μ ρ H D G E a S) k := by
  have hl : AnalyticAt ℂ log k := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [isOpen_slitPlane.eventually_mem c] with z hz using differentiableAt_log hz
  have hs : AnalyticAt ℂ whittakerShift k := by unfold whittakerShift; fun_prop
  exact (hs.mul hl).cexp.mul h

theorem boundary_matching {C μ : ℝ} (lo : 327 / 100 ≤ C) (hi : C ≤ 105 / 32)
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
        let g := connectionRatio μ ρ H D G E a S
        AnalyticAt ℂ g 0 ∧ g 0 = 2 ^ (-2 * (μ : ℂ)) * Gamma (-↑μ) / Gamma μ ∧
        HasDerivAt g (whittakerRatio μ 0 * (2 / 3 * Real.pi * tan (Real.pi * (μ : ℂ)))) 0 ∧
        ∀ᶠ r : ℝ in atTop, ∃ w : ℂ → ℝ → ℂ, ∃ δ : ℝ, 0 < δ ∧
          BoundaryProducts μ ρ H D G E g (normalization μ ρ H D G E a S) w r δ ∧
          ∀ k ∈ halfDisk δ, NormalizedRay C k r (w k) ∧
            AnalyticAt ℂ (fun z => w z r) k ∧ AnalyticAt ℂ (fun z => deriv (w z) r) k ∧
            AnalyticAt ℂ (fun z => restored z (w z) r * matchedSlope μ ρ H D G E g z r) k ∧
            AnalyticAt ℂ (fun z => slope z (w z) r * matched μ ρ H D G E g z r) k ∧
            restored k (w k) r * matchedSlope μ ρ H D G E g k r =
              slope k (w k) r * matched μ ρ H D G E g k r ∧
            (restored k (w k) r, slope k (w k) r) ≠ (0,0) ∧
            readSeries (point ρ k r) D = k^2 * R k ∧
            readSeries (point ρ k r) D = -readSeries (point ρ k r) E ∧
            CenterMatch μ ρ k r (g k) (restored k (w k) r) (slope k (w k) r) H D G E := by
  have gap (n : ℤ) : (n : ℂ) + 2 * μ ≠ 0 := by
    have h : 1 / 20 ≤ ‖(n : ℂ) + 2 * μ‖ := neutral_gap lo hi eq (by simp; norm_num) n
    exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) h)
  have neg (n : ℤ) : (n : ℂ) + 2 * -(μ : ℂ) ≠ 0 := by
    intro e
    apply gap (-n)
    rw [Int.cast_neg]
    linear_combination -e
  have ind : (μ : ℂ)^2 = 6 + ((C : ℂ) - 4)^2 / 64 := by exact_mod_cast eq
  filter_upwards [self_mem_nhdsWithin, moving_window lo hi hm eq] with ρ hr data
  have nz : ρ ≠ (0 : ℂ) := hr
  obtain ⟨u,H,D,G,E,R,cr,rz,coef,hu,hp,hn,posCol,negCol,win⟩ := data
  obtain ⟨Q, plus⟩ := chart nz gap ind hu hp
  rw [← mul_neg] at hn
  obtain ⟨T, minus⟩ := chart nz neg (by rw [neg_sq]; exact ind) hu hn
  rw [mul_neg] at hn
  refine ⟨u,H,D,G,E,R,cr,rz,coef,hu,hp,hn,posCol,negCol,?_⟩
  obtain ⟨_,dp⟩ := log_system gap hp
  obtain ⟨_,dn⟩ := log_system neg (by rw [mul_neg]; exact hn)
  have seg := segment (ρ := ρ)
    (plus.and (minus.and (read_analytic.eventually_analyticAt.and (dp.and dn))))
  filter_upwards [self_mem_nhdsWithin, win, seg] with a ha fam region
  obtain ⟨S,scale,an,val,ds,disk⟩ := fam
  let g := connectionRatio μ ρ H D G E a S
  refine ⟨S,an,val,ds,?_⟩
  filter_upwards [disk, region, safe_tail C, eventually_gt_atTop 0, unscaled_vectors C]
    with r out area safe pos nzv
  obtain ⟨w, hw, center, realMatch⟩ := out
  obtain ⟨δ, hd, sub⟩ := Metric.eventually_nhds_iff.mp
    (scale.eventually_analyticAt.and (area.2.and (an.eventually_analyticAt.and center)))
  have cut (k : ℂ) (hk : 0 < k.re) : k * r ∈ slitPlane := by
    left
    simpa using mul_pos hk pos
  let N := normalization μ ρ H D G E a S
  let L := fun k => leftData μ ρ H D G E g k r
  let U := fun k => rightData μ ρ H D G E Q T g k r
  let F := fun k => restored k (w k) r
  let P := fun k => slope k (w k) r
  have cols (k : ℂ) (small : ‖k‖ < δ) (c : k ∈ slitPlane) (cx : k*r ∈ slitPlane) :
      AnalyticAt ℂ N k ∧ AnalyticAt ℂ L k ∧ AnalyticAt ℂ U k := by
    obtain ⟨sc,⟨_,_,h,_⟩,ag,_⟩ := sub (y := k) (by simpa using small)
    obtain ⟨ap,bp⟩ := mode_analytic μ H D Q cx h
    obtain ⟨am,bm⟩ := mode_analytic (-μ) G E T cx h
    exact ⟨normalized_analytic sc c, am.add (ag.mul ap), bm.add (ag.mul bp)⟩
  have toSigned (k : ℂ) (small : ‖k‖ < δ) (cx : k*r ∈ slitPlane) :
      L k = matched μ ρ H D G E g k r ∧ U k = matchedSlope μ ρ H D G E g k r := by
    obtain ⟨_,⟨p,n,_⟩,_⟩ := sub (y := k) (by simpa using small)
    obtain ⟨kn,rn⟩ := mul_ne_zero_iff.mp (slitPlane_ne_zero cx)
    unfold L U leftData rightData matched matchedSlope
    rw [slope_eq kn rn (n _ _ (safe r le_rfl) cx rfl).1,
      slope_eq kn rn (p _ _ (safe r le_rfl) cx rfl).1, mode_eq kn rn, mode_eq kn rn]
    exact ⟨rfl, by ring⟩
  have rays (k : ℂ) (hk : k ∈ halfDisk δ) : AnalyticAt ℂ F k ∧ AnalyticAt ℂ P k := by
    obtain ⟨_,aw,ad⟩ := hw k hk.1
    have ac : AnalyticAt ℂ (fun z => unscaledCarrier z r) k := by
      unfold unscaledCarrier whittakerShift
      fun_prop
    have ab : AnalyticAt ℂ (fun z => z + whittakerShift z / r) k := by
      unfold whittakerShift
      fun_prop
    exact ⟨ac.mul aw, ac.mul (ad.sub (ab.mul aw))⟩
  have realEq : ∀ᶠ t : ℝ in 𝓝[>] 0, F t = N t * L t ∧ P t = N t * U t := by
    have pa : 0 < a := ha
    filter_upwards [self_mem_nhdsWithin, realMatch,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos pa pos))] with t ht m small
    have pt : 0 < t := ht
    have bound : r ≤ a / t := ((lt_div_iff₀ pt).mpr ((lt_div_iff₀' pos).mp small)).le
    obtain ⟨b,eb,_,m1⟩ := m
    rw [eb] at m1
    apply fixed_pair pt pos bound safe (hw t pt).1 _ m1
    intro x hx
    have c : (t : ℂ) * x ∈ slitPlane := by
      rw [← ofReal_mul]
      exact ofReal_mem_slitPlane.mpr (mul_pos pt (pos.trans_le hx.1))
    obtain ⟨p,n,_⟩ := area.1 t pt x hx
    exact ⟨p _ _ (safe x hx.1) c rfl, n _ _ (safe x hx.1) c rfl⟩
  have inside (k : ℂ) (hk : k ∈ halfDisk δ) := cols k hk.2 (Or.inl hk.1) (cut k hk.1)
  have ef := extend_interval hd (f := F) (g := fun z => N z * L z)
    (fun k h => (rays k h).1) (fun k h => (inside k h).1.mul (inside k h).2.1)
    (realEq.mono fun _ h => h.1)
  have ep := extend_interval hd (f := P) (g := fun z => N z * U z)
    (fun k h => (rays k h).2) (fun k h => (inside k h).1.mul (inside k h).2.2)
    (realEq.mono fun _ h => h.2)
  refine ⟨w,δ,hd,?_,?_⟩
  · intro t ht small
    let k := rotated t
    have im : 0 < k.im := by
      simp only [k, rotated, I_mul_im, ofReal_re]
      positivity
    have cx : k*r ∈ slitPlane := Or.inr (by simpa using (mul_pos im pos).ne')
    obtain ⟨anN,anL,anU⟩ := cols k small (Or.inr im.ne') cx
    obtain ⟨el,eu⟩ := toSigned k small cx
    have hl := anL.continuousAt.continuousWithinAt (s := halfDisk δ) |>.tendsto
    have hu := anU.continuousAt.continuousWithinAt (s := halfDisk δ) |>.tendsto
    have hn' := anN.continuousAt.continuousWithinAt (s := halfDisk δ) |>.tendsto
    rw [el] at hl
    rw [eu] at hu
    have ev := eventually_mem_nhdsWithin (s := halfDisk δ) (a := k)
    have fl := (hn'.mul hl).congr' (ev.mono fun _ h => (ef h).symm)
    have pu := (hn'.mul hu).congr' (ev.mono fun _ h => (ep h).symm)
    have vl := hl.congr' (ev.mono fun z h => (toSigned z h.2 (cut z h.1)).1)
    have vu := hu.congr' (ev.mono fun z h => (toSigned z h.2 (cut z h.1)).2)
    have hN := (sub (y := k) (by simpa using small)).2.2.2.1
    refine ⟨hN,fl,pu,fl.mul vu,?_⟩
    rw [mul_right_comm (N k)]
    exact pu.mul vl
  intro k hk
  obtain ⟨hv,av,dv⟩ := hw k hk.1
  have near : ∀ᶠ z in 𝓝 k, z ∈ halfDisk δ := by
    exact (continuous_re.continuousAt.eventually (lt_mem_nhds hk.1)).and
      (continuous_norm.continuousAt.eventually (gt_mem_nhds hk.2))
  refine ⟨hv,av,dv,?_,?_,?_⟩
  · exact ((rays k hk).1.mul (inside k hk).2.2).congr
      (near.mono fun z h => congrArg (F z * ·) (toSigned z h.2 (cut z h.1)).2)
  · exact ((rays k hk).2.mul (inside k hk).2.1).congr
      (near.mono fun z h => congrArg (P z * ·) (toSigned z h.2 (cut z h.1)).1)
  obtain ⟨_,⟨p,n,_,dpos,dneg⟩,_,_,corr,opp,A,B,da,db,ne⟩ := sub (y := k) (by simpa using hk.2)
  have c := cut k hk.1
  obtain ⟨kn,rn⟩ := mul_ne_zero_iff.mp (slitPlane_ne_zero c)
  have h : F k * U k = P k * L k := by
    rw [ef hk, ep hk]
    ring
  unfold F P U L rightData leftData at h
  have jp := p _ _ (safe r le_rfl) c rfl
  have jn := n _ _ (safe r le_rfl) c rfl
  refine ⟨?_, nzv k _ hv, corr, opp, ?_⟩
  · rw [slope_eq kn rn jn.1, slope_eq kn rn jp.1, mode_eq kn rn, mode_eq kn rn] at h
    unfold matched matchedSlope
    linear_combination h
  have z : orbit (point ρ k r) 0 = point ρ k r := by simp [orbit]
  have plusEq := centered c jp (dpos _ _ z).1 db
  rw [← mul_neg] at da
  have minusEq := centered c jn (dneg _ _ z).1 da
  rw [plusEq.1, plusEq.2, minusEq.1, minusEq.2, mul_neg] at h
  have fac := factor_ratio (μ := μ) (ρ := ρ) (D := D) (E := E) (g k) hk.1 pos opp
  rw [mul_neg] at da
  unfold CenterMatch
  dsimp only [point]
  rw [da.deriv, db.deriv]
  refine ⟨ne _, ?_⟩
  apply mul_left_cancel₀ (show factor (-(μ : ℂ)) ρ k r E ≠ 0 from exp_ne_zero _)
  simp only [← mul_assoc (g k) (factor _ _ _ _ _), fac] at h
  unfold point at *
  linear_combination h

theorem fixed_radius_matching {C μ : ℝ} (lo : 327 / 100 ≤ C) (hi : C ≤ 105 / 32)
    (hm : 2 < μ) (eq : μ ^ 2 = 6 + (C - 4) ^ 2 / 64) :
    ∀ᶠ ρ : ℂ in 𝓝[≠] 0, ∃ u H D G E : Bidisk, ∃ R : ℂ → ℂ,
      ContinuousAt R 0 ∧ R 0 = D (2, 2) / ρ^4 ∧
      (let b := -121 / 9 + 2 * C / 9 - C ^ 2 / 32
       let c := 2014 / 81 - 43 * C / 216 + 3 * C ^ 2 / 64
       2 * R 0 = ((-c / (2 * μ * (μ ^ 2 - 1)) - 2 * (4/3) * b / (μ * (4 * μ ^ 2 - 1)) +
        3 * b ^ 2 / (2 * μ * (μ ^ 2 - 1) * (4 * μ ^ 2 - 1)) : ℝ) : ℂ)) ∧
      PhysicalSeries C ρ u ∧ ColumnAt (2*μ) u H D ∧ ColumnAt (-(2*μ)) u G E ∧
      ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ S : ℂ → RayOp,
        let g := connectionRatio μ ρ H D G E a S
        AnalyticAt ℂ g 0 ∧ g 0 = 2 ^ (-2 * (μ : ℂ)) * Gamma (-↑μ) / Gamma μ ∧
        HasDerivAt g (whittakerRatio μ 0 * (2 / 3 * Real.pi * tan (Real.pi * (μ : ℂ)))) 0 ∧
        ∀ᶠ r : ℝ in atTop, ∃ w : ℂ → ℝ → ℂ, ∃ δ : ℝ, 0 < δ ∧
          ∀ k ∈ halfDisk δ, NormalizedRay C k r (w k) ∧
            AnalyticAt ℂ (fun z => w z r) k ∧ AnalyticAt ℂ (fun z => deriv (w z) r) k ∧
            AnalyticAt ℂ (fun z => restored z (w z) r * matchedSlope μ ρ H D G E g z r) k ∧
            AnalyticAt ℂ (fun z => slope z (w z) r * matched μ ρ H D G E g z r) k ∧
            restored k (w k) r * matchedSlope μ ρ H D G E g k r =
              slope k (w k) r * matched μ ρ H D G E g k r ∧
            (restored k (w k) r, slope k (w k) r) ≠ (0,0) ∧
            readSeries (point ρ k r) D = k^2 * R k ∧
            readSeries (point ρ k r) D = -readSeries (point ρ k r) E ∧
            CenterMatch μ ρ k r (g k) (restored k (w k) r) (slope k (w k) r) H D G E := by
  filter_upwards [boundary_matching lo hi hm eq] with ρ data
  obtain ⟨u,H,D,G,E,R,cr,rz,coef,hu,hp,hn,_,_,win⟩ := data
  refine ⟨u,H,D,G,E,R,cr,rz,coef,hu,hp,hn,?_⟩
  filter_upwards [win] with a fam
  obtain ⟨S,an,val,ds,disk⟩ := fam
  refine ⟨S,an,val,ds,?_⟩
  filter_upwards [disk] with r out
  obtain ⟨w,δ,hd,_,inside⟩ := out
  exact ⟨w,δ,hd,inside⟩

theorem throat_window {p : ℂ × ℂ} {s ε : ℂ} {H : ℂ × ℂ → Bidisk}
    (a : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ => throatFactor ε (H q.1) q.2) (p,0))
    (ode : ∀ᶠ b in 𝓝 p, ∀ k : ℂ, b.2 = 3 * k ^ 2 →
      ∀ᶠ x in 𝓝 (0 : ℂ), x ∈ slitPlane →
        HasDerivAt (deriv (throatMode s ε (H b)))
          (radialPotential b.1 0 k x * throatMode s ε (H b) x) x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ b in 𝓝 p, ∀ k : ℂ, b.2 = 3 * k ^ 2 →
      ∀ x ∈ halfDisk δ, let f := throatMode s ε (H b)
        AnalyticAt ℂ f x ∧ HasDerivAt f (deriv f x) x ∧
        HasDerivAt (deriv f) (radialPotential b.1 0 k x * f x) x := by
  obtain ⟨δ,hd,small⟩ := Metric.mem_nhds_iff.mp a.eventually_analyticAt
  refine ⟨δ,hd,?_⟩
  filter_upwards [ode,Metric.ball_mem_nhds p hd] with b hb near k hk
  let f := throatMode s ε (H b)
  have af : AnalyticOnNhd ℂ f (halfDisk δ) := by
    intro x hx
    have mem : (b,x) ∈ ball (p,0) δ := by
      rw [mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right]
      exact ⟨near,hx.2⟩
    have hl : AnalyticAt ℂ log x := by
      rw [Complex.analyticAt_iff_eventually_differentiableAt]
      filter_upwards [isOpen_slitPlane.eventually_mem (show x ∈ slitPlane from Or.inl hx.1)]
        with y hy using differentiableAt_log hy
    have hf : AnalyticAt ℂ (throatFactor ε (H b)) x :=
      (small mem).comp (f := fun y => (b,y)) (analyticAt_const.prod analyticAt_id)
    exact ((analyticAt_const (v := (1 - s) / 2)).mul hl).cexp.mul hf
  have av : AnalyticOnNhd ℂ (radialPotential b.1 0 k) (halfDisk δ) := by
    intro x hx
    have pos := hx.1
    have n : x ≠ 0 := slitPlane_ne_zero (Or.inl pos)
    have o : x + 1 ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
      linarith
    have t : 3 * x + 4 ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      norm_num at this
      linarith
    unfold radialPotential exteriorNumerator
    simp only [add_zero]
    fun_prop (disch := first | exact n | exact o | exact t | positivity |
      simp [n,o,t])
  have eq : EqOn (deriv (deriv f)) (fun x => radialPotential b.1 0 k x * f x)
      (halfDisk δ) := by
    apply extend_interval hd (fun x hx => (af x hx).deriv.deriv)
      (fun x hx => (av x hx).mul (af x hx))
    have lim : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    filter_upwards [lim.eventually (hb k hk),self_mem_nhdsWithin] with x h pos
    exact (h (ofReal_mem_slitPlane.mpr pos)).deriv
  intro x hx
  refine ⟨af x hx,(af x hx).differentiableAt.hasDerivAt,?_⟩
  have d := (af x hx).deriv.differentiableAt.hasDerivAt
  rw [eq hx] at d
  exact d

theorem throat_coordinates (C z : ℂ) :
    ∃ ε : ℂ, ε ≠ 0 ∧ ∃ H G : ℂ × ℂ → Bidisk,
      ∃ δ : ℝ, 0 < δ ∧
      (∀ᶠ p in 𝓝 (C,z), throatFactor ε (H p) 0 = 1 ∧ throatFactor ε (G p) 0 = 1 ∧
        ∀ k : ℂ, p.2 = 3 * k ^ 2 →
        ∀ x ∈ halfDisk δ,
          let f := throatMode (3 / 2) ε (H p)
          let g := throatMode (-(3 / 2)) ε (G p)
          HasDerivAt f (deriv f x) x ∧ HasDerivAt g (deriv g x) x ∧
          HasDerivAt (deriv f) (radialPotential p.1 0 k x * f x) x ∧
          HasDerivAt (deriv g) (radialPotential p.1 0 k x * g x) x ∧
          f x * deriv g x - deriv f x * g x = 3 / 2) ∧
      ∀ᶠ x in 𝓝 (0 : ℂ), x ∈ slitPlane →
        ∀ y v : ℂ × ℂ → ℂ, AnalyticAt ℂ y (C,z) → AnalyticAt ℂ v (C,z) →
        ∃ A : ℂ × ℂ → ℂ × ℂ, AnalyticAt ℂ A (C,z) ∧ ∀ᶠ p in 𝓝 (C,z), ∀ S Q : ℂ,
          let f := throatMode (3 / 2) ε (H p)
          let g := throatMode (-(3 / 2)) ε (G p)
          (S * f x + Q * g x = y p ∧ S * deriv f x + Q * deriv g x = v p) ↔ (S,Q) = A p := by
  obtain ⟨ε,he,H,G,a,b,h⟩ := throat_basis C z
  obtain ⟨r,hr,u⟩ := throat_window (s := 3 / 2) a (by
    filter_upwards [h] with p hp k hk
    filter_upwards [(hp.2.2 k hk).2] with x hx cut using (hx cut).1)
  obtain ⟨t,ht,w⟩ := throat_window (s := -(3 / 2)) b (by
    filter_upwards [h] with p hp k hk
    filter_upwards [(hp.2.2 k hk).2] with x hx cut using (hx cut).2.1)
  refine ⟨ε,he,H,G,min r t,lt_min hr ht,?_,?_⟩
  · filter_upwards [h,u,w] with p hp m n
    refine ⟨hp.1,hp.2.1,fun k hk x hx => ?_⟩
    let f := throatMode (3 / 2) ε (H p)
    let g := throatMode (-(3 / 2)) ε (G p)
    have af : AnalyticOnNhd ℂ f (halfDisk (min r t)) :=
      fun y hy => (m k hk y ⟨hy.1,(lt_min_iff.mp hy.2).1⟩).1
    have ag : AnalyticOnNhd ℂ g (halfDisk (min r t)) :=
      fun y hy => (n k hk y ⟨hy.1,(lt_min_iff.mp hy.2).2⟩).1
    have det : EqOn (fun y => f y * deriv g y - deriv f y * g y)
        (fun _ => (3 / 2 : ℂ)) (halfDisk (min r t)) := by
      apply extend_interval (lt_min hr ht)
      · exact fun y hy => ((af y hy).mul (ag y hy).deriv).sub ((af y hy).deriv.mul (ag y hy))
      · exact fun _ _ => analyticAt_const
      · exact (hp.2.2 k hk).1
    obtain ⟨_,i,j⟩ := m k hk x ⟨hx.1,(lt_min_iff.mp hx.2).1⟩
    obtain ⟨_,l,o⟩ := n k hk x ⟨hx.1,(lt_min_iff.mp hx.2).2⟩
    exact ⟨i,l,j,o,det hx⟩
  obtain ⟨k,hk⟩ : ∃ k : ℂ, z = 3 * k ^ 2 := by
    refine ⟨(z / 3) ^ ((↑(2 : ℕ) : ℂ)⁻¹),?_⟩
    rw [cpow_nat_inv_pow _ (by decide : (2 : ℕ) ≠ 0)]
    ring
  filter_upwards [(h.self_of_nhds.2.2 k hk).2,throat_data (s := 3 / 2) a,
    throat_data (s := -(3 / 2)) b] with x hx u w cut y v ay av
  exact ⟨_,throat_project (u cut).1 (u cut).2 (w cut).1 (w cut).2 ay av (hx cut).2.2⟩

end
end GororobaMath.Cataldo.Physical
