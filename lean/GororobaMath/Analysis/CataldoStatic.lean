/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoEnergy

/-!
# Static normalization on the radial orbit

The logarithmic orbit contracts the inverse radius on the zero-frequency
axis. Opposite exponents cancel in the determinant at every step.
-/

@[expose] public section
open Filter Topology Complex Set
namespace GororobaMath.Cataldo
open Physical
noncomputable section

private theorem contract {f : ℂ → ℂ} (hc : ContinuousAt f 0)
    (h : ∀ᶠ t in 𝓝 (0 : ℂ), f (t * exp (-1)) = f t) :
    ∀ᶠ t in 𝓝 (0 : ℂ), f t = f 0 := by
  have small : ‖exp (-1)‖ < 1 := by simp [norm_exp]
  obtain ⟨δ, pos, sub⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) pos] with t ht
  have a (n : ℕ) : f (t * exp (-1) ^ n) = f t := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, sub, ih]
      rw [dist_zero_right, norm_mul, norm_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) small.le)) (by simpa using ht)
  have lim : Tendsto (fun n : ℕ => t * exp (-1) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one small).const_mul t
  exact tendsto_nhds_unique tendsto_const_nhds
    ((hc.tendsto.comp lim).congr a)

private theorem origin (H : Bidisk) : readSeries 0 H = H (0, 0) := by
  rw [← (read_sum.self_of_nhds H).tsum_eq, tsum_eq_single (0, 0)]
  · simp
  intro i hi
  rcases i with ⟨i, j⟩
  cases i <;> cases j <;> simp_all

private theorem zero_slope (s : ℂ) (H D Q : Bidisk)
    (h : HasDerivAt (logColumn s H D 0) (logSlope s H D Q 0 0) 0)
    (a : H (0, 0) = 0) (b : D (0, 0) = 0) :
    logSlope s H D Q 0 0 = s / 2 := by
  apply h.unique
  have e : ∀ z, orbit 0 z = 0 := by intro z; simp [orbit]
  unfold logColumn along
  simpa [e, origin, a, b] using!
    ((hasDerivAt_id' (0 : ℂ)).const_mul (s / 2)).cexp

private theorem shift_det {s : ℂ} {H D Q G E T : Bidisk} {p : ℂ × ℂ}
    (h : s / 2 + readSeries (orbit p 1) D = -(-s / 2 + readSeries (orbit p 1) E)) :
    determinant s H D Q G E T (orbit p 1) 0 = determinant s H D Q G E T p 1 := by
  have e : orbit (orbit p 1) 0 = orbit p 1 := by simp [orbit]
  simp only [determinant, logColumn, logSlope, along, e, mul_zero, mul_one, exp_zero, one_mul, h]
  generalize -s / 2 + readSeries (orbit p 1) E = v
  rw [show ∀ a b c d : ℂ, exp (-v) * a * (exp v * b) - exp (-v) * c * (exp v * d) =
    a * b - c * d from fun a b c d => by
      rw [show exp (-v) * a * (exp v * b) - exp (-v) * c * (exp v * d) =
        exp (-v) * exp v * (a*b-c*d) by ring, ← exp_add, neg_add_cancel, exp_zero, one_mul]]

/-- In minus, plus order the signed gap s is negative. The static
determinant has value −s on an entire neighborhood of inverse radius zero. -/
theorem static_axis {s : ℂ} {u H D G E : Bidisk}
    (hs : ∀ k : ℤ, (k : ℂ) + s ≠ 0) (ht : ∀ k : ℤ, (k : ℂ) + -s ≠ 0)
    (hp : ColumnAt s u H D) (hm : ColumnAt (-s) u G E)
    (a : H (0, 0) = 0) (b : D (0, 0) = 0) (c : G (0, 0) = 0) (d : E (0, 0) = 0) :
    ∀ᶠ t in 𝓝 (0 : ℂ),
      let p := (t, (0 : ℂ))
      let l := logColumn s H D p
      let r := logColumn (-s) G E p
      l 0 * deriv r 0 - deriv l 0 * r 0 = -s := by
  have ns : s ≠ 0 := by simpa using hs 0
  obtain ⟨Q, T, h⟩ :=
    opposite hs ht hp hm (by simp [origin, b, d]) (by simp [origin, a, b, c, d, ns])
  let f := fun t : ℂ => determinant s H D Q G E T (t, 0) 0
  have at0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (‖logPeriod‖ + 1) :=
    Metric.mem_ball_self (by positivity)
  have at1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) (‖logPeriod‖ + 1) := by
    have nz : logPeriod ≠ 0 := by simp [logPeriod, Real.pi_ne_zero]
    simpa [Metric.mem_ball] using norm_pos_iff.mpr nz
  have cr (J : Bidisk) : ContinuousAt (fun t : ℂ => readSeries (t, 0) J) 0 :=
    by
      have v : ContinuousAt (fun p => readSeries p J) 0 :=
        read_analytic.continuousAt.clm_apply continuousAt_const
      exact v.comp (f := fun t : ℂ => (t, 0)) (continuousAt_id.prodMk continuousAt_const)
  have fc : ContinuousAt f 0 := by
    simp only [f, determinant, logColumn, logSlope, along, orbit, neg_zero, exp_zero,
      mul_one, mul_zero, one_mul]
    fun_prop
  have ax := (show Tendsto (fun t : ℂ => (t, (0 : ℂ))) (𝓝 0) (𝓝 0) from
    tendsto_id.prodMk_nhds tendsto_const_nhds).eventually h
  have step : ∀ᶠ t in 𝓝 (0 : ℂ), f (t * exp (-1)) = f t := by
    have lim : Tendsto (fun t : ℂ => t * exp (-1)) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℂ))).mul_const (exp (-1))
    filter_upwards [ax, lim.eventually ax] with t i j
    have e : (t * exp (-1), (0 : ℂ)) = orbit (t, 0) 1 := by simp [orbit]
    unfold f
    rw [e, shift_det, (i.2.2 1 at1).1]
    rw [← e]
    exact j.1
  have init : f 0 = -s := by
    obtain ⟨_, l, r⟩ := h.self_of_nhds.2.2 0 at0
    change determinant s H D Q G E T 0 0 = -s
    rw [determinant, zero_slope _ _ _ _ l a b, zero_slope _ _ _ _ r c d]
    simp only [logColumn, along, show orbit 0 0 = 0 by simp [orbit], origin, a, c,
      mul_zero, exp_zero, one_mul, add_zero]
    ring
  filter_upwards [ax, contract fc step] with t i j
  obtain ⟨_, l, r⟩ := i.2.2 0 at0
  dsimp only
  rw [l.deriv, r.deriv]
  exact j.trans init

/-- Center the energy column at a physical radius. The diagonal exponent
has zero derivative along the orbit, including at zero frequency. -/
theorem energy_center {s : ℂ} {u H D : Bidisk}
    (hs : ∀ k : ℤ, (k : ℂ) + s ≠ 0) (hc : ColumnAt s u H D)
    (hh : reflectY H = H) (hd : reflectY D = D) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 0, ∀ ρ k r : ℂ, r ∈ slitPlane → p = point ρ k r →
      let F := fun x => energyMode ρ (s/2) (3*k^2) x H D
      let L := logColumn s H D p
      let B := exp ((1/2 + s/2 + readSeries p D) * log r)
      F r = B * L 0 ∧ HasDerivAt F (B * (r⁻¹ * (deriv L 0 + L 0 / 2))) r := by
  obtain ⟨Q, h⟩ := log_system hs hc
  filter_upwards [h, energy_value.eventually_nhds] with p hp ev ρ k r cut eq
  intro F L B
  obtain ⟨dd, da, _⟩ := hp p 0 (by simp [orbit])
  let Z := fun x => log x - log r
  have zero : Z r = 0 := sub_self _
  have dl : HasDerivAt Z r⁻¹ r := (hasDerivAt_log cut).sub_const _
  let A := fun t => exp ((1/2 + s/2 + along p D t) * log r)
  have db : HasDerivAt A 0 0 := by
    simpa [A] using ((dd.const_add (1/2 + s/2)).mul_const (log r)).cexp
  let W := fun t => A t * exp (t/2) * L t
  have dw : HasDerivAt W (B * (deriv L 0 + L 0 / 2)) (Z r) := by
    rw [zero]
    have d := (db.mul ((hasDerivAt_id' (0 : ℂ)).div_const 2).cexp).mul da
    convert d using 1
    simp only [B, L, da.deriv, A, along, Pi.mul_apply, orbit, neg_zero, exp_zero,
      mul_one, zero_div]
    ring
  have nr := slitPlane_ne_zero cut
  have ct : ContinuousAt (point ρ k) r := by unfold point; fun_prop
  rw [eq] at ev
  have e : F =ᶠ[𝓝 r] W ∘ Z := by
    filter_upwards [ct.tendsto.eventually ev, eventually_ne_nhds nr] with t et nt
    have shift : orbit p (Z t) = point ρ k t := by
      rw [eq]
      simp only [orbit, Z, point, neg_sub, exp_sub, exp_log nr, exp_log nt]
      ext1 <;> simp only [div_eq_mul_inv] <;> field_simp
    have ev' := et ρ (3*k^2) k t rfl rfl
    simp only [F, energyMode, ev' H hh, ev' D hd, Function.comp_apply, W, A, L,
      logColumn, along, shift, ← mul_assoc, ← exp_add]
    unfold Z
    congr 2
    ring
  constructor
  · rw [e.eq_of_nhds, Function.comp_apply, zero]
    simp [W, A, B, along, orbit]
  · convert (dw.comp r dl).congr_of_eventuallyEq e using 1
    ring

private theorem roots {C ρ s : ℂ} {u H D : Bidisk} (hb : indicialBase C ≠ 0)
    (hs : ∀ k : ℤ, (k : ℂ) + s ≠ 0) (hu : PhysicalSeries C ρ u)
    (hc : ColumnAt s u H D) (sel : SelectedColumn s C ρ H D) :
    H (0, 0) = 0 ∧ D (0, 0) = 0 := by
  obtain ⟨a, _, _, _, d, _⟩ := forcing_jet hb hs hu hc sel.1 sel.2.2.1
  exact ⟨a, d 0 (by decide) 0⟩

/-- The matching pair uses the growing column H first in the construction.
The determinant takes the decaying column G first. -/
theorem static_normalization {C ρ μ : ℂ} {u H D G E : Bidisk}
    (hb : indicialBase C ≠ 0) (hs : ∀ k : ℤ, (k : ℂ) + 2*μ ≠ 0)
    (hu : PhysicalSeries C ρ u)
    (hp : ColumnAt (2*μ) u H D) (hn : ColumnAt (-(2*μ)) u G E)
    (i : SelectedColumn (2*μ) C ρ H D) (j : SelectedColumn (-(2*μ)) C ρ G E) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∀ r : ℂ, r ∈ slitPlane → t = r⁻¹ / ρ →
      let l := fun x => energyMode ρ (-μ) 0 x G E
      let v := fun x => energyMode ρ μ 0 x H D
      l r * deriv v r - deriv l r * v r = 2*μ := by
  have ht (k : ℤ) : (k : ℂ) + -(2*μ) ≠ 0 := by
    intro e
    apply hs (-k)
    rw [Int.cast_neg]
    linear_combination -e
  obtain ⟨a, b⟩ := roots hb hs hu hp i
  obtain ⟨c, d⟩ := roots hb ht hu hn j
  have nz : 2*μ ≠ 0 := by simpa using hs 0
  obtain ⟨_, _, op⟩ :=
    opposite hs ht hp hn (by simp [origin, b, d]) (by simp [origin, a, b, c, d, nz])
  have axis := static_axis hs ht hp hn a b c d
  have center := (energy_center hs hp i.2.1 i.2.2.1).and
    (energy_center ht hn j.2.1 j.2.2.1)
  have lim : Tendsto (fun t : ℂ => (t, (0 : ℂ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [axis, lim.eventually (op.and center)] with t h e r cut eq
  have p : (t, (0 : ℂ)) = point ρ 0 r := by simp [point, eq]
  have v := e.2.1 ρ 0 r cut p
  have l := e.2.2 ρ 0 r cut p
  have opp := e.1.1
  have fac : exp ((1/2 + μ + readSeries (t, 0) D)*log r) *
      exp ((1/2 + -μ + readSeries (t, 0) E)*log r) = r := by
    rw [← exp_add, ← add_mul]
    have z : 1/2 + μ + readSeries (t, 0) D + (1/2 + -μ + readSeries (t, 0) E) = 1 := by
      linear_combination opp
    rw [z, one_mul, exp_log (slitPlane_ne_zero cut)]
  have n := slitPlane_ne_zero cut
  dsimp only at h v l ⊢
  simp only [neg_div, mul_div_cancel_left₀ _ (show (2 : ℂ) ≠ 0 by norm_num),
    zero_pow (by decide : 2 ≠ 0), mul_zero] at v l
  rw [v.2.deriv, l.2.deriv, l.1, v.1]
  generalize exp ((1/2 + μ + readSeries (t, 0) D)*log r) = A at *
  generalize exp ((1/2 + -μ + readSeries (t, 0) E)*log r) = B at *
  field_simp
  linear_combination -2*A*B*h + (4*μ)*fac

/-- Continue the selected column in stiffness with the prescribed signed root. -/
theorem selected_germ {C μ : ℝ} {ρ : ℂ} {H D : Bidisk}
    (eq : μ ^ 2 = 6 + (C - 4) ^ 2 / 64) (sel : SelectedColumn (2 * μ) C ρ H D) :
    ∃ m : ℂ → ℂ, ∃ h d : ℂ → Bidisk, m C = μ ∧ h C = H ∧ d C = D ∧
      AnalyticAt ℂ m C ∧ AnalyticAt ℂ h C ∧ AnalyticAt ℂ d C ∧
      (∀ᶠ c in 𝓝 (C : ℂ), m c ^ 2 = indexSquare c ∧ reflectY (h c) = h c ∧
        reflectY (d c) = d c ∧ ∃ u, PhysicalSeries c ρ u ∧ ColumnAt (2*m c) u (h c) (d c)) ∧
      ∀ᶠ a : ℝ in atTop,
        let F := translatedMode ρ m h d
        AnalyticAt ℂ (fun p => F (p, a)) (C, 0) ∧
        AnalyticAt ℂ (fun p => deriv (fun x => F (p, x)) a) (C, 0) := by
  obtain ⟨_, _, _, h, d, ah, ad, eh, ed, g⟩ := sel
  obtain ⟨m, am, mc, em⟩ := signed_index eq
  let i := fun c => (2*m c, c)
  have ai : AnalyticAt ℂ i C := (analyticAt_const.mul am).prod analyticAt_id
  have e : i C = (2*(μ : ℂ), (C : ℂ)) := by simp [i, mc]
  rw [← e] at ah ad eh ed g
  have a := ah.comp ai
  have b := ad.comp ai
  refine ⟨m, h ∘ i, d ∘ i, mc, eh, ed, am, a, b, em.and (ai.continuousAt.tendsto.eventually g), ?_⟩
  have data := translated_data (ρ := ρ) (real_base_ne_zero C) am a b
  let r := fun x : ℝ => (x : ℂ) - physicalShift C
  have large : Tendsto (fun x => ‖r x‖) atTop atTop := by
    apply tendsto_atTop.2
    intro M
    filter_upwards [eventually_ge_atTop (M + (physicalShift C).re)] with x hx
    apply le_trans _ (re_le_norm (r x))
    simp only [r, sub_re, ofReal_re]
    linarith
  have small : Tendsto (fun x => (r x)⁻¹ / ρ) atTop (𝓝 0) := by
    rw [tendsto_norm_atTop_iff_cobounded] at large
    simpa using (tendsto_inv₀_cobounded.comp large).div_const ρ
  filter_upwards [small.eventually data, eventually_gt_atTop (physicalShift C).re] with x hx he
  exact hx x rfl (Or.inl (by simpa [r] using sub_pos.mpr he))

private theorem combine {a b l u v w c t F P : ℂ}
    (na : a ≠ 0) (e : t * b = a * c)
    (nv : (l + c * u, v + c * w) ≠ (0, 0)) (m : F * (v + c * w) = P * (l + c * u)) :
    (a*l+t*(b*u), a*v+t*(b*w)) ≠ (0, 0) ∧ F*(a*v+t*(b*w)) = P*(a*l+t*(b*u)) := by
  rw [← mul_assoc t b u, ← mul_assoc t b w, e, mul_assoc a c u, mul_assoc a c w,
    ← mul_add, ← mul_add]
  constructor
  · intro h
    exact nv (Prod.ext ((mul_eq_zero.mp (congrArg Prod.fst h)).resolve_left na)
      ((mul_eq_zero.mp (congrArg Prod.snd h)).resolve_left na))
  · linear_combination a*m

/-- Transport the outgoing line, including its slope, through the exact
principal-branch multiplier. Either component can vanish separately. -/
theorem outgoing_identification {C ρ μ : ℂ} {u H D G E : Bidisk}
    (hs : ∀ k : ℤ, (k : ℂ) + 2*μ ≠ 0)
    (hp : ColumnAt (2*μ) u H D) (hn : ColumnAt (-(2*μ)) u G E)
    (i : SelectedColumn (2*μ) C ρ H D) (j : SelectedColumn (-(2*μ)) C ρ G E) :
    ∀ᶠ r : ℝ in atTop, ∀ᶠ k : ℂ in 𝓝 0, ∀ g F P : ℂ,
      readSeries (point ρ k r) D = -readSeries (point ρ k r) E →
      CenterMatch μ ρ k r g F P H D G E →
      let t := coefficient μ ρ k r g D
      let l := fun x => energyMode ρ (-μ) (3*k^2) x G E
      let v := fun x => energyMode ρ μ (3*k^2) x H D
      let y := l r + t * v r
      let w := deriv l r + t * deriv v r
      (y, w) ≠ (0, 0) ∧ F*w = P*y := by
  have ht (k : ℤ) : (k : ℂ) + -(2*μ) ≠ 0 := by
    intro e
    apply hs (-k)
    rw [Int.cast_neg]
    linear_combination -e
  have center := (energy_center hs hp i.2.1 i.2.2.1).and
    (energy_center ht hn j.2.1 j.2.2.1)
  filter_upwards [radial_window center ρ, eventually_gt_atTop 0] with r h hr
  filter_upwards [h] with k e g F P opp m
  have cut := ofReal_mem_slitPlane.mpr hr
  have v := e.1 ρ k r cut rfl
  have l := e.2 ρ k r cut rfl
  dsimp only at v l ⊢
  simp only [neg_div, mul_div_cancel_left₀ _ (show (2 : ℂ) ≠ 0 by norm_num)] at v l
  rw [v.2.deriv, l.2.deriv, l.1, v.1]
  apply combine (exp_ne_zero _) _ m.1 m.2
  change coefficient μ ρ k r g D * exp ((1/2 + μ + readSeries (point ρ k r) D)*log r) =
    exp ((1/2 + -μ + readSeries (point ρ k r) E)*log r) * ratioAt μ ρ k r g D
  rw [ratioAt, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hr.ne'), mul_left_comm, ← exp_add, opp]
  congr 2
  ring

private theorem static_read {C ρ s : ℂ} {u H D : Bidisk} (hb : indicialBase C ≠ 0)
    (hs : ∀ k : ℤ, (k : ℂ) + s ≠ 0) (hu : PhysicalSeries C ρ u)
    (hc : ColumnAt s u H D) (sel : SelectedColumn s C ρ H D) :
    ∀ᶠ t in 𝓝 (0 : ℂ), readSeries (t, 0) D = 0 := by
  obtain ⟨_, z, off, _⟩ := diagonal_modes (by simpa using hs 0) hc
    (physical_modes hb hu).1 sel.1
  have lim : Tendsto (fun t : ℂ => (t, (0 : ℂ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [lim.eventually read_sum] with t h
  rw [← (h D).tsum_eq]
  rw [← tsum_zero (β := ℕ × ℕ) (α := ℂ)]
  apply tsum_congr
  rintro ⟨i, j⟩
  cases j with
  | succ j => simp
  | zero =>
    cases i with
    | zero => simp [z]
    | succ i => simp [off _ _ (Nat.succ_ne_zero i)]

/-- The minus solution and its derivative both vanish at the infinite end.
The potential uses the same translation as the energy coordinates. -/
theorem static_tail {C μ : ℝ} {ρ : ℂ} {u G E : Bidisk}
    (hm : 2 < μ) (eq : μ ^ 2 = 6 + (C - 4) ^ 2 / 64) (nz : ρ ≠ 0)
    (hs : ∀ k : ℤ, (k : ℂ) + -(2*μ) ≠ 0)
    (hu : PhysicalSeries C ρ u) (hn : ColumnAt (-(2*μ)) u G E)
    (j : SelectedColumn (-(2*μ)) C ρ G E) :
    let L := fun x => energyMode ρ (-(μ : ℂ)) 0 x G E
    ∃ Y V : ℝ → ℂ, Tendsto Y atTop (𝓝 0) ∧ Tendsto V atTop (𝓝 0) ∧
      ∀ᶠ r : ℝ in atTop, Y r = L r ∧ V r = deriv L r ∧
        HasDerivAt Y (V r) r ∧
        HasDerivAt V (radialPotential C (physicalShift C) 0 r * Y r) r := by
  intro L
  have ind : (-(2*(μ : ℂ))) ^ 2 / 4 = 6 + ((C : ℂ) - 4) ^ 2 / 64 := by
    have e : (μ : ℂ) ^ 2 = 6 + ((C : ℂ) - 4) ^ 2 / 64 := by exact_mod_cast eq
    linear_combination e
  obtain ⟨Q, a⟩ := radial_column hs ind hn hu
  let p : ℂ × ℂ := (ρ⁻¹, 0)
  let s := -(2*(μ : ℂ))
  let Y := fun x : ℂ => exp (log x / 2) * logColumn s G E p (log x)
  let V := fun x : ℂ => exp (log x / 2) / x *
    (logSlope s G E Q p (log x) + logColumn s G E p (log x) / 2)
  let t := fun x : ℂ => x⁻¹ / ρ
  have lim : Tendsto (fun r : ℝ => t r) atTop (𝓝 0) := by
    have hi := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero (𝕜 := ℝ))
    simpa [Function.comp_def, t] using! hi.div_const ρ
  have lp := lim.prodMk_nhds (tendsto_const_nhds (x := (0 : ℂ)))
  have orbit_eq (x : ℂ) (hx : x ≠ 0) : orbit p (log x) = (t x, 0) := by
    simp [orbit, p, t, exp_neg, exp_log hx, div_eq_mul_inv, mul_comm]
  have ev : ∀ᶠ r : ℝ in atTop, Y r = L r ∧ V r = deriv L r ∧
      HasDerivAt (fun x : ℝ => Y x) (V r) r ∧
      HasDerivAt (fun x : ℝ => V x) (radialPotential C (physicalShift C) 0 r * Y r) r := by
    filter_upwards [lp.eventually a, lp.eventually energy_value.eventually_nhds,
      eventually_gt_atTop 0, eventually_gt_atTop (-(physicalShift C).re)] with r h b pos big
    have nr := ofReal_ne_zero.mpr pos.ne'
    have cut := ofReal_mem_slitPlane.mpr pos
    have realpos : 0 < ((r : ℂ) + physicalShift C).re := by
      rw [add_re, ofReal_re]
      linarith
    have n₀ : (r : ℂ) + physicalShift C ≠ 0 := ne_of_apply_ne re (by rw [zero_re]; linarith)
    have n₁ : (r : ℂ) + physicalShift C + 1 ≠ 0 :=
      ne_of_apply_ne re (by rw [add_re, one_re, zero_re]; linarith)
    have n₂ : 3 * ((r : ℂ) + physicalShift C) + 4 ≠ 0 := by
      apply ne_of_apply_ne re
      rw [add_re] at realpos
      simp only [zero_re, add_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
      linarith
    have der : HasDerivAt Y (V r) (r : ℂ) ∧
        HasDerivAt V (radialPotential C (physicalShift C) 0 r * Y r) (r : ℂ) :=
      h p log r 0 nr n₀ n₁ n₂ (hasDerivAt_log cut) (orbit_eq _ nr)
        (by dsimp only [t]; field_simp) (by simp)
    have ct : ContinuousAt (fun x : ℂ => (t x, (0 : ℂ))) r := by unfold t; fun_prop
    have e : L =ᶠ[𝓝 (r : ℂ)] Y := by
      filter_upwards [ct.tendsto.eventually b, eventually_ne_nhds nr] with x h' nx
      have z := h' ρ 0 0 x (by simp [point, t]) (by simp)
      simp only [Y, L, energyMode, logColumn, along, orbit_eq _ nx, z G j.2.1, z E j.2.2.1,
        ← mul_assoc, ← exp_add, s]
      congr 2
      ring
    exact ⟨e.eq_of_nhds.symm, (der.1.congr_of_eventuallyEq e).deriv.symm,
      der.1.comp_ofReal, der.2.comp_ofReal⟩
  let B := fun r : ℝ => exp ((1/2 - (μ : ℂ)) * log r)
  have small : Tendsto B atTop (𝓝 0) := by
    have neg : 1/2 - μ < 0 := by linarith
    have m := Real.tendsto_exp_atBot.comp
      (Real.tendsto_log_atTop.const_mul_atTop_of_neg neg)
    have v := continuous_ofReal.continuousAt.tendsto.comp m
    refine (show Tendsto _ atTop (𝓝 (0 : ℂ)) by simpa using v).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    simp [B, ofReal_log hr.le, ofReal_exp]
  have read (J : Bidisk) : Tendsto (fun r : ℝ => readSeries (t r, 0) J) atTop
      (𝓝 (readSeries 0 J)) := by
    have v : ContinuousAt (fun p => readSeries p J) 0 :=
      read_analytic.continuousAt.clm_apply continuousAt_const
    exact v.tendsto.comp lp
  have inv : Tendsto (fun r : ℝ => (r : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using! continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have reduce := (lim.eventually (static_read (real_base_ne_zero C) hs hu hn j)).and
    (eventually_gt_atTop 0)
  refine ⟨_, _, ?_, ?_, ev⟩
  · have z := small.mul ((read G).const_add 1)
    rw [zero_mul] at z
    apply z.congr'
    filter_upwards [reduce] with r h
    simp only [Y, B, logColumn, along, orbit_eq _ (ofReal_ne_zero.mpr h.2.ne'), h.1,
      add_zero, ← mul_assoc, ← exp_add, s]
    congr 2
    ring
  · have z := (small.mul inv).mul ((((read G).const_add 1).const_mul (-(μ : ℂ))).add
      (read Q) |>.add (((read G).const_add 1).div_const 2))
    rw [zero_mul, zero_mul] at z
    apply z.congr'
    filter_upwards [reduce] with r h
    simp only [V, B, logSlope, logColumn, along, orbit_eq _ (ofReal_ne_zero.mpr h.2.ne'),
      h.1, add_zero, s]
    rw [show (1/2 - (μ : ℂ)) * log r = log r / 2 + -(2*(μ : ℂ))/2 * log r by ring, exp_add]
    ring

/-- A neutral solution agrees with the normalized singular mode on a throat
interval and decays with its slope at the infinite end. -/
def NeutralSolution (C : ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ U W : ℝ → ℂ, Tendsto U atTop (𝓝 0) ∧ Tendsto W atTop (𝓝 0) ∧
    (∀ x : ℝ, 0 < x → HasDerivAt U (W x) x ∧
      HasDerivAt W (radialPotential C 0 0 x * U x) x) ∧
    ∀ᶠ b : ℝ in 𝓝[>] 0, U b = f b ∧ W b = deriv f b

private theorem vanish {U W Y V A : ℝ → ℂ}
    (u : Tendsto U atTop (𝓝 0)) (w : Tendsto W atTop (𝓝 0))
    (y : Tendsto Y atTop (𝓝 0)) (v : Tendsto V atTop (𝓝 0))
    (h : ∀ᶠ x in atTop, HasDerivAt U (W x) x ∧ HasDerivAt W (A x * U x) x)
    (g : ∀ᶠ x in atTop, HasDerivAt Y (V x) x ∧ HasDerivAt V (A x * Y x) x) :
    ∀ᶠ x in atTop, U x * V x - W x * Y x = 0 := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 (h.and g)
  filter_upwards [eventually_ge_atTop a] with x hx
  have lim := (u.mul v).sub (w.mul y)
  rw [zero_mul, sub_zero] at lim
  apply tendsto_nhds_unique _ lim
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop x] with b hb
  exact interval_wronskian hb (fun r hr => (ha r (hx.trans hr.1)).1)
    (fun r hr => (ha r (hx.trans hr.1)).2)

private theorem shift_real (C : ℝ) : ((physicalShift C).re : ℂ) = physicalShift C := by
  let h := (-121 / 9 + 2 * C / 9 - C ^ 2 / 32) / (2 * ((C ^ 2 - 8 * C + 384) / 64))
  have e : physicalShift C = h := by
    unfold h physicalShift inverseCube indicialBase
    push_cast
    rfl
  rw [e, ofReal_re]

/-- A neutral solution makes the transported minus column collinear with
the singular mode. The quantifier over transports retains the exact
witness used in the analytic projection. -/
theorem threshold_contact {C μ : ℝ} {ρ : ℂ} {u G E : Bidisk} {f : ℂ → ℂ}
    (hm : 2 < μ) (eq : μ ^ 2 = 6 + (C - 4) ^ 2 / 64) (nz : ρ ≠ 0)
    (hs : ∀ k : ℤ, (k : ℂ) + -(2*μ) ≠ 0)
    (hu : PhysicalSeries C ρ u) (hn : ColumnAt (-(2*μ)) u G E)
    (j : SelectedColumn (-(2*μ)) C ρ G E) (neutral : NeutralSolution C f) :
    let L := fun x => energyMode ρ (-(μ : ℂ)) 0 x G E
    ∀ᶠ a : ℝ in atTop, ∀ᶠ b : ℝ in 𝓝[>] 0, ∀ Y V : ℝ → ℂ,
      Y a = L (a - physicalShift C) → V a = deriv L (a - physicalShift C) →
      (∀ x ∈ Icc b a, HasDerivAt Y (V x) x ∧
        HasDerivAt V (radialPotential C 0 0 x * Y x) x) →
      f b * V b - deriv f b * Y b = 0 := by
  intro L
  obtain ⟨U, W, tu, tw, sol, base⟩ := neutral
  obtain ⟨Z, T, tz, tt, tail⟩ := static_tail hm eq nz hs hu hn j
  let h := (physicalShift C).re
  let r := fun x : ℝ => x - h
  have lim : Tendsto r atTop atTop := by
    apply tendsto_atTop.2
    intro M
    filter_upwards [eventually_ge_atTop (M+h)] with x hx
    exact le_sub_iff_add_le.mpr hx
  have tr (x : ℝ) : (r x : ℂ) = x - physicalShift C := by
    simp [r, h, shift_real]
  have sys : ∀ᶠ x : ℝ in atTop, HasDerivAt (Z ∘ r) (T (r x)) x ∧
      HasDerivAt (T ∘ r) (radialPotential C 0 0 x * Z (r x)) x := by
    filter_upwards [lim.eventually tail] with x hx
    have dr : HasDerivAt r 1 x := (hasDerivAt_id' x).sub_const h
    have e : radialPotential C (physicalShift C) 0 (r x) = radialPotential C 0 0 x := by
      simp [radialPotential, tr]
    exact ⟨by simpa using hx.2.2.1.scomp x dr, by simpa [e] using hx.2.2.2.scomp x dr⟩
  have z := vanish tu tw (tz.comp lim) (tt.comp lim)
    ((eventually_gt_atTop (0 : ℝ)).mono sol) sys
  filter_upwards [z, lim.eventually tail, eventually_gt_atTop 0] with a za ea pa
  filter_upwards [base, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pa)]
    with b eb pb ba Y V y v g
  have e := interval_wronskian ba (fun x hx => sol x (lt_of_lt_of_le pb hx.1)) g
  rw [← eb.1, ← eb.2, e, y, v, ← tr]
  simpa only [Function.comp_apply, ea.1, ea.2.1, L] using za

/-- Project the two selected analytic germs at a common physical radius.
The determinant is evaluated at the static center of the same germs. -/
theorem physical_projection {C μ : ℝ} {ρ : ℂ} {u H D G E : Bidisk}
    (eq : μ ^ 2 = 6 + (C - 4) ^ 2 / 64)
    (hs : ∀ k : ℤ, (k : ℂ) + 2 * μ ≠ 0)
    (hu : PhysicalSeries C ρ u)
    (hp : ColumnAt (2 * μ) u H D) (hn : ColumnAt (-(2 * μ)) u G E)
    (i : SelectedColumn (2 * μ) C ρ H D) (j : SelectedColumn (-(2 * μ)) C ρ G E) :
    ∃ m n : ℂ → ℂ, ∃ h d g e : ℂ → Bidisk,
      m C = μ ∧ n C = -(μ : ℂ) ∧ h C = H ∧ d C = D ∧ g C = G ∧ e C = E ∧
      (∀ᶠ c in 𝓝 (C : ℂ), m c = -n c ∧ m c ^ 2 = indexSquare c ∧
        (∃ v, PhysicalSeries c ρ v ∧ ColumnAt (2 * m c) v (h c) (d c)) ∧
        (∃ v, PhysicalSeries c ρ v ∧ ColumnAt (2 * n c) v (g c) (e c))) ∧
      ∀ᶠ a : ℝ in atTop,
        let L := translatedMode ρ n g e
        let U := translatedMode ρ m h d
        let y := fun p => L (p, a)
        let v := fun p => deriv (fun x => L (p, x)) a
        let z := fun p => U (p, a)
        let w := fun p => deriv (fun x => U (p, x)) a
        ProjectedPair C a y v z w ∧
          y (C, 0) * w (C, 0) - v (C, 0) * z (C, 0) = 2 * μ := by
  obtain ⟨m, h, d, mc, hc, dc, am, _, _, plus, pos⟩ := selected_germ eq i
  have neg : (-μ) ^ 2 = 6 + (C - 4) ^ 2 / 64 := by rw [neg_sq, eq]
  obtain ⟨n, g, e, nc, gc, ec, an, _, _, minus, neg⟩ :=
    selected_germ neg (by rw [ofReal_neg, mul_neg]; exact j)
  rw [ofReal_neg] at nc
  have sep : m C - n C ≠ 0 := by
    rw [mc, nc, ← ofReal_neg, ← ofReal_sub]
    exact ofReal_ne_zero.mpr (by nlinarith [sq_nonneg (C - 4)])
  refine ⟨m, n, h, d, g, e, mc, nc, hc, dc, gc, ec, ?_, ?_⟩
  · filter_upwards [plus, minus, (am.sub an).continuousAt.eventually_ne sep] with c l r b
    have p : (m c - n c) * (m c + n c) = 0 := by linear_combination l.1 - r.1
    exact ⟨eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp p).resolve_left b),
      l.1, l.2.2.2, r.2.2.2⟩
  have det := static_normalization (real_base_ne_zero C) hs hu hp hn i j
  have lim : Tendsto (fun a : ℝ => a - (physicalShift C).re) atTop atTop := by
    apply tendsto_atTop.2
    intro M
    filter_upwards [eventually_ge_atTop (M + (physicalShift C).re)] with a ha
    exact le_sub_iff_add_le.mpr ha
  have hi := continuous_ofReal.continuousAt.tendsto.comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have small : Tendsto (fun r : ℝ => (r : ℂ)⁻¹ / ρ) atTop (𝓝 0) := by
    simpa [Function.comp_def] using! hi.div_const ρ
  filter_upwards [pos, neg, (small.comp lim).eventually det, eventually_gt_atTop 0,
    eventually_gt_atTop (physicalShift C).re] with a p q b ha big
  refine ⟨projected_pair ha q.1 q.2 p.1 p.2, ?_⟩
  have cut : (a : ℂ) - physicalShift C ∈ slitPlane :=
    Or.inl (by simpa [sub_re] using sub_pos.mpr big)
  have b' := b _ cut (by simp [shift_real])
  dsimp only [translatedMode]
  rw [nc, gc, ec, mc, hc, dc]
  rw [deriv_comp_sub_const (fun x => energyMode ρ (μ : ℂ) 0 x H D),
    deriv_comp_sub_const (fun x => energyMode ρ (-(μ : ℂ)) 0 x G E)]
  exact b'

/-- For every neutral solution the static regular coefficient vanishes.
The common normalization fixes the product of the two surviving entries. -/
theorem neutral_projection {C μ : ℝ} {ρ : ℂ} {u H D G E : Bidisk} {f : ℂ → ℂ}
    (hm : 2 < μ) (eq : μ ^ 2 = 6 + (C - 4) ^ 2 / 64) (nz : ρ ≠ 0)
    (hs : ∀ k : ℤ, (k : ℂ) + 2 * μ ≠ 0)
    (hu : PhysicalSeries C ρ u)
    (hp : ColumnAt (2 * μ) u H D) (hn : ColumnAt (-(2 * μ)) u G E)
    (i : SelectedColumn (2 * μ) C ρ H D) (j : SelectedColumn (-(2 * μ)) C ρ G E)
    (neutral : NeutralSolution C f) :
    let L := fun x => energyMode ρ (-(μ : ℂ)) 0 x G E
    let U := fun x => energyMode ρ μ 0 x H D
    ∀ᶠ a : ℝ in atTop, ∀ᶠ b : ℝ in 𝓝[>] 0, ∀ Y V : ℝ → ℂ, ∀ g e S Q R P : ℂ,
      let r := (a : ℂ) - physicalShift C
      Y a = L r → V a = deriv L r →
      (∀ x ∈ Icc b a, HasDerivAt Y (V x) x ∧
        HasDerivAt V (radialPotential C 0 0 x * Y x) x) →
      f b * e - deriv f b * g = 3 / 2 →
      S * f b + Q * g = Y b → S * deriv f b + Q * e = V b →
      3 / 2 * (S * P - Q * R) = Y a * deriv U r - V a * U r →
      Q = 0 ∧ S ≠ 0 ∧ P ≠ 0 ∧ 3 * S * P / 2 = 2 * μ := by
  intro L U
  have ht (k : ℤ) : (k : ℂ) + -(2 * μ) ≠ 0 := by
    intro e
    apply hs (-k)
    rw [Int.cast_neg]
    linear_combination -e
  have z := threshold_contact hm eq nz ht hu hn j neutral
  have det := static_normalization (real_base_ne_zero C) hs hu hp hn i j
  have large : Tendsto (fun x : ℝ => ‖(x : ℂ) - physicalShift C‖) atTop atTop := by
    apply tendsto_atTop.2
    intro M
    filter_upwards [eventually_ge_atTop (M + (physicalShift C).re)] with x hx
    apply le_trans _ (re_le_norm _)
    rw [sub_re, ofReal_re]
    linarith
  rw [tendsto_norm_atTop_iff_cobounded] at large
  have small : Tendsto (fun x : ℝ => ((x : ℂ) - physicalShift C)⁻¹ / ρ) atTop (𝓝 0) := by
    simpa using (tendsto_inv₀_cobounded.comp large).div_const ρ
  filter_upwards [z, small.eventually det, eventually_gt_atTop (physicalShift C).re] with a h o ha
  filter_upwards [h] with b l Y V g e S Q R P r y v ode basis value slope outer
  have zero := l Y V y v ode
  have cut : r ∈ slitPlane := Or.inl (by simpa [r, sub_re] using sub_pos.mpr ha)
  rw [y, v] at outer
  have hμ := ofReal_ne_zero.mpr (show μ ≠ 0 by linarith)
  obtain ⟨iffQ, product⟩ := neutral_minor basis value slope (outer.trans (o r cut rfl)) hμ
  exact ⟨iffQ.mp zero, product zero⟩

end
end GororobaMath.Cataldo
