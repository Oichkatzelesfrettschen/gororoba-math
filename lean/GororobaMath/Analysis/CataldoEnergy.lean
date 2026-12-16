/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoSegment

/-!
# Energy coordinates for the exterior series

Reflection kills odd powers of the scaled frequency. Halving the second
index of each monomial gives a bounded linear operation on coefficients.
This construction keeps the parameter neighborhood independent of the
choice of square root.
-/

@[expose] public section
open Filter Topology
open scoped lp
namespace GororobaMath.Cataldo
noncomputable section

def halfMode (i : ℕ × ℕ) : Bidisk := monomial (i.1, i.2 / 2)

theorem half_bound (i) : ‖halfMode i‖ ≤ 1 := (mono_norm _).le

def energyCoefficients : BidiskOp := liftFamily halfMode half_bound

private theorem read_mode {p : ℂ × ℂ}
    (h : ∀ u : Bidisk, HasSum (fun i : ℕ × ℕ => u i * (p.1 ^ i.1 * p.2 ^ i.2)) (readSeries p u))
    (i : ℕ × ℕ) : readSeries p (monomial i) = p.1 ^ i.1 * p.2 ^ i.2 := by
  apply (h _).unique
  apply (hasSum_ite_eq i (p.1 ^ i.1 * p.2 ^ i.2)).congr_fun
  intro j
  by_cases h : i = j
  · subst j
    simp [monomial]
  · simp [monomial, Ne.symm h]

theorem energy_descent :
    ∀ᶠ p : ℂ × ℂ in 𝓝 0, ∀ u : Bidisk, reflectY u = u →
      HasSum (fun i : ℕ × ℕ => u i * (p.1 ^ i.1 * p.2 ^ i.2))
        (readSeries (p.1, p.2 ^ 2) (energyCoefficients u)) := by
  have hc : ContinuousAt (fun p : ℂ × ℂ => (p.1, p.2 ^ 2)) 0 := by fun_prop
  have ht : Tendsto (fun p : ℂ × ℂ => (p.1, p.2 ^ 2)) (𝓝 0) (𝓝 0) := by
    change Tendsto _ _ (𝓝 ((0 : ℂ), (0 : ℂ)))
    simpa [ContinuousAt] using hc
  filter_upwards [ht.eventually read_sum] with p hp u hu
  let q := (p.1, p.2 ^ 2)
  have hs := (lift_summable halfMode half_bound u).hasSum.mapL (readSeries q)
  apply hs.congr_fun
  intro i
  symm
  rw [map_smul, smul_eq_mul, halfMode, read_mode hp]
  rcases Nat.even_or_odd i.2 with h | h
  · have e : 2 * (i.2 / 2) = i.2 := by obtain ⟨k, hk⟩ := h; omega
    change u i * (p.1 ^ i.1 * (p.2 ^ 2) ^ (i.2 / 2)) = _
    rw [← pow_mul, e]
  · have e := reflect_mode u i
    rw [hu, h.neg_one_pow, neg_one_mul] at e
    have z : u i = 0 := by linear_combination e / 2
    simp [z]

open Physical Complex

/-- Squaring the second scaled coordinate replaces k² by z/3. -/
def energyPoint (ρ z r : ℂ) := (r⁻¹ / ρ, z / 3 * (r / ρ) ^ 2)

def energyValue (ρ z r : ℂ) (u : Bidisk) :=
  readSeries (energyPoint ρ z r) (energyCoefficients u)

theorem energy_value :
    ∀ᶠ p : ℂ × ℂ in 𝓝 0, ∀ ρ z k r : ℂ, p = point ρ k r → z = 3 * k ^ 2 →
      ∀ u : Bidisk, reflectY u = u → energyValue ρ z r u = readSeries p u := by
  filter_upwards [energy_descent, read_sum] with p h a ρ z k r eq hz u hu
  have e : energyPoint ρ z r = (p.1, p.2 ^ 2) := by
    rw [eq, hz]
    ext1
    · rfl
    simp only [point, energyPoint, div_eq_mul_inv]
    ring
  unfold energyValue
  rw [e]
  exact (h u hu).unique (a u)

/-- The radial power uses the translated radius alone. -/
def energyMode (ρ μ z r : ℂ) (H D : Bidisk) :=
  exp ((1 / 2 + μ + energyValue ρ z r D) * log r) * (1 + energyValue ρ z r H)

theorem energy_mode {ρ μ z k r : ℂ} {H D : Bidisk}
    (hk : k ≠ 0) (hr : r ≠ 0) (split : log (k * r) = log k + log r)
    (h : energyValue ρ z r H = readSeries (point ρ k r) H)
    (d : energyValue ρ z r D = readSeries (point ρ k r) D) :
    mode μ ρ H D k r = exp ((1 / 2 + μ + energyValue ρ z r D) * log k) *
      energyMode ρ μ z r H D := by
  have e : orbit (base ρ k) (branchLog k r) = point ρ k r := by
    simp only [orbit, base, branchLog, exp_neg, exp_log (mul_ne_zero hk hr), point]
    ext1
    · rw [mul_inv, div_eq_mul_inv, div_eq_mul_inv]
      field_simp
    · ring
  simp only [mode, logColumn, along, e, energyMode, h, d]
  simp only [branchLog, split, ← mul_assoc, ← exp_add]
  congr 2
  ring

theorem energy_overlap :
    ∀ᶠ p : ℂ × ℂ in 𝓝 0, ∀ (ρ μ k : ℂ) (r : ℝ), 0 < r → k ≠ 0 → p = point ρ k r →
      ∀ H D : Bidisk, reflectY H = H → reflectY D = D →
        mode μ ρ H D k r =
          exp ((1 / 2 + μ + energyValue ρ (3 * k ^ 2) r D) * log k) *
          energyMode ρ μ (3 * k ^ 2) r H D := by
  filter_upwards [energy_value] with p ev ρ μ k r hr hk eq H D hh hd
  subst p
  apply energy_mode hk (ofReal_ne_zero.mpr hr.ne')
  · rw [log_mul_ofReal r hr k hk, ofReal_log hr.le, add_comm]
  · exact ev ρ _ k r rfl rfl H hh
  · exact ev ρ _ k r rfl rfl D hd

abbrev EnergyInput := (ℂ × ℂ) × ℂ

def translatedMode (ρ : ℂ) (m : ℂ → ℂ) (H D : ℂ → Bidisk) (p : EnergyInput) :=
  energyMode ρ (m p.1.1) p.1.2 (p.2 - physicalShift p.1.1) (H p.1.1) (D p.1.1)

theorem translated_data {ρ C : ℂ} {m : ℂ → ℂ} {H D : ℂ → Bidisk}
    (hb : indicialBase C ≠ 0) (hm : AnalyticAt ℂ m C)
    (hh : AnalyticAt ℂ H C) (hd : AnalyticAt ℂ D C) :
    ∀ᶠ t : ℂ in 𝓝 0, ∀ a : ℂ, t = (a - physicalShift C)⁻¹ / ρ →
      a - physicalShift C ∈ slitPlane →
      let F := translatedMode ρ m H D
      AnalyticAt ℂ (fun p => F (p, a)) (C, 0) ∧
      AnalyticAt ℂ (fun p => deriv (fun x => F (p, x)) a) (C, 0) := by
  have lim : Tendsto (fun t : ℂ => (t, (0 : ℂ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [lim.eventually read_analytic.eventually_analyticAt] with t ht a eq cut
  intro F
  let b : ℂ × ℂ := (C, 0)
  let x : EnergyInput := (b, a)
  let c := fun p : EnergyInput => p.1.1
  let r := fun p : EnergyInput => p.2 - physicalShift (c p)
  have ac : AnalyticAt ℂ c x := analyticAt_fst.comp analyticAt_fst
  have ar : AnalyticAt ℂ r x := analyticAt_snd.sub ((shift_analytic hb).fun_comp ac)
  have al : AnalyticAt ℂ log (r x) := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [isOpen_slitPlane.eventually_mem cut] with y hy using differentiableAt_log hy
  let q := fun p : EnergyInput => energyPoint ρ p.1.2 (r p)
  have aq : AnalyticAt ℂ q x := by
    have az : AnalyticAt ℂ (fun p : EnergyInput => p.1.2) x :=
      analyticAt_snd.comp analyticAt_fst
    exact ((ar.inv (slitPlane_ne_zero cut)).div_const).prod
      (az.div_const.mul (ar.div_const.pow 2))
  have atq : AnalyticAt ℂ readSeries (q x) := by
    simpa [q, x, b, energyPoint, r, c, eq] using ht
  have av (U : ℂ → Bidisk) (hu : AnalyticAt ℂ U C) :
      AnalyticAt ℂ (fun p : EnergyInput => energyValue ρ p.1.2 (r p) (U (c p))) x := by
    let app : Bidisk →L[ℂ] (Bidisk →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ
    have au := (energyCoefficients.analyticAt _).comp (hu.fun_comp ac)
    exact (app.analyticAt_bilinear _).comp (au.prod (atq.fun_comp aq))
  have af : AnalyticAt ℂ F x :=
    (((analyticAt_const.add (hm.fun_comp ac)).add (av D hd)).mul
      (al.fun_comp ar)).cexp.mul (analyticAt_const.add (av H hh))
  have ins : AnalyticAt ℂ (fun p : ℂ × ℂ => (p, a)) b := analyticAt_id.prod analyticAt_const
  refine ⟨af.comp (f := fun p => (p, a)) ins, ?_⟩
  have ad : AnalyticAt ℂ (fun p => fderiv ℂ F (p, a) (0, 1)) b :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0, 1) : EnergyInput)).analyticAt _).comp
      (af.fderiv.comp (f := fun p => (p, a)) ins)
  apply ad.congr
  filter_upwards [ins.continuousAt.tendsto.eventually af.eventually_analyticAt] with p hp
  exact (hp.differentiableAt.hasFDerivAt.comp_hasDerivAt a
    (HasDerivAt.prodMk (hasDerivAt_const a p) (hasDerivAt_id' a))).deriv.symm

def indexSquare (c : ℂ) := 6 + (c - 4) ^ 2 / 64

/-- Normalize a square root by its value at the center, retaining either sign. -/
theorem signed_index {C μ : ℝ} (eq : μ ^ 2 = 6 + (C - 4) ^ 2 / 64) :
    ∃ m : ℂ → ℂ, AnalyticAt ℂ m C ∧ m C = μ ∧ ∀ᶠ c in 𝓝 (C : ℂ),
      m c ^ 2 = indexSquare c := by
  have e : indexSquare C = (μ : ℂ) ^ 2 := by unfold indexSquare; exact_mod_cast eq.symm
  have n : indexSquare C ≠ 0 := by
    rw [e]
    have h : μ ≠ 0 := by nlinarith [sq_nonneg (C - 4)]
    exact pow_ne_zero _ (ofReal_ne_zero.mpr h)
  let f := fun c => indexSquare c / indexSquare C
  have u : f C = 1 := div_self n
  have a : AnalyticAt ℂ f C := by unfold f indexSquare; fun_prop
  have cut : f C ∈ slitPlane := u.symm ▸ one_mem_slitPlane
  have al : AnalyticAt ℂ log (f C) := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [isOpen_slitPlane.eventually_mem cut] with y hy using differentiableAt_log hy
  refine ⟨fun c => μ * exp (log (f c) / 2),
    analyticAt_const.mul ((al.fun_comp a).div_const.cexp), by simp [u], ?_⟩
  filter_upwards [a.continuousAt.eventually (isOpen_slitPlane.eventually_mem cut)] with c hc
  rw [mul_pow, sq (exp _), ← exp_add, add_halves, exp_log (slitPlane_ne_zero hc), ← e]
  exact mul_div_cancel₀ _ n

/-- The input series represents the translated physical potential. Each small
scale supplies analytic exterior Cauchy data in stiffness and energy. -/
theorem exterior_data {C μ : ℝ} (lo : 327 / 100 ≤ C) (hi : C ≤ 105 / 32)
    (eq : μ ^ 2 = 6 + (C - 4) ^ 2 / 64) :
    ∃ m : ℂ → ℂ, m C = μ ∧ AnalyticAt ℂ m C ∧
      ∀ᶠ ρ : ℂ in 𝓝 0, ∃ H D : ℂ → Bidisk,
        (∀ᶠ c in 𝓝 (C : ℂ), m c ^ 2 = indexSquare c ∧ reflectY (H c) = H c ∧
          reflectY (D c) = D c ∧ ∃ u, PhysicalSeries c ρ u ∧ ColumnAt (2 * m c) u (H c) (D c)) ∧
        ∀ᶠ a : ℝ in atTop, 0 < a ∧ (a : ℂ) - physicalShift C ∈ slitPlane ∧
          let F := translatedMode ρ m H D
          AnalyticAt ℂ (fun p => F (p, a)) (C, 0) ∧
          AnalyticAt ℂ (fun p => deriv (fun x => F (p, x)) a) (C, 0) := by
  obtain ⟨m, am, mc, em⟩ := signed_index eq
  obtain ⟨u, au, zu, _, rep, both⟩ := joint_columns lo hi eq
  obtain ⟨H, D, branch, _, _, col⟩ := both μ (Or.inl rfl)
  let g := fun p : ClosureScale => (2 * m p.1, p)
  let v := fun p : ClosureScale => (2 * m p.1, u p)
  let b : ClosureScale := (C, 0)
  have eg : g b = (↑(2 * μ : ℝ), b) := by simp [g, b, mc]
  have ev : v b = (↑(2 * μ : ℝ), 0) := by simp [v, b, mc, zu]
  have ag : AnalyticAt ℂ g b :=
    (analyticAt_const.mul (am.fun_comp (f := Prod.fst) analyticAt_fst)).prod analyticAt_id
  have av : AnalyticAt ℂ v b :=
    (analyticAt_const.mul (am.fun_comp (f := Prod.fst) analyticAt_fst)).prod au
  have ah : AnalyticAt ℂ H (v b) := ev ▸ branch.1
  have ad : AnalyticAt ℂ D (v b) := ev ▸ branch.2.1
  have near := ag.continuousAt.tendsto
  rw [eg] at near
  have good := (near.eventually col).and rep
  have lim : Tendsto (fun ρ : ℂ => ((C : ℂ), ρ)) (𝓝 0) (𝓝 b) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  refine ⟨m, mc, am, ?_⟩
  filter_upwards [lim.eventually good.eventually_nhds,
    lim.eventually (ah.fun_comp av).eventually_analyticAt,
    lim.eventually (ad.fun_comp av).eventually_analyticAt] with ρ h hh hd
  let i := fun c : ℂ => (c, ρ)
  have ai : AnalyticAt ℂ i C := analyticAt_id.prod analyticAt_const
  refine ⟨fun c => H (v (i c)), fun c => D (v (i c)), ?_, ?_⟩
  · filter_upwards [em, ai.continuousAt.tendsto.eventually h] with c ec hc
    exact ⟨ec, hc.1.2.1, hc.1.2.2, u (i c), hc.2.2.2, hc.1.1⟩
  have data := translated_data (ρ := ρ) (real_base_ne_zero C) am
    (hh.fun_comp (f := i) (x := (C : ℂ)) ai) (hd.fun_comp (f := i) (x := (C : ℂ)) ai)
  let r := fun a : ℝ => (a : ℂ) - physicalShift C
  have large : Tendsto (fun a => ‖r a‖) atTop atTop := by
    apply tendsto_atTop.2
    intro M
    filter_upwards [eventually_ge_atTop (M + (physicalShift C).re)] with a ha
    apply le_trans _ (re_le_norm (r a))
    simp only [r, sub_re, ofReal_re]
    linarith
  have small : Tendsto (fun a => (r a)⁻¹ / ρ) atTop (𝓝 0) := by
    rw [tendsto_norm_atTop_iff_cobounded] at large
    simpa using (tendsto_inv₀_cobounded.comp large).div_const ρ
  filter_upwards [small.eventually data, eventually_gt_atTop 0,
    eventually_gt_atTop (physicalShift C).re] with a ha pos lt
  have cut : r a ∈ slitPlane := Or.inl (by simpa [r] using sub_pos.mpr lt)
  exact ⟨pos, cut, ha a rfl cut⟩

open Set

theorem interval_wronskian {a b : ℝ} (ba : b < a) {Y V Z W U : ℝ → ℂ}
    (h : ∀ x ∈ Icc b a, HasDerivAt Y (V x) x ∧ HasDerivAt V (U x * Y x) x)
    (g : ∀ x ∈ Icc b a, HasDerivAt Z (W x) x ∧ HasDerivAt W (U x * Z x) x) :
    Y b * W b - V b * Z b = Y a * W a - V a * Z a := by
  let L := fun x => Y x * W x - V x * Z x
  have d (x) (hx : x ∈ Icc b a) : HasDerivWithinAt L 0 (Icc b a) x := by
    obtain ⟨i, j⟩ := h x hx
    obtain ⟨k, l⟩ := g x hx
    have e := (i.mul l).sub (j.mul k)
    convert e.hasDerivWithinAt using 1
    ring
  have le := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0 : ℂ)) (C := 0) d (by simp) (convex_Icc b a)
    (right_mem_Icc.mpr ba.le) (left_mem_Icc.mpr ba.le)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [zero_mul] using le))

def ProjectedPair (C : ℂ) (a : ℝ) (y v u w : ℂ × ℂ → ℂ) : Prop :=
    ∃ ε : ℂ, ε ≠ 0 ∧ ∃ H G : ℂ × ℂ → Bidisk, ∃ δ : ℝ, 0 < δ ∧
      (∀ᶠ p in 𝓝 (C, (0 : ℂ)), ∀ k : ℂ, p.2 = 3 * k ^ 2 →
        ∀ x ∈ halfDisk δ,
          let f := throatMode (3 / 2) ε (H p)
          let g := throatMode (-(3 / 2)) ε (G p)
          HasDerivAt f (deriv f x) x ∧ HasDerivAt g (deriv g x) x ∧
          HasDerivAt (deriv f) (radialPotential p.1 0 k x * f x) x ∧
          HasDerivAt (deriv g) (radialPotential p.1 0 k x * g x) x ∧
          f x * deriv g x - deriv f x * g x = 3 / 2) ∧
      ∀ᶠ b : ℝ in 𝓝[>] 0, b < a ∧ (b : ℂ) ∈ halfDisk δ ∧
        ∃ A B : ℂ × ℂ → ℂ × ℂ, AnalyticAt ℂ A (C, 0) ∧ AnalyticAt ℂ B (C, 0) ∧
          ∀ᶠ p in 𝓝 (C, (0 : ℂ)),
            let f := throatMode (3 / 2) ε (H p)
            let g := throatMode (-(3 / 2)) ε (G p)
            let col := fun (c : ℂ × ℂ) (j l : ℂ) =>
              ∃ Y V : ℝ → ℂ, Y a = j ∧ V a = l ∧
                (∀ k : ℂ, p.2 = 3 * k ^ 2 → ∀ x ∈ Icc b a, HasDerivAt Y (V x) x ∧
                  HasDerivAt V (radialPotential p.1 0 k x * Y x) x) ∧
                c.1 * f b + c.2 * g b = Y b ∧ c.1 * deriv f b + c.2 * deriv g b = V b
            (throatFactor ε (H p) 0 = 1 ∧ throatFactor ε (G p) 0 = 1 ∧
              f b * deriv g b - deriv f b * g b = 3 / 2) ∧
            col (A p) (y p) (v p) ∧ col (B p) (u p) (w p) ∧
              3 / 2 * ((A p).1 * (B p).2 - (A p).2 * (B p).1) =
                y p * w p - v p * u p

/-- A common basis gives a single normalization for both amplitudes.
The determinant on the right uses the supplied data at the outer radius. -/
theorem projected_pair {C : ℂ} {a : ℝ} (ha : 0 < a) {y v u w : ℂ × ℂ → ℂ}
    (ay : AnalyticAt ℂ y (C, 0)) (av : AnalyticAt ℂ v (C, 0))
    (au : AnalyticAt ℂ u (C, 0)) (aw : AnalyticAt ℂ w (C, 0)) :
    ProjectedPair C a y v u w := by
  obtain ⟨ε, ne, H, G, δ, hd, basis, project⟩ := throat_transport C 0 ha
  refine ⟨ε, ne, H, G, δ, hd, ?_, ?_⟩
  · filter_upwards [basis] with p hp using hp.2.2
  filter_upwards [project] with b hb
  obtain ⟨Y, V, A, aa, hY, cY⟩ := hb.2.2 y v ay av
  obtain ⟨Z, W, B, ab, hZ, cZ⟩ := hb.2.2 u w au aw
  refine ⟨hb.1, hb.2.1, A, B, aa, ab, ?_⟩
  filter_upwards [basis, cY, cZ] with p hp i j
  intro f g col
  have l := (i (A p).1 (A p).2).mpr rfl
  have r := (j (B p).1 (B p).2).mpr rfl
  obtain ⟨y₀, v₀, h⟩ := hY p
  obtain ⟨z₀, w₀, k⟩ := hZ p
  obtain ⟨t, ht⟩ : ∃ t : ℂ, p.2 = 3 * t ^ 2 := by
    refine ⟨(p.2 / 3) ^ ((↑(2 : ℕ) : ℂ)⁻¹), ?_⟩
    rw [cpow_nat_inv_pow _ (by decide : 2 ≠ 0)]
    ring
  have det := (hp.2.2 t ht b hb.2.1).2.2.2.2
  refine ⟨⟨hp.1, hp.2.1, det⟩, ⟨Y p, V p, y₀, v₀, h, l⟩, ⟨Z p, W p, z₀, w₀, k, r⟩, ?_⟩
  have e := interval_wronskian hb.1 (U := fun x => radialPotential p.1 0 t x)
    (h t ht) (k t ht)
  rw [y₀, v₀, z₀, w₀, ← l.1, ← l.2, ← r.1, ← r.2] at e
  rw [← e]
  nth_rw 1 [← det]
  ring

/-- Both signs use one positive scale, one fixed physical radius and one
normalized throat basis. The outer determinant remains unevaluated. -/
theorem analytic_amplitudes {C μ : ℝ} (lo : 327 / 100 ≤ C) (hi : C ≤ 105 / 32)
    (pos : 0 < μ) (eq : μ ^ 2 = 6 + (C - 4) ^ 2 / 64) :
    ∃ m n : ℂ → ℂ, m C = -(μ : ℂ) ∧ n C = μ ∧ AnalyticAt ℂ m C ∧ AnalyticAt ℂ n C ∧
      ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ ∧ ∃ H D G E : ℂ → Bidisk,
        (∀ᶠ c in 𝓝 (C : ℂ), m c = -n c ∧ n c ^ 2 = indexSquare c ∧
          reflectY (H c) = H c ∧ reflectY (D c) = D c ∧
          reflectY (G c) = G c ∧ reflectY (E c) = E c ∧
          (∃ u, PhysicalSeries c ρ u ∧ ColumnAt (2 * m c) u (H c) (D c)) ∧
          (∃ v, PhysicalSeries c ρ v ∧ ColumnAt (2 * n c) v (G c) (E c))) ∧
        ∀ᶠ a : ℝ in atTop, 0 < a ∧ (a : ℂ) - physicalShift C ∈ slitPlane ∧
          let F := translatedMode ρ m H D
          let L := translatedMode ρ n G E
          ProjectedPair C a (fun p => F (p, a)) (fun p => deriv (fun x => F (p, x)) a)
            (fun p => L (p, a)) (fun p => deriv (fun x => L (p, x)) a) := by
  obtain ⟨m, mc, am, left⟩ := exterior_data (μ := -μ) lo hi (by rw [neg_sq, eq])
  obtain ⟨n, nc, an, right⟩ := exterior_data lo hi eq
  rw [ofReal_neg] at mc
  have sep : m C - n C ≠ 0 := by
    rw [mc, nc, ← ofReal_neg, ← ofReal_sub]
    exact ofReal_ne_zero.mpr (by linarith)
  have lim : Tendsto (fun ρ : ℝ => (ρ : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine ⟨m, n, mc, nc, am, an, ?_⟩
  filter_upwards [self_mem_nhdsWithin, lim.eventually left, lim.eventually right] with ρ hr l r
  obtain ⟨H, D, h, x⟩ := l
  obtain ⟨G, E, g, y⟩ := r
  refine ⟨hr, H, D, G, E, ?_, ?_⟩
  · filter_upwards [h, g, (am.sub an).continuousAt.eventually_ne sep] with c i j ne
    have z : (m c - n c) * (m c + n c) = 0 := by linear_combination i.1 - j.1
    exact ⟨eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp z).resolve_left ne),
      j.1, i.2.1, i.2.2.1, j.2.1, j.2.2.1, i.2.2.2, j.2.2.2⟩
  filter_upwards [x, y] with a i j
  exact ⟨i.1, i.2.1, projected_pair i.1 i.2.2.1 i.2.2.2 j.2.2.1 j.2.2.2⟩

/-- The neutral condition is collinearity with the singular throat mode.
A nonzero outer Wronskian then excludes either zero diagonal entry. -/
theorem neutral_minor {f d g e y v S Q R P m : ℂ}
    (basis : f * e - d * g = 3 / 2) (value : S * f + Q * g = y)
    (slope : S * d + Q * e = v)
    (outer : 3 / 2 * (S * P - Q * R) = 2 * m) (hm : m ≠ 0) :
    (f * v - d * y = 0 ↔ Q = 0) ∧
      (f * v - d * y = 0 → S ≠ 0 ∧ P ≠ 0 ∧ 3 * S * P / 2 = 2 * m) := by
  have h : f * v - d * y = Q * (3 / 2) := by
    rw [← value, ← slope, ← basis]
    ring
  have iffQ : f * v - d * y = 0 ↔ Q = 0 := by
    rw [h, mul_eq_zero]
    norm_num
  refine ⟨iffQ, fun a => ?_⟩
  rw [iffQ.mp a, zero_mul, sub_zero] at outer
  have n : S * P ≠ 0 := by
    intro z
    rw [z, mul_zero] at outer
    exact mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hm outer.symm
  exact ⟨(mul_ne_zero_iff.mp n).1, (mul_ne_zero_iff.mp n).2, by linear_combination outer⟩


end
end GororobaMath.Cataldo
