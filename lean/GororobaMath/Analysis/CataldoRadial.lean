/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoGap

/-!
# Logarithmic differentiation of the bidisk columns

The path (t exp(−z), y exp z) fixes the product. Its infinitesimal
generator multiplies mode (i,j) by j−i. Differentiating evaluation
in the dual space keeps the unbounded weight off the coefficient space.
-/

@[expose] public section

open Filter Topology Complex

namespace GororobaMath.Cataldo

noncomputable section

abbrev SeriesDual := Bidisk →L[ℂ] ℂ

def orbit (p : ℂ × ℂ) (z : ℂ) := (p.1 * exp (-z), p.2 * exp z)

def along (p : ℂ × ℂ) (f : Bidisk) (z : ℂ) := readSeries (orbit p z) f

private def Regular (p : ℂ × ℂ) : Prop :=
  AnalyticAt ℂ readSeries p ∧
  (∀ᶠ q in 𝓝 p, ∀ u : Bidisk,
    HasSum (fun i : ℕ × ℕ => u i * (q.1 ^ i.1 * q.2 ^ i.2)) (readSeries q u)) ∧
  ‖p.1‖ < 1 ∧ ‖p.2‖ < 1

private theorem regular_near : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), Regular p := by
  filter_upwards [read_analytic.eventually_analyticAt, eventually_eventually_nhds.mpr read_sum,
    Metric.ball_mem_nhds (0 : ℂ × ℂ) zero_lt_one] with p ha he hp
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] at hp
  exact ⟨ha, he, hp⟩

private theorem coordinates {p : ℂ × ℂ} (hp : Regular p) :
    ∃ E : SeriesDual, (∀ f, HasDerivAt (along p f) (E f) 0) ∧
      (∀ i : ℕ × ℕ, E (monomial i) =
        (((i.2 : ℤ) - i.1 : ℤ) : ℂ) * readSeries p (monomial i)) ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), ∀ f g,
        along p (cauchyProduct f g) z = along p f z * along p g z) := by
  have ho : DifferentiableAt ℂ (orbit p) 0 := by unfold orbit; fun_prop
  have hz : orbit p 0 = p := by simp [orbit]
  have hl : Tendsto (orbit p) (𝓝 0) (𝓝 p) := by
    simpa only [hz] using ho.continuousAt.tendsto
  have hd := (show DifferentiableAt ℂ readSeries (orbit p 0) by
    rw [hz]; exact hp.1.differentiableAt).comp 0 ho
  let E := deriv (readSeries ∘ orbit p) 0
  have he (f) : HasDerivAt (along p f) (E f) 0 := by
    simpa [E, along, Function.comp_def] using!
      (hd.hasDerivAt.clm_apply (hasDerivAt_const (0 : ℂ) f))
  refine ⟨E, he, ?_, ?_⟩
  · intro i
    have eval (q : ℂ × ℂ) (h : HasSum (fun j : ℕ × ℕ =>
        monomial i j * (q.1 ^ j.1 * q.2 ^ j.2)) (readSeries q (monomial i))) :
        readSeries q (monomial i) = q.1 ^ i.1 * q.2 ^ i.2 := by
      rw [← h.tsum_eq, tsum_eq_single i]
      · simp [monomial]
      · intro j hj
        simp [monomial, Pi.single_eq_of_ne hj]
    let k := (((i.2 : ℤ) - i.1 : ℤ) : ℂ)
    have h : HasDerivAt (fun z => exp (k * z) * readSeries p (monomial i))
        (k * readSeries p (monomial i)) 0 := by
      simpa using! (((hasDerivAt_id' (0 : ℂ)).const_mul k).cexp.mul_const
        (readSeries p (monomial i)))
    apply (he (monomial i)).unique
    apply h.congr_of_eventuallyEq
    filter_upwards [hl.eventually hp.2.1] with z hq
    rw [along, eval _ (hq _), eval p (hp.2.1.self_of_nhds _)]
    simp only [orbit, mul_pow, ← Complex.exp_natCast_mul, k, Int.cast_sub, Int.cast_natCast]
    rw [sub_mul, sub_eq_add_neg, exp_add, mul_neg]
    ring
  · have h₁ := (continuous_fst.tendsto p).norm.eventually (gt_mem_nhds hp.2.2.1)
    have h₂ := (continuous_snd.tendsto p).norm.eventually (gt_mem_nhds hp.2.2.2)
    filter_upwards [hl.eventually hp.2.1, hl.eventually h₁, hl.eventually h₂] with z hq ht hy
    obtain ⟨ev, evs, _, hm⟩ := bidisk_evaluation _ _ ht.le hy.le
    have eq : readSeries (orbit p z) = ev :=
      ContinuousLinearMap.ext (fun f => (hq f).unique (evs f))
    simp only [along, eq, hm, implies_true]

private theorem euler {p : ℂ × ℂ} (E : SeriesDual) (a b j : BidiskOp) (s : ℂ)
    (he : ∀ i : ℕ × ℕ, E (monomial i) =
      (((i.2 : ℤ) - i.1 : ℤ) : ℂ) * readSeries p (monomial i))
    (hs : ∀ k : ℤ, (k : ℂ) + s ≠ 0)
    (act : ∀ i : ℕ × ℕ, let k := (i.2 : ℤ) - i.1
                        let v := (((k : ℂ) + s)⁻¹ : ℂ)
                        a (monomial i) = (v / k) • monomial i ∧
                        b (monomial i) = (if k = 0 then 0 else v) • monomial i ∧
                        j (monomial i) = (if k = 0 then v else 0) • monomial i) :
    (∀ f, E (a f) = readSeries p (b f)) ∧
    (∀ f, E (b f) = readSeries p f - s * (readSeries p (b f) + readSeries p (j f))) ∧
    (∀ f, E (j f) = 0) := by
  let R := readSeries p
  have A : E.comp a = R.comp b := by
    apply bidisk_basis_eq
    intro i
    simp only [ContinuousLinearMap.comp_apply, (act i).1, (act i).2.1, map_smul, he,
      smul_eq_mul, R]
    split
    next h => simp [h]
    next h => field_simp [Int.cast_ne_zero.mpr h]
  have B : E.comp b = R - s • (R.comp b + R.comp j) := by
    apply bidisk_basis_eq
    intro i
    simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply, add_apply,
      (act i).2.1, (act i).2.2, map_smul, he, smul_eq_mul, R]
    have hn := hs ((i.2 : ℤ) - i.1)
    split
    next h =>
      rw [h, Int.cast_zero, zero_add] at hn
      simp [h, hn]
    next h =>
      field_simp
      ring
  have J : E.comp j = 0 := by
    apply bidisk_basis_eq
    intro i
    simp only [ContinuousLinearMap.comp_apply, (act i).2.2, map_smul, he, smul_eq_mul]
    split
    next h => simp [h]
    next => simp
  exact ⟨DFunLike.congr_fun A, DFunLike.congr_fun B, DFunLike.congr_fun J⟩

local infixl:72 " ⋆ " => cauchyProduct

private theorem scalar_equation (s U H D T B : ℂ) :
    let M := s * D + D ^ 2
    let Q := B - (D + D) * (H - s * T) - M * T
    U + U * H - s * B - M - (D + D) * (Q - s * (H - s * T)) - M * (H - s * T) =
      (s ^ 2 / 4 + U - (s / 2 + D) ^ 2) * (1 + H) - 2 * (s / 2 + D) * Q := by
  dsimp only
  ring

private theorem orbit_system {s : ℂ} {u h d : Bidisk}
    (hs : ∀ k : ℤ, (k : ℂ) + s ≠ 0) (hc : ColumnAt s u h d) :
    ∃ Q : Bidisk, ∀ p, Regular p →
    let P := fun z => 1 + along p h z
    let ν := s / 2 + readSeries p d
    HasDerivAt (along p d) 0 0 ∧ HasDerivAt P (along p Q 0) 0 ∧
      HasDerivAt (along p Q)
        ((s ^ 2 / 4 + readSeries p u - ν ^ 2) * P 0 - 2 * ν * along p Q 0) 0 := by
  obtain ⟨a, b, j, act, hh, hd, hz, hf⟩ := hc
  let F := u + u ⋆ h
  let M := s • d + d ⋆ d
  let Q := b F - (d + d) ⋆ (h - s • b h) - M ⋆ b h
  refine ⟨Q, fun p hp => ?_⟩
  obtain ⟨E, de, he, hm⟩ := coordinates hp
  obtain ⟨A, B, J⟩ := euler E a b j s he hs act
  let R := readSeries p
  have zero (f) : along p f 0 = R f := by simp [along, orbit, R]
  have mul (f g) : R (f ⋆ g) = R f * R g := by
    simpa only [zero] using hm.self_of_nhds f g
  have rule (f g) : E (f ⋆ g) = E f * R g + R f * E g := by
    have z := (de f).mul (de g)
    rw [zero, zero] at z
    apply (de (f ⋆ g)).unique
    exact z.congr_of_eventuallyEq (hm.mono fun _ hx => hx f g)
  have ed : E d = 0 := by rw [hd, J]
  have jd : j (d ⋆ d) = d ⋆ (j d) := by
    have sym (i : ℕ × ℕ) : j (monomial i) =
        (if (i.2 : ℤ) - i.1 = 0 then s⁻¹ else 0) • monomial i := by
      rw [(act i).2.2]
      split
      next e => simp [e]
      next => rfl
    rw [hd]
    exact diagonal_commutes j j (fun k => if k = 0 then s⁻¹ else 0)
      sym (fun i => ⟨_, sym i⟩) _ _
  have proj : s * R (j F) = s * R d + R d ^ 2 := by
    have t : j F = d + j (d ⋆ d) := by
      rw [map_sub] at hd
      exact (sub_eq_iff_eq_add.mp hd.symm)
    rw [t, map_add, jd, mul]
    have fix : s * R (j d) = R d := (map_smul R s (j d)).symm.trans (congrArg R hf)
    linear_combination R d * fix
  have eM : E M = 0 := by simp [M, rule, ed]
  have eh : E h = R Q := by
    conv_lhs => rw [hh]
    simp only [Q, F, M, map_sub E, map_sub R, map_add E, map_smul E,
      rule, ed, A, B, hz, map_zero, mul, map_smul R, smul_eq_mul]
    ring
  have q : R Q = R (b F) - (R d + R d) * (R h - s * R (b h)) -
      (s * R d + R d ^ 2) * R (b h) := by
    simp only [Q, M, map_sub R, map_add R, mul, map_smul R, smul_eq_mul, sq]
  refine ⟨ed ▸ de d, ?_, ?_⟩
  · rw [zero, ← eh]
    exact (de h).const_add 1
  · apply (de Q).congr_deriv
    change E Q = _ * (1 + along p h 0) - _ * along p Q 0
    rw [zero, zero]
    have e : E Q = R F - s * (R (b F) + R (j F)) -
        (R d + R d) * (R Q - s * (R h - s * R (b h))) -
        R M * (R h - s * R (b h)) := by
      conv_lhs => unfold Q
      simp only [map_sub, rule, eM, map_add E, map_add R, ed, B, eh, hz, map_zero, map_smul E,
        smul_eq_mul]
      unfold R at *; ring
    rw [e, q, mul_add s (R (b F)), proj]
    have f : R F = R u + R u * R h := by unfold F; rw [map_add, mul]
    have m : R M = s * R d + R d ^ 2 := by
      simp only [M, map_add R, map_smul R, smul_eq_mul, mul, sq]
    rw [f, m]
    convert scalar_equation s (R u) (R h) (R d) (R (b h)) (R (b F)) using 1
    ring

private theorem translate_deriv (p : ℂ × ℂ) (z : ℂ) (f : Bidisk) (v : ℂ)
    (h : HasDerivAt (along (orbit p z) f) v 0) :
    HasDerivAt (along p f) v z := by
  have he : along p f = fun t => along (orbit p z) f (t - z) := by
    funext t
    simp only [along, orbit, mul_assoc, ← exp_add, add_sub_cancel]
    rw [show -z + -(t - z) = -t by ring]
  rw [he]
  have h' : HasDerivAt (along (orbit p z) f) v (z - z) := by simpa
  simpa using! h'.comp (h := fun t => t - z) z ((hasDerivAt_id' z).sub_const z)

/-- The carrier and the logarithmic derivative use one coefficient
family Q for every evaluation point of both variables. -/
def logColumn (s : ℂ) (h d : Bidisk) (p : ℂ × ℂ) (z : ℂ) :=
  exp ((s / 2 + along p d z) * z) * (1 + along p h z)

def logSlope (s : ℂ) (h d Q : Bidisk) (p : ℂ × ℂ) (z : ℂ) :=
  let ν := s / 2 + along p d z
  exp (ν * z) * (ν * (1 + along p h z) + along p Q z)

theorem log_system {s : ℂ} {u h d : Bidisk}
    (hs : ∀ k : ℤ, (k : ℂ) + s ≠ 0) (hc : ColumnAt s u h d) :
    ∃ Q : Bidisk, ∀ᶠ q in 𝓝 (0 : ℂ × ℂ), ∀ p z, orbit p z = q →
      HasDerivAt (along p d) 0 z ∧
      HasDerivAt (logColumn s h d p) (logSlope s h d Q p z) z ∧
      HasDerivAt (logSlope s h d Q p)
        ((s ^ 2 / 4 + readSeries q u) * logColumn s h d p z) z := by
  obtain ⟨Q, hQ⟩ := orbit_system hs hc
  refine ⟨Q, ?_⟩
  filter_upwards [regular_near] with q hq p z h
  subst q
  obtain ⟨hd, hh, hq'⟩ := hQ _ hq
  have dz := translate_deriv p z d 0 hd
  have eq (f) : along (orbit p z) f 0 = along p f z := by simp [along, orbit]
  simp only [eq] at hh hq'
  let ν := fun t => s / 2 + along p d t
  have dn : HasDerivAt ν 0 z := dz.const_add _
  have dh : HasDerivAt (along p h) (along p Q z) z := by
    apply translate_deriv
    simpa using! hh.sub_const 1
  have dq := translate_deriv p z Q _ hq'
  have de : HasDerivAt (fun t => exp (ν t * t)) (exp (ν z * z) * ν z) z := by
    simpa using! (dn.mul (hasDerivAt_id' z)).cexp
  refine ⟨dz, ?_, ?_⟩
  · convert! de.mul (dh.const_add 1) using 1
    change _ = exp (ν z * z) * ν z * _ + exp (ν z * z) * _
    simp only [logSlope, ν]
    ring
  · convert! de.mul ((dn.mul (dh.const_add 1)).add dq) using 1
    simp only [logColumn, ν, along, Pi.add_apply, Pi.mul_apply]
    ring

/-- The shifted radial potential at x = r + h. -/
def radialPotential (C h κ r : ℂ) :=
  let x := r + h
  exteriorNumerator C 1 x / (576 * (x + 1) ^ 2 * (3 * x + 4) ^ 2 * x ^ 2) +
    κ ^ 2 * (1 + 4 / 3 / x)

private theorem radial_identity (C h κ r : ℂ) (hr : r ≠ 0)
    (h₀ : r + h ≠ 0) (h₁ : r + h + 1 ≠ 0) (h₂ : 3 * (r + h) + 4 ≠ 0) :
    translatedTail C h r⁻¹ (κ * r) + indicialBase C = r ^ 2 * radialPotential C h κ r := by
  rw [translated_equation C h r⁻¹ (κ * r) (r + h) (inv_ne_zero hr)
    (by rw [add_mul, mul_inv_cancel₀ hr]) h₀ h₁ h₂]
  unfold radialPotential
  dsimp only
  rw [div_mul_eq_div_div, inv_pow, div_inv_eq_mul]
  ring

/-- Each normalized sign satisfies the physical radial equation on
every regular logarithm chart inside the common scaled bidisk.
The coordinates satisfy ρt = 1/r and ρy = κr. -/
theorem radial_column {s C h ρ : ℂ} {u H D : Bidisk}
    (hs : ∀ k : ℤ, (k : ℂ) + s ≠ 0)
    (hi : s ^ 2 / 4 = 6 + (C - 4) ^ 2 / 64)
    (hc : ColumnAt s u H D)
    (hu : ∀ t y : ℂ, ‖t‖ ≤ 1 → ‖y‖ ≤ 1 →
      HasSum (fun i : ℕ × ℕ => u i * (t ^ i.1 * y ^ i.2))
        (translatedTail C h (ρ * t) (ρ * y))) :
    ∃ Q : Bidisk, ∀ᶠ q in 𝓝 (0 : ℂ × ℂ), ∀ (p : ℂ × ℂ) (L : ℂ → ℂ) (r κ : ℂ),
      r ≠ 0 → r + h ≠ 0 → r + h + 1 ≠ 0 → 3 * (r + h) + 4 ≠ 0 →
      HasDerivAt L r⁻¹ r → orbit p (L r) = q → ρ * q.1 = r⁻¹ → ρ * q.2 = κ * r →
      let v := logColumn s H D p
      let w := logSlope s H D Q p
      let f := fun t => exp (L t / 2) * v (L t)
      let g := fun t => exp (L t / 2) / t * (w (L t) + v (L t) / 2)
      HasDerivAt f (g r) r ∧ HasDerivAt g (radialPotential C h κ r * f r) r := by
  obtain ⟨Q, hQ⟩ := log_system hs hc
  refine ⟨Q, ?_⟩
  filter_upwards [hQ, regular_near] with q eq hq p L r κ hr h₀ h₁ h₂ hl ho ht hy
  obtain ⟨_, hv, hw⟩ := eq p (L r) ho
  have ev := (hq.2.1.self_of_nhds u).unique (hu _ _ hq.2.2.1.le hq.2.2.2.le)
  have V : s ^ 2 / 4 + readSeries q u = 1 / 4 + r ^ 2 * radialPotential C h κ r := by
    rw [hi, ← indicial_identity, ev, ht, hy, ← radial_identity C h κ r hr h₀ h₁ h₂]
    ring
  rw [V] at hw
  exact complex_radial_pushforward _ _ _ _ _ hr hl hv hw

end

end GororobaMath.Cataldo
