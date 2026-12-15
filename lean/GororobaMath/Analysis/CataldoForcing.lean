/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoPeriod
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.IntervalCases

/-!
# The mixed mode of the translated exterior column

Index (i, j) counts powers of t and y in that order. The coefficient
at scale ρ carries ρ^(i+j). The physical product κ = (ρt)(ρy) gives
the positive column the correction κ²R(κ), with R(0) = D(2,2)/ρ⁴.
The opposite column carries its negative. The real logarithmic
coefficient γ = 2R(0) enters the conditional width limit as −γ/3.
-/

@[expose] public section

open Filter Topology

namespace GororobaMath.Cataldo

noncomputable section

private theorem unique_quad {f g : ℂ → ℂ} {a b c d e k : ℂ}
    (hf : QuadraticTail f a b c) (hg : QuadraticTail g d e k) (he : f =ᶠ[𝓝 0] g) :
    a = d ∧ b = e ∧ c = k := by
  obtain ⟨R, hr, h⟩ := hf
  obtain ⟨S, hs, l⟩ := hg
  have ha : a = d := by
    simpa using h.self_of_nhds.symm.trans (he.self_of_nhds.trans l.self_of_nhds)
  subst d
  have cancel (x y : ℂ) (F : ℂ → ℂ) (hc : ContinuousAt F 0)
      (hh : ∀ᶠ t in 𝓝[≠] (0 : ℂ), x = y + t * F t) : x = y := by
    have ht := (continuousAt_const (y := y) |>.add (continuousAt_id.mul hc)).tendsto
    simpa using tendsto_nhds_unique_of_eventuallyEq
      (tendsto_const_nhds (x := x)) (ht.mono_left nhdsWithin_le_nhds) hh
  have hb : b = e := by
    apply cancel _ _ (fun t => k - c + t * (S t - R t)) (by fun_prop)
    filter_upwards [self_mem_nhdsWithin, h.filter_mono nhdsWithin_le_nhds,
      l.filter_mono nhdsWithin_le_nhds, he.filter_mono nhdsWithin_le_nhds] with t ht ht₁ ht₂ heq
    apply mul_left_cancel₀ (show t ≠ 0 from ht)
    linear_combination ht₁.symm.trans (heq.trans ht₂)
  subst e
  refine ⟨rfl, rfl, ?_⟩
  apply cancel _ _ (fun t => S t - R t) (hs.sub hr)
  filter_upwards [self_mem_nhdsWithin, h.filter_mono nhdsWithin_le_nhds,
    l.filter_mono nhdsWithin_le_nhds, he.filter_mono nhdsWithin_le_nhds] with t ht ht₁ ht₂ heq
  apply mul_left_cancel₀ (pow_ne_zero 2 (show t ≠ 0 from ht))
  linear_combination ht₁.symm.trans (heq.trans ht₂)

private def mode (i : ℕ × ℕ) := lp.evalCLM ℂ (fun _ : ℕ × ℕ => ℂ) 1 i

private theorem drop_axis (step : ℕ × ℕ → ℕ × ℕ)
    (back : ℕ × ℕ → Option (ℕ × ℕ)) (inv : ∀ i j, back i = some j ↔ step j = i)
    (p : ℂ → ℂ × ℂ) (hp : ContinuousAt p 0)
    (ha : AnalyticAt ℂ readSeries (p 0))
    (he : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ i, readSeries (p z) (monomial i) =
      readSeries (p 0) (monomial i) +
        z * ((back i).elim 0 fun j => readSeries (p z) (monomial j))) :
    ∃ L : BidiskOp, (∀ u : Bidisk, ∀ i, L u i = u (step i)) ∧
      ∀ u, QuadraticTail (fun z => readSeries (p z) u)
        (readSeries (p 0) u) (readSeries (p 0) (L u)) (readSeries (p 0) (L (L u))) := by
  let K := fun i => (back i).elim (0 : Bidisk) monomial
  have hk : ∀ i, ‖K i‖ ≤ 1 := by
    intro i
    unfold K
    cases back i <;> simp [mono_norm]
  let L := liftFamily K hk
  have hl (i) : L (monomial i) = K i := by
    change ∑' j, monomial i j • K j = K i
    rw [tsum_eq_single i]
    · simp [monomial]
    · intro j hj
      simp [monomial, Pi.single_eq_of_ne hj]
  refine ⟨L, ?_, ?_⟩
  · intro u i
    have m : (mode i).comp L = mode (step i) := by
      apply bidisk_basis_eq
      intro j
      change L (monomial j) i = monomial j (step i)
      rw [hl]
      unfold K
      simp only [monomial, lp.single_apply, Pi.single_apply, ← inv]
      cases back j <;> simp [monomial, Pi.single_apply, eq_comm]
    exact DFunLike.congr_fun m u
  · intro u
    refine ⟨fun z => readSeries (p z) (L (L (L u))),
      (ha.continuousAt.comp hp).clm_apply continuousAt_const, ?_⟩
    filter_upwards [he] with z hz
    have m : readSeries (p z) = readSeries (p 0) + z • (readSeries (p z)).comp L := by
      apply bidisk_basis_eq
      intro i
      simp only [hz i, add_apply, smul_apply,
        ContinuousLinearMap.comp_apply, hl, K]
      cases back i <;> simp
    have e (v) := DFunLike.congr_fun m v
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul] at e
    rw [e u, e (L u), e (L (L u))]
    ring

private theorem monomial_near : ∀ᶠ p : ℂ × ℂ in 𝓝 0, ∀ i : ℕ × ℕ,
    readSeries p (monomial i) = p.1 ^ i.1 * p.2 ^ i.2 := by
  filter_upwards [read_sum] with p hp i
  rw [← (hp (monomial i)).tsum_eq, tsum_eq_single i]
  · simp [monomial]
  · intro j hj
    simp [monomial, Pi.single_eq_of_ne hj]

private theorem axis (u : Bidisk) :
    QuadraticTail (fun t => readSeries (t, 0) u) (u (0, 0)) (u (1, 0)) (u (2, 0)) := by
  have hz (v : Bidisk) : readSeries (0, 0) v = v (0, 0) := by
    simp only [readSeries, readZero, peel, zero_smul, add_zero, sub_zero, Ring.inverse_one,
      ContinuousLinearMap.comp_apply, one_apply_eq_self]
    rfl
  have z : ∀ i : ℕ × ℕ, readSeries (0, 0) (monomial i) = (0 : ℂ)^i.1 * 0^i.2 :=
    monomial_near.self_of_nhds
  obtain ⟨L, hl, h⟩ := drop_axis (fun i => (i.1 + 1, i.2))
    (fun i => match i.1 with | 0 => none | m+1 => some (m, i.2))
    (by rintro ⟨_|m, n⟩ ⟨a, b⟩ <;> simp [eq_comm])
    (fun t => (t, 0)) (by fun_prop) read_analytic (by
      filter_upwards [(show Tendsto (fun t : ℂ => (t, (0 : ℂ))) (𝓝 0) (𝓝 0) from
        tendsto_id.prodMk_nhds tendsto_const_nhds).eventually monomial_near] with t ht
      rintro ⟨_|m, n⟩
      · simp only [ht, pow_zero, one_mul, z, Option.elim_none, mul_zero, add_zero]
      · simp only [ht, pow_succ, z, mul_zero, zero_mul, Option.elim_some, zero_add]
        ring)
  simpa only [hz, hl] using h u

private theorem vertical :
    ∃ L : BidiskOp, (∀ u : Bidisk, ∀ i, L u i = u (i.1, i.2 + 1)) ∧
      ∀ᶠ t : ℂ in 𝓝 0, ∀ u, QuadraticTail (fun y => readSeries (t, y) u)
        (readSeries (t, 0) u) (readSeries (t, 0) (L u)) (readSeries (t, 0) (L (L u))) := by
  have e : ∀ᶠ t : ℂ in 𝓝 0, ∃ L : BidiskOp, (∀ u : Bidisk, ∀ i, L u i = u (i.1, i.2 + 1)) ∧
      ∀ u, QuadraticTail (fun y => readSeries (t, y) u)
        (readSeries (t, 0) u) (readSeries (t, 0) (L u)) (readSeries (t, 0) (L (L u))) := by
    have h := monomial_near.and read_analytic.eventually_analyticAt
    rw [show (0 : ℂ × ℂ) = (0, 0) from rfl, nhds_prod_eq] at h
    filter_upwards [h.curry] with t ht
    apply drop_axis _ (fun i => match i.2 with | 0 => none | n+1 => some (i.1, n))
      _ (fun y => (t, y)) (by fun_prop) ht.self_of_nhds.2
    · filter_upwards [ht] with y hy
      rintro ⟨m, _|n⟩
      · simp only [hy.1, pow_zero, mul_one, ht.self_of_nhds.1, Option.elim_none, mul_zero,
          add_zero]
      · simp only [hy.1, pow_succ, ht.self_of_nhds.1, mul_zero, Option.elim_some, zero_add]
        ring
    · rintro ⟨m, _|n⟩ ⟨a, b⟩ <;> simp [eq_comm]
  obtain ⟨L, hl, _⟩ := e.self_of_nhds
  refine ⟨L, hl, ?_⟩
  filter_upwards [e] with t ht
  obtain ⟨M, hm, h⟩ := ht
  have he : M = L := by ext u i; rw [hm, hl]
  exact he ▸ h

def PhysicalSeries (C ρ : ℂ) (u : Bidisk) : Prop :=
  ∀ t y : ℂ, ‖t‖ ≤ 1 → ‖y‖ ≤ 1 →
    HasSum (fun i : ℕ × ℕ => u i * (t ^ i.1 * y ^ i.2))
      (translatedTail C (physicalShift C) (ρ * t) (ρ * y))

def quarticShift (C : ℂ) :=
  inverseQuartic C - 3 * inverseCube C * physicalShift C / 2

theorem physical_modes {C ρ : ℂ} {u : Bidisk} (hb : indicialBase C ≠ 0)
    (hu : PhysicalSeries C ρ u) :
    u (0, 0) = 0 ∧ u (1, 0) = 0 ∧ u (2, 0) = quarticShift C * ρ^2 ∧
    u (0, 2) = ρ^2 ∧ u (2, 2) = -(4/3) * physicalShift C * ρ^4 := by
  let h := physicalShift C
  have ev : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0), readSeries p u =
      translatedTail C h (ρ * p.1) (ρ * p.2) := by
    filter_upwards [read_sum, Metric.ball_mem_nhds (0 : ℂ × ℂ) zero_lt_one] with p hp hn
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] at hn
    exact (hp u).unique (hu _ _ hn.1.le hn.2.le)
  rw [nhds_prod_eq] at ev
  have st : QuadraticTail (fun t => translatedTail C h (ρ*t) 0) 0 0 (quarticShift C * ρ^2) := by
    obtain ⟨R, hr, he⟩ := (translated_shift C h hb rfl).2
    have ht : Tendsto (fun t => ρ*t) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := ρ)).mul
        (show Tendsto (fun t : ℂ => t) (𝓝 0) (𝓝 0) from tendsto_id)
    refine ⟨fun t => ρ^3 * R (ρ*t), continuousAt_const.mul ?_, ?_⟩
    · exact (show ContinuousAt R (ρ*0) by simpa using hr).comp (by fun_prop)
    filter_upwards [ht.eventually he] with t ht'
    rw [ht']
    unfold quarticShift h
    ring
  obtain ⟨a, b, c⟩ := unique_quad (axis u) st (by
    filter_upwards [ev.curry] with t ht
    simpa using ht.self_of_nhds)
  obtain ⟨L, hl, hv⟩ := vertical
  let F := fun t => ρ^2 * (1 + 4/3 * (ρ*t) * pole h (ρ*t))
  have eq : (fun t => readSeries (t, 0) (L (L u))) =ᶠ[𝓝 0] F := by
    filter_upwards [ev.curry, hv] with t ht hy
    have q : QuadraticTail (fun y => translatedTail C h (ρ*t) (ρ*y))
        (translatedTail C h (ρ*t) 0) 0 (F t) := by
      refine ⟨fun _ => 0, continuousAt_const, Eventually.of_forall fun y => ?_⟩
      unfold translatedTail F
      ring
    exact (unique_quad (hy u) q ht).2.2
  have q : QuadraticTail F (ρ^2) (4/3*ρ^3) (-(4/3)*h*ρ^4) := by
    refine ⟨fun t => 4/3*h^2*ρ^5 * pole h (ρ*t), ?_, ?_⟩
    · unfold pole
      fun_prop (disch := simp)
    have hn : ∀ᶠ t : ℂ in 𝓝 0, 1 + h * (ρ*t) ≠ 0 :=
      (show ContinuousAt (fun t => 1 + h * (ρ*t)) 0 by fun_prop).eventually_ne (by simp)
    filter_upwards [hn] with t ht
    unfold F pole
    apply mul_left_cancel₀ ht
    have hi := mul_inv_cancel₀ ht
    linear_combination (4/3*ρ^3*t - 4/3*h^2*ρ^5*t^3) * hi
  obtain ⟨d, _, e⟩ := unique_quad (axis (L (L u))) q eq
  simp only [hl] at d e
  exact ⟨a, b, c, d, e⟩

private theorem product_mode (u v : Bidisk) (m n : ℕ) :
    cauchyProduct u v (m, n) = ∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (n+1),
      u (i, j) * v (m-i, n-j) := by
  have ext (a b : Bidisk →L[ℂ] ℂ) (x : Bidisk)
      (h : ∀ i, a (monomial i) = b (monomial i)) : a x = b x :=
    DFunLike.congr_fun (bidisk_basis_eq h) x
  let B := mode (m, n)
  have em (i) (x : Bidisk) : mode i x = x i := rfl
  refine ext (B.comp (cauchyProduct.flip v))
    (∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (n+1), v (m-i, n-j) • mode (i, j))
    u ?_ |>.trans ?_
  · rintro ⟨a, b⟩
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      sum_apply, smul_apply, smul_eq_mul]
    have hm (i j) : mode (i, j) (monomial (a, b)) = if i = a ∧ j = b then 1 else 0 := by
      change monomial (a, b) (i, j) = _
      simp [monomial, Pi.single_apply]
    simp only [hm, ite_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_ite_eq',
      Finset.mem_range, Order.lt_add_one_iff, Finset.sum_const_zero]
    split_ifs with ha hb
    all_goals
      first
      | apply ext (B.comp (cauchyProduct (monomial (a, b)))) (mode (m-a, n-b)) v
      | apply ext (B.comp (cauchyProduct (monomial (a, b)))) 0 v
    all_goals
      rintro ⟨c, d⟩
      simp only [ContinuousLinearMap.comp_apply, cauchy_monomial, B, em, zero_apply]
      simp only [monomial, lp.single_apply, Pi.single_apply, Prod.mk_add_mk, Prod.mk.injEq]
      first | omega | split_ifs <;> first | rfl | omega
  · simp [sum_apply, em, mul_comm]

private theorem weight_mode (A : BidiskOp) (w : ℕ × ℕ → ℂ)
    (ha : ∀ i, A (monomial i) = w i • monomial i) (v : Bidisk) (i) :
    A v i = w i * v i := by
  have e : (mode i).comp A = w i • mode i := by
    apply bidisk_basis_eq
    intro j
    change A (monomial j) i = w i * monomial j i
    rw [ha]
    by_cases h : i = j
    · simp [h]
    · simp [monomial, Pi.single_eq_of_ne h]
  exact DFunLike.congr_fun e v

private theorem odd_zero {u : Bidisk} (hu : reflectY u = u) (i : ℕ) : u (i, 1) = 0 := by
  have e := reflect_mode u (i, 1)
  rw [hu] at e
  norm_num at e
  linear_combination e / 2

private theorem diagonal_modes {s : ℂ} {u H D : Bidisk} (hs : s ≠ 0)
    (hc : ColumnAt s u H D) (hu : u (0, 0) = 0) (hd : s + D (0, 0) ≠ 0) :
    H (0, 0) = 0 ∧ D (0, 0) = 0 ∧ (∀ i j, i ≠ j → D (i, j) = 0) ∧
    s * D (2, 2) = u (2, 2) + cauchyProduct u H (2, 2) - cauchyProduct D D (2, 2) := by
  obtain ⟨a, b, J, act, _, eq, hz, _⟩ := hc
  have m := weight_mode J _ (fun i => (act i).2.2)
  have h := m H (0, 0)
  rw [hz] at h
  have e (i j : ℕ) := congrArg (fun v : Bidisk => v (i, j)) eq
  have z := e 0 0
  have t := e 2 2
  norm_num [m, product_mode u H 0 0, product_mode D D 0 0, hu] at z h t
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact h.resolve_left hs
  · apply (mul_eq_zero.mp (show (s + D (0, 0)) * D (0, 0) = 0 from ?_)).resolve_left hd
    field_simp at z
    linear_combination z
  · intro i j hij
    simpa [m, sub_eq_zero, Ne.symm hij] using e i j
  · field_simp at t
    linear_combination t

theorem forcing {μ C ρ : ℂ} {u H D : Bidisk} (hb : indicialBase C ≠ 0)
    (hr : ρ ≠ 0) (hs : ∀ k : ℤ, (k : ℂ) + 2*μ ≠ 0)
    (hu : PhysicalSeries C ρ u) (he : reflectY u = u)
    (hc : ColumnAt (2*μ) u H D) (hd : 2*μ + D (0, 0) ≠ 0) :
    H (1, 0) = 0 ∧ 4 * (1-μ) * (H (2, 0) / ρ^2) = quarticShift C ∧
      4 * (1+μ) * (H (0, 2) / ρ^2) = 1 := by
  obtain ⟨u0, u1, u2, uy, _⟩ := physical_modes hb hu
  obtain ⟨h0, d0, off, _⟩ := diagonal_modes (by simpa using hs 0) hc u0 hd
  obtain ⟨a, b, J, act, eq, _⟩ := hc
  have ma := weight_mode a _ (fun i => (act i).1)
  have e (i j : ℕ) := congrArg (fun v : Bidisk => v (i, j)) eq
  have x := e 1 0
  have y := e 2 0
  have z := e 0 2
  simp only [lp.coeFn_sub, Pi.sub_apply, product_mode, ma, lp.coeFn_add, Pi.add_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at x y z
  norm_num [Finset.sum_range_succ, u0, u1, u2, uy, odd_zero he,
    h0, d0, off 1 0 (by decide), off 2 0 (by decide), off 0 1 (by decide),
    off 0 2 (by decide)] at x y z
  refine ⟨x, ?_, ?_⟩
  · rw [y]
    have hn : -2 + 2*μ ≠ 0 := by simpa using hs (-2)
    rw [← mul_div_assoc, div_eq_iff (pow_ne_zero 2 hr)]
    linear_combination quarticShift C * ρ^2 * mul_inv_cancel₀ hn
  · rw [z]
    have hn : 2 + 2*μ ≠ 0 := by simpa using hs 2
    rw [← mul_div_assoc, div_eq_iff (pow_ne_zero 2 hr)]
    linear_combination ρ^2 * mul_inv_cancel₀ hn

theorem mixed_mode {μ C ρ : ℂ} {u H D : Bidisk} (hb : indicialBase C ≠ 0)
    (hr : ρ ≠ 0) (hs : ∀ k : ℤ, (k : ℂ) + 2*μ ≠ 0)
    (hu : PhysicalSeries C ρ u) (he : reflectY u = u)
    (hc : ColumnAt (2*μ) u H D) (hd : 2*μ + D (0, 0) ≠ 0) (hp : reflectY D = D) :
    μ * (2 * D (2, 2) / ρ^4) =
      -(4/3) * physicalShift C + H (2, 0) / ρ^2 + quarticShift C * (H (0, 2) / ρ^2) := by
  obtain ⟨u0, u1, u2, uy, um⟩ := physical_modes hb hu
  obtain ⟨h0, d0, off, t⟩ := diagonal_modes (by simpa using hs 0) hc u0 hd
  have x := (forcing hb hr hs hu he hc hd).1
  norm_num [product_mode, Finset.sum_range_succ, u0, u1, u2, uy, um, x, h0, d0,
    odd_zero he, odd_zero hp, off 1 0 (by decide), off 2 0 (by decide),
    off 0 2 (by decide)] at t
  field_simp
  linear_combination 3 * t

theorem unitSeries {c : ℕ → ℂ} {f : ℂ → ℂ}
    (h : ∀ z : ℂ, ‖z‖ ≤ 1 → HasSum (fun n => c n * z ^ n) (f z)) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
  refine ⟨1, ?_, zero_lt_one, ?_⟩
  · have hs := (h 1 (by simp)).summable.norm
    simpa using (FormalMultilinearSeries.ofScalars ℂ c).le_radius_of_summable_norm
      (r := 1) (by simpa [FormalMultilinearSeries.ofScalars_norm] using hs)
  · intro y hy
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one] at hy
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using h y hy.le

theorem vertical_slice {C ρ : ℂ} {u : Bidisk} (hu : PhysicalSeries C ρ u)
    (t : ℂ) (ht : ‖t‖ ≤ 1) (n : ℕ) :
    HasSum (fun i : ℕ => u (i,n) * t ^ i)
      ((if n = 0 then translatedTail C (physicalShift C) (ρ*t) 0 else 0) +
       (if n = 2 then ρ^2 * (1 + 4/3 * (ρ*t) * pole (physicalShift C) (ρ*t)) else 0)) := by
  let F := fun y => translatedTail C (physicalShift C) (ρ*t) (ρ*y)
  let b := ρ^2 * (1 + 4/3 * (ρ*t) * pole (physicalShift C) (ρ*t))
  let p := fun j : ℕ => (if j = 0 then F 0 else 0) + (if j = 2 then b else 0)
  let c := fun j : ℕ => ∑' i : ℕ, u (i,j) * t ^ i
  have hs (j : ℕ) : Summable (fun i : ℕ => u (i,j) * t ^ i) := by
    simpa using ((hu t 1 ht (by simp)).summable.prod_symm.prod_factor j)
  have he : HasFPowerSeriesAt F (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
    apply unitSeries
    intro z hz
    apply ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr (hu t z ht hz)).prod_fiberwise
    intro j
    simpa only [c, mul_assoc, Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
      using! (hs j).hasSum.mul_right (z ^ j)
  have hp : HasFPowerSeriesAt F (FormalMultilinearSeries.ofScalars ℂ p) 0 := by
    apply unitSeries
    intro z _
    have h := (hasSum_ite_eq (0 : ℕ) (F 0)).add (hasSum_ite_eq 2 (b * z ^ 2))
    rw [show F 0 + b * z ^ 2 = F z by unfold F b translatedTail; ring] at h
    refine h.congr_fun fun j => ?_
    simp only [p, add_mul, ite_mul, zero_mul]
    split_ifs <;> subst_vars <;> simp_all
  have e := congrArg (fun P : FormalMultilinearSeries ℂ ℂ ℂ => P.coeff n)
    (he.eq_formalMultilinearSeries hp)
  simp only [FormalMultilinearSeries.coeff_ofScalars] at e
  have h : HasSum (fun i : ℕ => u (i,n) * t ^ i) (c n) := (hs n).hasSum
  rw [e] at h
  simpa only [p, F, b, mul_zero] using h

theorem horizontal_support {C ρ : ℂ} {u : Bidisk} (hu : PhysicalSeries C ρ u)
    (i n : ℕ) (hn : n ≠ 0) (hn' : n ≠ 2) : u (i,n) = 0 := by
  have h : HasFPowerSeriesAt (fun _ => (0 : ℂ))
      (FormalMultilinearSeries.ofScalars ℂ (fun k => u (k,n))) 0 := by
    apply unitSeries
    intro t ht
    simpa [hn, hn'] using vertical_slice hu t ht n
  have h' : HasFPowerSeriesAt (fun _ => (0 : ℂ))
      (FormalMultilinearSeries.ofScalars ℂ (fun _ => (0 : ℂ))) 0 := by
    apply unitSeries
    intro t _
    simp
  simpa only [FormalMultilinearSeries.coeff_ofScalars] using
    congrArg (fun P : FormalMultilinearSeries ℂ ℂ ℂ => P.coeff i) (h.eq_formalMultilinearSeries h')

theorem mixed_linear {C ρ : ℂ} {u : Bidisk} (hu : PhysicalSeries C ρ u) :
    u (1,2) = 4/3 * ρ^3 := by
  let h := physicalShift C
  let F := fun t => ρ^2 * (1 + 4/3 * (ρ*t) * pole h (ρ*t))
  have hs : HasFPowerSeriesAt F
      (FormalMultilinearSeries.ofScalars ℂ (fun k => u (k,2))) 0 := by
    apply unitSeries
    intro t ht
    simpa [F, h] using vertical_slice hu t ht 2
  have ht := (hasDerivAt_id' (0 : ℂ)).const_mul ρ
  have hp := ((ht.const_mul h).const_add 1).inv (by simp)
  have hd := ((((ht.const_mul (4/3 : ℂ)).mul hp).const_add 1).const_mul (ρ^2))
  have e := hs.hasDerivAt.unique (show HasDerivAt F _ 0 from hd)
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, one_pow, mul_one,
    mul_zero, add_zero, Pi.inv_apply, inv_one, zero_mul] at e
  rw [e]
  ring

private def VanishesThroughOne (u : Bidisk) := ∀ i ≤ 1, ∀ j, u (i,j) = 0

private theorem VanishesThroughOne.product {u : Bidisk} (h : VanishesThroughOne u) (v : Bidisk) :
    VanishesThroughOne (cauchyProduct u v) := by
  intro i hi j
  rw [product_mode]
  apply Finset.sum_eq_zero
  intro k hk
  have hk' : k ≤ 1 := le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hi
  simp [h k hk']

private theorem column_jet {s C ρ : ℂ} {u H D : Bidisk} (hb : indicialBase C ≠ 0)
    (hs : ∀ k : ℤ, (k : ℂ) + s ≠ 0)
    (hu : PhysicalSeries C ρ u) (hc : ColumnAt s u H D)
    (hd : s + D (0, 0) ≠ 0) (hp : reflectY D = D) :
    VanishesThroughOne D ∧ ∀ i : ℕ, i ≤ 1 → ∀ n : ℕ,
      let k : ℂ := (n : ℂ) - i
      H (i,n) = ((k + s)⁻¹ / k) * (u (i,n) + cauchyProduct u H (i,n)) := by
  obtain ⟨_, d0, off, _⟩ := diagonal_modes (by simpa using hs 0) hc (physical_modes hb hu).1 hd
  have hD : VanishesThroughOne D := by
    intro i hi j
    by_cases e : i = j
    · subst j
      interval_cases i
      · exact d0
      · exact odd_zero hp 1
    exact off i j e
  obtain ⟨a, b, J, act, eq, _⟩ := hc
  have ma := weight_mode a _ (fun i => (act i).1)
  have h1 : VanishesThroughOne (D + D) := by
    intro i hi j
    simp only [lp.coeFn_add, Pi.add_apply, hD i hi, add_zero]
  have h2 : VanishesThroughOne (s • D + cauchyProduct D D) := by
    intro i hi j
    simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, hD i hi,
      hD.product D i hi, smul_zero, add_zero]
  refine ⟨hD, ?_⟩
  intro i hi n
  have e := congrArg (fun v : Bidisk => v (i,n)) eq
  simpa only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_add, Pi.add_apply, ma,
    h1.product (b H) i hi, h2.product (a H) i hi, sub_zero, Int.cast_sub, Int.cast_natCast] using e

/-- Horizontal degrees zero and one see only the quadratic term and
its first variation. The diagonal normalization fixes the two free
coefficients and parity removes the linear exponent correction. -/
theorem forcing_jet {s C ρ : ℂ} {u H D : Bidisk} (hb : indicialBase C ≠ 0)
    (hs : ∀ k : ℤ, (k : ℂ) + s ≠ 0)
    (hu : PhysicalSeries C ρ u) (hc : ColumnAt s u H D)
    (hd : s + D (0, 0) ≠ 0) (hp : reflectY D = D) :
    H (0,0) = 0 ∧ H (1,1) = 0 ∧ H (0,1) = 0 ∧ H (1,0) = 0 ∧
    (∀ i : ℕ, i ≤ 1 → ∀ n, D (i,n) = 0) ∧
    ∀ n : ℕ, let z : ℂ := if n = 0 then 1 else 0
      ((n + 2 : ℂ) * (n + 2 + s) * H (0,n+2) = ρ^2 * (z + H (0,n))) ∧
      ((n + 1 : ℂ) * (n + 1 + s) * H (1,n+2) =
        ρ^2 * H (1,n) + 4/3 * ρ^3 * (z + H (0,n))) := by
  obtain ⟨d, e⟩ := column_jet hb hs hu hc hd hp
  obtain ⟨u0, u1, _, u2, _⟩ := physical_modes hb hu
  have u3 := mixed_linear hu
  have a0 := e 0 (by decide) 0
  have a1 := e 1 le_rfl 1
  have a2 := e 0 (by decide) 1
  have a3 := e 1 le_rfl 0
  have v (i : ℕ) : u (i,1) = 0 := horizontal_support hu i 1 (by decide) (by decide)
  norm_num [product_mode, Finset.sum_range_succ, v, u0, u1] at a0 a1 a2 a3
  refine ⟨a0, a1, a2, a3, d, ?_⟩
  intro n
  have p (i j : ℕ) (hi : i ≤ 1) : u (i,j) = if j = 2 then u (i,2) else 0 := by
    split
    · subst j; rfl
    next h =>
      by_cases hj : j = 0
      · subst j; interval_cases i <;> assumption
      exact horizontal_support hu i j hj h
  have b0 := e 0 (by decide) (n+2)
  have b1 := e 1 le_rfl (n+2)
  have pp (i k : ℕ) (hi : i ≤ 1) :
      (∑ j ∈ Finset.range (n+2+1), u (i,j) * H (k,n+2-j)) = u (i,2) * H (k,n) := by
    rw [Finset.sum_eq_single 2]
    · simp
    · intro j _ hj
      simp only [p i j hi, hj, ↓reduceIte, zero_mul]
    · simp
  have pu (i : ℕ) (hi : i ≤ 1) : u (i,n+2) = (if n = 0 then 1 else 0) * u (i,2) := by
    rw [p i (n+2) hi]
    simp
  simp only [product_mode, Nat.zero_add, Finset.sum_range_succ _ 1, Finset.sum_range_one] at b0 b1
  simp only [Nat.sub_zero, Nat.sub_self, pp 0 _ (by decide), pp 1 _ le_rfl,
    pu 0 (by decide), pu 1 le_rfl, u2, u3, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_zero, sub_zero] at b0 b1
  have h0 : (n : ℂ) + 2 + s ≠ 0 := by simpa using hs ((n : ℤ) + 2)
  have h1 : (n : ℂ) + 1 + s ≠ 0 := by simpa using hs ((n : ℤ) + 1)
  have h2 : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (show n + 2 ≠ 0 by omega)
  have h3 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (show n + 1 ≠ 0 by omega)
  rw [show (n : ℂ) + 2 - 1 = n + 1 by ring] at b1
  dsimp
  rw [b0, b1]
  constructor
  · rw [mul_assoc, ← mul_assoc ((n : ℂ) + 2 + s)]
    field_simp
  · field_simp
    ring

private theorem diagonal_series (D : Bidisk) (d0 : D (0, 0) = 0) (d1 : D (1, 1) = 0)
    (off : ∀ i j, i ≠ j → D (i, j) = 0) :
    ∃ R : ℂ → ℂ, ContinuousAt R 0 ∧ R 0 = D (2, 2) ∧
      ∀ᶠ p : ℂ × ℂ in 𝓝 0, readSeries p D = (p.1*p.2)^2 * R (p.1*p.2) := by
  have h := monomial_near.and (read_sum.and read_analytic.eventually_analyticAt)
  have hn := (show Tendsto Prod.swap (𝓝 ((0 : ℂ), (0 : ℂ))) (𝓝 0)
    from continuous_swap.continuousAt).eventually h
  rw [nhds_prod_eq] at hn
  obtain ⟨v, hv, hne⟩ := ((hn.curry.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  change v ≠ 0 at hne
  obtain ⟨L, hl, hq⟩ := drop_axis (fun i => (i.1+1, i.2))
    (fun i => match i.1 with | 0 => none | m+1 => some (m, i.2))
    (by rintro ⟨_|m, n⟩ ⟨a, b⟩ <;> simp [eq_comm])
    (fun t => (t, v)) (by fun_prop) hv.self_of_nhds.2.2 (by
      filter_upwards [hv] with t ht
      simp only [Prod.swap_prod_mk] at ht
      have z := hv.self_of_nhds.1
      simp only [Prod.swap_prod_mk] at z
      rintro ⟨_|m, n⟩
      · simp only [ht.1, pow_zero, one_mul, z, Option.elim_none, mul_zero, add_zero]
      · simp only [ht.1, pow_succ, z, mul_zero, zero_mul, Option.elim_some, zero_add]
        ring)
  have ev (F : Bidisk) (m : ℕ) (hf : ∀ i, F (0, i) = D (m, i)) :
      readSeries (0, v) F = D (m, m) * v^m := by
    have hs := hv.self_of_nhds.2.1 F
    simp only [Prod.swap_prod_mk] at hs
    rw [← hs.tsum_eq, tsum_eq_single (0, m)]
    · simp [hf]
    · rintro ⟨_|a, b⟩ hi
      · simp [hf, off m b (by grind)]
      · simp
  obtain ⟨S, hs, eq⟩ := hq D
  rw [ev D 0 (by simp), ev (L D) 1 (by simp [hl]), ev (L (L D)) 2 (by simp [hl]),
    d0, d1] at eq
  refine ⟨fun z => D (2, 2) + z / v^3 * S (z/v), ?_, by simp, ?_⟩
  · have hc : ContinuousAt S (0/v) := by simpa using hs
    exact continuousAt_const.add ((by fun_prop : ContinuousAt (fun z => z / v^3) 0).mul
      (hc.comp (f := fun z => z / v) (by fun_prop)))
  have ht : Tendsto (fun p : ℂ × ℂ => p.1*p.2/v) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun p : ℂ × ℂ => p.1*p.2/v) 0 := by fun_prop
    simpa using hc.tendsto
  filter_upwards [read_sum, ht.eventually hv, ht.eventually eq] with p hp hq' he
  have same : readSeries p D = readSeries (p.1*p.2/v, v) D := by
    apply (hp D).unique
    apply (hq'.2.1 D).congr_fun
    rintro ⟨i, j⟩
    by_cases hij : i = j
    · subst j
      simp [← mul_pow, div_mul_cancel₀ _ hne]
    · simp [off i j hij]
  rw [same, he]
  field_simp
  ring

theorem resonance {μ C ρ : ℂ} {u H D : Bidisk} (hb : indicialBase C ≠ 0)
    (hr : ρ ≠ 0) (hs : ∀ k : ℤ, (k : ℂ) + 2*μ ≠ 0)
    (hu : PhysicalSeries C ρ u) (he : reflectY u = u)
    (hc : ColumnAt (2*μ) u H D) (hd : 2*μ + D (0, 0) ≠ 0) (hp : reflectY D = D) :
    ∃ R : ℂ → ℂ, ContinuousAt R 0 ∧ R 0 = D (2, 2) / ρ^4 ∧
      μ * (2 * R 0) =
        -(4/3) * physicalShift C + H (2, 0) / ρ^2 + quarticShift C * (H (0, 2) / ρ^2) ∧
      ∀ᶠ p : ℂ × ℂ in 𝓝 0,
        let κ := (ρ*p.1)*(ρ*p.2)
        readSeries p D = κ^2 * R κ := by
  obtain ⟨_, d0, off, _⟩ := diagonal_modes (by simpa using hs 0) hc (physical_modes hb hu).1 hd
  obtain ⟨S, hs', hz, eq⟩ := diagonal_series D d0 (odd_zero hp 1) off
  refine ⟨fun κ => S (κ/ρ^2) / ρ^4, ?_, by simp [hz], ?_, ?_⟩
  · have h : ContinuousAt S (0/ρ^2) := by simpa using hs'
    exact (h.comp (f := fun κ => κ/ρ^2) (by fun_prop)).div_const _
  · simpa [hz, mul_div_assoc] using mixed_mode hb hr hs hu he hc hd hp
  · filter_upwards [eq] with p h
    dsimp
    rw [h, show ρ * p.1 * (ρ * p.2) / ρ^2 = p.1*p.2 by field_simp]
    field_simp

/-- The recurrence determines the complex mixed coefficient as the
embedding of the real Wigner coefficient, even at complex scale. -/
theorem real_resonance {μ C : ℝ} {ρ : ℂ} {u H D : Bidisk}
    (hm : 2 < μ) (hi : μ ^ 2 = 6 + (C - 4) ^ 2 / 64)
    (hb : indicialBase C ≠ 0) (hr : ρ ≠ 0) (hs : ∀ k : ℤ, (k : ℂ) + 2*μ ≠ 0)
    (hu : PhysicalSeries C ρ u) (he : reflectY u = u)
    (hc : ColumnAt (2*μ) u H D) (hd : 2*μ + D (0, 0) ≠ 0) (hp : reflectY D = D) :
    let b := -121 / 9 + 2 * C / 9 - C ^ 2 / 32
    let c := 2014 / 81 - 43 * C / 216 + 3 * C ^ 2 / 64
    2 * D (2, 2) / ρ^4 = ((-c / (2 * μ * (μ ^ 2 - 1)) -
      2 * (4/3) * b / (μ * (4 * μ ^ 2 - 1)) +
      3 * b ^ 2 / (2 * μ * (μ ^ 2 - 1) * (4 * μ ^ 2 - 1)) : ℝ) : ℂ) := by
  intro b c
  let h := b / (2 * (μ^2 - 1/4))
  let V := c - 3*b*h/2
  let p := V / (4 * (1-μ))
  let q := 1 / (4 * (1+μ))
  let g := (-(4/3)*h + p + V*q) / μ
  have hb' : indicialBase C = ((μ^2 - 1/4 : ℝ) : ℂ) := by
    rw [hi]
    unfold indicialBase
    push_cast
    ring
  have h' : physicalShift C = (h : ℂ) := by
    unfold physicalShift inverseCube h b
    rw [hb']
    push_cast
    rfl
  have v' : quarticShift C = (V : ℂ) := by
    unfold quarticShift inverseCube inverseQuartic V c b
    rw [h']
    push_cast
    rfl
  have l : 4 * (1-μ) * p = V := mul_div_cancel₀ _ (by nlinarith)
  have r : 4 * (1+μ) * q = 1 := mul_div_cancel₀ _ (by nlinarith)
  have d : μ * g = -(4/3)*h + p + V*q := mul_div_cancel₀ _ (by linarith)
  have sh : (4 * μ ^ 2 - 1) * h = 2 * b := by
    have hn : μ^2 - 1/4 ≠ 0 := by nlinarith
    have e : 2 * (μ^2 - 1/4) * h = b := mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hn)
    linear_combination 2 * e
  rw [← wigner_log μ (4/3) b c h V p q g hm sh rfl l r d]
  obtain ⟨_, x, y⟩ := forcing hb hr hs hu he hc hd
  have t := mixed_mode hb hr hs hu he hc hd hp
  rw [v'] at x
  have xp : H (2, 0) / ρ^2 = (p : ℂ) := by
    apply mul_left_cancel₀ (show (4 : ℂ)*(1-μ) ≠ 0 by
      exact_mod_cast (show 4*(1-μ) ≠ 0 by linarith))
    rw [x]
    exact_mod_cast l.symm
  have yq : H (0, 2) / ρ^2 = (q : ℂ) := by
    apply mul_left_cancel₀ (show (4 : ℂ)*(1+μ) ≠ 0 by
      exact_mod_cast (show 4*(1+μ) ≠ 0 by linarith))
    rw [y]
    exact_mod_cast r.symm
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (show μ ≠ 0 by linarith))
  rw [t, h', v', xp, yq]
  have e := congrArg Complex.ofReal d.symm
  push_cast at e
  exact e

/-- A local bidisk statement reaches each sufficiently large real radius,
with the frequency neighborhood chosen after the radius. -/
theorem radial_window {P : ℂ × ℂ → Prop} (h : ∀ᶠ p in 𝓝 0, P p) (ρ : ℂ) :
    ∀ᶠ r : ℝ in atTop, ∀ᶠ κ : ℂ in 𝓝 0, P ((r : ℂ)⁻¹ / ρ, κ * r / ρ) := by
  have hn := eventually_eventually_nhds.mpr h
  have ht : Tendsto (fun r : ℝ => ((r : ℂ)⁻¹ / ρ, (0 : ℂ))) atTop (𝓝 0) := by
    have hi := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero (𝕜 := ℝ))
    simpa [Function.comp_def] using! (hi.div_const ρ).prodMk_nhds
      (tendsto_const_nhds (x := (0 : ℂ)))
  filter_upwards [ht.eventually hn] with r hr
  have e : Tendsto (fun κ : ℂ => ((r : ℂ)⁻¹ / ρ, κ * r / ρ)) (𝓝 0)
      (𝓝 ((r : ℂ)⁻¹ / ρ, (0 : ℂ))) := by
    simpa using (show ContinuousAt (fun κ : ℂ => ((r : ℂ)⁻¹ / ρ, κ * r / ρ)) 0 by fun_prop).tendsto
  exact e.eventually hr

theorem small_resonance {μ C : ℝ} (lo : 327 / 100 ≤ C) (hi : C ≤ 328 / 100)
    (hm : 2 < μ) (hiμ : μ ^ 2 = 6 + (C - 4) ^ 2 / 64) (hb : indicialBase C ≠ 0) :
    ∀ᶠ ρ : ℂ in 𝓝[≠] 0, ∃ u H D G E Q T : Bidisk,
      PhysicalSeries C ρ u ∧ ColumnAt (2*μ) u H D ∧ ColumnAt (-(2*μ)) u G E ∧
      (2*μ + D (0, 0) ≠ 0 ∧ reflectY D = D ∧ -(2*μ) + E (0, 0) ≠ 0 ∧ reflectY E = E) ∧
      ∃ R : ℂ → ℂ, ContinuousAt R 0 ∧ R 0 = D (2, 2) / ρ^4 ∧
      (let b := -121 / 9 + 2 * C / 9 - C ^ 2 / 32
       let c := 2014 / 81 - 43 * C / 216 + 3 * C ^ 2 / 64
       2 * R 0 = ((-c / (2 * μ * (μ ^ 2 - 1)) - 2 * (4/3) * b / (μ * (4 * μ ^ 2 - 1)) +
        3 * b ^ 2 / (2 * μ * (μ ^ 2 - 1) * (4 * μ ^ 2 - 1)) : ℝ) : ℂ)) ∧
      ∀ᶠ r : ℝ in atTop, ∀ᶠ κ : ℂ in 𝓝 0,
        let p := ((r : ℂ)⁻¹ / ρ, κ * r / ρ)
        determinant (2*μ) H D Q G E T p 0 ≠ 0 ∧
          HasDerivAt (logColumn (2*μ) H D p) (logSlope (2*μ) H D Q p 0) 0 ∧
          HasDerivAt (logColumn (-(2*μ)) G E p) (logSlope (-(2*μ)) G E T p 0) 0 ∧
          readSeries p D = κ^2 * R κ ∧ readSeries p E = -(κ^2 * R κ) := by
  obtain ⟨u, _, _, lim, eu, sol⟩ := joint_columns lo hi hiμ hb
  obtain ⟨H, D, hp, _, _, ep⟩ := sol μ (.inl rfl)
  obtain ⟨G, E, hn, _, _, en⟩ := sol (-μ) (.inr rfl)
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_neg, mul_neg] at hp hn ep en
  let s : ℂ := 2*μ
  have hs : ∀ᶠ z in 𝓝 s, ∀ k : ℤ, (k : ℂ) + z ≠ 0 := by
    filter_upwards [Metric.ball_mem_nhds s (show (0 : ℝ) < 4/100 by norm_num)] with z hz k
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h := neutral_gap lo hi hiμ (s := z) (by simpa [s] using hz.le) k
    exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) h)
  have tp : Tendsto (fun ρ : ℂ => ((C : ℂ), ρ)) (𝓝[≠] 0) (𝓝 (C, (0 : ℂ))) :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).mono_left nhdsWithin_le_nhds
  have sn : μ ≠ 0 := by linarith
  have nz : ∀ᶠ x in 𝓝 (-s, (0 : Bidisk)), x.1 + E x (0, 0) ≠ 0 :=
    (continuousAt_fst.add (readZero.continuous.continuousAt.comp hn.2.1.continuousAt)).eventually_ne
      (by simp [hn.2.2.2.1, sn])
  filter_upwards [self_mem_nhdsWithin, tp.eventually eu,
    (tendsto_const_nhds.prodMk_nhds tp).eventually ep,
    (tendsto_const_nhds.prodMk_nhds tp).eventually en,
    (tendsto_const_nhds.prodMk_nhds (lim.comp tp)).eventually nz,
    (tendsto_const_nhds.prodMk_nhds (lim.comp tp)).eventually (small_opposite hs hp hn)]
    with ρ hr he h g he₀ o
  change ρ ≠ 0 at hr
  obtain ⟨hd, Q, T, ht⟩ := o
  have hu : PhysicalSeries C ρ (u (C, ρ)) := he.2.2
  obtain ⟨R, hc, hz, _, er⟩ := resonance hb hr hs.self_of_nhds hu he.1 h.1 hd h.2.2
  refine ⟨_, _, _, _, _, Q, T, hu, h.1, g.1, ⟨hd, h.2.2, he₀, g.2.2⟩, R, hc, hz, ?_, ?_⟩
  · rw [hz, ← mul_div_assoc]
    exact real_resonance hm hiμ hb hr hs.self_of_nhds hu he.1 h.1 hd h.2.2
  · filter_upwards [radial_window (ht.and er) ρ, eventually_gt_atTop 0] with r e hr'
    filter_upwards [e] with κ he'
    obtain ⟨⟨eq, ne, derivs⟩, ev⟩ := he'
    have nr : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr'.ne'
    dsimp only at ev ⊢
    rw [show ρ * ((r : ℂ)⁻¹ / ρ) * (ρ * (κ * r / ρ)) = κ by field_simp] at ev
    have der := derivs 0 (Metric.mem_ball_self (by positivity))
    refine ⟨ne, der.2.1, der.2.2, ev, ?_⟩
    rw [← ev]
    dsimp only [s, Function.comp_apply] at eq
    linear_combination eq
end

end GororobaMath.Cataldo
