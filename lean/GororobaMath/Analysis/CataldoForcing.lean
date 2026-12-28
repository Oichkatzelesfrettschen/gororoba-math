/- SPDX-License-Identifier: Apache-2.0 -/
module

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.CauchyIntegral
public import GororobaMath.Analysis.CataldoPeriod
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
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

/-- The constant term shifts the indicial root while the inverse keeps its reference gap. -/
theorem shifted_indicial {s : ℂ} {u H D : Bidisk} (hs : s ≠ 0)
    (hc : ColumnAt s u H D) :
    H (0, 0) = 0 ∧ (s / 2 + D (0, 0)) ^ 2 = s ^ 2 / 4 + u (0, 0) := by
  obtain ⟨a,b,J,act,_,eq,hz,_⟩ := hc
  have m := weight_mode J _ (fun i => (act i).2.2)
  have h := m H (0, 0)
  rw [hz] at h
  norm_num at h
  have h0 := h.resolve_left hs
  refine ⟨h0,?_⟩
  have z := congrArg (fun v : Bidisk => v (0, 0)) eq
  norm_num [m, product_mode u H 0 0, product_mode D D 0 0, h0] at z
  field_simp at z
  linear_combination z

theorem shifted_branch {s : ℂ} {H D : Bidisk → Bidisk} {C : ℂ}
    (hs : s ≠ 0) (hn : s ^ 2 / 4 = indicialBase C + 1 / 4)
    {U : ℂ → Bidisk} (hu : AnalyticAt ℂ U C)
    (he : ∀ᶠ c in 𝓝 C, U c (0, 0) = indicialBase c - indicialBase C)
    (hd : AnalyticAt ℂ D (U C)) (hc : ∀ᶠ c in 𝓝 C, ColumnAt s (U c) (H (U c)) (D (U c)))
    (hz : s + D (U C) (0, 0) ≠ 0) :
    let m := fun c => s / 2 + D (U c) (0, 0)
    AnalyticAt ℂ m C ∧ m C = s / 2 ∧
      ∀ᶠ c in 𝓝 C, m c ^ 2 = 6 + (c - 4) ^ 2 / 64 := by
  have a := (readZero.analyticAt _).comp (hd.comp hu)
  have eq : ∀ᶠ c in 𝓝 C, (s / 2 + D (U c) (0, 0)) ^ 2 = 6 + (c - 4) ^ 2 / 64 := by
    filter_upwards [hc,he] with c e z
    rw [(shifted_indicial hs e).2,z,hn,← indicial_identity]
    ring
  refine ⟨analyticAt_const.add a,?_,eq⟩
  have zero : D (U C) (0, 0) * (s + D (U C) (0, 0)) = 0 := by
    have e := (shifted_indicial hs hc.self_of_nhds).2
    rw [he.self_of_nhds] at e
    linear_combination e
  dsimp only
  rw [(mul_eq_zero.mp zero).resolve_right hz,add_zero]

theorem shifted_family (C h : ℂ) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∃ U : ℂ → ℂ → Bidisk,
      Tendsto (fun ε => U ε C) (𝓝 0) (𝓝 0) ∧
      ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ (U ε) C ∧ ∀ c,
        U ε c (0, 0) = indicialBase c - indicialBase C ∧
        ∀ t y : ℂ, ‖t‖ ≤ 1 → ‖y‖ ≤ 1 →
          HasSum (fun i : ℕ × ℕ => U ε c i * (t ^ i.1 * y ^ i.2))
            (translatedTail c h (ρ * ε * t) (ρ * ε * y) + indicialBase c - indicialBase C) := by
  filter_upwards [translated_scaling 0 h,translated_scaling 1 h,translated_scaling (-1) h]
    with ρ a b d
  obtain ⟨A,la,ea⟩ := a
  obtain ⟨B,lb,eb⟩ := b
  obtain ⟨D,ld,ed⟩ := d
  let U := fun ε (c : ℂ) =>
    (1 - c ^ 2) • scaledTail A ε + ((c ^ 2 + c) / 2) • scaledTail B ε +
      ((c ^ 2 - c) / 2) • scaledTail D ε +
      (indicialBase c - indicialBase C) • monomial (0, 0)
  refine ⟨U,?_,?_⟩
  · have mul (v : ℂ → Bidisk) (hv : Tendsto v (𝓝 0) (𝓝 0)) (c : ℂ) :
        Tendsto (fun ε => c • v ε) (𝓝 0) (𝓝 0) := by
      simpa only [smul_zero] using hv.const_smul c
    have lim := ((mul _ la (1 - C ^ 2)).add (mul _ lb ((C ^ 2 + C) / 2))).add
      (mul _ ld ((C ^ 2 - C) / 2))
    simp only [add_zero] at lim
    simp only [U,sub_self,zero_smul,add_zero]
    exact lim
  have unit : ∀ᶠ ε : ℂ in 𝓝 0, ‖ε‖ < 1 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [unit] with ε he
  refine ⟨?_,fun c => ⟨?_,?_⟩⟩
  · have u : AnalyticAt ℂ (fun c : ℂ => c) C := analyticAt_id
    have v : AnalyticAt ℂ indicialBase C := by unfold indicialBase; fun_prop
    exact ((((analyticAt_const.sub (u.pow 2)).smul analyticAt_const).add
      (((u.pow 2).add u).div_const.smul analyticAt_const)).add
      (((u.pow 2).sub u).div_const.smul analyticAt_const)).add
        ((v.sub analyticAt_const).smul analyticAt_const)
  · have zero (v : Bidisk) : readZero (scaledTail v ε) = 0 := by
      change scaledTail v ε 0 = 0
      simp only [scaled_mode v he.le, ↓reduceIte]
    have one : readZero (monomial (0, 0)) = 1 := by
      change monomial (0, 0) (0, 0) = 1
      simp [monomial]
    change readZero (U ε c) = _
    simp only [U,map_add,map_smul,zero,one,mul_zero,add_zero,zero_add,smul_eq_mul,mul_one]
  intro t y ht hy
  obtain ⟨ev,hs,_,_⟩ := bidisk_evaluation t y ht hy
  have z : ev (monomial (0, 0)) = 1 := by
    rw [← (hs _).tsum_eq,tsum_eq_single (0, 0)]
    · simp [monomial]
    · intro i hi
      simp [monomial,hi]
  have value : ev (U ε c) =
      translatedTail c h (ρ * ε * t) (ρ * ε * y) + indicialBase c - indicialBase C := by
    simp only [U,map_add,map_smul,smul_eq_mul,z,
      (hs _).unique (ea ε t y he.le ht hy),(hs _).unique (eb ε t y he.le ht hy),
      (hs _).unique (ed ε t y he.le ht hy)]
    generalize (ρ : ℂ) * ε * t = X
    generalize (ρ : ℂ) * ε * y = Y
    unfold translatedTail exteriorNumerator indicialBase
    ring
  rw [← value]
  exact hs _

theorem shifted_columns {C μ : ℝ} (lo : 327 / 100 ≤ C) (hi : C ≤ 105 / 32)
    (hm : μ ^ 2 = 6 + (C - 4) ^ 2 / 64) (h : ℂ) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ᶠ ε in 𝓝 (0 : ℂ),
      ∃ U H D : ℂ → Bidisk, AnalyticAt ℂ H C ∧ AnalyticAt ℂ D C ∧
        (let m := fun c => (μ : ℂ) + D c (0, 0)
         AnalyticAt ℂ m C ∧ m C = μ ∧
           ∀ᶠ c in 𝓝 (C : ℂ), m c ^ 2 = 6 + (c - 4) ^ 2 / 64) ∧
        ∀ᶠ c in 𝓝 (C : ℂ), ColumnAt (2 * μ) (U c) (H c) (D c) ∧
          ∀ t y : ℂ, ‖t‖ ≤ 1 → ‖y‖ ≤ 1 →
            HasSum (fun i : ℕ × ℕ => U c i * (t ^ i.1 * y ^ i.2))
              (translatedTail c h (ρ * ε * t) (ρ * ε * y) + indicialBase c - indicialBase C) := by
  obtain ⟨H,D,_,_,br,_,_⟩ := translated_columns lo hi hm h
  push_cast at br
  have sn : 2 * (μ : ℂ) ≠ 0 := by
    have m : μ ≠ 0 := by nlinarith [sq_nonneg (C - 4)]
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr m)
  have hn : (2 * (μ : ℂ)) ^ 2 / 4 = indicialBase C + 1 / 4 := by
    rw [indicial_identity]
    have e := congrArg Complex.ofReal hm
    push_cast at e
    linear_combination e
  have sol := br.eventually
  obtain ⟨_,_,_,_,ah,ad,_,d0,_⟩ := br
  have nz := (continuousAt_const (y := 2 * (μ : ℂ)) |>.add
    (readZero.continuous.continuousAt.comp ad.continuousAt)).eventually_ne
      (y := 0) (by simp [d0,sn])
  filter_upwards [shifted_family C h] with ρ fam
  obtain ⟨U,lim,good⟩ := fam
  filter_upwards [good,lim.eventually ah.eventually_analyticAt,
    lim.eventually ad.eventually_analyticAt,lim.eventually nz,
    lim.eventually (eventually_eventually_nhds.mpr sol)] with ε input u v n near
  obtain ⟨au,f⟩ := input
  have hc := au.continuousAt.eventually near
  refine ⟨U ε,H ∘ U ε,D ∘ U ε,u.comp au,v.comp au,?_,?_⟩
  · have e := shifted_branch (U := U ε) (H := H) (D := D) sn hn au
      (Eventually.of_forall fun c => (f c).1) v hc n
    simpa only [Function.comp_def,mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℂ) ≠ 0)] using e
  · filter_upwards [hc] with c col
    exact ⟨col,(f c).2⟩

theorem diagonal_modes {s : ℂ} {u H D : Bidisk} (hs : s ≠ 0)
    (hc : ColumnAt s u H D) (hu : u (0, 0) = 0) (hd : s + D (0, 0) ≠ 0) :
    H (0, 0) = 0 ∧ D (0, 0) = 0 ∧ (∀ i j, i ≠ j → D (i, j) = 0) ∧
    s * D (2, 2) = u (2, 2) + cauchyProduct u H (2, 2) - cauchyProduct D D (2, 2) := by
  obtain ⟨h0,z⟩ := shifted_indicial hs hc
  obtain ⟨a, b, J, act, _, eq, _, _⟩ := hc
  have m := weight_mode J _ (fun i => (act i).2.2)
  have e (i j : ℕ) := congrArg (fun v : Bidisk => v (i, j)) eq
  have t := e 2 2
  norm_num [m] at t
  refine ⟨h0, ?_, ?_, ?_⟩
  · apply (mul_eq_zero.mp (show (s + D (0, 0)) * D (0, 0) = 0 from ?_)).resolve_left hd
    rw [hu] at z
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
  simp only [FunLike.coe_sub, Pi.sub_apply, product_mode, ma, FunLike.coe_add, Pi.add_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at x y z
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
    simp only [FunLike.coe_add, Pi.add_apply, hD i hi, add_zero]
  have h2 : VanishesThroughOne (s • D + cauchyProduct D D) := by
    intro i hi j
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, hD i hi,
      hD.product D i hi, smul_zero, add_zero]
  refine ⟨hD, ?_⟩
  intro i hi n
  have e := congrArg (fun v : Bidisk => v (i,n)) eq
  simpa only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_add, Pi.add_apply, ma,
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

/-- The actual fixed-scale witnesses extend jointly in gap and stiffness.
The inequality selects the small root of the constant-mode equation. -/
def SelectedColumn (s C ρ : ℂ) (H D : Bidisk) : Prop :=
  s + D (0, 0) ≠ 0 ∧ reflectY H = H ∧ reflectY D = D ∧
  ∃ h d : ℂ × ℂ → Bidisk, AnalyticAt ℂ h (s, C) ∧ AnalyticAt ℂ d (s, C) ∧
    h (s, C) = H ∧ d (s, C) = D ∧
    ∀ᶠ p in 𝓝 (s, C), reflectY (h p) = h p ∧ reflectY (d p) = d p ∧
      ∃ u, PhysicalSeries p.2 ρ u ∧ ColumnAt p.1 u (h p) (d p)

private theorem select_column {s C : ℂ} {u : ClosureScale → Bidisk}
    {H D : ℂ × Bidisk → Bidisk} (hu : AnalyticAt ℂ u (C, 0)) (hz : u (C, 0) = 0)
    (he : ∀ᶠ p : ClosureScale in 𝓝 (C, 0), PhysicalSeries p.1 p.2 (u p))
    (hm : MovingColumn s H D)
    (hs : ∀ᶠ p : ℂ × ClosureScale in 𝓝 (s, (C, 0)),
      ColumnAt p.1 (u p.2) (H (p.1, u p.2)) (D (p.1, u p.2)) ∧
      reflectY (H (p.1, u p.2)) = H (p.1, u p.2) ∧ reflectY (D (p.1, u p.2)) = D (p.1, u p.2)) :
    ∀ᶠ ρ : ℂ in 𝓝[≠] 0, s + D (s, u (C, ρ)) (0, 0) ≠ 0 →
      SelectedColumn s C ρ (H (s, u (C, ρ))) (D (s, u (C, ρ))) := by
  let v := fun p : ℂ × ClosureScale => (p.1, u p.2)
  have av : AnalyticAt ℂ v (s, (C, 0)) :=
    analyticAt_fst.prod (hu.fun_comp (f := Prod.snd) (x := (s, C, 0)) analyticAt_snd)
  have e : v (s, (C, 0)) = (s, 0) := by simp [v, hz]
  have a : AnalyticAt ℂ H (v (s, (C, 0))) := e ▸ hm.1
  have b : AnalyticAt ℂ D (v (s, (C, 0))) := e ▸ hm.2.1
  have lim : Tendsto (fun ρ : ℂ => (s, C, ρ)) (𝓝[≠] 0) (𝓝 (s, C, 0)) :=
    (tendsto_const_nhds.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds tendsto_id)).mono_left nhdsWithin_le_nhds
  have snd : Tendsto (fun p : ℂ × ClosureScale => p.2) (𝓝 (s, C, 0)) (𝓝 (C, 0)) :=
    continuous_snd.continuousAt
  have good := hs.and (snd.eventually he)
  filter_upwards [lim.eventually (a.fun_comp av).eventually_analyticAt,
    lim.eventually (b.fun_comp av).eventually_analyticAt, lim.eventually good.eventually_nhds]
    with ρ ah ad g nz
  let i := fun p : ℂ × ℂ => (p.1, p.2, ρ)
  have ai : AnalyticAt ℂ i (s, C) := analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)
  refine ⟨nz, g.self_of_nhds.1.2.1, g.self_of_nhds.1.2.2, _, _,
    ah.fun_comp (f := i) (x := (s, C)) ai, ad.fun_comp (f := i) (x := (s, C)) ai,
    rfl, rfl, ?_⟩
  filter_upwards [(show Tendsto i (𝓝 (s, C)) (𝓝 (s, C, ρ)) from ai.continuousAt).eventually g]
    with p h
  exact ⟨h.1.2.1, h.1.2.2, _, h.2, h.1.1⟩

theorem small_resonance {μ C : ℝ} (lo : 327 / 100 ≤ C) (hi : C ≤ 105 / 32)
    (hm : 2 < μ) (hiμ : μ ^ 2 = 6 + (C - 4) ^ 2 / 64) :
    ∀ᶠ ρ : ℂ in 𝓝[≠] 0, ∃ u H D G E Q T : Bidisk,
      PhysicalSeries C ρ u ∧ ColumnAt (2*μ) u H D ∧ ColumnAt (-(2*μ)) u G E ∧
      SelectedColumn (2*μ) C ρ H D ∧ SelectedColumn (-(2*μ)) C ρ G E ∧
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
  have hb := real_base_ne_zero C
  obtain ⟨u, au, zu, lim, eu, sol⟩ := joint_columns lo hi hiμ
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
    select_column au zu (eu.mono fun _ h => h.2.2) hp ep,
    select_column au zu (eu.mono fun _ h => h.2.2) hn en,
    (tendsto_const_nhds.prodMk_nhds tp).eventually ep,
    (tendsto_const_nhds.prodMk_nhds tp).eventually en,
    (tendsto_const_nhds.prodMk_nhds (lim.comp tp)).eventually nz,
    (tendsto_const_nhds.prodMk_nhds (lim.comp tp)).eventually (small_opposite hs hp hn)]
    with ρ hr he pos neg h g he₀ o
  change ρ ≠ 0 at hr
  obtain ⟨hd, Q, T, ht⟩ := o
  have hu : PhysicalSeries C ρ (u (C, ρ)) := he.2.2
  obtain ⟨R, hc, hz, _, er⟩ := resonance hb hr hs.self_of_nhds hu he.1 h.1 hd h.2.2
  refine ⟨_, _, _, _, _, Q, T, hu, h.1, g.1, pos hd, neg he₀, R, hc, hz, ?_, ?_⟩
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

noncomputable section

/-- The rational numerator is quadratic in stiffness and affine in energy
with a constant energy coefficient. Four exact slices suffice. -/
theorem throat_family (C z : ℂ) :
    ∃ U : ℂ → (ℂ × ℂ) → Bidisk,
      Tendsto (fun ε => U ε (C,z)) (𝓝 0) (𝓝 0) ∧
      ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ (U ε) (C,z) ∧
        ∀ p : ℂ × ℂ, U ε p (0,0) = 0 ∧ ∀ t : ℂ, ‖t‖ ≤ 1 →
          HasSum (fun i : ℕ × ℕ => U ε p i * (t ^ i.1 * (0 : ℂ) ^ i.2))
            (throatTail p.1 p.2 (1 / 2 * ε * t)) := by
  obtain ⟨a,ha,ea⟩ := throat_scaling 0 0
  obtain ⟨b,hb,eb⟩ := throat_scaling 1 0
  obtain ⟨d,hd,ed⟩ := throat_scaling (-1) 0
  obtain ⟨e,he,ee⟩ := throat_scaling 0 1
  let U := fun ε (p : ℂ × ℂ) =>
    (1 - p.1 ^ 2 - p.2) • scaledTail a ε + ((p.1 ^ 2 + p.1) / 2) • scaledTail b ε +
      ((p.1 ^ 2 - p.1) / 2) • scaledTail d ε + p.2 • scaledTail e ε
  refine ⟨U, ?_, ?_⟩
  · have mul (v : ℂ → Bidisk) (hv : Tendsto v (𝓝 0) (𝓝 0)) (c : ℂ) :
        Tendsto (fun ε => c • v ε) (𝓝 0) (𝓝 0) := by
      simpa only [smul_zero] using hv.const_smul c
    have lim := (((mul _ ha (1 - C ^ 2 - z)).add
      (mul _ hb ((C ^ 2 + C) / 2))).add
      (mul _ hd ((C ^ 2 - C) / 2))).add (mul _ he z)
    simp only [add_zero] at lim
    exact lim
  have unit : ∀ᶠ ε : ℂ in 𝓝 0, ‖ε‖ < 1 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [unit] with ε h
  refine ⟨?_, fun p => ⟨?_, ?_⟩⟩
  · have x : AnalyticAt ℂ (fun p : ℂ × ℂ => p.1) (C,z) := analyticAt_fst
    have y : AnalyticAt ℂ (fun p : ℂ × ℂ => p.2) (C,z) := analyticAt_snd
    exact (((((analyticAt_const.sub (x.pow 2)).sub y).smul analyticAt_const).add
      (((x.pow 2).add x).div_const.smul analyticAt_const)).add
      (((x.pow 2).sub x).div_const.smul analyticAt_const)).add (y.smul analyticAt_const)
  · have zero (v : Bidisk) : readZero (scaledTail v ε) = 0 := by
      change scaledTail v ε 0 = 0
      simp only [scaled_mode v h.le, ↓reduceIte]
    change readZero (U ε p) = 0
    simp only [U, map_add, map_smul, zero, smul_zero, add_zero]
  intro t ht
  obtain ⟨ev,hs,_,_⟩ := bidisk_evaluation t 0 ht (by simp)
  have E (w : Bidisk) (m n : ℂ)
      (s : ∀ t y : ℂ, ‖t‖ ≤ 1 → ‖y‖ ≤ 1 →
        HasSum (fun i : ℕ × ℕ => w i * (t ^ i.1 * y ^ i.2))
          (throatTail m n (1 / 2 * ε * t))) :
      ev w = throatTail m n (1 / 2 * ε * t) :=
    (hs w).unique (s _ _ ht (by simp))
  have value : ev (U ε p) = throatTail p.1 p.2 (1 / 2 * ε * t) := by
    simp only [U, map_add, map_smul, smul_eq_mul,
      E _ 0 0 (ea ε h.le), E _ 1 0 (eb ε h.le),
      E _ (-1) 0 (ed ε h.le), E _ 0 1 (ee ε h.le)]
    generalize (1 / 2 : ℂ) * ε * t = x
    unfold throatTail exteriorNumerator
    ring
  rw [← value]
  exact hs _

end
theorem throat_gap (s : ℂ) (hs : s = 3 / 2 ∨ s = -(3 / 2)) (n : ℤ) :
    1 / 20 ≤ ‖(n : ℂ) + s‖ := by
  have pos (k : ℤ) : 1 / 20 ≤ ‖(k : ℂ) + 3 / 2‖ := by
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    norm_num
    rcases le_or_gt k (-2) with h | h
    · have h' : (k : ℝ) ≤ -2 := by exact_mod_cast h
      exact le_trans (by linarith) (neg_le_abs _)
    · have h' : (-1 : ℝ) ≤ k := by exact_mod_cast (show -1 ≤ k by omega)
      exact le_trans (by linarith) (le_abs_self _)
  rcases hs with rfl | rfl
  · exact pos n
  · rw [← norm_neg, neg_add, neg_neg, ← Int.cast_neg]
    exact pos (-n)

noncomputable section

def ThroatColumn (s : ℂ) (u H D : Bidisk) :=
  ColumnAt s u H D ∧ H (0,0) = 0 ∧
    ∀ᶠ t : ℂ in 𝓝 0, readSeries (t,0) D = 0

private theorem throat_branch {s : ℂ} (hs : s = 3 / 2 ∨ s = -(3 / 2)) :
    ∃ H D : Bidisk → Bidisk, AnalyticAt ℂ H 0 ∧ AnalyticAt ℂ D 0 ∧
      ∀ᶠ u in 𝓝 (0 : Bidisk), u (0,0) = 0 → ThroatColumn s u (H u) (D u) := by
  obtain ⟨a,b,j,act,H,D,ah,ad,h0,d0,uniq,sol⟩ := bidisk_columns s (throat_gap s hs)
  have branch : ColumnBranch s H D := ⟨a,b,j,act,ah,ad,h0,d0,uniq,sol⟩
  have sn : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have nz : ∀ᶠ u in 𝓝 (0 : Bidisk), s + D u (0,0) ≠ 0 :=
    (continuousAt_const.add (readZero.continuous.continuousAt.comp ad.continuousAt)).eventually_ne
      (by simp [d0, sn])
  refine ⟨H,D,ah,ad,?_⟩
  filter_upwards [branch.eventually, nz] with u col ne hu
  obtain ⟨h,d,off,_⟩ := diagonal_modes sn col hu ne
  refine ⟨col,h,?_⟩
  have lim : Tendsto (fun t : ℂ => (t,(0 : ℂ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [lim.eventually read_sum] with t ht
  rw [← (ht (D u)).tsum_eq]
  refine Eq.trans (tsum_congr (g := fun _ => (0 : ℂ)) ?_) (by simp)
  rintro ⟨i,k⟩
  cases k with
  | zero =>
    cases i with
    | zero => simp [d]
    | succ n => simp [off (n+1) 0 (by omega)]
  | succ k => simp

theorem throat_columns (C z : ℂ) :
    ∀ᶠ ε in 𝓝 (0 : ℂ), ∃ U H D G E : (ℂ × ℂ) → Bidisk,
      AnalyticAt ℂ U (C,z) ∧ AnalyticAt ℂ H (C,z) ∧ AnalyticAt ℂ G (C,z) ∧
      ∀ᶠ p in 𝓝 (C,z), ThroatColumn (3 / 2) (U p) (H p) (D p) ∧
        ThroatColumn (-(3 / 2)) (U p) (G p) (E p) ∧
        ∀ᶠ t in 𝓝 (0 : ℂ), readSeries (t,0) (U p) = throatTail p.1 p.2 (1 / 2 * ε * t) := by
  obtain ⟨U,small,fam⟩ := throat_family C z
  obtain ⟨H,D,ah,_,pos⟩ := throat_branch (Or.inl rfl)
  obtain ⟨G,E,ag,_,neg⟩ := throat_branch (Or.inr rfl)
  filter_upwards [fam, small.eventually ah.eventually_analyticAt,
    small.eventually ag.eventually_analyticAt,
    small.eventually (eventually_eventually_nhds.mpr (pos.and neg))] with ε h a b near
  obtain ⟨au,ev⟩ := h
  refine ⟨U ε, H ∘ U ε, D ∘ U ε, G ∘ U ε, E ∘ U ε, au, a.comp au, b.comp au, ?_⟩
  filter_upwards [au.continuousAt.eventually near] with p hp
  obtain ⟨hz,hv⟩ := ev p
  refine ⟨hp.1 hz,hp.2 hz,?_⟩
  have lim : Tendsto (fun t : ℂ => (t,(0 : ℂ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [lim.eventually read_sum, continuous_norm.continuousAt.eventually
    (gt_mem_nhds (show ‖(0 : ℂ)‖ < 1 by simp))] with t ht h
  exact (ht _).unique (hv t h.le)

end
open Complex
noncomputable section

theorem throat_potential (C k x : ℂ) (hx : x ≠ 0)
    (h1 : x + 1 ≠ 0) (h2 : 3 * x + 4 ≠ 0) :
    9 / 16 + throatTail C (3 * k ^ 2) x =
      1 / 4 + x ^ 2 * radialPotential C 0 k x := by
  unfold throatTail radialPotential pole
  simp only [add_zero, one_mul]
  rw [show 1 + 3 / 4 * x = (3 * x + 4) / 4 by ring, add_comm 1 x]
  generalize exteriorNumerator C 1 x = A
  generalize x + 1 = B at h1 ⊢
  generalize 3 * x + 4 = E at h2 ⊢
  field_simp
  ring

def throatFactor (ε : ℂ) (H : Bidisk) (x : ℂ) :=
  1 + readSeries (2 / ε * x,0) H

def throatMode (s ε : ℂ) (H : Bidisk) (x : ℂ) :=
  exp (((1 - s) / 2) * log x) * throatFactor ε H x

theorem throat_factor {s ε : ℂ} {U H D : Bidisk} (h : ThroatColumn s U H D) :
    AnalyticAt ℂ (throatFactor ε H) 0 ∧ throatFactor ε H 0 = 1 := by
  have ev : readSeries 0 H = H (0,0) := by
    rw [← (read_sum.self_of_nhds H).tsum_eq, tsum_eq_single (0,0)]
    · simp
    · rintro ⟨i,j⟩ hij
      by_cases hi : i = 0
      · have hj : j ≠ 0 := by rintro rfl; exact hij (by simp [hi])
        simp [zero_pow hj]
      · simp [zero_pow hi]
  have p : AnalyticAt ℂ (fun x : ℂ => (2 / ε * x,(0 : ℂ))) 0 :=
    (analyticAt_const.mul analyticAt_id).prod analyticAt_const
  have a : AnalyticAt ℂ readSeries (2 / ε * 0,0) := by
    rw [mul_zero]
    exact read_analytic
  exact ⟨analyticAt_const.add (((ContinuousLinearMap.apply ℂ ℂ H).analyticAt _).comp
    (a.comp (f := fun x : ℂ => (2 / ε * x,(0 : ℂ))) p)),
    by rw [throatFactor, mul_zero, show ((0,0) : ℂ × ℂ) = 0 from rfl,
      ev,h.2.1,add_zero]⟩

/-- The first bidisk coordinate grows with radius in this chart.
Reversing log radius negates the slope and preserves the second derivative. -/
theorem throat_equation {s C k ε : ℂ} {U H D : Bidisk}
    (hs : s = 3 / 2 ∨ s = -(3 / 2)) (he : ε ≠ 0) (hc : ThroatColumn s U H D)
    (hu : ∀ᶠ t in 𝓝 (0 : ℂ), readSeries (t, 0) U = throatTail C (3 * k ^ 2) (1 / 2 * ε * t)) :
    ∀ᶠ x in 𝓝 (0 : ℂ), x ∈ slitPlane →
      HasDerivAt (deriv (throatMode s ε H))
        (radialPotential C 0 k x * throatMode s ε H x) x := by
  have gap (n : ℤ) : (n : ℂ) + s ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (throat_gap s hs n))
  obtain ⟨Q,jet⟩ := log_system gap hc.1
  let p : ℂ × ℂ := (2 / ε,0)
  let v := fun y => logColumn s H D p (-y)
  let q := fun y => -logSlope s H D Q p (-y)
  let F := fun x => exp (log x / 2) * v (log x)
  let P := fun x => exp (log x / 2) / x * (q (log x) + v (log x) / 2)
  have lim : Tendsto (fun x : ℂ => 2 / ε * x) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto (fun x : ℂ => x) (𝓝 0) (𝓝 0)).const_mul (2 / ε)
  have orb (x : ℂ) (hx : x ∈ slitPlane) : orbit p (-log x) = (2 / ε * x,0) := by
    simp [orbit,p,exp_log (slitPlane_ne_zero hx)]
  have data : ∀ᶠ x in 𝓝 (0 : ℂ), x ∈ slitPlane →
      throatMode s ε H x = F x ∧ HasDerivAt F (P x) x ∧
      HasDerivAt P (radialPotential C 0 k x * F x) x := by
    filter_upwards [lim.eventually hu,lim.eventually hc.2.2,
      (lim.prodMk_nhds tendsto_const_nhds).eventually jet,
      (show ContinuousAt (fun x : ℂ => x + 1) 0 by fun_prop).eventually_ne (y := 0) (by norm_num),
      (show ContinuousAt (fun x : ℂ => 3 * x + 4) 0 by fun_prop).eventually_ne
        (y := 0) (by norm_num)]
      with x u d j h1 h2 hx
    obtain ⟨_,dv,dq⟩ := j _ _ (orb x hx)
    have xn := slitPlane_ne_zero hx
    have val : 1 / 2 * ε * (2 / ε * x) = x := by field_simp
    rw [val] at u
    have sq : s ^ 2 / 4 = 9 / 16 := by rcases hs with rfl | rfl <;> norm_num
    rw [u,sq,throat_potential C k x xn h1 h2] at dq
    have dn := (hasDerivAt_id' (log x)).neg
    refine ⟨?_, complex_radial_pushforward v q log x _ xn
      (by simpa using (hasDerivAt_id' x).clog hx) ?_ ?_⟩
    · unfold F v throatMode throatFactor logColumn along
      rw [orb x hx,d,add_zero,← mul_assoc,← exp_add]
      congr 2
      ring
    · simpa [v,q,Function.comp_def] using dv.comp _ dn
    · simpa [v,q,Function.comp_def,Pi.neg_def] using! (dq.comp _ dn).neg
  filter_upwards [eventually_eventually_nhds.mpr data] with x h hx
  have ev := h.and (isOpen_slitPlane.eventually_mem hx)
  have eq : throatMode s ε H =ᶠ[𝓝 x] F := ev.mono fun _ e => (e.1 e.2).1
  have der : deriv (throatMode s ε H) =ᶠ[𝓝 x] P :=
    eq.deriv.trans (ev.mono fun _ e => (e.1 e.2).2.1.deriv)
  rw [eq.eq_of_nhds]
  exact (h.self_of_nhds hx).2.2.congr_of_eventuallyEq der

theorem throat_joint {ε : ℂ} {p : ℂ × ℂ} {H : ℂ × ℂ → Bidisk}
    (h : AnalyticAt ℂ H p) :
    AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ => throatFactor ε (H q.1) q.2) (p,0) := by
  let L := ContinuousLinearMap.id ℂ (Bidisk →L[ℂ] ℂ)
  have a : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ => (2 / ε * q.2,(0 : ℂ))) (p,0) :=
    (analyticAt_const.mul analyticAt_snd).prod analyticAt_const
  have r : AnalyticAt ℂ readSeries (2 / ε * 0,0) := by
    rw [mul_zero]
    exact read_analytic
  have ra : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ => readSeries (2 / ε * q.2,0)) (p,0) :=
    r.comp (g := readSeries) (f := fun q : (ℂ × ℂ) × ℂ => (2 / ε * q.2,(0 : ℂ))) a
  have ha : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ => H q.1) (p,0) := h.comp analyticAt_fst
  exact analyticAt_const.add ((L.analyticAt_bilinear _).comp (ra.prod ha))

def throatSlope (s ε : ℂ) (H : Bidisk) (x : ℂ) :=
  (1 - s) / 2 * throatFactor ε H x + x * deriv (throatFactor ε H) x

theorem throat_jet {s ε : ℂ} {U H D : Bidisk} (h : ThroatColumn s U H D) :
    ContinuousAt (throatSlope s ε H) 0 ∧ throatSlope s ε H 0 = (1 - s) / 2 ∧
    ∀ᶠ x in 𝓝 (0 : ℂ), x ∈ slitPlane →
      HasDerivAt (throatMode s ε H)
        (exp (((1 - s) / 2) * log x) / x * throatSlope s ε H x) x := by
  obtain ⟨a,b⟩ := throat_factor (ε := ε) h
  refine ⟨(continuousAt_const.mul a.continuousAt).add
    (continuousAt_id.mul a.deriv.continuousAt), by simp [throatSlope,b],?_⟩
  filter_upwards [a.eventually_analyticAt] with x hx cut
  have dx := (((hasDerivAt_id' x).clog cut).const_mul ((1 - s) / 2)).cexp
  convert dx.mul hx.differentiableAt.hasDerivAt using 1
  · rfl
  unfold throatSlope
  have xn := slitPlane_ne_zero cut
  field_simp

def throatDet (ε : ℂ) (H G : Bidisk) (x : ℂ) :=
  throatFactor ε H x * throatSlope (-(3 / 2)) ε G x -
    throatSlope (3 / 2) ε H x * throatFactor ε G x

theorem throat_determinant {ε : ℂ} {U H D G E : Bidisk}
    (h : ThroatColumn (3 / 2) U H D) (g : ThroatColumn (-(3 / 2)) U G E) :
    Tendsto (throatDet ε H G) (𝓝 0) (𝓝 (3 / 2)) ∧
    ∀ᶠ x in 𝓝 (0 : ℂ), x ∈ slitPlane →
      let f := throatMode (3 / 2) ε H
      let v := throatMode (-(3 / 2)) ε G
      f x * deriv v x - deriv f x * v x = throatDet ε H G x ∧ throatDet ε H G x ≠ 0 := by
  obtain ⟨a,b⟩ := throat_factor (ε := ε) h
  obtain ⟨c,d⟩ := throat_factor (ε := ε) g
  obtain ⟨e,i,j⟩ := throat_jet (ε := ε) h
  obtain ⟨l,m,n⟩ := throat_jet (ε := ε) g
  have ct : ContinuousAt (throatDet ε H G) 0 :=
    (a.continuousAt.mul l).sub (e.mul c.continuousAt)
  have val : throatDet ε H G 0 = 3 / 2 := by
    rw [throatDet,b,d,i,m]
    norm_num
  refine ⟨val ▸ ct.tendsto,?_⟩
  filter_upwards [j,n,ct.eventually_ne (y := 0) (by rw [val]; norm_num)] with x u v ne cut
  refine ⟨?_,ne⟩
  rw [(u cut).deriv,(v cut).deriv]
  have xn := slitPlane_ne_zero cut
  have ex : exp (((1 - (3 / 2 : ℂ)) / 2) * log x) *
      exp (((1 - -(3 / 2 : ℂ)) / 2) * log x) = x := by
    rw [← exp_add,show (1 - (3 / 2 : ℂ)) / 2 * log x +
      (1 - -(3 / 2 : ℂ)) / 2 * log x = log x by ring,exp_log xn]
  unfold throatMode throatDet
  generalize exp (((1 - (3 / 2 : ℂ)) / 2) * log x) = A at ex ⊢
  generalize exp (((1 - -(3 / 2 : ℂ)) / 2) * log x) = B at ex ⊢
  field_simp
  linear_combination
    (throatFactor ε H x * throatSlope (-(3 / 2)) ε G x -
      throatSlope (3 / 2) ε H x * throatFactor ε G x) * ex

theorem throat_wronskian {C k ε : ℂ} {U H D G E : Bidisk}
    (he : ε ≠ 0) (h : ThroatColumn (3 / 2) U H D) (g : ThroatColumn (-(3 / 2)) U G E)
    (u : ∀ᶠ t in 𝓝 (0 : ℂ), readSeries (t, 0) U = throatTail C (3 * k ^ 2) (1 / 2 * ε * t)) :
    ∀ᶠ x : ℝ in 𝓝[>] 0,
      let f := throatMode (3 / 2) ε H
      let v := throatMode (-(3 / 2)) ε G
      f x * deriv v x - deriv f x * v x = 3 / 2 := by
  let f := throatMode (3 / 2) ε H
  let v := throatMode (-(3 / 2)) ε G
  let W := fun x : ℝ => f x * deriv v x - deriv f x * v x
  have lim : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hd : ∀ᶠ x in 𝓝[>] (0 : ℝ), HasDerivAt W 0 x := by
    filter_upwards [lim.eventually (throat_equation (Or.inl rfl) he h u),
      lim.eventually (throat_equation (Or.inr rfl) he g u),
      lim.eventually (throat_jet (ε := ε) h).2.2,lim.eventually (throat_jet (ε := ε) g).2.2,
      self_mem_nhdsWithin] with x a b c d pos
    have cut := ofReal_mem_slitPlane.mpr pos
    exact (complex_wronskian_derivative f v (deriv f) (deriv v) _ _
      (c cut).differentiableAt.hasDerivAt (d cut).differentiableAt.hasDerivAt
      (a cut) (b cut)).comp_ofReal
  obtain ⟨δ,hδ,sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hd
  obtain ⟨t,e⟩ := throat_determinant (ε := ε) h g
  have small : Set.Ioo 0 δ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ
  filter_upwards [small] with x hx
  change W x = _
  apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (t.comp lim)
  filter_upwards [small,lim.eventually e] with y hy ey
  exact (isOpen_Ioo.is_const_of_deriv_eq_zero (f := W)
    isPreconnected_Ioo (fun _ hz => (sub hz).differentiableAt.differentiableWithinAt)
    (fun _ hz => (sub hz).deriv) hx hy).trans (ey (ofReal_mem_slitPlane.mpr hy.1)).1

theorem throat_basis (C z : ℂ) :
    ∃ ε : ℂ, ε ≠ 0 ∧ ∃ H G : ℂ × ℂ → Bidisk,
      AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ => throatFactor ε (H q.1) q.2) ((C,z),0) ∧
      AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ => throatFactor ε (G q.1) q.2) ((C,z),0) ∧
      ∀ᶠ p in 𝓝 (C,z), throatFactor ε (H p) 0 = 1 ∧ throatFactor ε (G p) 0 = 1 ∧
        ∀ k : ℂ, p.2 = 3 * k ^ 2 →
        (∀ᶠ t : ℝ in 𝓝[>] 0,
          let f := throatMode (3 / 2) ε (H p)
          let g := throatMode (-(3 / 2)) ε (G p)
          f t * deriv g t - deriv f t * g t = 3 / 2) ∧
        ∀ᶠ x in 𝓝 (0 : ℂ), x ∈ slitPlane →
          let f := throatMode (3 / 2) ε (H p)
          let g := throatMode (-(3 / 2)) ε (G p)
          HasDerivAt (deriv f) (radialPotential p.1 0 k x * f x) x ∧
          HasDerivAt (deriv g) (radialPotential p.1 0 k x * g x) x ∧
          f x * deriv g x - deriv f x * g x ≠ 0 := by
  obtain ⟨ε,⟨U,H,D,G,E,_,a,b,ev⟩,he⟩ :=
    ((throat_columns C z).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  refine ⟨ε,he,H,G,throat_joint a,throat_joint b,?_⟩
  filter_upwards [ev] with p hp
  obtain ⟨h,g,u⟩ := hp
  refine ⟨(throat_factor h).2,(throat_factor g).2,?_⟩
  intro k hk
  rw [hk] at u
  have ne : ε ≠ 0 := he
  refine ⟨throat_wronskian ne h g u,?_⟩
  filter_upwards [throat_equation (Or.inl rfl) ne h u,throat_equation (Or.inr rfl) ne g u,
    (throat_determinant (ε := ε) h g).2] with x m n d cut
  exact ⟨m cut,n cut,(d cut).1.trans_ne (d cut).2⟩

theorem throat_data {p : ℂ × ℂ} {H : ℂ × ℂ → Bidisk} {s ε : ℂ}
    (a : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ => throatFactor ε (H q.1) q.2) (p,0)) :
    ∀ᶠ x in 𝓝 (0 : ℂ), x ∈ slitPlane →
      AnalyticAt ℂ (fun b => throatMode s ε (H b) x) p ∧
      AnalyticAt ℂ (fun b => deriv (throatMode s ε (H b)) x) p := by
  let F := fun q : (ℂ × ℂ) × ℂ => throatMode s ε (H q.1) q.2
  have lim : Tendsto (fun x : ℂ => (p,x)) (𝓝 0) (𝓝 (p,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [lim.eventually a.eventually_analyticAt] with x hx cut
  have hl : AnalyticAt ℂ log x := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [isOpen_slitPlane.eventually_mem cut] with y hy using differentiableAt_log hy
  have hf : AnalyticAt ℂ F (p,x) :=
    ((analyticAt_const (v := (1 - s) / 2)).mul (hl.comp (g := log) analyticAt_snd)).cexp.mul hx
  have ht : AnalyticAt ℂ (fun b : ℂ × ℂ => (b,x)) p := analyticAt_id.prod analyticAt_const
  refine ⟨hf.comp (f := fun b => (b,x)) ht,?_⟩
  have d : AnalyticAt ℂ (fun b => fderiv ℂ F (b,x) (0,1)) p :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0,1) : (ℂ × ℂ) × ℂ)).analyticAt _).comp
      (hf.fderiv.comp (f := fun b => (b,x)) ht)
  apply d.congr
  filter_upwards [ht.continuousAt.tendsto.eventually hf.eventually_analyticAt] with b hb
  exact (hb.differentiableAt.hasFDerivAt.comp_hasDerivAt x
    (HasDerivAt.prodMk (hasDerivAt_const x b) (hasDerivAt_id' x))).deriv.symm

def throatProject (f d g e y v : ℂ) :=
  ((y * e - v * g) / (f * e - d * g), (f * v - d * y) / (f * e - d * g))

theorem throat_project {p : ℂ × ℂ} {f d g e y v : ℂ × ℂ → ℂ}
    (a : AnalyticAt ℂ f p) (b : AnalyticAt ℂ d p) (c : AnalyticAt ℂ g p)
    (l : AnalyticAt ℂ e p) (u : AnalyticAt ℂ y p) (w : AnalyticAt ℂ v p)
    (ne : f p * e p - d p * g p ≠ 0) :
    let A := fun t => throatProject (f t) (d t) (g t) (e t) (y t) (v t)
    AnalyticAt ℂ A p ∧ ∀ᶠ t in 𝓝 p, ∀ S Q : ℂ,
      (S * f t + Q * g t = y t ∧ S * d t + Q * e t = v t) ↔ (S,Q) = A t := by
  have det := (a.mul l).sub (b.mul c)
  refine ⟨(((u.mul l).sub (w.mul c)).div det ne).prod
    (((a.mul w).sub (b.mul u)).div det ne),?_⟩
  filter_upwards [det.continuousAt.eventually_ne ne] with t ht
  change f t * e t - d t * g t ≠ 0 at ht
  intro S Q
  simp only [throatProject, Prod.mk.injEq]
  constructor
  · rintro ⟨r,s⟩
    rw [← r,← s]
    constructor <;> apply (eq_div_iff ht).mpr <;> ring
  · rintro ⟨r,s⟩
    rw [r,s]
    generalize eq : f t * e t - d t * g t = A at ht ⊢
    constructor <;> field_simp
    · linear_combination y t * eq
    · linear_combination v t * eq

theorem throat_neutral {f d g e y v Y V S R P m : ℂ}
    (det : f * e - d * g = 3 / 2) (outer : y * V - v * Y = 2 * m)
    (minus : throatProject f d g e y v = (S, 0))
    (plus : throatProject f d g e Y V = (R, P)) :
    3 * S * P / 2 = 2 * m := by
  simp only [throatProject,det,Prod.mk.injEq] at minus plus
  rw [← minus.1,← plus.2,← outer]
  have q := (div_eq_zero_iff.mp minus.2).resolve_right (by norm_num)
  linear_combination (2 / 3) * (y * V - v * Y) * det + (2 / 3) * (Y * e - V * g) * q

end
end GororobaMath.Cataldo
