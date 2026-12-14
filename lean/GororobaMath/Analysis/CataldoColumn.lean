/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import GororobaMath.Analysis.CataldoCoulomb
public import GororobaMath.Analysis.CataldoForcing
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.Schwarz

/-!
# Frequency variation of the signed columns

The entire Coulomb series and the translated bidisk have the same two
coefficient recurrences after removing the diagonal radial power.
-/

@[expose] public section

open Complex Filter Topology
namespace GororobaMath.Cataldo
open KummerSeries

noncomputable section

private def coef (μ κ : ℂ) (n : ℕ) :=
  (cauchyPowerSeries (coulombUnit μ κ) 0 1).coeff n

private theorem expansion (μ κ : ℂ) :
    HasFPowerSeriesOnBall (coulombUnit μ κ)
      (cauchyPowerSeries (coulombUnit μ κ) 0 1) 0 ⊤ := by
  have hd : Differentiable ℂ (coulombUnit μ κ) :=
    fun z => (unit_analytic μ κ z).differentiableAt
  simpa using hd.hasFPowerSeriesOnBall 0 (R := 1) zero_lt_one

private theorem coef_zero {μ : ℂ} (hg : Gamma (1 + 2 * μ) ≠ 0) (κ : ℂ) :
    coef μ κ 0 = 1 := by
  have h := sum_coeff (expansion μ κ) 0
  rw [← (coulombUnit_at_zero (κ := κ) hg).2, ← h.tsum_eq, tsum_eq_single 0]
  · simp [coef]
  · intro n hn
    simp [zero_pow hn]

private def prev (μ κ : ℂ) (n : ℕ) :=
  if n = 0 then 0 else coef μ κ (n-1)

private theorem recurrence (μ κ : ℂ) (n : ℕ) :
    (n + 1 + 2 * μ) * (n + 1 : ℂ) * coef μ κ (n+1) =
      prev μ κ n + 4/3 * κ * coef μ κ n := by
  let f := coulombUnit μ κ
  let L := fun n : ℕ => (n + 1 + 2 * μ) * (n + 1 : ℂ) * coef μ κ (n+1)
  let R := fun n => prev μ κ n + 4/3 * κ * coef μ κ n
  let g := fun z => (z + 2 * whittakerShift κ) * f z
  have hl : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℂ L) 0 := by
    apply unitSeries
    intro z _
    have h := euler (advance (expansion μ κ)) z (1 + 2 * μ)
    rw [radial_unit] at h
    refine h.congr_fun fun k => ?_
    rw [next_coeff]
    unfold L coef
    ring
  have hr : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℂ R) 0 := by
    apply unitSeries
    intro z _
    have h := sum_coeff (expansion μ κ) z
    have hp : HasSum (fun n => prev μ κ n * z ^ n) (z * f z) := by
      have hs : HasSum (fun n => prev μ κ (n+1) * z ^ (n+1)) (z * f z) := by
        refine (h.mul_left z).congr_fun fun k => ?_
        simp [prev, coef, pow_succ, mul_comm, mul_assoc]
      simpa [prev] using (hasSum_nat_add_iff (f := fun n => prev μ κ n * z ^ n) 1).mp hs
    have he := hp.add (h.mul_left (2 * whittakerShift κ))
    rw [← add_mul] at he
    refine he.congr_fun fun k => ?_
    unfold R whittakerShift coef
    ring
  simpa only [FormalMultilinearSeries.coeff_ofScalars] using
    congrArg (fun P : FormalMultilinearSeries ℂ ℂ ℂ => P.coeff n) (hl.eq_formalMultilinearSeries hr)

private def GapBound (μ : ℂ) := ∀ k : ℤ, 1 / 20 ≤ ‖(k : ℂ) + 2 * μ‖

private theorem GapBound.ne {μ : ℂ} (hs : GapBound μ) (k : ℤ) :
    (k : ℂ) + 2 * μ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hs k))

private theorem denom {μ : ℂ} (hs : GapBound μ) (n : ℕ) :
    ((n : ℂ) + 1 + 2 * μ) * (n + 1) ≠ 0 := by
  apply mul_ne_zero
  · simpa using hs.ne ((n : ℤ) + 1)
  · exact_mod_cast Nat.succ_ne_zero n

private theorem coef_diff {μ : ℂ} (hg : Gamma (1 + 2 * μ) ≠ 0) (hs : GapBound μ)
    (n : ℕ) : Differentiable ℂ (fun κ => coef μ κ n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp only [coef_zero hg]; exact differentiable_const _
    | succ n =>
      have hp : Differentiable ℂ (fun κ => prev μ κ n) := by
        unfold prev
        split
        · exact differentiable_const _
        · exact ih (n-1) (by omega)
      have h : (fun κ => coef μ κ (n+1)) = fun κ =>
          (prev μ κ n + 4/3 * κ * coef μ κ n) / ((n + 1 + 2 * μ) * (n + 1 : ℂ)) := by
        funext κ
        rw [eq_div_iff (denom hs n), mul_comm, recurrence]
      rw [h]
      exact (hp.add (((differentiable_const _).mul differentiable_id).mul
        (ih n (by omega)))).div_const _

private theorem coef_bound {μ : ℂ} (hg : Gamma (1 + 2 * μ) ≠ 0) (hs : GapBound μ)
    {κ : ℂ} (hk : ‖κ‖ ≤ 1) (n : ℕ) : ‖coef μ κ n‖ ≤ 60 ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [coef_zero hg]
    | succ n =>
      have hp : ‖prev μ κ n‖ ≤ 60 ^ n := by
        unfold prev
        split
        · simp
        · exact (ih (n-1) (by omega)).trans (pow_le_pow_right₀ (by norm_num) (by omega))
      have h₁ : 1 / 20 ≤ ‖(n : ℂ) + 1 + 2 * μ‖ := by simpa using hs ((n : ℤ) + 1)
      have h₂ : 1 ≤ ‖(n : ℂ) + 1‖ := by
        rw [← Nat.cast_succ, Complex.norm_natCast]; exact_mod_cast Nat.succ_pos n
      have h₃ : ‖(4 / 3 : ℂ) * κ‖ ≤ 2 := by
        rw [norm_mul, norm_div]
        norm_num
        linarith
      have e := norm_add_le (prev μ κ n) (4/3 * κ * coef μ κ n)
      rw [← recurrence, norm_mul, norm_mul, norm_mul ((4 / 3 : ℂ) * κ)] at e
      have hb := (mul_le_mul_of_nonneg_right
        (mul_le_mul h₁ h₂ zero_le_one (norm_nonneg _)) (norm_nonneg (coef μ κ (n+1)))).trans e
      have hc := mul_le_mul h₃ (ih n (by omega)) (norm_nonneg _) (by norm_num)
      rw [pow_succ]
      linarith [show 0 ≤ (60 : ℝ)^n by positivity]

private def first (μ : ℂ) (n : ℕ) := deriv (fun κ => coef μ κ n) 0

private theorem first_rec {μ : ℂ} (hg : Gamma (1 + 2 * μ) ≠ 0) (hs : GapBound μ)
    (n : ℕ) :
    (n + 1 + 2 * μ) * (n + 1 : ℂ) * first μ (n+1) =
      (if n = 0 then 0 else first μ (n-1)) + 4/3 * coef μ 0 n := by
  have hd (m) := (coef_diff hg hs m 0).hasDerivAt
  have hp : HasDerivAt (fun κ => prev μ κ n) (if n = 0 then 0 else first μ (n-1)) 0 := by
    unfold prev
    split
    · exact hasDerivAt_const _ _
    · exact hd _
  have h := (hd (n+1)).const_mul ((n + 1 + 2 * μ) * (n + 1 : ℂ))
  have e :=
    (hp.add (((hasDerivAt_id' (0 : ℂ)).const_mul (4/3 : ℂ)).mul (hd n)))
      |>.congr_of_eventuallyEq
      (f₁ := fun κ => (n + 1 + 2 * μ) * (n + 1 : ℂ) * coef μ κ (n+1))
      (Eventually.of_forall fun κ => recurrence μ κ n)
  simpa [first] using h.unique e

private theorem unit_sums {μ : ℂ} (hg : Gamma (1 + 2 * μ) ≠ 0) (hs : GapBound μ)
    {y : ℂ} (hy : 60 * ‖y‖ < 1) :
    HasSum (fun n => coef μ 0 n * y ^ n) (coulombUnit μ 0 y) ∧
    HasSum (fun n => first μ n * y ^ n) (deriv (fun κ => coulombUnit μ κ y) 0) ∧
    DifferentiableOn ℂ (fun κ => coulombUnit μ κ y) (Metric.ball 0 1) ∧
    ∀ κ : ℂ, ‖κ‖ ≤ 1 → 60 * ‖y‖ ≤ 1/2 → ‖coulombUnit μ κ y‖ ≤ 2 := by
  let F := fun (n : ℕ) (κ : ℂ) => coef μ κ n * y ^ n
  have h (κ : ℂ) : HasSum (fun n => F n κ) (coulombUnit μ κ y) := by
    refine (sum_coeff (expansion μ κ) y).congr_fun fun n => mul_comm _ _
  have hd (n) : DifferentiableOn ℂ (F n) (Metric.ball 0 1) :=
    ((coef_diff hg hs n).mul_const _).differentiableOn
  have hb (n) {κ : ℂ} (hk : ‖κ‖ ≤ 1) : ‖F n κ‖ ≤ (60 * ‖y‖) ^ n := by
    unfold F
    rw [norm_mul, norm_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (coef_bound hg hs hk n) (by positivity)
  have hu (n) (κ : ℂ) (hk : κ ∈ Metric.ball (0 : ℂ) 1) : ‖F n κ‖ ≤ (60 * ‖y‖) ^ n :=
    hb n (by simpa using (Metric.mem_ball.mp hk).le)
  have ht := summable_geometric_of_lt_one (by positivity) hy
  have e : (fun κ => ∑' n, F n κ) = fun κ => coulombUnit μ κ y := funext fun κ => (h κ).tsum_eq
  have hv := hasSum_deriv_of_summable_norm ht hd Metric.isOpen_ball hu
    (Metric.mem_ball_self zero_lt_one)
  have hf := differentiableOn_tsum_of_summable_norm ht hd Metric.isOpen_ball hu
  rw [e] at hv hf
  refine ⟨h 0, hv.congr_fun ?_, hf, ?_⟩
  · intro n
    exact ((coef_diff hg hs n 0).hasDerivAt.mul_const _).deriv.symm
  · intro κ hk hq
    have hh := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
    have he := (h κ).norm_le_of_bounded hh (fun n => (hb n hk).trans
      (pow_le_pow_left₀ (by positivity) hq _))
    norm_num at he
    exact he

private theorem scaled_rows {μ C ρ : ℂ} {u H D : Bidisk} (hb : indicialBase C ≠ 0)
    (hg : Gamma (1 + 2 * μ) ≠ 0) (hs : GapBound μ)
    (hu : PhysicalSeries C ρ u) (hc : ColumnAt (2 * μ) u H D)
    (hd : 2 * μ + D (0, 0) ≠ 0) (hp : reflectY D = D) :
    H (1,0) = 0 ∧ (∀ i : ℕ, i ≤ 1 → ∀ n, D (i,n) = 0) ∧
    ∀ n : ℕ, (if n = 0 then 1 else 0) + H (0,n) = ρ^n * coef μ 0 n ∧
      H (1,n+1) = ρ^(n+2) * first μ n := by
  obtain ⟨a,b,c,d,e,h⟩ := forcing_jet hb hs.ne hu hc hd hp
  refine ⟨d,e,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      simp [a,b,first,coef_zero hg]
    | succ n =>
      constructor
      · rw [ite_eq_right (Nat.succ_ne_zero _), zero_add]
        apply mul_left_cancel₀ (denom hs n)
        rw [← mul_assoc, mul_right_comm _ (ρ ^ _), recurrence]
        cases n with
        | zero => simp [c,prev]
        | succ k =>
          have he := (h k).1
          dsimp only at he
          rw [(ih k (by omega)).1] at he
          simp only [Nat.cast_succ, prev, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel_right,
            mul_zero, zero_mul, add_zero, pow_succ]
          linear_combination he
      · apply mul_left_cancel₀ (denom hs n)
        rw [← mul_assoc, mul_right_comm _ (ρ ^ _), first_rec hg hs]
        have he := (h n).2
        dsimp only at he
        rw [(ih n (by omega)).1] at he
        cases n with
        | zero =>
          simp only [d, ite_true, pow_zero] at he ⊢
          linear_combination he
        | succ k =>
          rw [(ih k (by omega)).2] at he
          simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel_right, pow_succ] at he ⊢
          linear_combination he

private def row (H : Bidisk) (z : ℂ) (i : ℕ) := ∑' n : ℕ, H (i,n) * z ^ n

private theorem horizontal (H : Bidisk) :
    ∀ᶠ z : ℂ in 𝓝 0, readSeries (0,z) H = row H z 0 ∧
      HasDerivAt (fun t => readSeries (t,z) H) (row H z 1) 0 := by
  have hn : Tendsto (fun z : ℂ => ((0 : ℂ),z)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [hn.eventually (eventually_eventually_nhds.mpr read_sum),
    Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z he hz
  have hz' : ‖z‖ ≤ 1 := by simpa using (Metric.mem_ball.mp hz).le
  let g := fun t : ℂ => ∑' i, row H z i * t^i
  have h : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℂ (row H z)) 0 := by
    apply unitSeries
    intro t ht
    obtain ⟨_,hs,_⟩ := bidisk_evaluation t z ht hz'
    apply Summable.hasSum
    apply HasSum.summable
    apply (hs H).prod_fiberwise
    intro i
    obtain ⟨_,hu,_⟩ := bidisk_evaluation 1 z (by simp) hz'
    have hr : Summable (fun n : ℕ => H (i,n) * z^n) := by
      simpa using (hu H).summable.prod_factor i
    refine (hr.hasSum.mul_right (t^i)).congr_fun fun n => ?_
    ring
  have eq : (fun t => readSeries (t,z) H) =ᶠ[𝓝 0] g := by
    have ht : Tendsto (fun t : ℂ => (t,z)) (𝓝 0) (𝓝 (0,z)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually he] with t e
    have v := (e H).prod_fiberwise (g := fun i => row H z i * t^i) (by
      intro i
      convert ((e H).summable.prod_factor i).hasSum using 1
      rw [row, ← tsum_mul_right]
      exact tsum_congr fun n => by ring)
    exact v.tsum_eq.symm
  constructor
  · rw [eq.eq_of_nhds]
    simp [g, zero_pow_eq]
  · simpa [FormalMultilinearSeries.ofScalars_apply_eq] using h.hasDerivAt.congr_of_eventuallyEq eq

theorem column_unit_jet {μ C ρ : ℂ} {u H D : Bidisk} (hb : indicialBase C ≠ 0)
    (hg : Gamma (1 + 2 * μ) ≠ 0) (hs : ∀ k : ℤ, 1 / 20 ≤ ‖(k : ℂ) + 2 * μ‖)
    (hu : PhysicalSeries C ρ u) (hc : ColumnAt (2 * μ) u H D)
    (hd : 2 * μ + D (0, 0) ≠ 0) (hp : reflectY D = D) (hr : ρ ≠ 0) :
    ∀ᶠ y : ℂ in 𝓝[≠] 0,
      let p := fun κ : ℂ => (κ / (y * ρ), y / ρ)
      1 + readSeries (p 0) H = coulombUnit μ 0 y ∧
      HasDerivAt (fun κ => 1 + readSeries (p κ) H)
        (deriv (fun κ => coulombUnit μ κ y) 0) 0 ∧
      readSeries (p 0) D = 0 ∧ HasDerivAt (fun κ => readSeries (p κ) D) 0 0 ∧
      DifferentiableOn ℂ (fun κ => coulombUnit μ κ y) (Metric.ball 0 1) ∧
      ∀ κ : ℂ, ‖κ‖ ≤ 1 → ‖coulombUnit μ κ y‖ ≤ 2 := by
  obtain ⟨b,d,h⟩ := scaled_rows hb hg hs hu hc hd hp
  have ht : Tendsto (fun y : ℂ => y / ρ) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℂ)) (s := {0}ᶜ))).div_const ρ
  filter_upwards [ht.eventually (horizontal H), ht.eventually (horizontal D),
    self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1/120))] with y a e yn hy
  change y ≠ 0 at yn
  rw [Metric.mem_ball, dist_zero_right] at hy
  obtain ⟨v,w,l,q⟩ := unit_sums hg hs (y := y) (by linarith)
  have t := (hasDerivAt_id' (0 : ℂ)).div_const (y * ρ)
  have r (i) (hi : i ≤ 1) : row D (y / ρ) i = 0 := by simp [row, d i hi]
  dsimp only
  rw [zero_div, a.1, e.1, r 0 (by decide)]
  refine ⟨?_, ?_, rfl, ?_, l, fun κ hk => q κ hk (by linarith)⟩
  · have s : HasSum (fun n : ℕ => H (0,n) * (y / ρ)^n) (coulombUnit μ 0 y - 1) := by
      refine (v.sub (hasSum_ite_eq (0 : ℕ) (1 : ℂ))).congr_fun fun n => ?_
      rw [eq_sub_iff_add_eq, div_pow]
      have hn := (h n).1
      cases n with
      | zero => simpa [add_comm] using hn
      | succ n =>
        simp only [Nat.succ_ne_zero, ite_false, zero_add, add_zero] at hn ⊢
        rw [hn]
        field_simp
    rw [row, s.tsum_eq]
    ring
  · have s : row H (y / ρ) 1 = deriv (fun κ => coulombUnit μ κ y) 0 * (y * ρ) := by
      apply HasSum.tsum_eq
      suffices hsum : HasSum (fun n : ℕ => H (1,n+1) * (y / ρ)^(n+1))
          (deriv (fun κ => coulombUnit μ κ y) 0 * (y * ρ)) by
        simpa [b] using (hasSum_nat_add_iff (f := fun n => H (1,n) * (y / ρ)^n) 1).mp hsum
      refine (w.mul_right (y * ρ)).congr_fun fun n => ?_
      rw [(h n).2, div_pow, pow_succ, pow_succ]
      field_simp
      rw [pow_succ, mul_assoc]
    have ha := a.2
    rw [← zero_div (y * ρ)] at ha
    have g := ha.comp 0 t
    rw [s, mul_one_div, mul_div_cancel_right₀ _ (mul_ne_zero yn hr)] at g
    exact g.const_add _
  · have ha := e.2
    rw [← zero_div (y * ρ)] at ha
    have g := ha.comp 0 t
    rw [r 1 le_rfl, zero_mul] at g
    exact g

open Metric Set

private theorem radial_jet {F : ℂ → ℂ → ℂ} {y : ℂ} {M : ℝ}
    (h : ∀ᶠ p : ℂ × ℂ in 𝓝 ((0 : ℂ), y),
      F 0 p.2 = 0 ∧ HasDerivAt (fun k => F k p.2) 0 0 ∧
      DifferentiableAt ℂ (fun k => F k p.2) p.1 ∧
      DifferentiableAt ℂ (F p.1) p.2 ∧ ‖F p.1 p.2‖ ≤ M) :
    deriv (F 0) y = 0 ∧ HasDerivAt (fun k => deriv (F k) y) 0 0 := by
  obtain ⟨r,hr,e⟩ := Metric.eventually_nhds_iff.mp h
  have a {k z} (hk : k ∈ ball (0 : ℂ) r) (hz : z ∈ ball y r) :=
    e (y := (k,z)) (by rw [Prod.dist_eq]; exact max_lt hk hz)
  have h0 := mem_ball_self (x := (0 : ℂ)) hr
  have hz : F 0 =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [ball_mem_nhds y hr] with z he using (a h0 he).1
  have eq : deriv (F 0) y = 0 := hz.deriv_eq.trans (deriv_const _ _)
  refine ⟨eq, hasDerivAt_iff_tendsto_slope.mpr ?_⟩
  have lim : Tendsto (fun k : ℂ => (2 * (M / r / r * ‖k‖)) / r) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (show ContinuousAt (fun k : ℂ => (2 * (M / r / r * ‖k‖)) / r) 0 by
      fun_prop).continuousWithinAt (s := {0}ᶜ) |>.tendsto
  apply squeeze_zero_norm' _ lim
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hr)] with k kn hk
  change k ≠ 0 at kn
  let g := fun z => F k z / k
  have bound (z) (hz : z ∈ ball y r) : ‖g z‖ ≤ M / r / r * ‖k‖ := by
    let f := fun t => F t z
    have hd : DifferentiableOn ℂ f (ball 0 r) :=
      fun _ ht => (a ht hz).2.2.1.differentiableWithinAt
    have m : MapsTo f (ball 0 r) (closedBall (f 0) M) := by
      intro t ht
      rw [mem_closedBall, show f 0 = 0 from (a h0 hz).1, dist_zero_right]
      exact (a ht hz).2.2.2.2
    have d := (Complex.differentiableOn_dslope (ball_mem_nhds 0 hr)).mpr hd
    have n : MapsTo (dslope f 0) (ball 0 r) (closedBall (dslope f 0 0) (M/r)) := by
      intro t ht
      rw [mem_closedBall, dslope_same, show deriv f 0 = 0 from (a h0 hz).2.1.deriv, dist_zero_right]
      exact Complex.norm_dslope_le_div_of_mapsTo_ball hd m ht
    have b := Complex.dist_le_div_mul_dist_of_mapsTo_ball d n (mem_ball.mp hk)
    rw [dslope_same, show deriv f 0 = 0 from (a h0 hz).2.1.deriv, dist_zero_right,
      dist_zero_right, dslope_of_ne _ kn, slope_def_field, show f 0 = 0 from (a h0 hz).1,
      sub_zero, sub_zero] at b
    exact b
  have hd : DifferentiableOn ℂ g (ball y r) :=
    fun _ ht => ((a hk ht).2.2.2.1.div_const _).differentiableWithinAt
  have m : MapsTo g (ball y r) (closedBall (g y) (2 * (M / r / r * ‖k‖))) := by
    intro z ht
    rw [mem_closedBall, dist_eq_norm, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (bound z ht) (bound y (mem_ball_self hr)))
  rw [slope_def_field, eq, sub_zero, sub_zero, ← deriv_div_const]
  exact Complex.norm_deriv_le_div_of_mapsTo_ball hd m hr

def signedColumn (μ ρ : ℂ) (H D : Bidisk) (κ y : ℂ) :=
  let p := (κ / (y * ρ), y / ρ)
  y ^ (1/2 + μ + readSeries p D) * (1 + readSeries p H)

private theorem power_jet {μ ρ y : ℂ} {H D : Bidisk}
    (hy : y ≠ 0)
    (v : 1 + readSeries (0 / (y * ρ), y / ρ) H = coulombUnit μ 0 y)
    (h : HasDerivAt (fun κ => 1 + readSeries (κ / (y * ρ), y / ρ) H)
      (deriv (fun κ => coulombUnit μ κ y) 0) 0)
    (d : readSeries (0 / (y * ρ), y / ρ) D = 0)
    (e : HasDerivAt (fun κ => readSeries (κ / (y * ρ), y / ρ) D) 0 0)
    (l : DifferentiableAt ℂ (fun κ => coulombUnit μ κ y) 0) :
    signedColumn μ ρ H D 0 y = coulombColumn μ 0 y ∧
    HasDerivAt (fun κ => signedColumn μ ρ H D κ y - coulombColumn μ κ y) 0 0 := by
  constructor
  · simp only [signedColumn, coulombColumn, d, v, add_zero]
  rw [zero_div] at d
  have a := ((e.const_add (1/2 + μ)).const_cpow (c := y) (.inl hy)).mul h
  have b := l.hasDerivAt.const_mul (y ^ (1/2 + μ))
  simpa [signedColumn, coulombColumn, d] using! a.sub b

private theorem signed_diff {μ ρ κ y : ℂ} {H D : Bidisk}
    (hr : ρ ≠ 0) (hy : y ∈ slitPlane)
    (ha : AnalyticAt ℂ readSeries (κ / (y * ρ), y / ρ)) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ => signedColumn μ ρ H D p.1 p.2) (κ,y) := by
  have hn := slitPlane_ne_zero hy
  have h : DifferentiableAt ℂ (fun p : ℂ × ℂ => (p.1/(p.2*ρ), p.2/ρ)) (κ,y) :=
    by fun_prop (disch := exact mul_ne_zero hn hr)
  have r (f : Bidisk) := (ha.differentiableAt.comp (κ,y) h).clm_apply
    (differentiableAt_const (c := f))
  exact (differentiableAt_snd.cpow ((r D).const_add _) hy).mul ((r H).const_add _)

private theorem signed_regular {μ ρ y : ℂ} {H D : Bidisk} (hr : ρ ≠ 0)
    (hy : y ∈ slitPlane) (ha : AnalyticAt ℂ readSeries (0, y / ρ)) :
    AnalyticAt ℂ (fun k => signedColumn μ ρ H D k y) 0 ∧
    AnalyticAt ℂ (fun k => deriv (signedColumn μ ρ H D k) y) 0 := by
  let F := fun p : ℂ × ℂ => signedColumn μ ρ H D p.1 p.2
  let q := fun p : ℂ × ℂ => (p.1 / (p.2 * ρ), p.2 / ρ)
  have hq : AnalyticAt ℂ q (0, y) := by
    apply AnalyticAt.prod
    · exact analyticAt_fst.div (analyticAt_snd.mul analyticAt_const)
        (show y * ρ ≠ 0 from mul_ne_zero (slitPlane_ne_zero hy) hr)
    · exact analyticAt_snd.div_const
  have a : AnalyticAt ℂ readSeries (q (0, y)) := by simpa [q] using ha
  have ev (u : Bidisk) : AnalyticAt ℂ (fun p => readSeries (q p) u) (0, y) :=
    ((ContinuousLinearMap.apply ℂ ℂ u).analyticAt _).comp (a.comp hq)
  have hl : AnalyticAt ℂ log y := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [isOpen_slitPlane.eventually_mem hy] with z hz using differentiableAt_log hz
  have hf : AnalyticAt ℂ F (0, y) := by
    apply (((hl.comp analyticAt_snd).mul
      ((analyticAt_const (v := (1 / 2 + μ : ℂ))).add (ev D))).cexp.mul
      ((analyticAt_const (v := (1 : ℂ))).add (ev H))).congr
    filter_upwards [continuousAt_snd.tendsto.eventually (isOpen_slitPlane.eventually_mem hy)]
      with p hp
    simp only [F, signedColumn, cpow_def_of_ne_zero (slitPlane_ne_zero hp),
      Pi.mul_apply, Pi.add_apply, Function.comp_apply, q]
  have ht : AnalyticAt ℂ (fun k : ℂ => (k, y)) 0 := analyticAt_id.prod analyticAt_const
  refine ⟨hf.comp (f := fun k : ℂ => (k, y)) ht, ?_⟩
  have b : AnalyticAt ℂ (fun k : ℂ => fderiv ℂ F (k, y) (0, 1)) 0 :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0, 1) : ℂ × ℂ)).analyticAt _).comp
      (hf.fderiv.comp (f := fun k : ℂ => (k, y)) ht)
  apply b.congr
  filter_upwards [ht.continuousAt.tendsto.eventually hf.eventually_analyticAt] with k hk
  exact (hk.differentiableAt.hasFDerivAt.comp_hasDerivAt y
    (HasDerivAt.prodMk (hasDerivAt_const y k) (hasDerivAt_id' y))).deriv.symm

theorem signed_column_jet {μ C ρ : ℂ} {u H D : Bidisk} (hb : indicialBase C ≠ 0)
    (hg : Gamma (1 + 2 * μ) ≠ 0) (hs : ∀ k : ℤ, 1 / 20 ≤ ‖(k : ℂ) + 2 * μ‖)
    (hu : PhysicalSeries C ρ u) (hc : ColumnAt (2 * μ) u H D)
    (hd : 2 * μ + D (0, 0) ≠ 0) (hp : reflectY D = D) (hr : ρ ≠ 0) :
    ∀ᶠ y : ℂ in 𝓝[≠] 0, y ∈ slitPlane →
      let F := signedColumn μ ρ H D
      let G := coulombColumn μ
      AnalyticAt ℂ (fun k => F k y) 0 ∧
      AnalyticAt ℂ (fun k => deriv (F k) y) 0 ∧
      (∀ᶠ k in 𝓝 0, DifferentiableAt ℂ (F k) y ∧ DifferentiableAt ℂ (G k) y) ∧
      F 0 y = G 0 y ∧ HasDerivAt (fun κ => F κ y - G κ y) 0 0 ∧
      deriv (F 0) y = deriv (G 0) y ∧
      HasDerivAt (fun κ => deriv (F κ) y - deriv (G κ) y) 0 0 := by
  let F := signedColumn μ ρ H D
  let G := coulombColumn μ
  have ht : Tendsto (fun y : ℂ => ((0 : ℂ), y / ρ)) (𝓝[≠] 0) (𝓝 ((0 : ℂ),(0 : ℂ))) := by
    have t : Tendsto (fun y : ℂ => y / ρ) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℂ)) (s := {0}ᶜ))).div_const ρ
    exact tendsto_const_nhds.prodMk_nhds t
  have hj := column_unit_jet hb hg hs hu hc hd hp hr
  filter_upwards [ht.eventually read_analytic.eventually_analyticAt, hj,
    eventually_eventually_nhdsWithin.mpr hj] with y ha j je hy
  have ha0 : AnalyticAt ℂ readSeries ((0 : ℂ)/(y * ρ), y / ρ) := by simpa using ha
  have yn := slitPlane_ne_zero hy
  rw [nhdsWithin_eq_nhds.mpr (isOpen_compl_singleton.mem_nhds yn)] at je
  have e := power_jet (μ := μ) (ρ := ρ) (H := H) (D := D) yn j.1 j.2.1 j.2.2.1 j.2.2.2.1
    (j.2.2.2.2.1.differentiableAt (ball_mem_nhds _ zero_lt_one))
  have he : ∀ᶠ p : ℂ × ℂ in 𝓝 ((0 : ℂ), y),
      p.2 ∈ slitPlane ∧ AnalyticAt ℂ readSeries (p.1/(p.2*ρ), p.2/ρ) := by
    have t : ContinuousAt (fun p : ℂ × ℂ => (p.1/(p.2*ρ), p.2/ρ)) ((0 : ℂ), y) := by
      fun_prop (disch := exact mul_ne_zero yn hr)
    exact (continuousAt_snd.tendsto.eventually (isOpen_slitPlane.eventually_mem hy)).and
      (t.tendsto.eventually ha0.eventually_analyticAt)
  have radial {k z} (hz : z ∈ slitPlane) (h : AnalyticAt ℂ readSeries (k/(z*ρ), z/ρ)) :
      DifferentiableAt ℂ (F k) z ∧ DifferentiableAt ℂ (G k) z :=
    ⟨(signed_diff (μ := μ) (H := H) (D := D) hr hz h).comp z
      ((differentiableAt_const k).prodMk differentiableAt_id),
      (differentiableAt_id.cpow (differentiableAt_const (1/2 + μ)) hz).mul
        (unit_analytic μ k z).differentiableAt⟩
  have reg := signed_regular (μ := μ) (H := H) (D := D) hr hy ha
  have ht' : Tendsto (fun k : ℂ => (k, y)) (𝓝 0) (𝓝 ((0 : ℂ), y)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  refine ⟨reg.1, reg.2, ?_, e.1, e.2, ?_⟩
  · filter_upwards [ht'.eventually he] with k h using radial h.1 h.2
  let M := ‖F 0 y‖ + 1 + (‖y ^ (1/2 + μ)‖ + 1) * 2
  have cf : ContinuousAt (fun p : ℂ × ℂ => F p.1 p.2) ((0 : ℂ), y) :=
    (signed_diff hr hy ha0).continuousAt
  have cg : ContinuousAt (fun p : ℂ × ℂ => p.2 ^ (1/2 + μ)) ((0 : ℂ), y) :=
    continuousAt_snd.cpow continuousAt_const hy
  have result : deriv (fun z => F 0 z - G 0 z) y = 0 ∧
      HasDerivAt (fun k => deriv (fun z => F k z - G k z) y) 0 0 := by
    apply radial_jet (M := M) (F := fun k z => F k z - G k z)
    filter_upwards [he, continuousAt_snd.tendsto.eventually je,
      continuousAt_fst.tendsto.eventually (ball_mem_nhds (0 : ℂ) zero_lt_one),
      cf.norm.tendsto.eventually (gt_mem_nhds (lt_add_one _)),
      cg.norm.tendsto.eventually (gt_mem_nhds (lt_add_one _))] with p ep jp hk bf bg
    obtain ⟨z,a⟩ := ep
    have dp := (jp.2.2.2.2.1.differentiableAt (isOpen_ball.mem_nhds hk))
    have v := power_jet (μ := μ) (ρ := ρ) (H := H) (D := D) (slitPlane_ne_zero z)
      jp.1 jp.2.1 jp.2.2.1 jp.2.2.2.1
      (jp.2.2.2.2.1.differentiableAt (ball_mem_nhds _ zero_lt_one))
    have dr := radial z a
    refine ⟨sub_eq_zero.mpr v.1,v.2,?_,dr.1.sub dr.2,?_⟩
    · exact ((signed_diff (μ := μ) (H := H) (D := D) hr z a).comp p.1
        (differentiableAt_id.prodMk (differentiableAt_const p.2))).sub (dp.const_mul _)
    · apply (norm_sub_le _ _).trans
      apply add_le_add (le_of_lt bf)
      unfold G coulombColumn
      rw [norm_mul]
      exact mul_le_mul (le_of_lt bg) (jp.2.2.2.2.2 _ (by simpa using (mem_ball.mp hk).le))
        (norm_nonneg _) (by positivity)
  have d := radial hy ha0
  rw [deriv_fun_sub d.1 d.2, sub_eq_zero] at result
  refine ⟨result.1, result.2.congr_of_eventuallyEq ?_⟩
  filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually he] with k h
  have a := radial h.1 h.2
  exact (deriv_fun_sub a.1 a.2).symm

def ColumnAgreement (μ ρ : ℂ) (H D : Bidisk) (y : ℂ) : Prop :=
  let F := signedColumn μ ρ H D
  let G := coulombColumn μ
  AnalyticAt ℂ (fun k => F k y) 0 ∧
  AnalyticAt ℂ (fun k => deriv (F k) y) 0 ∧
  (∀ᶠ k in 𝓝 0, DifferentiableAt ℂ (F k) y ∧ DifferentiableAt ℂ (G k) y) ∧
  F 0 y = G 0 y ∧ HasDerivAt (fun κ => F κ y - G κ y) 0 0 ∧
  deriv (F 0) y = deriv (G 0) y ∧
  HasDerivAt (fun κ => deriv (F κ) y - deriv (G κ) y) 0 0

theorem column_comparison {μ C ρ : ℂ} {u H D G E : Bidisk} (hb : indicialBase C ≠ 0)
    (hs : ∀ k : ℤ, 1 / 20 ≤ ‖(k : ℂ) + 2 * μ‖) (hr : ρ ≠ 0)
    (hu : PhysicalSeries C ρ u)
    (hc : ColumnAt (2 * μ) u H D) (hd : 2 * μ + D (0, 0) ≠ 0) (hp : reflectY D = D)
    (hn : ColumnAt (-(2 * μ)) u G E) (he : -(2 * μ) + E (0, 0) ≠ 0) (hq : reflectY E = E) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ColumnAgreement μ ρ H D a ∧ ColumnAgreement (-μ) ρ G E a := by
  have gap : GapBound (-μ) := by
    intro k
    rw [← norm_neg]
    simpa [mul_neg, add_comm] using hs (-k)
  have gamma {ν : ℂ} (h : GapBound ν) : Gamma (1 + 2*ν) ≠ 0 := by
    apply Gamma_ne_zero
    intro n e
    apply h.ne ((n : ℤ) + 1)
    push_cast
    linear_combination e
  have t : Tendsto (fun a : ℝ => (a : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with a ha using
      ofReal_ne_zero.mpr (show 0 < a from ha).ne'
  rw [← mul_neg] at hn he
  filter_upwards [self_mem_nhdsWithin,
    t.eventually (signed_column_jet hb (gamma hs) hs hu hc hd hp hr),
    t.eventually (signed_column_jet hb (gamma gap) gap hu hn he hq hr)] with a ha p q
  exact ⟨p (ofReal_mem_slitPlane.mpr ha), q (ofReal_mem_slitPlane.mpr ha)⟩

end

end GororobaMath.Cataldo
