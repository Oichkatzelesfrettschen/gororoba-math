/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# The outgoing Volterra equation

Compactifying a tail with density bounded by a multiple of the inverse
square gives the integral from zero to x. Iteration gains a factorial
even if the operator norm exceeds one.
-/

@[expose] public section

namespace GororobaMath.Cataldo

open Filter Topology

/-- Continuous radial data in the compact coordinate x = y₀ / y. -/
abbrev TailData := C(Set.Icc (0 : ℝ) 1, ℂ)

/-- A triangular bound with a constant independent of the evaluation radius. -/
def VolterraBound (T : TailData →L[ℂ] TailData) (M : ℝ) : Prop :=
  ∀ (f : TailData) (x : Set.Icc (0 : ℝ) 1),
    ‖T f x‖ ≤ M * ∫ t in (0 : ℝ)..x.1, ‖Set.IccExtend zero_le_one f t‖

variable {T : TailData →L[ℂ] TailData} {M : ℝ}

/-- Each integration of a monomial divides by its new degree. -/
theorem iterate_bound (hm : 0 ≤ M) (ht : VolterraBound T M) (f : TailData)
    (n : ℕ) (x : Set.Icc (0 : ℝ) 1) :
    ‖(T ^ n) f x‖ ≤ (M ^ n / n.factorial * ‖f‖) * x.1 ^ n := by
  induction n generalizing x with
  | zero => simpa using f.norm_coe_le_norm x
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    refine (ht _ x).trans ?_
    let c := M ^ n / n.factorial * ‖f‖
    have hc : Continuous (fun t => ‖Set.IccExtend zero_le_one ((T ^ n) f) t‖) :=
      ((continuous_IccExtend_iff (h := zero_le_one)).mpr ((T ^ n) f).continuous).norm
    have hd : Continuous (fun t : ℝ => c * t ^ n) := by fun_prop
    calc
      _ ≤ M * ∫ t in (0 : ℝ)..x.1, c * t ^ n := by
        apply mul_le_mul_of_nonneg_left _ hm
        apply intervalIntegral.integral_mono_on x.2.1 (hc.intervalIntegrable _ _)
          (hd.intervalIntegrable _ _)
        intro t ht'
        have hi : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht'.1, ht'.2.trans x.2.2⟩
        rw [Set.IccExtend_of_mem zero_le_one _ hi]
        exact ih ⟨t, hi⟩
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
          sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ M]
        unfold c
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring

private theorem neumann_unit {R : Type*} [NormedRing R] [CompleteSpace R]
    (t : R) (m : ℝ) (h : ∀ n : ℕ, ‖t ^ n‖ ≤ m ^ n / n.factorial) :
    IsUnit (1 - t) := by
  have hs : Summable (fun n : ℕ => t ^ n) :=
    Summable.of_norm_bounded (Real.summable_pow_div_factorial m) h
  exact ⟨⟨1 - t, ∑' n : ℕ, t ^ n, hs.one_sub_mul_tsum_pow, hs.tsum_pow_mul_one_sub⟩, rfl⟩

/-- A norm-convergent Neumann series supplies both inverse identities. -/
theorem volterra_unit (hm : 0 ≤ M) (ht : VolterraBound T M) : IsUnit (1 - T) := by
  apply neumann_unit T M
  intro n
  have hn : 0 ≤ M ^ n / (n.factorial : ℝ) := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hn
  intro f
  apply (ContinuousMap.norm_le _ (mul_nonneg hn (norm_nonneg f))).mpr
  intro x
  exact (iterate_bound hm ht f n x).trans
    (mul_le_of_le_one_right (mul_nonneg hn (norm_nonneg f))
      (pow_le_one₀ x.2.1 x.2.2))

/-- The solution to f = g + T f is unique. Inversion is analytic at T
even for large Volterra bounds. -/
theorem outgoing_solution (hm : 0 ≤ M) (ht : VolterraBound T M) (g : TailData) :
    AnalyticAt ℂ (fun S : TailData →L[ℂ] TailData => Ring.inverse (1 - S) g) T ∧
    ∀ f : TailData, f = g + T f ↔ f = Ring.inverse (1 - T) g := by
  have h := volterra_unit hm ht
  have ha : AnalyticAt ℂ Ring.inverse (1 - T) :=
    analyticAt_inverse (𝕜 := ℂ) (A := TailData →L[ℂ] TailData) h.unit
  constructor
  · exact ((ContinuousLinearMap.apply ℂ TailData g).analyticAt _).comp
      (ha.comp (analyticAt_const.sub analyticAt_id))
  intro f
  have he : f = g + T f ↔ (1 - T) f = g := by
    simp [sub_eq_iff_eq_add]
  rw [he]
  constructor
  · intro hf
    rw [← hf, ← mul_apply_eq_comp, (Ring.isUnit_iff_inverse_mul_cancel _).mp h]
    rfl
  · intro hf
    rw [hf, ← mul_apply_eq_comp, Ring.isUnit_iff_mul_inverse_cancel.mp h]
    rfl

open MeasureTheory

/-- The concrete integral operator, its triangular estimate and its analytic
resolvent share a single witness. -/
def KernelSolution (K : Set.Icc (0 : ℝ) 1 → ℝ → ℂ) (M : ℝ) (g : TailData) : Prop :=
  ∃ T : TailData →L[ℂ] TailData, VolterraBound T M ∧
    (∀ f x, T f x = ∫ t in (0 : ℝ)..x.1, K x t * Set.IccExtend zero_le_one f t) ∧
    AnalyticAt ℂ (fun S : TailData →L[ℂ] TailData => Ring.inverse (1 - S) g) T ∧
    (∀ f : TailData, (∀ x, f x = g x +
      ∫ t in (0 : ℝ)..x.1, K x t * Set.IccExtend zero_le_one f t) ↔
        f = Ring.inverse (1 - T) g) ∧
    ∃! f : TailData, ∀ x, f x = g x +
      ∫ t in (0 : ℝ)..x.1, K x t * Set.IccExtend zero_le_one f t

/-- Solve the compactified outgoing equation for a bounded triangular kernel.
Continuity in the first variable is required only at positive integration
coordinates. The corner at infinity may have different directional limits. -/
theorem solve_kernel (K : Set.Icc (0 : ℝ) 1 → ℝ → ℂ) (g : TailData)
    (hm : 0 ≤ M) (hc : ∀ x, Continuous (K x))
    (hx : ∀ t ∈ Set.Ioc (0 : ℝ) 1, Continuous (fun x => K x t))
    (hb : ∀ x, ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖K x t‖ ≤ M)
    (hz : ∀ x, ∀ t ∈ Set.Ioc x.1 1, K x t = 0) :
    KernelSolution K M g := by
  let F := fun (f : TailData) x t => K x t * Set.IccExtend zero_le_one f t
  have cont (f : TailData) (x) : Continuous (F f x) :=
    (hc x).mul (continuous_IccExtend_iff.mpr f.continuous)
  have bound (f : TailData) (x) (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
      ‖F f x t‖ ≤ M * ‖f‖ := by
    unfold F
    rw [norm_mul]
    exact mul_le_mul (hb x t ht) (f.norm_coe_le_norm _) (norm_nonneg _) hm
  let L (f : TailData) : TailData :=
    ⟨fun x => ∫ t in (0 : ℝ)..1, F f x t, by
      apply continuous_iff_continuousAt.mpr
      intro x
      apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (F := F f) (fun _ => M * ‖f‖)
      · exact Eventually.of_forall fun y => (cont f y).aestronglyMeasurable
      · rw [Set.uIoc_of_le zero_le_one]
        exact Eventually.of_forall fun y => Eventually.of_forall (bound f y)
      · exact intervalIntegrable_const
      · rw [Set.uIoc_of_le zero_le_one]
        exact Eventually.of_forall fun t ht =>
          ((hx t ht).mul continuous_const).tendsto x⟩
  have normL (f : TailData) : ‖L f‖ ≤ M * ‖f‖ := by
    apply (ContinuousMap.norm_le _ (mul_nonneg hm (norm_nonneg f))).mpr
    intro x
    change ‖∫ t in (0 : ℝ)..1, F f x t‖ ≤ _
    refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (g := fun _ => M * ‖f‖) (Eventually.of_forall (bound f x)) intervalIntegrable_const).trans ?_
    simp
  let T : TailData →L[ℂ] TailData := LinearMap.mkContinuous
    { toFun := L
      map_add' := by
        intro f p
        ext x
        change (∫ t in (0 : ℝ)..1, F (f + p) x t) =
          (∫ t in (0 : ℝ)..1, F f x t) + ∫ t in (0 : ℝ)..1, F p x t
        rw [← intervalIntegral.integral_add ((cont f x).intervalIntegrable _ _)
          ((cont p x).intervalIntegrable _ _)]
        apply intervalIntegral.integral_congr
        intro t _
        simp [F, Set.IccExtend, mul_add]
      map_smul' := by
        intro c f
        ext x
        change (∫ t in (0 : ℝ)..1, F (c • f) x t) = c • ∫ t in (0 : ℝ)..1, F f x t
        rw [← intervalIntegral.integral_smul]
        apply intervalIntegral.integral_congr
        intro t _
        simp [F, Set.IccExtend, mul_left_comm] } M normL
  have trunc (f : TailData) (x) : T f x = ∫ t in (0 : ℝ)..x.1, F f x t := by
    change (∫ t in (0 : ℝ)..1, F f x t) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((cont f x).intervalIntegrable 0 x.1) ((cont f x).intervalIntegrable x.1 1)]
    have tail : (∫ t in x.1..1, F f x t) = 0 := by
      rw [← intervalIntegral.integral_zero (a := x.1) (b := 1) (μ := volume) (E := ℂ)]
      apply intervalIntegral.integral_congr_ae
      rw [Set.uIoc_of_le x.2.2]
      exact Eventually.of_forall fun t ht => by simp [F, hz x t ht]
    rw [tail, add_zero]
  have ht : VolterraBound T M := by
    intro f x
    rw [trunc, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.norm_integral_le_of_norm_le x.2.1
    · refine Eventually.of_forall fun t h => ?_
      unfold F
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb x t ⟨h.1, h.2.trans x.2.2⟩) (norm_nonneg _)
    · exact (continuous_const.mul
        (continuous_IccExtend_iff.mpr f.continuous).norm).intervalIntegrable _ _
  have eqv (f : TailData) : (∀ x, f x = g x + ∫ t in (0 : ℝ)..x.1, F f x t) ↔
      f = Ring.inverse (1 - T) g := by
    rw [← (outgoing_solution hm ht g).2, ContinuousMap.ext_iff]
    simp only [ContinuousMap.add_apply, trunc]
  exact ⟨T, ht, trunc, (outgoing_solution hm ht g).1, eqv, _, (eqv _).mpr rfl,
    fun f h => (eqv f).mp h⟩

/-- The square of the decaying carrier ratio integrates to at most one.
The real part of the frequency correction may have either sign. -/
theorem carrier_integral (s y : ℝ) (c : ℂ) (hy : 0 < y) (hs : y ≤ s) (hc : c.re ≤ y) :
    ‖∫ v in y..s, Complex.exp ((-2 : ℂ) * (s - v : ℝ) + c * Real.log (s / v))‖ ≤ 1 := by
  have cont : Continuous (fun v : ℝ => Real.exp v * Real.exp (-s)) := by fun_prop
  refine (intervalIntegral.norm_integral_le_of_norm_le hs ?_
    (cont.intervalIntegrable _ _)).trans ?_
  swap
  · rw [intervalIntegral.integral_mul_const, integral_exp, sub_mul,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    exact sub_le_self _ (by positivity)
  · refine Eventually.of_forall fun v hv => ?_
    have hv0 := hy.trans hv.1
    have hp := hv0.trans_le hv.2
    have hlog := Real.log_nonneg ((one_le_div hv0).mpr hv.2)
    have hup := Real.log_le_sub_one_of_pos (div_pos hp hv0)
    have hmul : c.re * Real.log (s / v) ≤ s - v := by
      calc
        _ ≤ v * Real.log (s / v) :=
          mul_le_mul_of_nonneg_right (hc.trans hv.1.le) hlog
        _ ≤ v * (s / v - 1) := mul_le_mul_of_nonneg_left hup hv0.le
        _ = _ := by field_simp
    rw [Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp]
    simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, mul_zero, sub_zero]
    linarith [hv.2]

/-- Compactification s = a/t cancels the inverse square with the Jacobian.
The kernel representation only applies at positive t. Its extension at zero
enters through continuity of each row. -/
theorem solve_carrier (a B : ℝ) (c : ℂ) (S : ℝ → ℂ)
    (K : Set.Icc (0 : ℝ) 1 → ℝ → ℂ) (ha : 0 < a) (hb : 0 ≤ B) (hc : c.re ≤ a)
    (hs : ∀ s ≥ a, ‖S s‖ ≤ B / s ^ 2)
    (hr : ∀ x, Continuous (K x))
    (hx : ∀ t ∈ Set.Ioc (0 : ℝ) 1, Continuous (fun x => K x t))
    (hk : ∀ x, ∀ t ∈ Set.Ioc (0 : ℝ) 1, K x t =
      if t ≤ x.1 then
        (∫ v in a / x.1..a / t, Complex.exp ((-2 : ℂ) * (a / t - v : ℝ) +
          c * Real.log (a / t / v))) * S (a / t) * (↑(a / t ^ 2) : ℂ)
      else 0) :
    KernelSolution K (B / a) 1 := by
  apply solve_kernel (M := B / a) K (1 : TailData) (by positivity) hr hx
  · intro x t ht
    rw [hk x t ht]
    split
    next h =>
      have ht0 := ht.1
      have hx0 := ht0.trans_le h
      have hy := le_div_self ha.le hx0 x.2.2
      have hst := div_le_div_of_nonneg_left ha.le ht0 h
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      calc
        _ ≤ 1 * (B / (a / t) ^ 2) * (a / t ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul
            (carrier_integral _ _ c (div_pos ha hx0) hst (hc.trans hy))
            (hs _ (hy.trans hst)) (norm_nonneg _) zero_le_one) (by positivity)
        _ = _ := by field_simp
    next => rw [norm_zero]; positivity
  · intro x t ht
    rw [hk x t ⟨x.2.1.trans_lt ht.1, ht.2⟩, ite_eq_right (not_le.mpr ht.1)]

end GororobaMath.Cataldo
