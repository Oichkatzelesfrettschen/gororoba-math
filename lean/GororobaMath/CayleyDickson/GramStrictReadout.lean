/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramPairTail

/-! # Strict tail from moments even at an atom

Contract singular values by 1 - 2⁻ⁿ before applying the paired kernel.
The shift tends to zero but dominates the smoothing width 8⁻ⁿ at the cutoff.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set GramLimit
namespace CayleyDickson.Tower.Projection.AllOrders

def shrink (n : ℕ) : ℝ := 1 - (1 / 2 : ℝ) ^ n

def contract (n : ℕ) (x : ℝ) : ℝ := shrink n ^ 2 * x

theorem shrink_mem (n : ℕ) : shrink n ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)),
    sub_le_self _ (by positivity)⟩

theorem root_contract (n : ℕ) (x : ℝ) :
    Real.sqrt (contract n x) = shrink n * Real.sqrt x := by
  rw [contract, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (shrink_mem n).1]

private theorem separation (x : ℝ) :
    ∀ᶠ n in atTop, (4 < contract n x ↔ 4 < x) ∧
      (1 / 2 : ℝ)^n ≤ |2 - Real.sqrt (contract n x)| := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)
  have eq (y : ℝ) : 4 < y ↔ 2 < Real.sqrt y := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  by_cases hx : 4 < x
  · have hs := (eq x).mp hx
    have ht := (((tendsto_const_nhds (x := (1 : ℝ))).sub h).mul_const (Real.sqrt x)).sub h
    rw [sub_zero, sub_zero, one_mul] at ht
    filter_upwards [ht.eventually (lt_mem_nhds hs)] with n hn
    change 2 < shrink n * Real.sqrt x - (1 / 2 : ℝ)^n at hn
    rw [eq (contract n x), root_contract]
    exact ⟨iff_of_true (by linarith [show 0 < (1 / 2 : ℝ)^n by positivity]) hx,
      le_trans (by linarith) (neg_le_abs _)⟩
  · have hs := le_of_not_gt (mt (eq x).mpr hx)
    filter_upwards with n
    rw [eq (contract n x), root_contract]
    have hu := mul_le_mul_of_nonneg_left hs (shrink_mem n).1
    unfold shrink at hu ⊢
    have hp : 0 < (1 / 2 : ℝ)^n := by positivity
    exact ⟨iff_of_false (by linarith) hx, le_trans (by linarith) (le_abs_self _)⟩

def probe (n : ℕ) (x : ℝ) := approx (kernel (8^n)) (contract n x)

theorem probe_limit (x : ℝ) :
    Tendsto (fun n => probe n x) atTop (𝓝 ((Ioi (4 : ℝ)).indicator (1 : ℝ → ℝ) x)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num : (1 : ℝ) / 8 < 1)).const_mul (1/2)
  have hh := h.add (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 : ℝ) / 4 < 1))
  rw [mul_zero, zero_add] at hh
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards [separation x] with n hn
  have he := (envelopeBounds n (contract n x)).2.2
  have hu : envelope n (contract n x) ≤ (1 / 4 : ℝ)^n := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (1 / 2 : ℝ)^n)
    rw [← mul_pow, show (1/2 : ℝ)*(1/4) = 1/8 by norm_num]
    exact (mul_le_mul_of_nonneg_right hn.2 (envelopeBounds _ _).1).trans he
  have hi : (Ioi (4 : ℝ)).indicator (1 : ℝ → ℝ) x =
      (Ioi (4 : ℝ)).indicator (1 : ℝ → ℝ) (contract n x) := by
    simp only [indicator, mem_Ioi, hn.1, Pi.one_apply]
  rw [Real.norm_eq_abs, abs_sub_comm, hi]
  exact (pointwiseError kernelEstimate n _).trans (add_le_add le_rfl hu)

private theorem contract_meas (n : ℕ) : Measurable (contract n) := by
  unfold contract
  fun_prop

private theorem smooth_limit (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (fun n => smoothMass (μ.map (contract n)) n) atTop (𝓝 (μ.real (Ioi 4))) := by
  have hm (n : ℕ) : Measurable (approx (kernel (8^n))) := by
    have hk : Measurable (kernel (8^n)) := by
      unfold kernel
      apply StronglyMeasurable.measurable
      apply StronglyMeasurable.integral_prod_right
      apply Measurable.stronglyMeasurable
      unfold Function.uncurry
      fun_prop
    unfold approx
    fun_prop
  have hb (n : ℕ) : ∀ᵐ x ∂μ, ‖probe n x‖ ≤ (3 : ℝ) := by
    filter_upwards with x
    let y := contract n x
    have h := pointwiseError kernelEstimate n y
    have he := (envelopeBounds n y).2.1
    have hp : (1 / 8 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [abs_le] at h
    change ‖approx (kernel (8^n)) y‖ ≤ _
    rw [Real.norm_eq_abs, abs_le]
    by_cases hy : y ∈ Ioi (4 : ℝ)
    · rw [indicator_of_mem hy, Pi.one_apply] at h
      constructor <;> linarith
    · rw [indicator_of_notMem hy] at h
      constructor <;> linarith
  have hi := tendsto_integral_of_dominated_convergence (μ := μ) (F := probe)
    (fun _ => (3 : ℝ)) (fun n => ((hm n).comp (contract_meas n)).aestronglyMeasurable)
    (integrable_const _) hb (Eventually.of_forall probe_limit)
  rw [integral_indicator_one measurableSet_Ioi] at hi
  exact hi.congr fun n => (integral_map (contract_meas n).aemeasurable
    (hm n).aestronglyMeasurable).symm

def strictMass (a : ℕ → ℝ) (n : ℕ) :=
  momentMass (fun k => (shrink n ^ 2)^k * a k) n

theorem strict_error {a : ℕ → ℝ} {μ : ProbabilityMeasure ℝ} (ha : Represents a μ) (n : ℕ) :
    |smoothMass ((μ : Measure ℝ).map (contract n)) n - strictMass a n| ≤ (1/4 : ℝ)^n := by
  let ν := (μ : Measure ℝ).map (contract n)
  have hm := (contract_meas n).aemeasurable (μ := (μ : Measure ℝ))
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance
  have hs : ∀ᵐ x ∂ν, 0 ≤ x := by
    apply (ae_map_iff hm (by measurability)).mpr
    exact ha.support.mono fun x hx => mul_nonneg (sq_nonneg _) hx
  have hf (k : ℕ) : Integrable (fun x => x^k) ν := by
    apply (integrable_map_measure (by fun_prop) hm).mpr
    simpa only [Function.comp_def, contract, mul_pow] using
      (ha.finite k).const_mul ((shrink n ^ 2)^k)
  have mom (k : ℕ) : (∫ x, x^k ∂ν) = (shrink n ^ 2)^k * a k := by
    unfold ν
    rw [integral_map hm (by fun_prop)]
    simp only [contract, mul_pow, integral_const_mul, ha.moment]
  have read : partialMass ν n = strictMass a n := by
    unfold partialMass strictMass
    rw [← show (fun i => ∫ x, x^i ∂ν) = (fun i => (shrink n ^ 2)^i * a i) from funext mom]
    exact readoutOfMoments hs hf _ _ (by positivity)
  let k := 8 * (8^n)^2
  have hk : 8 ≤ k := (orderRate n).1
  have hg : (∫ x, x^k ∂ν) ≤ 2^k * k.factorial := by
    rw [mom]
    refine (mul_le_mul_of_nonneg_left (ha.growth k)
      (by positivity : 0 ≤ (shrink n ^ 2)^k)).trans ?_
    exact mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ (sq_nonneg _) (pow_le_one₀ (shrink_mem n).1 (shrink_mem n).2))
  have h := meanTaylorBound hs hf _ k hk (8^n) (by positivity) hg
  rw [← read]
  refine approxErrorOfRate n ?_ (kernelIntegrable kernelEstimate n)
    (taperedOfError kernelEstimate n h.1)
  refine h.2.trans ((pairing_ratio k hk _ (by unfold k; push_cast; rfl)).trans ?_)
  unfold k
  push_cast
  rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have he : (4 : ℝ)^n ≤ (8^n)^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; gcongr; norm_num
  exact mul_le_mul (by norm_num) he (by positivity) (by norm_num)

theorem strict_readout {a : ℕ → ℝ} {μ : ProbabilityMeasure ℝ} (ha : Represents a μ) :
    Tendsto (strictMass a) atTop (𝓝 ((μ : Measure ℝ).real (Ioi 4))) := by
  have ht := smooth_limit (μ : Measure ℝ)
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 : ℝ) / 4 < 1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using ht.sub hz)
    (by simpa only [add_zero] using ht.add hz)
  · intro n
    linarith [(abs_le.mp (strict_error ha n)).2]
  · intro n
    linarith [(abs_le.mp (strict_error ha n)).1]

theorem strict_tail :
    Tendsto (strictMass moments) atTop (𝓝 ((limitingLaw : Measure ℝ).real (Ioi 4))) :=
  strict_readout represents

private theorem probe_upper (n : ℕ) (x : ℝ) :
    probe n x ≤ (Ioi (4 : ℝ)).indicator (1 : ℝ → ℝ) x + 2 * (1 / 4 : ℝ)^n := by
  let y := contract n x
  have hp : (1 / 8 : ℝ)^n ≤ (1 / 4 : ℝ)^n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  by_cases hx : 4 < x
  · rw [indicator_of_mem (show x ∈ Ioi (4 : ℝ) from hx), Pi.one_apply]
    have ht : 0 < 2 + Real.sqrt y := by positivity
    have h := kernelEstimate n (2 + Real.sqrt y)
    rw [halfSign, ite_eq_right ht.not_gt, abs_of_pos ht] at h
    have hu : (max 1 (8^n * (2 + Real.sqrt y)))⁻¹ ≤ (1 / 8 : ℝ)^n := by
      rw [one_div, inv_pow]
      exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
        ((le_mul_of_one_le_right (by positivity) (by linarith [Real.sqrt_nonneg y])).trans
          (le_max_right _ _))
    change approx _ y ≤ _
    rw [approx, add_div]
    linarith [(abs_le.mp h).1, kernel_floor (8^n) (2 - Real.sqrt y) (by positivity),
      show (0 : ℝ) ≤ (1 / 4 : ℝ)^n by positivity]
  · have hs : Real.sqrt x ≤ 2 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by linarith⟩
    have hr : Real.sqrt y ≤ 2 - (1 / 2 : ℝ)^n := by
      rw [show y = contract n x from rfl, root_contract]
      have h := mul_le_mul_of_nonneg_left hs (shrink_mem n).1
      unfold shrink at *
      linarith [show 0 < (1 / 2 : ℝ)^n by positivity]
    have hy : y ∉ Ioi (4 : ℝ) := by
      rw [mem_Ioi, ← show (2 : ℝ)^2 = 4 by norm_num, ← Real.lt_sqrt (by norm_num)]
      linarith [show 0 < (1 / 2 : ℝ)^n by positivity]
    have hu : envelope n y ≤ (1 / 4 : ℝ)^n := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (1 / 2 : ℝ)^n)
      rw [← mul_pow, show (1/2 : ℝ)*(1/4) = 1/8 by norm_num]
      exact (mul_le_mul_of_nonneg_right (by linarith [le_abs_self (2 - Real.sqrt y)] :
        (1 / 2 : ℝ)^n ≤ |2 - Real.sqrt y|) (envelopeBounds _ _).1).trans
        (envelopeBounds n y).2.2
    have h := pointwiseError kernelEstimate n y
    rw [indicator_of_notMem hy] at h
    rw [indicator_of_notMem (show x ∉ Ioi (4 : ℝ) from hx)]
    change approx _ y ≤ _
    linarith [(abs_le.mp h).1, show (0 : ℝ) ≤ (1 / 4 : ℝ)^n by positivity]

theorem strict_lower {a : ℕ → ℝ} {μ : ProbabilityMeasure ℝ} (ha : Represents a μ) (n : ℕ) :
    strictMass a n - 3 * (1 / 4 : ℝ)^n ≤ (μ : Measure ℝ).real (Ioi 4) := by
  let ν := (μ : Measure ℝ).map (contract n)
  have hm := (contract_meas n).aemeasurable (μ := (μ : Measure ℝ))
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance
  have hi := kernelIntegrable (μ := ν) kernelEstimate n
  have hj : Integrable ((Ioi (4 : ℝ)).indicator (1 : ℝ → ℝ)) (μ : Measure ℝ) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
  have bound : smoothMass ν n ≤ (μ : Measure ℝ).real (Ioi 4) + 2 * (1 / 4 : ℝ)^n := by
    rw [smoothMass, integral_map hm hi.aestronglyMeasurable,
      ← integral_indicator_one measurableSet_Ioi]
    have hc := integrable_const (μ := (μ : Measure ℝ)) (2 * (1 / 4 : ℝ)^n)
    have h := integral_mono ((integrable_map_measure hi.aestronglyMeasurable hm).mp hi)
      (hj.add hc) (fun x => probe_upper n x)
    simp only [Pi.add_apply] at h
    rw [integral_add hj hc, integral_const, probReal_univ, one_smul] at h
    exact h
  have h := (abs_le.mp (strict_error ha n)).1
  unfold ν at bound
  linarith

/-- Each step keeps the strongest certified lower bound seen so far. -/
def certified (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => max (certified a n) (strictMass a n - 3 * (1 / 4 : ℝ)^n)

theorem certified_step (a : ℕ → ℝ) (n : ℕ) :
    certified a n ≤ certified a (n + 1) := by
  rw [certified]
  exact le_max_left _ _

theorem certified_le {a : ℕ → ℝ} {μ : ProbabilityMeasure ℝ} (ha : Represents a μ) (n : ℕ) :
    certified a n ≤ (μ : Measure ℝ).real (Ioi 4) := by
  induction n with
  | zero => exact measureReal_nonneg
  | succ n ih => exact max_le ih (strict_lower ha n)

theorem certified_limit {a : ℕ → ℝ} {μ : ProbabilityMeasure ℝ} (ha : Represents a μ) :
    Tendsto (certified a) atTop (𝓝 ((μ : Measure ℝ).real (Ioi 4))) := by
  have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 : ℝ) / 4 < 1)).const_mul 3
  have ht := (strict_readout ha).sub hz
  rw [mul_zero, sub_zero] at ht
  apply (tendsto_add_atTop_iff_nat 1).mp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
    (fun n => le_max_right _ _) (fun n => certified_le ha _)

/-- The exact probability is a sum of nonnegative finite moment expressions.
Convergence does not give a uniform stopping rule for decimal accuracy. -/
theorem strict_series :
    let A := certified moments
    (∀ n, 0 ≤ A (n+1) - A n) ∧
    HasSum (fun n => A (n+1) - A n) ((limitingLaw : Measure ℝ).real (Ioi 4)) := by
  have h (n : ℕ) := sub_nonneg.mpr (certified_step moments n)
  refine ⟨h, (hasSum_iff_tendsto_nat_of_nonneg h _).mpr ?_⟩
  refine (certified_limit represents).congr fun n => ?_
  rw [Finset.sum_range_sub, show certified moments 0 = 0 by rfl, sub_zero]

end CayleyDickson.Tower.Projection.AllOrders
