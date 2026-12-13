/- SPDX-License-Identifier: Apache-2.0 -/
module
public import GororobaMath.CayleyDickson.GramTight
public import GororobaMath.CayleyDickson.GramUniform
public import GororobaMath.CayleyDickson.GramWindow
public import GororobaMath.CayleyDickson.GramKernel

/-! # Passage from normalized traces to the empirical Gram law

Capping the kth power at R loses at most the moment of order 2k
divided by R. Weak convergence controls each bounded test separately.
-/

@[expose] public section
open MeasureTheory Filter Topology Set CayleyDickson.Tower
open scoped ENNReal
namespace GramLimit
noncomputable section

def cutoff (k R : ℕ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min ((max x 0)^k) R)
    (by fun_prop) R fun x => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact min_le_right _ _

theorem cutoff_loss (k R : ℕ) (hr : 0 < R) (x : ℝ) (hx : 0 ≤ x) :
    x^k - x^(k+k) / R ≤ cutoff k R x ∧ cutoff k R x ≤ x^k := by
  change _ ≤ min ((max x 0)^k) (R : ℝ) ∧ min ((max x 0)^k) (R : ℝ) ≤ _
  rw [max_eq_left hx, pow_add]
  refine ⟨le_min (sub_le_self _ (by positivity)) ?_, min_le_left _ _⟩
  rw [sub_le_comm, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (x^k - R)]

variable {u : ∀ n, CayleyDickson.Tower ℝ n} {m : ℕ → ℝ}

def TraceLimits (u : ∀ n, CayleyDickson.Tower ℝ n) (m : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, Tendsto (fun n => (gram (u n) ^ k).trace / 2^n) atTop (𝓝 (m k))

theorem limitMoments (hm : TraceLimits u m) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {μ : ProbabilityMeasure ℝ} (hw : Tendsto (fun i => gramLaw (u (φ i))) atTop (𝓝 μ)) :
    (∀ᵐ x ∂(μ : Measure ℝ), 0 ≤ x) ∧ ∀ k : ℕ,
      Integrable (fun x : ℝ => x^k) (μ : Measure ℝ) ∧
      (∫ x : ℝ, x^k ∂(μ : Measure ℝ)) = m k := by
  have pos (n : ℕ) (i : BitVec n) : 0 ≤ (gram_isHermitian (u n)).eigenvalues i := by
    have hp : (gram (u n)).PosSemidef := by
      unfold gram
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Matrix.posSemidef_conjTranspose_mul_self _
    exact hp.eigenvalues_nonneg i
  have supp : ∀ᵐ x ∂(μ : Measure ℝ), 0 ≤ x := by
    rw [ae_iff, show {x : ℝ | ¬0 ≤ x} = Iio 0 by ext; simp]
    apply le_antisymm _ bot_le
    refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw isOpen_Iio).trans ?_
    refine (liminf_le_limsup).trans (limsup_le_of_le ?_ ?_)
    · isBoundedDefault
    apply Eventually.of_forall
    intro j
    apply le_of_eq
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    change (gramMeasure _).real _ = 0
    rw [← integral_indicator_one measurableSet_Iio, gramMeasure_integral]
    apply div_eq_zero_iff.mpr
    exact Or.inl (Finset.sum_eq_zero fun i _ =>
      indicator_of_notMem (s := Iio (0:ℝ)) (not_lt.mpr (pos (φ j) i)) _)
  refine ⟨supp, fun k => ?_⟩
  have hc : Tendsto (fun R => ∫ x, cutoff k R x ∂(μ : Measure ℝ)) atTop (𝓝 (m k)) := by
    have ht : Tendsto (fun R : ℕ => m k - m (k+k) / R) atTop (𝓝 (m k)) := by
      simpa using (tendsto_const_nhds (x := m k)).sub
        ((tendsto_const_nhds (x := m (k+k))).div_atTop
          (tendsto_natCast_atTop_atTop (R := ℝ)))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
    · filter_upwards [eventually_gt_atTop 0] with R hr
      apply le_of_tendsto_of_tendsto ((hm k |>.sub ((hm (k+k)).div_const R)).comp hφ)
        ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw) (cutoff k R))
      apply Eventually.of_forall
      intro j
      simp only [Function.comp_apply, ← gramMeasure_power]
      change _ ≤ ∫ x, cutoff k R x ∂gramMeasure (u (φ j))
      rw [gramMeasure_integral, gramMeasure_integral, gramMeasure_integral,
        div_right_comm _ ((2:ℝ)^φ j) (R : ℝ), ← sub_div, Finset.sum_div, ← Finset.sum_sub_distrib]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact Finset.sum_le_sum fun i _ => (cutoff_loss k R hr _ (pos (φ j) i)).1
    · apply Eventually.of_forall
      intro R
      apply le_of_tendsto_of_tendsto
        ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw) (cutoff k R))
        ((hm k).comp hφ)
      apply Eventually.of_forall
      intro j
      simp only [Function.comp_apply, ← gramMeasure_power]
      change (∫ x, cutoff k R x ∂gramMeasure (u (φ j))) ≤ _
      rw [gramMeasure_integral, gramMeasure_integral]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Finset.sum_le_sum
      intro i _
      change min ((max _ 0)^k) (R : ℝ) ≤ _
      rw [max_eq_left (pos _ i)]
      exact min_le_left _ _
  have hn (R : ℕ) : 0 ≤ᵐ[(μ : Measure ℝ)] ⇑(cutoff k R) := by
    apply Eventually.of_forall
    intro x
    change (0 : ℝ) ≤ min ((max x 0)^k) (R : ℝ)
    positivity
  have hm' : ∀ᵐ x ∂(μ : Measure ℝ), Monotone (fun R => cutoff k R x) := by
    filter_upwards with x i j hij
    exact min_le_min le_rfl (Nat.cast_le.mpr hij)
  have hp : ∀ᵐ x ∂(μ : Measure ℝ), Tendsto (fun R => cutoff k R x) atTop (𝓝 (x^k)) := by
    filter_upwards [supp] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (x^k))] with R hR
    change x^k = min ((max x 0)^k) (R : ℝ)
    rw [max_eq_left hx, min_eq_left hR]
  have he := ENNReal.tendsto_ofReal hc
  simp_rw [ofReal_integral_eq_lintegral_ofReal ((cutoff k _).integrable _) (hn _)] at he
  have hi : Integrable (fun x : ℝ => x^k) (μ : Measure ℝ) := by
    refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal
      (supp.mono fun x hx => pow_nonneg hx k)).mpr ?_⟩
    rw [tendsto_nhds_unique (lintegral_tendsto_of_tendsto_of_monotone
      (fun R => ((cutoff k R).continuous.measurable.ennreal_ofReal).aemeasurable)
      (hm'.mono fun _ h _ _ hle => ENNReal.ofReal_le_ofReal (h hle))
      (hp.mono fun _ h => ENNReal.tendsto_ofReal h)) he]
    exact ENNReal.ofReal_lt_top
  exact ⟨hi, tendsto_nhds_unique (integral_tendsto_of_tendsto_of_monotone
    (fun R => (cutoff k R).integrable _) hi hm' hp) hc⟩

structure Represents (m : ℕ → ℝ) (μ : ProbabilityMeasure ℝ) : Prop where
  support : ∀ᵐ x ∂(μ : Measure ℝ), 0 ≤ x
  finite : ∀ k : ℕ, Integrable (fun x : ℝ => x^k) (μ : Measure ℝ)
  moment : ∀ k : ℕ, (∫ x : ℝ, x^k ∂(μ : Measure ℝ)) = m k
  growth : ∀ k : ℕ, m k ≤ 2 ^ k * k.factorial

def half (x : ℝ) := x / 2

theorem half_measurable : Measurable half := by unfold half; fun_prop

theorem Represents.scaled {μ : ProbabilityMeasure ℝ} (a : Represents m μ) (k : ℕ) :
    (∫ x : ℝ, x^k ∂(μ : Measure ℝ).map half) = m k / 2 ^ k := by
  rw [integral_map half_measurable.aemeasurable (by fun_prop)]
  simp only [half, div_pow, integral_div, a.moment]

theorem Represents.law {μ : ProbabilityMeasure ℝ} (a : Represents m μ) :
    FactorialLaw ((μ : Measure ℝ).map half) := by
  constructor
  · apply (ae_map_iff half_measurable.aemeasurable (by measurability)).mpr
    exact a.support.mono fun _ hx => div_nonneg hx (by norm_num)
  · intro k
    apply (integrable_map_measure (by fun_prop) half_measurable.aemeasurable).mpr
    simpa only [Function.comp_def, half, div_pow] using (a.finite k).div_const (2 ^ k)
  · intro k
    rw [a.scaled, div_le_iff₀ (by positivity), mul_comm]
    exact a.growth k

theorem Represents.unique {μ ν : ProbabilityMeasure ℝ} (a : Represents m μ)
    (b : Represents m ν) : μ = ν := by
  let _ := (Measure.isProbabilityMeasure_map_iff (μ := (μ : Measure ℝ))
    half_measurable.aemeasurable).mpr inferInstance
  let _ := (Measure.isProbabilityMeasure_map_iff (μ := (ν : Measure ℝ))
    half_measurable.aemeasurable).mpr inferInstance
  have he := a.law.determinate b.law fun k => (a.scaled k).trans (b.scaled k).symm
  have h := congrArg (Measure.map (fun x : ℝ => x * 2)) he
  rw [Measure.map_map (by fun_prop) half_measurable,
      Measure.map_map (by fun_prop) half_measurable] at h
  have hi : (fun x : ℝ => x * 2) ∘ half = id := by ext; simp [half]
  rw [hi, Measure.map_id, Measure.map_id] at h
  exact ProbabilityMeasure.toMeasure_injective h

theorem pair_growth (k : ℕ) : pairCount k ≤ 2 ^ k * k.factorial := by
  induction k with
  | zero => simp [pairCount]
  | succ k ih =>
    rw [pairCount, Nat.factorial_succ, pow_succ]
    push_cast
    calc
      _ ≤ (2 ^ k * k.factorial : ℝ) * (2 * k + 1) := by gcongr
      _ ≤ (2 ^ k * k.factorial : ℝ) * (2 * k + 2) := by gcongr; norm_num
      _ = _ := by ring

theorem gramLimit (hu : ∀ n, dot n (u n) (u n) = 1) (hm : TraceLimits u m)
    (hb : ∀ k, m k ≤ 2 ^ k * k.factorial) :
    ∃ μ : ProbabilityMeasure ℝ, Represents m μ ∧
      Tendsto (fun n => gramLaw (u n)) atTop (𝓝 μ) := by
  let seq := fun n => gramLaw (u n)
  have hc : IsCompact (closure (range seq)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply (gramTight u hu).subset
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  have ident {ν : ProbabilityMeasure ℝ} {φ : ℕ → ℕ} (h : StrictMono φ)
      (hν : Tendsto (seq ∘ φ) atTop (𝓝 ν)) : Represents m ν := by
    obtain ⟨hs, hi⟩ := limitMoments hm h.tendsto_atTop hν
    exact ⟨hs, fun k => (hi k).1, fun k => (hi k).2, hb⟩
  obtain ⟨μ, φ, hφ, ht⟩ := gramSubsequence u hu
  have ha := ident hφ ht
  refine ⟨μ, ha, ?_⟩
  change Tendsto seq atTop (𝓝 μ)
  intro S hS
  by_contra h
  obtain ⟨ψ, hψ, hn⟩ := extraction_of_frequently_atTop
    (show ∃ᶠ i in atTop, seq i ∉ S from fun he => h (he.mono fun _ hh => not_not.mp hh))
  obtain ⟨ν, _, θ, hθ, hv⟩ := hc.tendsto_subseq (x := seq ∘ ψ)
    (fun i => subset_closure (mem_range_self (ψ i)))
  have eq := (ident (hψ.comp hθ) hv).unique ha
  subst ν
  obtain ⟨i, hi⟩ := (show ∀ᶠ i in atTop, seq (ψ (θ i)) ∈ S from hv hS).exists
  exact hn (θ i) hi

open SphereMoment
/-- A common probability-one event controls every omitted moment.
The starting index may depend on the sample and order, but not the radius. -/
theorem omittedMoments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (v : ∀ n : ℕ, Ω → Surface (Ambient n))
    (law : ∀ n, MeasurePreserving (v n) P (uniformSphere (Ambient n))) :
    ∀ᵐ x ∂P, ∀ k : ℕ, ∀ᶠ n in atTop, ∀ R : ℝ, 0 < R →
      let a := unitOperand n (v n x)
      (∫ y : ℝ, (Ioi R).indicator (fun z => z^k) y ∂gramMeasure a) ≤
        (pairCount (k+1) + 1) / R := by
  filter_upwards [trace_concentration v law] with x hx k
  filter_upwards [(hx (k+1)).eventually (gt_mem_nhds zero_lt_one)] with n hn R hr a
  have ht : (∫ y : ℝ, y^(k+1) ∂gramMeasure a) ≤ pairCount (k+1) + 1 := by
    rw [gramMeasure_power]
    have hu : target (k+1) n ≤ pairCount (k+1) := mean_upper (labels n) _
    change (gram a ^ (k+1)).trace / 2^n - target (k+1) n < 1 at hn
    linarith
  rw [le_div_iff₀ hr, ← integral_mul_const]
  apply le_trans _ ht
  rw [gramMeasure_integral, gramMeasure_integral]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro i _
  have hp : (gram a).PosSemidef := by
    unfold gram
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hi : 0 ≤ (gram_isHermitian a).eigenvalues i := hp.eigenvalues_nonneg i
  rw [indicator, pow_succ]
  split
  next h => exact mul_le_mul_of_nonneg_left (mem_Ioi.mp h).le (pow_nonneg hi _)
  next => rw [zero_mul]; positivity


/-- All couplings of uniform operands share the same limit once the deterministic
sphere means converge. -/
theorem uniformLimit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (v : ∀ n : ℕ, Ω → Surface (Ambient n))
    (law : ∀ n, MeasurePreserving (v n) P (uniformSphere (Ambient n)))
    (hm : ∀ k, Tendsto (target k) atTop (𝓝 (m k))) :
    ∃ μ : ProbabilityMeasure ℝ, Represents m μ ∧
      ∀ᵐ x ∂P, Tendsto (fun n => gramLaw (unitOperand n (v n x))) atTop (𝓝 μ) := by
  have h : ∀ᵐ x ∂P, ∃ μ : ProbabilityMeasure ℝ, Represents m μ ∧
      Tendsto (fun n => gramLaw (unitOperand n (v n x))) atTop (𝓝 μ) := by
    filter_upwards [trace_concentration v law] with x hx
    have hb (k : ℕ) : m k ≤ 2 ^ k * k.factorial :=
      le_of_tendsto (hm k) (Eventually.of_forall fun n =>
        (mean_upper (labels n) k).trans (pair_growth k))
    apply gramLimit (fun n => unit_dot n (v n x)) _ hb
    intro k
    simpa only [Pi.add_apply, sub_add_cancel, zero_add] using (hx k).add (hm k)
  obtain ⟨_, μ, hp, _⟩ := h.exists
  refine ⟨μ, hp, ?_⟩
  filter_upwards [h] with x hx
  obtain ⟨ν, hv, ht⟩ := hx
  rwa [hp.unique hv]


theorem Represents.readout_bound {μ : ProbabilityMeasure ℝ} (h : Represents m μ)
    (hb : ∀ k, m k ≤ k.factorial)
    (w : Window (μ : Measure ℝ)) (n : ℕ) :
    |(μ : Measure ℝ).real (Ioi 4) - momentMass m n| ≤ 50 * (1/4 : ℝ)^n := by
  rw [← show (fun i : ℕ => ∫ x : ℝ, x^i ∂(μ : Measure ℝ)) = m from funext h.moment]
  exact (momentTail ⟨h.support, h.finite, fun k => (h.moment k).trans_le (hb k)⟩ w).1 n

theorem towerTail {μ : ProbabilityMeasure ℝ} (h : Represents m μ)
    (hb : ∀ k, m k ≤ k.factorial)
    (hw : Tendsto (fun j => gramLaw (u j)) atTop (𝓝 μ))
    (bound : ∀ (n : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 / 2 → ∀ᶠ j in atTop,
      (gramLaw (u j) : Measure ℝ).real {x | |2 - Real.sqrt x| < δ} ≤
        8 * δ * Real.sqrt (2 ^ (n + 1)) + 5 / (2 * 2 ^ (n + 1))) :
    (μ : Measure ℝ) {4} = 0 ∧
    Tendsto (fun j => (gramLaw (u j) : Measure ℝ).real (Ioi 4)) atTop
      (𝓝 ((μ : Measure ℝ).real (Ioi 4))) ∧
    ∀ n, |(μ : Measure ℝ).real (Ioi 4) - momentMass m n| ≤ 50 * (1/4 : ℝ)^n := by
  have w := windowOfCompression hw bound
  exact ⟨w.noAtom, w.strictTailLimit hw, h.readout_bound hb w⟩

end
end GramLimit
