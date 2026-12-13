/- SPDX-License-Identifier: Apache-2.0 -/
module
public import GororobaMath.CayleyDickson.GramEmpirical
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Analysis.Matrix.PosDef

/-! # Weak subsequences of unit Gram spectra -/

@[expose] public section
namespace CayleyDickson.Tower
open MeasureTheory Set Filter Topology
open scoped ENNReal

variable {n : ℕ}

instance gramProbability (a : Tower ℝ n) : IsProbabilityMeasure (gramMeasure a) := by
  constructor
  have h := gramMeasure_integral a (fun _ => 1)
  have card_bitVec : Fintype.card (BitVec n) = 2^n := by
    rw [Fintype.card_congr
      (⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩ : BitVec n ≃ Fin (2^n)),
      Fintype.card_fin]
  apply (ENNReal.toReal_eq_one_iff _).mp
  simpa [integral_const, Measure.real, card_bitVec] using h

theorem gramOutside (a : Tower ℝ n) (ha : dot n a a = 1) (r : ℝ) (hr : 0 < r) :
    (gramMeasure a).real (Icc 0 r)ᶜ ≤ r⁻¹ := by
  have hps : (gram a).PosSemidef := by
    unfold gram
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have h1 : (∫ x : ℝ, x ∂gramMeasure a) = 1 := by
    simpa only [pow_one, show (gram a).trace = 2 ^ n * dot n a a from
      trace_transpose_mul_toMatrix_mulLeft a, ha, mul_one, div_self (by positivity : (2:ℝ)^n ≠ 0)]
      using gramMeasure_power a 1
  rw [← integral_indicator_one measurableSet_Icc.compl, ← one_div, le_div_iff₀ hr,
    ← integral_mul_const, ← h1]
  rw [gramMeasure_integral, gramMeasure_integral]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro i _
  have hi : 0 ≤ (gram_isHermitian a).eigenvalues i := hps.eigenvalues_nonneg i
  rw [Set.indicator]
  split
  next hx =>
    simp only [mem_compl_iff, mem_Icc, hi, true_and, not_le] at hx
    simpa using hx.le
  next => simpa using hi

/-- Tightness holds uniformly over deterministic choices of unit operands. -/
theorem gramTight (u : ∀ n, Tower ℝ n) (hu : ∀ n, dot n (u n) (u n) = 1) :
    IsTightMeasureSet (range fun n => gramMeasure (u n)) := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  obtain ⟨r, _, hr, hlt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hpos := ENNReal.ofReal_pos.mp hr
  refine ⟨Icc 0 r⁻¹, isCompact_Icc, ?_⟩
  rintro _ ⟨i, rfl⟩
  have h := gramOutside _ (hu i) r⁻¹ (by positivity)
  rw [inv_inv] at h
  exact le_trans (by simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    using ENNReal.ofReal_le_ofReal h) hlt.le

noncomputable def gramLaw (a : Tower ℝ n) : ProbabilityMeasure ℝ :=
  ⟨gramMeasure a, inferInstance⟩

theorem gramSubsequence (u : ∀ n, Tower ℝ n) (hu : ∀ n, dot n (u n) (u n) = 1) :
    ∃ μ : ProbabilityMeasure ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun i => gramLaw (u (φ i))) atTop (𝓝 μ) := by
  let seq := fun i => gramLaw (u i)
  have hc : IsCompact (closure (range seq)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply (gramTight u hu).subset
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  obtain ⟨μ, _, φ, hφ, hl⟩ := hc.tendsto_subseq (x := seq)
    (fun i => subset_closure (mem_range_self i))
  exact ⟨μ, φ, hφ, hl⟩

end CayleyDickson.Tower
