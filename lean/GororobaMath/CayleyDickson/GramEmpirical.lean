/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramSupport
public import GororobaMath.CayleyDickson.GramSpectrumBound

/-!
# Cayley-Dickson Gram measures

Use left multiplication in the recursive real basis. The measure has one atom
per singular value squared, with multiplicities and weight 1 / 2^n.
-/

@[expose] public section

namespace CayleyDickson.Tower

open MeasureTheory Filter Topology Matrix
open scoped ENNReal Finset

variable {n : ℕ}

/-- Empirical measure of the Gram eigenvalues, including repetitions. -/
noncomputable def gramMeasure (a : Tower ℝ n) : Measure ℝ :=
  ENNReal.ofReal ((2 : ℝ) ^ n)⁻¹ • ∑ i, Measure.dirac ((gram_isHermitian a).eigenvalues i)

instance (a : Tower ℝ n) : IsFiniteMeasure (gramMeasure a) := by
  unfold gramMeasure
  constructor
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem gramMeasure_integrable (a : Tower ℝ n) (f : ℝ → ℝ) :
    Integrable f (gramMeasure a) := by
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  exact integrable_finsetSum_measure.mpr fun _ _ => integrable_dirac (enorm_lt_top)

theorem gramMeasure_integral (a : Tower ℝ n) (f : ℝ → ℝ) :
    (∫ y, f y ∂gramMeasure a) =
      (∑ i, f ((gram_isHermitian a).eigenvalues i)) / 2 ^ n := by
  rw [gramMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, div_eq_inv_mul, integral_finsetSum_measure (fun _ _ =>
      integrable_dirac enorm_lt_top)]
  simp only [integral_dirac]

theorem gramMeasure_power (a : Tower ℝ n) (k : ℕ) :
    (∫ y : ℝ, y ^ k ∂gramMeasure a) = (gram a ^ k).trace / 2 ^ n := by
  rw [gramMeasure_integral]
  congr 1
  symm
  have hspec := (gram_isHermitian a).spectral_theorem
  conv_lhs => rw [hspec, ← map_pow, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm,
    ← mul_assoc]
  simp only [SetLike.coe_mem, Unitary.star_mul_self_of_mem, RCLike.ofReal_real_eq_id,
    CompTriple.comp_eq, diagonal_pow, one_mul, trace_diagonal]
  rfl

theorem gramMeasure_tail (a : Tower ℝ n) (t : ℝ) :
    (gramMeasure a).real (Set.Ioi t) =
      (#{i | t < (gram_isHermitian a).eigenvalues i} : ℝ) / 2 ^ n := by
  classical
  rw [← integral_indicator_one measurableSet_Ioi, gramMeasure_integral]
  simp [Set.indicator, Finset.sum_boole]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The variance and mean inputs concern normalized traces of the actual
left Gram operator. The conclusion counts eigenvalues with multiplicity. -/
theorem gram_tail_of_trace_bounds (P : Measure Ω) (u : ∀ n : ℕ, Ω → Tower ℝ n)
    (a : ℕ → ℕ → ℝ) (C : ℕ → ℝ)
    (hs : ∀ k : ℕ, k ≤ 8 → ∀ n, Integrable
      (fun x => ((gram (u n x) ^ k).trace / 2 ^ n - a k n) ^ 2) P)
    (hv : ∀ k : ℕ, k ≤ 8 → ∀ n,
      (∫ x, ((gram (u n x) ^ k).trace / 2 ^ n - a k n) ^ 2 ∂P) ≤ C k * (1 / 2) ^ n)
    (h0 : Tendsto (a 0) atTop (𝓝 (1)))
    (h1 : Tendsto (a 1) atTop (𝓝 (1)))
    (h2 : Tendsto (a 2) atTop (𝓝 (2)))
    (h3 : Tendsto (a 3) atTop (𝓝 (5)))
    (h4 : Tendsto (a 4) atTop (𝓝 (2216 / 155)))
    (h5 : Tendsto (a 5) atTop (𝓝 (87970 / 1953)))
    (h6 : Tendsto (a 6) atTop (𝓝 (63332348 / 413385)))
    (h7 : Tendsto (a 7) atTop (𝓝 (5019681961 / 9035415)))
    (h8 : ∀ n, a 8 n ≤ 2027025) :
    ∀ᵐ x ∂P, ∀ᶠ n in atTop,
      1 / 10 ^ 154 ≤
        (#{i | 43933 / 10000 < (gram_isHermitian (u n x)).eigenvalues i} : ℝ) / 2 ^ n := by
  simp_rw [← gramMeasure_tail]
  refine GramLimit.almostSureTail P (fun n x => gramMeasure (u n x)) a C
    (fun n x _ _ => gramMeasure_integrable _ _) ?_ ?_ h0 h1 h2 h3 h4 h5 h6 h7 h8
  · simpa only [GramLimit.moment, gramMeasure_power] using hs
  · simpa only [GramLimit.moment, gramMeasure_power] using hv

end CayleyDickson.Tower
