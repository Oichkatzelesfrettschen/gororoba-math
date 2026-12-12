/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramAverage

/-!
# Centered second moments under uniform sphere marginals

The trace sums include the two independent starting vertices. The law
of the operand at one level determines the integral at that level.
-/

@[expose] public section

open GramLimit MeasureTheory Module SphereMoment

noncomputable section

namespace CayleyDickson.Tower

variable {n d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (b : OrthonormalBasis (Fin d) ℝ E) (e : BitVec n ≃ Fin d)

def meanSum (k : ℕ) := traceSum k fun w => wordWeight (visits e w)

def varianceSum (k : ℕ) := (traceSum k fun v =>
  traceSum k fun w => wordWeight (visits e (v ++ w))) - meanSum e k ^ 2

def sample (k : ℕ) (x : Surface E) := (gram (operand b e x) ^ k).trace / 2 ^ n

omit [InnerProductSpace ℝ E] in
theorem continuous_words (k : ℕ) (f : List (BitVec n) → Surface E → ℝ)
    (hf : ∀ w, Continuous (f w)) : Continuous fun x => words n k fun w => f w x := by
  induction k generalizing f with
  | zero => exact hf []
  | succ k ih =>
    simp only [words]
    exact continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ =>
      ih (fun w => f (p :: q :: w)) (fun w => hf _)

theorem continuous_sample (k : ℕ) : Continuous (sample b e k) := by
  unfold sample
  simp only [trace_eq_sum, traceSum]
  apply Continuous.div_const
  apply continuous_finsetSum
  intro j _
  exact continuous_words k (fun w x => monomial (operand b e x) w * signedWalk false j j w)
    (fun w => (monomial_continuous b e w).mul continuous_const)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem centered_surface (k : ℕ) :
    (∫ x, (sample b e k x - meanSum e k) ^ 2 ∂sphereMeasure E) =
      (sphereMeasure E).real Set.univ * varianceSum e k := by
  have h := continuous_sample b e k
  have ha := integrable_of_continuous h
  have hb : Integrable (fun x => sample b e k x * sample b e k x) (sphereMeasure E) :=
    integrable_of_continuous (h.mul h)
  have hc := ha.const_mul (2 * meanSum e k)
  have eq (x : Surface E) : (sample b e k x - meanSum e k) ^ 2 =
      sample b e k x * sample b e k x - (2 * meanSum e k) * sample b e k x +
      meanSum e k ^ 2 := by ring
  simp only [eq]
  rw [integral_add (hb.sub' hc) (integrable_const _), integral_sub hb hc,
    integral_const_mul, integral_const, smul_eq_mul]
  unfold sample varianceSum meanSum
  rw [double_integral, trace_integral]
  ring

def uniformSphere (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Measure (Surface E) :=
  ENNReal.ofReal ((sphereMeasure E).real Set.univ)⁻¹ • sphereMeasure E

variable [Nontrivial E]

theorem centered_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u : Ω → Surface E} (law : MeasurePreserving u P (uniformSphere E)) (k : ℕ) :
    Integrable (fun x => (sample b e k (u x) - meanSum e k) ^ 2) P ∧
    (∫ x, (sample b e k (u x) - meanSum e k) ^ 2 ∂P) = varianceSum e k := by
  have hf : Continuous fun x => (sample b e k x - meanSum e k) ^ 2 :=
    ((continuous_sample b e k).sub continuous_const).pow _
  have hi : Integrable (fun x => (sample b e k x - meanSum e k) ^ 2) (uniformSphere E) :=
    (integrable_of_continuous hf).smul_measure ENNReal.ofReal_ne_top
  refine ⟨law.integrable_comp_of_integrable hi, ?_⟩
  have hm := hi.aestronglyMeasurable
  rw [← law.map_eq] at hm
  rw [← integral_map law.measurable.aemeasurable hm, law.map_eq, uniformSphere,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, centered_surface]
  exact inv_mul_cancel_left₀ sphereMeasure_real_univ_pos.ne' _

end CayleyDickson.Tower
