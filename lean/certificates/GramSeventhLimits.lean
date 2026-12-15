/- SPDX-License-Identifier: Apache-2.0 -/
import GramFoldAll
import Mathlib.Probability.ProductMeasure

/-!
# Seventh Gram moment and spectral tail for uniform operands

The on-demand assembly supplies all 43 orbit proofs. Each marginal is
uniform on its sphere. Different levels may use dependent operands.
-/

open Filter Topology GramLimit MeasureTheory SphereMoment

namespace CayleyDickson.Tower

theorem uniform_coupling_exists :
    ∃ P : Measure (∀ n : ℕ, Surface (Ambient n)), IsProbabilityMeasure P ∧
      ∀ n : ℕ, MeasurePreserving (fun f => f n) P (uniformSphere (Ambient n)) := by
  let μ := fun n : ℕ => uniformSphere (Ambient n)
  have prob : ∀ n, IsProbabilityMeasure (μ n) := by
    intro n
    constructor
    have h := sphereMeasure_real_univ_pos (E := Ambient n)
    rw [show μ n = uniformSphere (Ambient n) from rfl, uniformSphere,
      Measure.smul_apply, smul_eq_mul, ENNReal.ofReal_inv_of_pos h,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.inv_mul_cancel (ne_of_apply_ne (fun x => x.toReal) (by
      rw [ENNReal.toReal_zero]
      exact h.ne')) (measure_ne_top _ _)
  exact ⟨Measure.infinitePi μ, inferInstance, measurePreserving_eval_infinitePi μ⟩

theorem uniform_seventh_value :
    Tendsto (fun n => ∫ x, (gram (unitOperand n x) ^ 7).trace / 2 ^ n
      ∂uniformSphere (Ambient n)) atTop (𝓝 (5019681961 / 9035415 : ℝ)) := by
  rw [← Projection.Seventh.seventh_value]
  exact uniform_seventh_limit

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  (u : ∀ n : ℕ, Ω → Surface (Ambient n))
  (law : ∀ n, MeasurePreserving (u n) P (uniformSphere (Ambient n)))

include law in
theorem almost_sure_seventh_value :
    ∀ᵐ x ∂P, Tendsto (fun n => (gram (unitOperand n (u n x)) ^ 7).trace / 2 ^ n)
      atTop (𝓝 (5019681961 / 9035415 : ℝ)) := by
  rw [← Projection.Seventh.seventh_value]
  exact almost_sure_seventh_limit u law

include law in
theorem uniform_spectral_tail :
    ∀ᵐ x ∂P, ∀ᶠ n in atTop,
      1 / 10 ^ 154 ≤ (Finset.card {i | 43933 / 10000 <
        (gram_isHermitian (unitOperand n (u n x))).eigenvalues i} : ℝ) / 2 ^ n :=
  Projection.Seventh.seventh_tail u law

#print axioms Projection.Seventh.tables_checked
#print axioms uniform_coupling_exists
#print axioms uniform_seventh_value
#print axioms almost_sure_seventh_value
#print axioms uniform_spectral_tail

end CayleyDickson.Tower
