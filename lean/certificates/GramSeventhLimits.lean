/- SPDX-License-Identifier: Apache-2.0 -/
import GramFoldAll

/-!
# Seventh Gram moment and spectral tail for uniform operands

The on-demand assembly supplies all 43 orbit proofs. Each marginal is
uniform on its sphere. Different levels may use dependent operands.
-/

open Filter Topology GramLimit MeasureTheory SphereMoment

namespace CayleyDickson.Tower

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
#print axioms uniform_seventh_value
#print axioms almost_sure_seventh_value
#print axioms uniform_spectral_tail

end CayleyDickson.Tower
