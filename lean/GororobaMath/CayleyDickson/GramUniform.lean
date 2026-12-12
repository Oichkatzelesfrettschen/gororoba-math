/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramDecay

/-!
# Almost sure trace concentration for uniform Cayley-Dickson operands

Identify the real coordinates with the recursive basis by unsigned binary
index. Only the marginal law at each level enters the bound.
-/

@[expose] public section

open GramLimit MeasureTheory Module SphereMoment Filter Topology
open scoped Finset

noncomputable section

namespace CayleyDickson.Tower

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin (2 ^ n))

def labels (n : ℕ) : BitVec n ≃ Fin (2 ^ n) := BitVec.equivFin.toEquiv

def unitOperand (n : ℕ) := operand (EuclideanSpace.basisFun (Fin (2 ^ n)) ℝ)
  (labels n)

def target (k n : ℕ) := meanSum (labels n) k

theorem unit_dot (n : ℕ) (x : Surface (Ambient n)) :
    Tower.dot n (unitOperand n x) (unitOperand n x) = 1 := by
  rw [dot_eq_sum_repr]
  let b := EuclideanSpace.basisFun (Fin (2 ^ n)) ℝ
  let e : BitVec n ≃ Fin (2 ^ n) := BitVec.equivFin.toEquiv
  change ∑ i, coefficient (operand b e x) i * coefficient (operand b e x) i = 1
  simp only [operand_coeff, ← sq]
  exact (Equiv.sum_comp e _).trans (sum_inner_sq_eq_one b x)

theorem target_small (n k : ℕ) (hk : k ≤ 1) : target k n = 1 := by
  let b := EuclideanSpace.basisFun (Fin (2 ^ n)) ℝ
  let e : BitVec n ≃ Fin (2 ^ n) := BitVec.equivFin.toEquiv
  have h := trace_integral b e k
  change (∫ x, (gram (unitOperand n x) ^ k).trace / 2 ^ n ∂sphereMeasure (Ambient n)) =
    (sphereMeasure (Ambient n)).real Set.univ * target k n at h
  apply mul_left_cancel₀ (sphereMeasure_real_univ_pos (E := Ambient n)).ne'
  rw [← h, mul_one]
  apply integral_eq_total
  intro x
  interval_cases k
  · simp [Matrix.trace_one, dim_eq]
  · rw [pow_one, gram, trace_transpose_mul_toMatrix_mulLeft, unit_dot, mul_one, div_self]
    positivity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  (u : ∀ n : ℕ, Ω → Surface (Ambient n))
  (law : ∀ n, MeasurePreserving (u n) P (uniformSphere (Ambient n)))

include law

theorem trace_variance (k n : ℕ) :
    Integrable (fun x => ((gram (unitOperand n (u n x)) ^ k).trace / 2 ^ n - target k n) ^ 2) P ∧
    (∫ x, ((gram (unitOperand n (u n x)) ^ k).trace / 2 ^ n - target k n) ^ 2 ∂P) ≤
      varianceConstant k * (1 / 2) ^ n := by
  have h := centered_law (EuclideanSpace.basisFun (Fin (2 ^ n)) ℝ)
    BitVec.equivFin.toEquiv (law n) k
  exact ⟨h.1, h.2.trans_le (variance_upper _ k)⟩

theorem trace_concentration :
    ∀ᵐ x ∂P, ∀ k : ℕ, Tendsto
      (fun n => (gram (unitOperand n (u n x)) ^ k).trace / 2 ^ n - target k n)
      atTop (𝓝 0) := by
  rw [ae_all_iff]
  intro k
  exact concentrate P _ _ (varianceConstant k) (fun n => (trace_variance u law k n).1)
    (fun n => (trace_variance u law k n).2)

theorem tail_of_six_limits
    (h2 : Tendsto (target 2) atTop (𝓝 (2)))
    (h3 : Tendsto (target 3) atTop (𝓝 (5)))
    (h4 : Tendsto (target 4) atTop (𝓝 (2216 / 155)))
    (h5 : Tendsto (target 5) atTop (𝓝 (87970 / 1953)))
    (h6 : Tendsto (target 6) atTop (𝓝 (63332348 / 413385)))
    (h7 : Tendsto (target 7) atTop (𝓝 (5019681961 / 9035415))) :
    ∀ᵐ x ∂P, ∀ᶠ n in atTop,
      1 / 10 ^ 154 ≤ (#{i | 43933 / 10000 <
        (gram_isHermitian (unitOperand n (u n x))).eigenvalues i} : ℝ) / 2 ^ n := by
  refine gram_tail_of_trace_bounds P (fun n x => unitOperand n (u n x)) target varianceConstant
    (fun k _ n => (trace_variance u law k n).1)
    (fun k _ n => (trace_variance u law k n).2) ?_ ?_ h2 h3 h4 h5 h6 h7 ?_
  · exact tendsto_const_nhds.congr (fun n => (target_small n 0 (by decide)).symm)
  · exact tendsto_const_nhds.congr (fun n => (target_small n 1 (by decide)).symm)
  · intro n
    exact (mean_upper (labels n) 8).trans (by norm_num [pairCount])

end CayleyDickson.Tower
