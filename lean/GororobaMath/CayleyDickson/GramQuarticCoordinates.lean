/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramSpectrumBound
public import GororobaMath.CayleyDickson.CzMatrix
public import GororobaMath.CayleyDickson.BorderedLeftMul

/-!
# The Gram quartic in coordinates

Convention: `Tower.gram a = (L_a)ᵀ L_a` is the matrix of `x ↦ star a (a x)` in the basis of
`Tower.basis`. The entry of `L_a` at row `r` and column `j` is `sign (r ^^^ j) j * a_(r ^^^ j)`
(`Tower.repr_mul_e`), so `trace (M_a ^ 2)` is a quartic form in the coordinates of `a`. At level
five `gramEntry5 x i j` names the entry `(i, j)` of `M_a` as a function of the coordinates `x`.

## Main results

* `Tower.trace_gram_mul_gram_eq_sum`: `trace (M_a ^ 2)` as the sum of the squared entries.
* `Tower.trace_gram_mul_gram_five`: the same at level five, through `gramEntry5`.
-/

@[expose] public section

namespace CayleyDickson.Tower

open Matrix

/-- `trace (M_a ^ 2)` in coordinates: `M_a` is symmetric and its entry `(i, j)` is the sum over `r`
of the products of the entries of `L_a` in columns `i` and `j`. -/
theorem trace_gram_mul_gram_eq_sum {k : ℕ} (a : Tower ℝ k) :
    (gram a * gram a).trace = ∑ i, ∑ j, (∑ r,
      ((sign k (r ^^^ i) i : ℝ) * (basis ℝ k).repr a (r ^^^ i)) *
        ((sign k (r ^^^ j) j : ℝ) * (basis ℝ k).repr a (r ^^^ j))) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, gram, Matrix.transpose_apply,
    toMatrix_mulLeft_apply, repr_mul_e]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [sq]
  congr 1
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

/-- The entry `(i, j)` of `M_a` at level five, with `x` the coordinates of `a`. -/
def gramEntry5 (x : BitVec 5 → ℝ) (i j : BitVec 5) : ℝ :=
  ∑ r, ((sign 5 (r ^^^ i) i : ℝ) * x (r ^^^ i)) * ((sign 5 (r ^^^ j) j : ℝ) * x (r ^^^ j))

theorem gramEntry5_comm (x : BitVec 5 → ℝ) (i j : BitVec 5) : gramEntry5 x i j = gramEntry5 x j i :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- A sum over `BitVec 5` as a sum over `Fin 32` of the literals `n#5`. -/
theorem sum_bitVec_five (f : BitVec 5 → ℝ) : ∑ r, f r = ∑ n : Fin 32, f (BitVec.ofNat 5 n.val) :=
  (Fintype.sum_equiv BitVec.equivFin.toEquiv.symm _ _ fun n => by simp [BitVec.equivFin]).symm

theorem trace_gram_mul_gram_five (a : Tower ℝ 5) :
    (gram a * gram a).trace = ∑ i, ∑ j, gramEntry5 (fun r => (basis ℝ 5).repr a r) i j ^ 2 :=
  trace_gram_mul_gram_eq_sum a

end CayleyDickson.Tower
