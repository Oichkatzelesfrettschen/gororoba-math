/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.TowerModule
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The real tower as a Euclidean space

Convention: the level-`k` real tower `Tower ℝ k` with its basis `e`, indexed by `BitVec k`.
`ofEuclidean` reads a vector of `EuclideanSpace ℝ (BitVec k)` as the element `∑ p, x p • e p` of
the level-`k` real tower, so the coordinates of the tower element in the basis `e` are the
Euclidean coordinates of `x` (`repr_ofEuclidean`), and the vector `EuclideanSpace.single p 1`
becomes `e p` (`ofEuclidean_single`).
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

variable {k : ℕ}

/-- The element `∑ p, x p • e p` of the level-`k` real tower. -/
noncomputable def ofEuclidean (x : EuclideanSpace ℝ (BitVec k)) : Tower ℝ k :=
  ∑ p, x p • e ℝ k p

theorem repr_ofEuclidean (x : EuclideanSpace ℝ (BitVec k)) (q : BitVec k) :
    (basis ℝ k).repr (ofEuclidean x) q = x q := by
  simp only [ofEuclidean, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.coe_smul, Pi.smul_apply, repr_e, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem ofEuclidean_add (x y : EuclideanSpace ℝ (BitVec k)) :
    ofEuclidean (x + y) = ofEuclidean x + ofEuclidean y := by
  simp only [ofEuclidean, PiLp.add_apply, add_smul, Finset.sum_add_distrib]

theorem ofEuclidean_sub (x y : EuclideanSpace ℝ (BitVec k)) :
    ofEuclidean (x - y) = ofEuclidean x - ofEuclidean y := by
  simp only [ofEuclidean, PiLp.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem ofEuclidean_single (p : BitVec k) :
    ofEuclidean (EuclideanSpace.single p (1 : ℝ)) = e ℝ k p := by
  simp [ofEuclidean, EuclideanSpace.single]

end Tower

end CayleyDickson
