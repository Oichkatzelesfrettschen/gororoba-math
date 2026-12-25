/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.AnnihilatorBound
public import GororobaMath.CayleyDickson.AnnihilatorSymmetry
public import GororobaMath.CayleyDickson.TowerModule

/-!
# A trilinear operation of the doubling and its closed form

Convention: `Tower ℝ k` is the Cayley-Dickson tower of `GororobaMath.CayleyDickson.Tower`, with
`mk a b * mk c d = mk (a * c - star d * b) (d * a + b * star c)` (`Tower.mk_mul_mk`). Embed `x` of
level `k` as `mk x x`, and let `p (a, b) = (a + b) / 2` and
`h (a, b) = ((a - b) / 2, -(a - b) / 2)`.
The operation `p (h (x y) z) - p (x h (y z))` on the embeddings is

    (z y*) x - (x y*) z

for all `x`, `y`, `z` at every level. Three facts give it, each from `u + u* = 2 re u` alone:
`h (mk x x * mk y y) = mk (-(x y*)) (x y*)`, `p (mk (-v) v * mk z z) = -(v z)` and
`p (mk x x * mk (-v) v) = -(v* x)`. No associativity or alternativity enters. At level 3 the
`m_3` test of gororoba-open reads the right side as minus twice a triple cross product of the
octonions; that reading is not proved here.

## Main results

* `Tower.halving_mk_mul_mk`, `Tower.halfSum_mk_neg_mul`, `Tower.halfSum_mk_mul_mk_neg`: the three
  facts, written with `reHalf` and `imHalf`.
* `Tower.halving_trilinear_eq`: the closed form.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

variable {k : ℕ}

theorem mul_star_eq_two_re_smul_sub (x y : Tower ℝ k) : x * star y = (2 * re k y) • x - x * y := by
  have h : x * star y + x * y = (2 * re k y) • x := by
    rw [← mul_add, star_add_self k y, mul_smul_comm', mul_one]
  exact eq_sub_of_add_eq h

theorem star_mul_eq_two_re_smul_sub (y x : Tower ℝ k) : star y * x = (2 * re k y) • x - y * x := by
  have h : star y * x + y * x = (2 * re k y) • x := by
    rw [← add_mul, star_add_self k y, smul_mul_assoc', one_mul]
  exact eq_sub_of_add_eq h

/-- Half the difference of the halves of `mk x x * mk y y` is `-(x y*)`. -/
theorem halving_mk_mul_mk (x y : Tower ℝ k) :
    (1 / 2 : ℝ) • (reHalf ℝ k (mk x x * mk y y) - imHalf ℝ k (mk x x * mk y y)) =
      -(x * star y) := by
  rw [mk_mul_mk, reHalf_mk, imHalf_mk, mul_star_eq_two_re_smul_sub x y,
    star_mul_eq_two_re_smul_sub y x]
  module

theorem halfSum_mk_neg_mul (v z : Tower ℝ k) :
    (1 / 2 : ℝ) • (reHalf ℝ k (mk (-v) v * mk z z) + imHalf ℝ k (mk (-v) v * mk z z)) =
      -(v * z) := by
  rw [mk_mul_mk, reHalf_mk, imHalf_mk, mul_star_eq_two_re_smul_sub v z,
    star_mul_eq_two_re_smul_sub z v]
  simp only [neg_mul, mul_neg]
  module

theorem halfSum_mk_mul_mk_neg (x v : Tower ℝ k) :
    (1 / 2 : ℝ) • (reHalf ℝ k (mk x x * mk (-v) v) + imHalf ℝ k (mk x x * mk (-v) v)) =
      -(star v * x) := by
  rw [mk_mul_mk, reHalf_mk, imHalf_mk, star_neg]
  simp only [mul_neg]
  rw [mul_star_eq_two_re_smul_sub x v, star_mul_eq_two_re_smul_sub v x]
  module

/-- The closed form of `p (h (x y) z) - p (x h (y z))` on the embeddings `mk x x`. -/
theorem halving_trilinear_eq (x y z : Tower ℝ k) :
    let h : Tower ℝ (k + 1) → Tower ℝ (k + 1) := fun s =>
      mk ((1 / 2 : ℝ) • (reHalf ℝ k s - imHalf ℝ k s))
        (-((1 / 2 : ℝ) • (reHalf ℝ k s - imHalf ℝ k s)))
    let p : Tower ℝ (k + 1) → Tower ℝ k := fun s => (1 / 2 : ℝ) • (reHalf ℝ k s + imHalf ℝ k s)
    p (h (mk x x * mk y y) * mk z z) - p (mk x x * h (mk y y * mk z z)) =
      z * star y * x - x * star y * z := by
  intro h p
  simp only [h, p]
  rw [halving_mk_mul_mk x y, halving_mk_mul_mk y z, neg_neg, neg_neg, halfSum_mk_neg_mul,
    halfSum_mk_mul_mk_neg, star_mul, star_star]
  abel

end Tower

end CayleyDickson
