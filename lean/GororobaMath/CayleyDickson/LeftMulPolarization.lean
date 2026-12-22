/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.AlternativeIdentities

/-!
# The anticommutator of two left multiplications at levels up to three

Convention: `Tower R k` is the Cayley-Dickson tower of `GororobaMath.CayleyDickson.Tower` over a
commutative ring whose star is the identity, and `mulLeft R k a` is `y ↦ a * y`.

At levels up to 3 the left alternative law reads `L_a L_a = L_(a a)`
(`Tower.mulLeft_sq_of_le_three`). Its polarization is `L_a L_b + L_b L_a = L_(a b + b a)`: the
anticommutator of two left multiplications is a left multiplication. For pure `a` and `b` the
element `a b + b a` is `(-2 * dot a b) • 1` (`Tower.mul_add_mul_of_star_eq_neg`), so the left
multiplications by orthogonal pure elements anticommute.

## Main results

* `Tower.mulLeft_mul_add_mulLeft_mul_of_le_three`: the polarized law at levels up to 3.
* `Tower.mul_mul_add_mul_mul_of_le_three`: its form on elements.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

universe u

variable {R : Type u} [CommRing R] [StarRing R] [TrivialStar R] {k : ℕ}

/-- At levels up to 3, `a (b y) + b (a y) = (a b + b a) y`. -/
theorem mul_mul_add_mul_mul_of_le_three (hk : k ≤ 3) (a b y : Tower R k) :
    a * (b * y) + b * (a * y) = (a * b + b * a) * y := by
  have h := left_alternative_of_le_three hk (a + b) y
  have ha := left_alternative_of_le_three hk a y
  have hb := left_alternative_of_le_three hk b y
  simp only [add_mul, mul_add] at h ⊢
  linear_combination (norm := abel) h - ha - hb

/-- At levels up to 3 the anticommutator of two left multiplications is the left multiplication by
the anticommutator. -/
theorem mulLeft_mul_add_mulLeft_mul_of_le_three (hk : k ≤ 3) (a b : Tower R k) :
    mulLeft R k a * mulLeft R k b + mulLeft R k b * mulLeft R k a =
      mulLeft R k (a * b + b * a) :=
  LinearMap.ext fun y => mul_mul_add_mul_mul_of_le_three hk a b y

end Tower

end CayleyDickson
