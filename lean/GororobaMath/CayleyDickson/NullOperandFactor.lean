/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.DoublingUnit
public import GororobaMath.CayleyDickson.TowerModule

/-!
# Left multiplication by a null operand factors through the square of its imaginary part

Convention: `Tower R (k + 1)` is the Cayley-Dickson tower of `GororobaMath.CayleyDickson.Tower`
over a commutative ring `R` whose star is the identity, `h = mk 0 1` is the doubling unit, and
`y = mk a b` has imaginary halves (`star a = -a`, `star b = -b`). For `c = α + β h` put
`c' = α - β h`. Left multiplication by `h` squares to `-1` (`CayleyDickson.unit_mul_unit_mul`)
and anticommutes with left multiplication by `y`
(`CayleyDickson.unit_mul_mul_add_mul_unit_mul`), so

    (c + y) ((c' - y) x) = (α² + β²) x - y (y x).

When `α² + β² = -N(y)`, the null operands of row A5-797 of gororoba-quantum, the right side is
`-(L_y² + N(y)) x`, so the kernel of `L_(c' - y)` lies in the kernel of `L_y² + N(y)`. The count of
A5-797, half the dimension of that kernel, is not proved here.

## Main results

* `Tower.add_mul_sub_mul_eq`: the factorization.
* `Tower.mul_mul_eq_of_sub_mul_eq_zero`: a vector killed by `c' - y` satisfies
  `y (y x) = (α² + β²) x`.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

variable {R : Type*} [CommRing R] [StarRing R] [TrivialStar R] {k : ℕ}

theorem add_mul_sub_mul_eq (a b : Tower R k) (ha : star a = -a) (hb : star b = -b) (α β : R)
    (x : Tower R (k + 1)) :
    (α • 1 + β • mk 0 1 + mk a b) * ((α • 1 - β • mk 0 1 - mk a b) * x) =
      (α * α + β * β) • x - mk a b * (mk a b * x) := by
  have hu : (mk 0 1 : Tower R (k + 1)) * (mk 0 1 * x) = -x :=
    CayleyDickson.unit_mul_unit_mul (A := Tower R k) x
  have hy : (mk 0 1 : Tower R (k + 1)) * (mk a b * x) = -(mk a b * (mk 0 1 * x)) :=
    eq_neg_of_add_eq_zero_left
      (CayleyDickson.unit_mul_mul_add_mul_unit_mul (A := Tower R k) a b ha hb x)
  simp only [add_mul, sub_mul, mul_sub, smul_mul_assoc', mul_smul_comm', one_mul, hu, hy]
  module

theorem mul_mul_eq_of_sub_mul_eq_zero {a b : Tower R k} (ha : star a = -a) (hb : star b = -b)
    {α β : R} {x : Tower R (k + 1)} (hx : (α • 1 - β • mk 0 1 - mk a b) * x = 0) :
    mk a b * (mk a b * x) = (α * α + β * β) • x := by
  have h := add_mul_sub_mul_eq a b ha hb α β x
  rw [hx, mul_zero] at h
  exact (sub_eq_zero.1 h.symm).symm

end Tower

end CayleyDickson
