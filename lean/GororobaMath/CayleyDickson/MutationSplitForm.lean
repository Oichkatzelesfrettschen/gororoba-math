/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.Alternative
public import GororobaMath.CayleyDickson.DivisionLevels
public import GororobaMath.CayleyDickson.ScalarMutation

/-!
# The scalar mutation changes the zero products over a field with a square root of `-1`

Convention: `Tower R k` has the product `(p, q) (c, d) = (p c - star d q, d p + q star c)` with the
identity as the star of `R`, and `mutMul t x y = (1 + t) • (x * y) + (1 - t) • (y * x)` is twice the
scalar mutation of the product with parameter `t`.

Over an ordered domain the mutation with `t ≠ 0` has exactly the zero products of the tower
(`Tower.mutMul_eq_zero_iff`), because there `x * y = 0` forces `y * x = 0`. Over a ring without
zero divisors with `2 ≠ 0` and `I * I = -1` that fails from level 2 on. With `p = (1, I)` and
`d = (1, -I)` at level 1, `d * p = 0` and `d * star p = d * d = (2, -2 I)`, so `x = (p, 0)` and
`y = (0, d)` satisfy `x * y = 0` and `y * x = (0, d * d) ≠ 0`, and the mutated product is
`(1 - t) • (y * x)`. It vanishes only for `t = 1`, where `mutMul 1 x y` is twice the product. At
levels 0 and 1 the product is commutative and the mutation is twice the product for every `t`.

## Main results

* `Tower.exists_mul_eq_zero_and_mutMul_ne_zero`: at every level from 2 on, over a ring without zero
  divisors with `2 ≠ 0` and `I * I = -1`, a pair with `x * y = 0` whose mutated product is nonzero
  for every `t ≠ 1`.
* `Tower.mutMul_eq_two_smul_of_le_one`: at levels up to 1 the mutation is twice the product.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

universe u

variable {R : Type u} [CommRing R] [StarRing R] [TrivialStar R] {k : ℕ}

/-- At levels up to 1 every scalar mutation is twice the product. -/
theorem mutMul_eq_two_smul_of_le_one (hk : k ≤ 1) (t : R) (x y : Tower R k) :
    mutMul t x y = (2 : R) • (x * y) := by
  rw [mutMul, mul_comm_of_le_one hk y x]
  module

/-- At every level from 2 on, over a ring without zero divisors with `2 ≠ 0` and `I * I = -1`, some
zero product `x * y` has a nonzero mutated product for every parameter `t ≠ 1`. The order hypothesis
of `Tower.mutMul_eq_zero_iff` cannot be dropped. -/
theorem exists_mul_eq_zero_and_mutMul_ne_zero [NoZeroDivisors R] (h2 : (2 : R) ≠ 0) {I : R}
    (hI : I * I = -1) (m : ℕ) :
    ∃ x y : Tower R (2 + m), x * y = 0 ∧ ∀ t : R, t ≠ 1 → mutMul t x y ≠ 0 := by
  let p : Tower R 1 := mk (show Tower R 0 from (1 : R)) (show Tower R 0 from I)
  let d : Tower R 1 := mk (show Tower R 0 from (1 : R)) (show Tower R 0 from -I)
  have hdp : d * p = 0 := by
    change mk _ _ = mk _ _
    refine mk_inj.2 ⟨?_, ?_⟩
    · change (1 : R) * 1 - star I * -I = 0
      rw [star_trivial]
      linear_combination hI
    · change I * 1 + -I * star (1 : R) = 0
      rw [star_trivial]
      ring
  have hds : star p = d := (star_mk _ _).trans (mk_inj.2 ⟨star_trivial (R := R) 1, rfl⟩)
  have hdd : re 1 (d * d) = 2 := by
    change (1 : R) * 1 - star (-I) * -I = 2
    rw [star_trivial]
    linear_combination -hI
  let x : Tower R 2 := mk p 0
  let y : Tower R 2 := mk 0 d
  have hxy : x * y = 0 := by
    change mk p 0 * mk 0 d = 0
    rw [mk_mul_mk, mul_zero, mul_zero, sub_zero, hdp, zero_mul, add_zero]
    exact (zero_eq_mk 1).symm
  have hyx : y * x = mk 0 (d * d) := by
    change mk 0 d * mk p 0 = _
    rw [mk_mul_mk, zero_mul, star_zero, zero_mul, sub_zero, zero_mul, zero_add, hds]
  have hyx0 : ∀ s : R, s ≠ 0 → s • (y * x) ≠ 0 := by
    intro s hs h
    rw [hyx, smul_mk] at h
    have hr := congrArg (re 1) (mk_inj.1 (h.trans (zero_eq_mk 1))).2
    rw [re_smul, hdd, re_zero] at hr
    exact mul_ne_zero hs h2 hr
  have hsmul : ∀ (s : R) (z : Tower R 2), lift 2 m (s • z) = s • lift 2 m z := by
    intro s z
    induction m with
    | zero => rfl
    | succ m ih =>
      change mk (lift 2 m (s • z)) 0 = s • mk (lift 2 m z) 0
      rw [ih, smul_mk, smul_zero]
  refine ⟨lift 2 m x, lift 2 m y, by rw [← lift_mul, hxy, lift_zero], fun t ht h => ?_⟩
  rw [mutMul, ← lift_mul, ← lift_mul, hxy, lift_zero, smul_zero, zero_add, ← hsmul,
    ← lift_zero 2 m] at h
  exact hyx0 (1 - t) (sub_ne_zero.2 (Ne.symm ht)) (lift_injective 2 m h)

end Tower

end CayleyDickson
