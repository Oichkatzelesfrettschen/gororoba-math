/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.AlignedPairEndpoints
public import GororobaMath.CayleyDickson.TwoTermComplexNullity

/-!
# The nullity of a mixed two-term element from its two twisted coordinates

Convention: `e R k i` is the basis unit of `Tower R k` with index `i : BitVec k`, and
`BitVec.cons J b` is the index at level `k + 1` with top bit `J` and low part `b`. The nullity of an
element is the rank of the kernel of left multiplication by it, over a nontrivial commutative ring
with the identity as star in which `2` is not a zero divisor and `I * I = -1`.

The element `e (cons false a) + e (cons true b)` of level `k + 1` is the pair `(e a, e b)`. Its
twisted coordinates at level `k` are `z = e a + I e b` and `z' = e a - I e b`. For nonzero distinct
`a` and `b` the doubling recursion gives the nullity `2 ^ k - 4 - 2 N` of the pair, with `N` the
nullity of `e a + e b`, and the complex two-term law gives `2 ^ (k - 1) - N` for both `z` and `z'`.
So the nullity of the pair is `4` less than the sum of the nullities of its two coordinates.

At `k = 4` this is the law `n_32 = 12 - 2 n`, `n_16(z) = n_16(z') = 8 - n` of the two-term elements
of the 32-dimensional algebra. The nullity of a pair is the sum of the nullities of two blocks, each
bordered by the other coordinate, and it is not the sum of the nullities of `z` and `z'` in general.

## Main results

* `Tower.finrank_ker_mulLeft_e_cons_add_four`: the nullity of the pair plus `4` is the sum of the
  nullities of `e a + I e b` and `e a - I e b`; `Tower.finrank_ker_mulLeft_e_cons_sub_add_four`
  is the law for the difference.
-/

@[expose] public section

open Module

namespace CayleyDickson

namespace Tower

universe u

variable {R : Type u} [CommRing R] [StarRing R] [TrivialStar R] [Nontrivial R]

/-- For nonzero distinct `a` and `b` and indices in different halves of level `k + 1`, the nullity
of `e (cons J a) + e (cons L b)` plus `4` is the sum of the nullities of `e a + I e b` and
`e a - I e b` at level `k`, which are equal. -/
theorem finrank_ker_mulLeft_e_cons_add_four (h2 : IsLeftRegular (2 : R)) {I : R} (hI : I * I = -1)
    {k : ℕ} {a b : BitVec k} (ha : a ≠ 0#k) (hb : b ≠ 0#k) (hab : a ≠ b) {J L : Bool}
    (hJL : J ≠ L) :
    finrank R (LinearMap.ker
        (mulLeft R (k + 1) (e R (k + 1) (BitVec.cons J a) + e R (k + 1) (BitVec.cons L b)))) + 4 =
      finrank R (LinearMap.ker (mulLeft R k (e R k a + I • e R k b))) +
        finrank R (LinearMap.ker (mulLeft R k (e R k a + -I • e R k b))) := by
  have h1 := alignedPairCount_cons_mixed_add hJL ha hb hab
  have h3 := two_mul_finrank_ker_add_finrank_ker_smul h2 hI hab
  have h4 := two_mul_finrank_ker_add_finrank_ker_smul h2 (I := -I) (by rw [neg_mul_neg, hI]) hab
  rw [finrank_ker_mulLeft_e_add_e h2] at h3 h4
  rw [finrank_ker_mulLeft_e_add_e h2]
  omega

/-- The same law for the difference `e (cons J a) - e (cons L b)`. -/
theorem finrank_ker_mulLeft_e_cons_sub_add_four (h2 : IsLeftRegular (2 : R)) {I : R}
    (hI : I * I = -1) {k : ℕ} {a b : BitVec k} (ha : a ≠ 0#k) (hb : b ≠ 0#k) (hab : a ≠ b)
    {J L : Bool} (hJL : J ≠ L) :
    finrank R (LinearMap.ker
        (mulLeft R (k + 1) (e R (k + 1) (BitVec.cons J a) - e R (k + 1) (BitVec.cons L b)))) + 4 =
      finrank R (LinearMap.ker (mulLeft R k (e R k a + I • e R k b))) +
        finrank R (LinearMap.ker (mulLeft R k (e R k a + -I • e R k b))) := by
  have hne : BitVec.cons J a ≠ BitVec.cons L b := fun h =>
    hJL (by simpa using congrArg BitVec.msb h)
  rw [← finrank_ker_mulLeft_e_cons_add_four h2 hI ha hb hab hJL,
    finrank_ker_mulLeft_e_sub_e h2 _ hne, finrank_ker_mulLeft_e_add_e h2]

end Tower

end CayleyDickson
