/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.LevelFiveNormLaw

/-!
# Vanishing sedenion products and a coordinate plane

Convention: the product of `Tower K k` is the Cayley-Dickson product of
`GororobaMath.CayleyDickson.Tower`, `(a, b) (c, d) = (a c - star d b, d a + b star c)`,
`Tower.mk` builds a pair, `Tower.dot` is the trace form, `Tower.basis K k` is the basis of units
indexed by `BitVec k`, and the star of `K` is the identity. Valuations are multiplicative.

The four octonion halves of a vanishing product of nonzero sedenions are nonzero and pairwise
orthogonal over a field with nonnegative squares (`Tower.halves_of_mk_mul_mk_eq_zero`). Three
nonzero pairwise orthogonal vectors span three dimensions, so no three halves lie in the span of
two units. The conditions on coordinate valuations in `Tower.val_halves_of_mk_mul_mk_eq_zero` allow
three halves in such a plane, and so does the condition that in each coordinate of the product, a
sum of products `± aᵢ cⱼ` and `± bᵢ dⱼ` of single coordinates, no term has a valuation above all
others: with `e i` the units of the octonions, both hold for `a`, `b` and `c` with two coordinates
of valuation one at `e 1` and `e 2` and `d` with two at `e 4` and `e 7`.

## Main results

* `Tower.mk_mul_mk_ne_zero_of_repr_eq_zero`: the product `(a, b) (c, d)` is nonzero when `a`, `b`
  and `c` lie in the span of two units.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

universe u

/-- The trace form with an element of the span of two units. -/
theorem dot_eq_add_of_repr_eq_zero {K : Type u} [CommRing K] [StarRing K] {k : ℕ}
    {i j : BitVec k} (hij : i ≠ j) {x : Tower K k}
    (hx : ∀ n, n ≠ i → n ≠ j → (basis K k).repr x n = 0) (y : Tower K k) :
    dot k x y = (basis K k).repr x i * (basis K k).repr y i +
      (basis K k).repr x j * (basis K k).repr y j := by
  rw [dot_eq_sum_repr, Fintype.sum_eq_add i j hij]
  rintro n ⟨hi, hj⟩
  rw [hx n hi hj, zero_mul]

/-- **Three halves in a coordinate plane.** A product of two nonzero sedenions `(a, b)` and `(c, d)`
does not vanish when `a`, `b` and `c` have at most the two coordinates `i` and `j`. -/
theorem mk_mul_mk_ne_zero_of_repr_eq_zero {K : Type u} [Field K] [StarRing K] [TrivialStar K]
    [PartialOrder K] [IsOrderedAddMonoid K] (hsq : ∀ x : K, 0 ≤ x * x) {a b c d : Tower K 3}
    (hu : (mk a b : Tower K 4) ≠ 0) (hw : (mk c d : Tower K 4) ≠ 0) {i j : BitVec 3}
    (ha : ∀ n, n ≠ i → n ≠ j → (basis K 3).repr a n = 0)
    (hb : ∀ n, n ≠ i → n ≠ j → (basis K 3).repr b n = 0)
    (hc : ∀ n, n ≠ i → n ≠ j → (basis K 3).repr c n = 0) : mk a b * mk c d ≠ 0 := by
  wlog hij : i ≠ j generalizing j
  · obtain rfl := not_not.1 hij
    refine this (j := i ^^^ 1#3) (fun n hn _ => ha n hn hn) (fun n hn _ => hb n hn hn)
      (fun n hn _ => hc n hn hn) ?_
    clear * -
    revert i
    decide
  intro h
  obtain ⟨-, ⟨hab, hac, -, hbc, -, -⟩, ⟨nab, na⟩, -, nc⟩ := halves_of_mk_mul_mk_eq_zero hsq hu hw h
  have nb : dot 3 b b ≠ 0 := nab ▸ na
  rw [dot_eq_add_of_repr_eq_zero hij ha] at hab hac na
  rw [dot_eq_add_of_repr_eq_zero hij hb] at hbc nb
  rw [dot_eq_add_of_repr_eq_zero hij hc] at nc
  generalize (basis K 3).repr a i = a1 at *
  generalize (basis K 3).repr a j = a2 at *
  generalize (basis K 3).repr b i = b1 at *
  generalize (basis K 3).repr b j = b2 at *
  generalize (basis K 3).repr c i = c1 at *
  generalize (basis K 3).repr c j = c2 at *
  have h1 : (a1 * b2 - a2 * b1) * (a1 * c2 - a2 * c1) = 0 := by
    linear_combination (a1 * a1 + a2 * a2) * hbc - (a1 * c1 + a2 * c2) * hab
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact mul_ne_zero na nb (by
      linear_combination (a1 * b1 + a2 * b2) * hab + (a1 * b2 - a2 * b1) * h2)
  · exact mul_ne_zero na nc (by
      linear_combination (a1 * c1 + a2 * c2) * hac + (a1 * c2 - a2 * c1) * h2)

end Tower

end CayleyDickson
