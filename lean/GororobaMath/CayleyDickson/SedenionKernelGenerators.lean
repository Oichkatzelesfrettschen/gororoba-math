/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.HalvingTrilinearNorm

/-!
# Four kernel generators of a null sedenion

Convention: `Tower R 4` is the sedenion level of `GororobaMath.CayleyDickson.Tower` over a
commutative ring `R` whose star is the identity, `Tower.dot 4` its trace form, `x = mk a b` with
octonions `a` and `b`, and `h = mk 0 1` the doubling unit. For `y = h`, `y = mk a 0` and
`y = mk b 0`

    x (x* y) = N(x) y,     N(x) = dot 4 x x,

an identity of 16 terms in each coordinate, proved by expansion in the sixteen coordinates of `x`
(`Tower.oct8`). So when `N(x) = 0` the four elements `x*`, `x* h`, `x* (a, 0)` and `x* (b, 0)`
lie in the kernel of left multiplication by `x`: the kernel generators of row A5-794 of
gororoba-quantum. Their independence under the hypothesis of the generic row of that table, and the
upper bound `4` on the nullity there, are not proved here.

## Main results

* `Tower.mul_star_mul_mk_zero_one`, `Tower.mul_star_mul_mk_left`, `Tower.mul_star_mul_mk_right`:
  the three identities.
* `Tower.kernel_generators_of_dot_self_eq_zero`: the four kernel elements of a null sedenion.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

variable {R : Type*} [CommRing R] [StarRing R] [TrivialStar R]

omit [TrivialStar R] in
theorem smul_ofBase (r a : R) : r • ofBase a = ofBase (r * a) := rfl

omit [TrivialStar R] in
theorem zero_ofBase : (0 : Tower R 0) = ofBase 0 := rfl

omit [TrivialStar R] in
theorem one_ofBase : (1 : Tower R 0) = ofBase 1 := rfl

/-- The first half of an element of level `k + 1`. -/
def lo {k : ℕ} (x : Tower R (k + 1)) : Tower R k := CayleyDickson.re (A := Tower R k) x

/-- The second half of an element of level `k + 1`. -/
def hi {k : ℕ} (x : Tower R (k + 1)) : Tower R k := CayleyDickson.im (A := Tower R k) x

/-- The octonion with the coordinates `c0, …, c7`. -/
def oct8 (c0 c1 c2 c3 c4 c5 c6 c7 : R) : Tower R 3 :=
  mk (mk (mk (ofBase c0) (ofBase c1)) (mk (ofBase c2) (ofBase c3)))
    (mk (mk (ofBase c4) (ofBase c5)) (mk (ofBase c6) (ofBase c7)))

omit [CommRing R] [StarRing R] [TrivialStar R] in
/-- Every octonion is `oct8` of its eight coordinates. -/
theorem eq_oct8 (a : Tower R 3) :
    a = oct8 (show R from lo (lo (lo a))) (show R from hi (lo (lo a)))
      (show R from lo (hi (lo a))) (show R from hi (hi (lo a)))
      (show R from lo (lo (hi a))) (show R from hi (lo (hi a)))
      (show R from lo (hi (hi a))) (show R from hi (hi (hi a))) := rfl

/-- `x (x* h) = N(x) h` in coordinates. -/
theorem mul_star_mul_mk_zero_one_coords (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : R) :
    mk (oct8 a0 a1 a2 a3 a4 a5 a6 a7) (oct8 b0 b1 b2 b3 b4 b5 b6 b7) *
        (star (mk (oct8 a0 a1 a2 a3 a4 a5 a6 a7) (oct8 b0 b1 b2 b3 b4 b5 b6 b7)) *
          mk 0 1) =
      dot 4 (mk (oct8 a0 a1 a2 a3 a4 a5 a6 a7) (oct8 b0 b1 b2 b3 b4 b5 b6 b7))
          (mk (oct8 a0 a1 a2 a3 a4 a5 a6 a7) (oct8 b0 b1 b2 b3 b4 b5 b6 b7)) •
        mk 0 1 := by
  simp only [oct8, zero_eq_mk, one_eq_mk, zero_ofBase, one_ofBase, mk_mul_mk, star_mk, mk_sub_mk,
    mk_add_mk, neg_mk, dot_mk, smul_mk, ofBase_mul, ofBase_add, ofBase_sub, ofBase_neg, star_ofBase,
    dot_ofBase, smul_ofBase]
  congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> (congr 1; ring)

/-- `x (x* (a, 0)) = N(x) (a, 0)` in coordinates. -/
theorem mul_star_mul_mk_left_coords (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : R) :
    mk (oct8 a0 a1 a2 a3 a4 a5 a6 a7) (oct8 b0 b1 b2 b3 b4 b5 b6 b7) *
        (star (mk (oct8 a0 a1 a2 a3 a4 a5 a6 a7) (oct8 b0 b1 b2 b3 b4 b5 b6 b7)) *
          mk (oct8 a0 a1 a2 a3 a4 a5 a6 a7) 0) =
      dot 4 (mk (oct8 a0 a1 a2 a3 a4 a5 a6 a7) (oct8 b0 b1 b2 b3 b4 b5 b6 b7))
          (mk (oct8 a0 a1 a2 a3 a4 a5 a6 a7) (oct8 b0 b1 b2 b3 b4 b5 b6 b7)) •
        mk (oct8 a0 a1 a2 a3 a4 a5 a6 a7) 0 := by
  simp only [oct8, zero_eq_mk, zero_ofBase, mk_mul_mk, star_mk, mk_sub_mk,
    mk_add_mk, neg_mk, dot_mk, smul_mk, ofBase_mul, ofBase_add, ofBase_sub, ofBase_neg, star_ofBase,
    dot_ofBase, smul_ofBase]
  congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> (congr 1; ring)

/-- `x (x* (b, 0)) = N(x) (b, 0)` in coordinates. -/
theorem mul_star_mul_mk_right_coords (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : R) :
    mk (oct8 a0 a1 a2 a3 a4 a5 a6 a7) (oct8 b0 b1 b2 b3 b4 b5 b6 b7) *
        (star (mk (oct8 a0 a1 a2 a3 a4 a5 a6 a7) (oct8 b0 b1 b2 b3 b4 b5 b6 b7)) *
          mk (oct8 b0 b1 b2 b3 b4 b5 b6 b7) 0) =
      dot 4 (mk (oct8 a0 a1 a2 a3 a4 a5 a6 a7) (oct8 b0 b1 b2 b3 b4 b5 b6 b7))
          (mk (oct8 a0 a1 a2 a3 a4 a5 a6 a7) (oct8 b0 b1 b2 b3 b4 b5 b6 b7)) •
        mk (oct8 b0 b1 b2 b3 b4 b5 b6 b7) 0 := by
  simp only [oct8, zero_eq_mk, zero_ofBase, mk_mul_mk, star_mk, mk_sub_mk,
    mk_add_mk, neg_mk, dot_mk, smul_mk, ofBase_mul, ofBase_add, ofBase_sub, ofBase_neg, star_ofBase,
    dot_ofBase, smul_ofBase]
  congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> (congr 1; ring)

/-- `x (x* h) = N(x) h` for every sedenion `x`. -/
theorem mul_star_mul_mk_zero_one (a b : Tower R 3) :
    mk a b * (star (mk a b) * mk 0 1) = dot 4 (mk a b) (mk a b) • mk 0 1 := by
  rw [eq_oct8 a, eq_oct8 b]
  exact mul_star_mul_mk_zero_one_coords _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- `x (x* (a, 0)) = N(x) (a, 0)` for `x = (a, b)`. -/
theorem mul_star_mul_mk_left (a b : Tower R 3) :
    mk a b * (star (mk a b) * mk a 0) = dot 4 (mk a b) (mk a b) • mk a 0 := by
  rw [eq_oct8 a, eq_oct8 b]
  exact mul_star_mul_mk_left_coords _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- `x (x* (b, 0)) = N(x) (b, 0)` for `x = (a, b)`. -/
theorem mul_star_mul_mk_right (a b : Tower R 3) :
    mk a b * (star (mk a b) * mk b 0) = dot 4 (mk a b) (mk a b) • mk b 0 := by
  rw [eq_oct8 a, eq_oct8 b]
  exact mul_star_mul_mk_right_coords _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- The four kernel generators of a null sedenion `x = (a, b)`. -/
theorem kernel_generators_of_dot_self_eq_zero {a b : Tower R 3}
    (hN : dot 4 (mk a b) (mk a b) = 0) :
    mk a b * star (mk a b) = 0 ∧ mk a b * (star (mk a b) * mk 0 1) = 0 ∧
      mk a b * (star (mk a b) * mk a 0) = 0 ∧ mk a b * (star (mk a b) * mk b 0) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(mul_star_eq_dot 4 (mk a b)).1, hN, zero_smul]
  · rw [mul_star_mul_mk_zero_one, hN, zero_smul]
  · rw [mul_star_mul_mk_left, hN, zero_smul]
  · rw [mul_star_mul_mk_right, hN, zero_smul]

end Tower

end CayleyDickson
