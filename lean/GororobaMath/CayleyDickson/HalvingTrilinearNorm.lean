/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.Alternative
public import GororobaMath.CayleyDickson.HalvingTrilinear

/-!
# The squared norm of the halving trilinear operation on the octonions

Convention: `Tower R 3` is the octonion level of `GororobaMath.CayleyDickson.Tower` over a
commutative ring `R` whose star is the identity, and `Tower.dot 3` its trace form.
`Tower.halving_trilinear_eq` writes the halving trilinear operation as
`m (x, y, z) = (z y*) x - (x y*) z`. On the octonions its squared norm is four times the Gram
determinant of `x`, `y`, `z`:

    |m|² = 4 (|x|² |y|² |z|² + 2 ⟨x, y⟩ ⟨y, z⟩ ⟨x, z⟩ - |x|² ⟨y, z⟩² - |y|² ⟨x, z⟩² - |z|² ⟨x, y⟩²).

The proof writes each octonion by its eight coordinates (`Tower.octOfCoords`), expands every
product to arithmetic in `R` and closes the identity of 1176 monomials on each side with `ring`,
at the default heartbeat and recursion limits.

## Main results

* `Tower.dot_halving_trilinear_coords`: the identity in coordinates.
* `Tower.dot_halving_trilinear_octonion`: the identity for all octonions.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

variable {R : Type*} [CommRing R] [StarRing R]

/-- A coefficient as an element of level `0`. -/
def ofBase (a : R) : Tower R 0 := a

theorem ofBase_mul (a b : R) : ofBase a * ofBase b = ofBase (a * b) := rfl

theorem ofBase_add (a b : R) : ofBase a + ofBase b = ofBase (a + b) := rfl

theorem ofBase_sub (a b : R) : ofBase a - ofBase b = ofBase (a - b) := rfl

theorem ofBase_neg (a : R) : -ofBase a = ofBase (-a) := rfl

omit [StarRing R] in
theorem dot_ofBase (a b : R) : dot 0 (ofBase a) (ofBase b) = a * b := rfl

variable [TrivialStar R]

theorem star_ofBase (a : R) : star (ofBase a) = ofBase a := by
  change (star a : R) = a
  exact star_trivial a

/-- The octonion with the coordinates `a 0, …, a 7`. -/
def octOfCoords (a : Fin 8 → R) : Tower R 3 :=
  mk (mk (mk (ofBase (a 0)) (ofBase (a 1))) (mk (ofBase (a 2)) (ofBase (a 3))))
    (mk (mk (ofBase (a 4)) (ofBase (a 5))) (mk (ofBase (a 6)) (ofBase (a 7))))

-- The rfl lemmas `ofBase_mul`, `ofBase_add`, `ofBase_sub` and `ofBase_neg` move the level-0
-- operations into `R`; without them simp times out on unfolding, and the unused-argument linter
-- does not record a use by `rfl`.
set_option linter.unusedSimpArgs false in
theorem dot_halving_trilinear_coords (a b c : Fin 8 → R) :
    dot 3 (octOfCoords c * star (octOfCoords b) * octOfCoords a -
        octOfCoords a * star (octOfCoords b) * octOfCoords c)
      (octOfCoords c * star (octOfCoords b) * octOfCoords a -
        octOfCoords a * star (octOfCoords b) * octOfCoords c) =
      4 * (dot 3 (octOfCoords a) (octOfCoords a) * dot 3 (octOfCoords b) (octOfCoords b) *
          dot 3 (octOfCoords c) (octOfCoords c) +
        2 * dot 3 (octOfCoords a) (octOfCoords b) * dot 3 (octOfCoords b) (octOfCoords c) *
          dot 3 (octOfCoords a) (octOfCoords c) -
        dot 3 (octOfCoords a) (octOfCoords a) * dot 3 (octOfCoords b) (octOfCoords c) ^ 2 -
        dot 3 (octOfCoords b) (octOfCoords b) * dot 3 (octOfCoords a) (octOfCoords c) ^ 2 -
        dot 3 (octOfCoords c) (octOfCoords c) * dot 3 (octOfCoords a) (octOfCoords b) ^ 2) := by
  simp only [octOfCoords, mk_mul_mk, star_mk, mk_sub_mk, mk_add_mk, neg_mk, dot_mk, ofBase_mul,
    ofBase_add, ofBase_sub, ofBase_neg, star_ofBase, dot_ofBase]
  ring

theorem dot_halving_trilinear_octonion (x y z : Tower R 3) :
    dot 3 (z * star y * x - x * star y * z) (z * star y * x - x * star y * z) =
      4 * (dot 3 x x * dot 3 y y * dot 3 z z + 2 * dot 3 x y * dot 3 y z * dot 3 x z -
        dot 3 x x * dot 3 y z ^ 2 - dot 3 y y * dot 3 x z ^ 2 - dot 3 z z * dot 3 x y ^ 2) := by
  obtain ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩ := x
  obtain ⟨⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩, ⟨⟨y4, y5⟩, ⟨y6, y7⟩⟩⟩ := y
  obtain ⟨⟨⟨z0, z1⟩, ⟨z2, z3⟩⟩, ⟨⟨z4, z5⟩, ⟨z6, z7⟩⟩⟩ := z
  exact dot_halving_trilinear_coords
    ![show R from x0, show R from x1, show R from x2, show R from x3, show R from x4,
      show R from x5, show R from x6, show R from x7]
    ![show R from y0, show R from y1, show R from y2, show R from y3, show R from y4,
      show R from y5, show R from y6, show R from y7]
    ![show R from z0, show R from z1, show R from z2, show R from z3, show R from z4,
      show R from z5, show R from z6, show R from z7]

end Tower

end CayleyDickson
