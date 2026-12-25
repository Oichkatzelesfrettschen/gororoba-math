/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.Alternative
public import GororobaMath.CayleyDickson.HalvingTrilinear

/-!
# The squared norm of the halving trilinear operation on the octonions

Convention: `Tower ℝ 3` is the octonion level of `GororobaMath.CayleyDickson.Tower` and
`Tower.dot 3` its trace form. `Tower.halving_trilinear_eq` writes the halving trilinear operation as
`m (x, y, z) = (z y*) x - (x y*) z`. On the octonions its squared norm is four times the Gram
determinant of `x`, `y`, `z`:

    |m|² = 4 (|x|² |y|² |z|² + 2 ⟨x, y⟩ ⟨y, z⟩ ⟨x, z⟩ - |x|² ⟨y, z⟩² - |y|² ⟨x, z⟩² - |z|² ⟨x, y⟩²).

The proof writes each octonion by its eight real coordinates (`Tower.octOfCoords`), expands every
product to real arithmetic and closes the identity of 1176 monomials on each side with `ring`.

## Main results

* `Tower.dot_halving_trilinear_coords`: the identity in coordinates.
* `Tower.dot_halving_trilinear_octonion`: the identity for all octonions.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

/-- A real number as an element of level `0`. -/
def ofReal0 (a : ℝ) : Tower ℝ 0 := a

theorem ofReal0_mul (a b : ℝ) : ofReal0 a * ofReal0 b = ofReal0 (a * b) := rfl

theorem ofReal0_add (a b : ℝ) : ofReal0 a + ofReal0 b = ofReal0 (a + b) := rfl

theorem ofReal0_sub (a b : ℝ) : ofReal0 a - ofReal0 b = ofReal0 (a - b) := rfl

theorem ofReal0_neg (a : ℝ) : -ofReal0 a = ofReal0 (-a) := rfl

theorem star_ofReal0 (a : ℝ) : star (ofReal0 a) = ofReal0 a := by
  change (star a : ℝ) = a
  exact star_trivial a

theorem dot_ofReal0 (a b : ℝ) : dot 0 (ofReal0 a) (ofReal0 b) = a * b := rfl

/-- The octonion with the real coordinates `a 0, …, a 7`. -/
def octOfCoords (a : Fin 8 → ℝ) : Tower ℝ 3 :=
  mk (mk (mk (ofReal0 (a 0)) (ofReal0 (a 1))) (mk (ofReal0 (a 2)) (ofReal0 (a 3))))
    (mk (mk (ofReal0 (a 4)) (ofReal0 (a 5))) (mk (ofReal0 (a 6)) (ofReal0 (a 7))))

-- simp nests the expansion of three octonion products past the default recursion depth of 512.
set_option maxRecDepth 20000 in
theorem dot_halving_trilinear_coords (a b c : Fin 8 → ℝ) :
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
  simp only [octOfCoords, mk_mul_mk, star_mk, mk_sub_mk, mk_add_mk, neg_mk, dot_mk, ofReal0_mul,
    ofReal0_add, ofReal0_sub, ofReal0_neg, star_ofReal0, dot_ofReal0]
  ring

theorem dot_halving_trilinear_octonion (x y z : Tower ℝ 3) :
    dot 3 (z * star y * x - x * star y * z) (z * star y * x - x * star y * z) =
      4 * (dot 3 x x * dot 3 y y * dot 3 z z + 2 * dot 3 x y * dot 3 y z * dot 3 x z -
        dot 3 x x * dot 3 y z ^ 2 - dot 3 y y * dot 3 x z ^ 2 - dot 3 z z * dot 3 x y ^ 2) := by
  obtain ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩ := x
  obtain ⟨⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩, ⟨⟨y4, y5⟩, ⟨y6, y7⟩⟩⟩ := y
  obtain ⟨⟨⟨z0, z1⟩, ⟨z2, z3⟩⟩, ⟨⟨z4, z5⟩, ⟨z6, z7⟩⟩⟩ := z
  exact dot_halving_trilinear_coords ![x0, x1, x2, x3, x4, x5, x6, x7]
    ![y0, y1, y2, y3, y4, y5, y6, y7] ![z0, z1, z2, z3, z4, z5, z6, z7]

end Tower

end CayleyDickson
