/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.DivisionLevels

/-!
# Level-2 base-case fixture for the multiplication algebra

Convention: the product of `Tower R k` is the Cayley-Dickson product of
`GororobaMath.CayleyDickson.Tower`, and `e R k p * e R k q = sign k p q • e R k (p ^^^ q)`
(`Tower.e_mul_e`). This module fixes two finite facts of level 2 over `ℤ`, by evaluation (`decide`):

* `Tower.LevelTwoMatrixUnit.sign_two_table`: the sign table of level 2, row `p`, column `q`. The
  companion script
  `docs/archive/reviews/level-two-multiplication-algebra/level_two_mul_algebra.py`
  ports `Tower.negSign` and requires its port to reproduce the same literal, so its matrices
  read the product of this tower and no other quaternion table.
* `Tower.LevelTwoMatrixUnit.sandwichDefect_e_zero` and the three lemmas after it: the map
  `x ↦ x - e₁ x e₁ - e₂ x e₂ - e₃ x e₃` sends `e₀` to `4 e₀` and `e₁, e₂, e₃` to `0`. Over a
  ring where 2 is a unit, a quarter of it is the matrix unit `E₀₀` in the multiplication algebra.

These are base cases only, over `ℤ` and on basis elements. The general statement, for `k ≥ 2`
when 2 is a unit, is `Tower.mulAlgebra_eq_top` (`GororobaMath.CayleyDickson.MulAlgebraTop`). The
companion script records that the 64 products `L_a R_b` of level 3 have determinant `±2⁶⁴ 3⁸`, so
the level-2 witness by products alone does not carry over to level 3 with only 2 a unit.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

namespace LevelTwoMatrixUnit

/-- Equality of integer quaternions, decided coordinatewise. -/
local instance : DecidableEq (Tower ℤ 2) :=
  inferInstanceAs (DecidableEq (CayleyDickson (CayleyDickson ℤ)))

/-- The four indices of level 2 in increasing order. -/
def indicesTwo : List (BitVec 2) := [0#2, 1#2, 2#2, 3#2]

/-- The sign table of level 2: entry `(p, q)` is `sign 2 p q`, the sign of `e p * e q`. -/
theorem sign_two_table :
    indicesTwo.map (fun p => indicesTwo.map (fun q => sign 2 p q)) =
      [[1, 1, 1, 1], [1, -1, 1, -1], [1, -1, -1, 1], [1, 1, -1, -1]] := by
  decide

/-- `x - e₁ x e₁ - e₂ x e₂ - e₃ x e₃` at level 2 over `ℤ`. -/
def sandwichDefect (x : Tower ℤ 2) : Tower ℤ 2 :=
  x - e ℤ 2 1#2 * x * e ℤ 2 1#2 - e ℤ 2 2#2 * x * e ℤ 2 2#2 - e ℤ 2 3#2 * x * e ℤ 2 3#2

theorem sandwichDefect_e_zero : sandwichDefect (e ℤ 2 0#2) = (4 : ℤ) • e ℤ 2 0#2 := by
  decide

theorem sandwichDefect_e_one : sandwichDefect (e ℤ 2 1#2) = 0 := by
  decide

theorem sandwichDefect_e_two : sandwichDefect (e ℤ 2 2#2) = 0 := by
  decide

theorem sandwichDefect_e_three : sandwichDefect (e ℤ 2 3#2) = 0 := by
  decide

end LevelTwoMatrixUnit

end Tower

end CayleyDickson
