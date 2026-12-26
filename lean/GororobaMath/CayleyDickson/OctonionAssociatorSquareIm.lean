/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.OctonionAssociatorSquareRe

/-!
# Coordinates of the square of the octonion associator map: the `im` half

The four coordinates of the `im` halves of `Tower.assocSquareLeft` and
`Tower.assocSquareRight` (OctonionAssociatorSquareRe), each closed by `ring`; the comment above
the first coordinate there records why the coordinates are split.

## Main results

* `Tower.assocSquare_im`: the `im` halves of the two sides agree when `a 0 = b 0 = 0`.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

section Coordinates

variable {R : Type*} [CommRing R]

variable [StarRing R] [TrivialStar R]

set_option Elab.async false in
set_option maxHeartbeats 400000 in
-- `ring` closes this coordinate in 304516 heartbeats (Lean 4.38.0-rc2).
set_option linter.unusedSimpArgs false in
-- The rfl lemmas `ofBase_mul`, `ofBase_add`, `ofBase_sub`, `ofBase_neg` and `ofBase_smul` move
-- the level-0 arithmetic into `R`, and `linter.unusedSimpArgs` reports some of them as unused.
theorem assocSquare_coord_4 (a b u : Fin 8 → R) (ha : a 0 = 0) (hb : b 0 = 0) :
    CayleyDickson.re (CayleyDickson.re (CayleyDickson.im (assocSquareLeft a b u))) =
      CayleyDickson.re (CayleyDickson.re (CayleyDickson.im (assocSquareRight a b u))) := by
  simp only [assocSquareLeft, assocSquareRight, associator, octOfCoords, oneCoords, mk_mul_mk,
    star_mk, mk_sub_mk, mk_add_mk, neg_mk, smul_mk, dot_mk, ofBase_mul, ofBase_add, ofBase_sub,
    ofBase_neg, star_ofBase, dot_ofBase, ofBase_smul, ha, hb]
  dsimp only [mk]
  rw [ofBase_inj]
  ring

set_option Elab.async false in
set_option maxHeartbeats 400000 in
-- `ring` closes this coordinate in 303460 heartbeats (Lean 4.38.0-rc2).
set_option linter.unusedSimpArgs false in
-- The rfl lemmas `ofBase_mul`, `ofBase_add`, `ofBase_sub`, `ofBase_neg` and `ofBase_smul` move
-- the level-0 arithmetic into `R`, and `linter.unusedSimpArgs` reports some of them as unused.
theorem assocSquare_coord_5 (a b u : Fin 8 → R) (ha : a 0 = 0) (hb : b 0 = 0) :
    CayleyDickson.im (CayleyDickson.re (CayleyDickson.im (assocSquareLeft a b u))) =
      CayleyDickson.im (CayleyDickson.re (CayleyDickson.im (assocSquareRight a b u))) := by
  simp only [assocSquareLeft, assocSquareRight, associator, octOfCoords, oneCoords, mk_mul_mk,
    star_mk, mk_sub_mk, mk_add_mk, neg_mk, smul_mk, dot_mk, ofBase_mul, ofBase_add, ofBase_sub,
    ofBase_neg, star_ofBase, dot_ofBase, ofBase_smul, ha, hb]
  dsimp only [mk]
  rw [ofBase_inj]
  ring

set_option Elab.async false in
set_option maxHeartbeats 400000 in
-- `ring` closes this coordinate in 303783 heartbeats (Lean 4.38.0-rc2).
set_option linter.unusedSimpArgs false in
-- The rfl lemmas `ofBase_mul`, `ofBase_add`, `ofBase_sub`, `ofBase_neg` and `ofBase_smul` move
-- the level-0 arithmetic into `R`, and `linter.unusedSimpArgs` reports some of them as unused.
theorem assocSquare_coord_6 (a b u : Fin 8 → R) (ha : a 0 = 0) (hb : b 0 = 0) :
    CayleyDickson.re (CayleyDickson.im (CayleyDickson.im (assocSquareLeft a b u))) =
      CayleyDickson.re (CayleyDickson.im (CayleyDickson.im (assocSquareRight a b u))) := by
  simp only [assocSquareLeft, assocSquareRight, associator, octOfCoords, oneCoords, mk_mul_mk,
    star_mk, mk_sub_mk, mk_add_mk, neg_mk, smul_mk, dot_mk, ofBase_mul, ofBase_add, ofBase_sub,
    ofBase_neg, star_ofBase, dot_ofBase, ofBase_smul, ha, hb]
  dsimp only [mk]
  rw [ofBase_inj]
  ring

set_option Elab.async false in
set_option maxHeartbeats 400000 in
-- `ring` closes this coordinate in 304484 heartbeats (Lean 4.38.0-rc2).
set_option linter.unusedSimpArgs false in
-- The rfl lemmas `ofBase_mul`, `ofBase_add`, `ofBase_sub`, `ofBase_neg` and `ofBase_smul` move
-- the level-0 arithmetic into `R`, and `linter.unusedSimpArgs` reports some of them as unused.
theorem assocSquare_coord_7 (a b u : Fin 8 → R) (ha : a 0 = 0) (hb : b 0 = 0) :
    CayleyDickson.im (CayleyDickson.im (CayleyDickson.im (assocSquareLeft a b u))) =
      CayleyDickson.im (CayleyDickson.im (CayleyDickson.im (assocSquareRight a b u))) := by
  simp only [assocSquareLeft, assocSquareRight, associator, octOfCoords, oneCoords, mk_mul_mk,
    star_mk, mk_sub_mk, mk_add_mk, neg_mk, smul_mk, dot_mk, ofBase_mul, ofBase_add, ofBase_sub,
    ofBase_neg, star_ofBase, dot_ofBase, ofBase_smul, ha, hb]
  dsimp only [mk]
  rw [ofBase_inj]
  ring

/-- The `im` half of `Tower.associator_associator_coords`. -/
theorem assocSquare_im (a b u : Fin 8 → R) (ha : a 0 = 0) (hb : b 0 = 0) :
    CayleyDickson.im (assocSquareLeft a b u) =
      CayleyDickson.im (assocSquareRight a b u) :=
  CayleyDickson.ext
    (CayleyDickson.ext (assocSquare_coord_4 a b u ha hb) (assocSquare_coord_5 a b u ha hb))
    (CayleyDickson.ext (assocSquare_coord_6 a b u ha hb) (assocSquare_coord_7 a b u ha hb))

end Coordinates

end Tower

end CayleyDickson
