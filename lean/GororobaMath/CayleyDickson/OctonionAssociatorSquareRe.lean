/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.HalvingTrilinearNorm
public import GororobaMath.CayleyDickson.LevelFiveNecessaryConditions
public import GororobaMath.CayleyDickson.NullSedenionAssociator

/-!
# Coordinates of the square of the octonion associator map: the `re` half

The two sides of `Tower.associator_associator_coords` in OctonionAssociatorSquare, as
`Tower.assocSquareLeft` and `Tower.assocSquareRight`, and the four coordinates of their `re`
halves, each closed by `ring` after the coordinates of `Tower.octOfCoords` are expanded.
OctonionAssociatorSquareIm holds the `im` half.

## Main results

* `Tower.assocSquare_re`: the `re` halves of the two sides agree when `a 0 = b 0 = 0`.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

section Coordinates

variable {R : Type*} [CommRing R]

omit [CommRing R] in
theorem ofBase_inj {a b : R} : ofBase a = ofBase b ↔ a = b := Iff.rfl

/-- The unit octonion written by its eight coordinates. -/
def oneCoords : Tower R 3 :=
  mk (mk (mk (ofBase 1) (ofBase 0)) (mk (ofBase 0) (ofBase 0)))
    (mk (mk (ofBase 0) (ofBase 0)) (mk (ofBase 0) (ofBase 0)))

variable [StarRing R] [TrivialStar R]

omit [TrivialStar R] in
theorem ofBase_smul (r a : R) : r • ofBase a = ofBase (r * a) := rfl

/-- The left side of `Tower.associator_associator_coords`. -/
def assocSquareLeft (a b u : Fin 8 → R) : Tower R 3 :=
  associator (octOfCoords a) (associator (octOfCoords a) (octOfCoords u) (octOfCoords b))
    (octOfCoords b)

/-- The right side of `Tower.associator_associator_coords`. -/
def assocSquareRight (a b u : Fin 8 → R) : Tower R 3 :=
  -(4 * (dot 3 (octOfCoords a) (octOfCoords a) * dot 3 (octOfCoords b) (octOfCoords b) -
          dot 3 (octOfCoords a) (octOfCoords b) ^ 2)) • octOfCoords u +
        (4 * (u 0 * dot 3 (octOfCoords a) (octOfCoords a) * dot 3 (octOfCoords b) (octOfCoords b) +
          dot 3 (octOfCoords a) (octOfCoords b) *
            dot 3 (octOfCoords u) (octOfCoords a * octOfCoords b))) • oneCoords +
        (4 * (dot 3 (octOfCoords b) (octOfCoords b) * dot 3 (octOfCoords u) (octOfCoords a) -
          dot 3 (octOfCoords a) (octOfCoords b) * dot 3 (octOfCoords u) (octOfCoords b))) •
            octOfCoords a +
        (4 * (dot 3 (octOfCoords a) (octOfCoords a) * dot 3 (octOfCoords u) (octOfCoords b) -
          dot 3 (octOfCoords a) (octOfCoords b) * dot 3 (octOfCoords u) (octOfCoords a))) •
            octOfCoords b +
        (4 * (dot 3 (octOfCoords u) (octOfCoords a * octOfCoords b) +
          dot 3 (octOfCoords a) (octOfCoords b) * u 0)) • (octOfCoords a * octOfCoords b)

-- Each coordinate is its own declaration, elaborated without `Elab.async` so that one `ring` call
-- runs at a time, and the eight coordinates sit in two modules of four: the memory of each call
-- stays with its process, while the compiled module is 84 KB. Measured on Lean 4.38.0-rc2 with
-- four threads: the eight calls in one proof peaked at 20.45 GB, eight declarations in parallel
-- reached 14.45 GB before the out-of-memory killer stopped the build on a 16 GB host, eight one at
-- a time peaked at 11.81 GB, and each module of four peaks at 7.75 GB in `lake build`.
set_option Elab.async false in
set_option maxHeartbeats 400000 in
-- `ring` closes this coordinate in 302469 heartbeats (Lean 4.38.0-rc2).
set_option linter.unusedSimpArgs false in
-- The rfl lemmas `ofBase_mul`, `ofBase_add`, `ofBase_sub`, `ofBase_neg` and `ofBase_smul` move
-- the level-0 arithmetic into `R`, and `linter.unusedSimpArgs` reports some of them as unused.
theorem assocSquare_coord_0 (a b u : Fin 8 → R) (ha : a 0 = 0) (hb : b 0 = 0) :
    CayleyDickson.re (CayleyDickson.re (CayleyDickson.re (assocSquareLeft a b u))) =
      CayleyDickson.re (CayleyDickson.re (CayleyDickson.re (assocSquareRight a b u))) := by
  simp only [assocSquareLeft, assocSquareRight, associator, octOfCoords, oneCoords, mk_mul_mk,
    star_mk, mk_sub_mk, mk_add_mk, neg_mk, smul_mk, dot_mk, ofBase_mul, ofBase_add, ofBase_sub,
    ofBase_neg, star_ofBase, dot_ofBase, ofBase_smul, ha, hb]
  dsimp only [mk]
  rw [ofBase_inj]
  ring

set_option Elab.async false in
set_option maxHeartbeats 400000 in
-- `ring` closes this coordinate in 304121 heartbeats (Lean 4.38.0-rc2).
set_option linter.unusedSimpArgs false in
-- The rfl lemmas `ofBase_mul`, `ofBase_add`, `ofBase_sub`, `ofBase_neg` and `ofBase_smul` move
-- the level-0 arithmetic into `R`, and `linter.unusedSimpArgs` reports some of them as unused.
theorem assocSquare_coord_1 (a b u : Fin 8 → R) (ha : a 0 = 0) (hb : b 0 = 0) :
    CayleyDickson.im (CayleyDickson.re (CayleyDickson.re (assocSquareLeft a b u))) =
      CayleyDickson.im (CayleyDickson.re (CayleyDickson.re (assocSquareRight a b u))) := by
  simp only [assocSquareLeft, assocSquareRight, associator, octOfCoords, oneCoords, mk_mul_mk,
    star_mk, mk_sub_mk, mk_add_mk, neg_mk, smul_mk, dot_mk, ofBase_mul, ofBase_add, ofBase_sub,
    ofBase_neg, star_ofBase, dot_ofBase, ofBase_smul, ha, hb]
  dsimp only [mk]
  rw [ofBase_inj]
  ring

set_option Elab.async false in
set_option maxHeartbeats 400000 in
-- `ring` closes this coordinate in 304378 heartbeats (Lean 4.38.0-rc2).
set_option linter.unusedSimpArgs false in
-- The rfl lemmas `ofBase_mul`, `ofBase_add`, `ofBase_sub`, `ofBase_neg` and `ofBase_smul` move
-- the level-0 arithmetic into `R`, and `linter.unusedSimpArgs` reports some of them as unused.
theorem assocSquare_coord_2 (a b u : Fin 8 → R) (ha : a 0 = 0) (hb : b 0 = 0) :
    CayleyDickson.re (CayleyDickson.im (CayleyDickson.re (assocSquareLeft a b u))) =
      CayleyDickson.re (CayleyDickson.im (CayleyDickson.re (assocSquareRight a b u))) := by
  simp only [assocSquareLeft, assocSquareRight, associator, octOfCoords, oneCoords, mk_mul_mk,
    star_mk, mk_sub_mk, mk_add_mk, neg_mk, smul_mk, dot_mk, ofBase_mul, ofBase_add, ofBase_sub,
    ofBase_neg, star_ofBase, dot_ofBase, ofBase_smul, ha, hb]
  dsimp only [mk]
  rw [ofBase_inj]
  ring

set_option Elab.async false in
set_option maxHeartbeats 400000 in
-- `ring` closes this coordinate in 303449 heartbeats (Lean 4.38.0-rc2).
set_option linter.unusedSimpArgs false in
-- The rfl lemmas `ofBase_mul`, `ofBase_add`, `ofBase_sub`, `ofBase_neg` and `ofBase_smul` move
-- the level-0 arithmetic into `R`, and `linter.unusedSimpArgs` reports some of them as unused.
theorem assocSquare_coord_3 (a b u : Fin 8 → R) (ha : a 0 = 0) (hb : b 0 = 0) :
    CayleyDickson.im (CayleyDickson.im (CayleyDickson.re (assocSquareLeft a b u))) =
      CayleyDickson.im (CayleyDickson.im (CayleyDickson.re (assocSquareRight a b u))) := by
  simp only [assocSquareLeft, assocSquareRight, associator, octOfCoords, oneCoords, mk_mul_mk,
    star_mk, mk_sub_mk, mk_add_mk, neg_mk, smul_mk, dot_mk, ofBase_mul, ofBase_add, ofBase_sub,
    ofBase_neg, star_ofBase, dot_ofBase, ofBase_smul, ha, hb]
  dsimp only [mk]
  rw [ofBase_inj]
  ring

/-- The `re` half of `Tower.associator_associator_coords`. -/
theorem assocSquare_re (a b u : Fin 8 → R) (ha : a 0 = 0) (hb : b 0 = 0) :
    CayleyDickson.re (assocSquareLeft a b u) =
      CayleyDickson.re (assocSquareRight a b u) :=
  CayleyDickson.ext
    (CayleyDickson.ext (assocSquare_coord_0 a b u ha hb) (assocSquare_coord_1 a b u ha hb))
    (CayleyDickson.ext (assocSquare_coord_2 a b u ha hb) (assocSquare_coord_3 a b u ha hb))

end Coordinates

end Tower

end CayleyDickson
