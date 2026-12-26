/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.HalvingTrilinearNorm
public import GororobaMath.CayleyDickson.LevelFiveNecessaryConditions
public import GororobaMath.CayleyDickson.NullSedenionAssociator

/-!
# The square of the octonion associator map

Convention: `Tower R 3` is the octonion level of `GororobaMath.CayleyDickson.Tower` over a
commutative ring `R` whose star is the identity, `dot 3` its trace form, `[a, u, b]` the associator
`(a u) b - a (u b)` and `T u = [a, u, b]`. For pure octonions `a` and `b` (`re a = re b = 0`) with
`N(a) = dot a a`, `N(b) = dot b b`, `s = dot a b` and `G = N(a) N(b) - s ^ 2`,

    T (T u) = -4 G u + 4 (re u N(a) N(b) + s dot u (a b)) 1 + 4 (N(b) dot u a - s dot u b) a
                + 4 (N(a) dot u b - s dot u a) b + 4 (dot u (a b) + s re u) (a b).

The proof writes each octonion by its eight coordinates (`Tower.octOfCoords`) and closes the eight
coordinate identities with `ring`. The associator depends only on the pure parts, so for every
`a` and `b` over a field with `2 ≠ 0` whose pure parts `a'`, `b'` have `G ≠ 0`, a `u` with
`T u = 0` satisfies `4 G u ∈ span {1, a', b', a' b'}`: the associator space of `a` and `b` lies in
that span and has dimension at most `4`. With `Tower.finrank_ker_mulLeft_mk_eq_finrank_assocSpace`
this bounds the nullity of a null sedenion `(a, b)` with `re a ≠ 0` and `G ≠ 0` by `4`, when
`2 ≠ 0`, the upper
bound of the generic row of rows A5-794 and A5-798 of gororoba-quantum. The case `G = 0`, which
the generic row allows over a field where `a' b'` can have a null pure part, the case
`re a = 0`, and the row of nullity `6` are not proved here.

## Main results

* `Tower.associator_associator_coords`: the closed form in the eight coordinates.
* `Tower.associator_associator_of_re_eq_zero`: the closed form of `T (T u)` for pure `a`, `b`.
* `Tower.associator_sub_re_smul_one`: the associator sees only the pure parts.
* `Tower.assocSpace_le_span`: for pure `a`, `b`, the associator space lies in `span {1, a, b, a b}`
  when `G ≠ 0` and `2 ≠ 0`; `Tower.assocSpace_sub_re` carries it to every `a`, `b`.
* `Tower.finrank_assocSpace_le_four`: its dimension is then at most `4`.
* `Tower.finrank_ker_mulLeft_mk_le_four`: the nullity of a null sedenion with `re a ≠ 0`, `G ≠ 0`
  and `2 ≠ 0` is at most `4`; over `F_2` the point `(1 + e_1, 1 + e_2)` has nullity `8`.
-/

@[expose] public section

open Module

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
private def assocSquareLeft (a b u : Fin 8 → R) : Tower R 3 :=
  associator (octOfCoords a) (associator (octOfCoords a) (octOfCoords u) (octOfCoords b))
    (octOfCoords b)

/-- The right side of `Tower.associator_associator_coords`. -/
private def assocSquareRight (a b u : Fin 8 → R) : Tower R 3 :=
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
-- runs at a time. Measured on Lean 4.38.0-rc2 with four threads: the eight calls in one proof
-- peaked at 20.45 GB, eight declarations elaborated in parallel reached 14.45 GB before the kernel
-- stopped the build on a 16 GB host, and one at a time the module peaks at 11.81 GB.
set_option Elab.async false in
set_option maxHeartbeats 400000 in
-- `ring` closes this coordinate in 302469 heartbeats (Lean 4.38.0-rc2).
set_option linter.unusedSimpArgs false in
-- The rfl lemmas `ofBase_mul`, `ofBase_add`, `ofBase_sub`, `ofBase_neg` and `ofBase_smul` move
-- the level-0 arithmetic into `R`, and `linter.unusedSimpArgs` reports some of them as unused.
private theorem assocSquare_coord_0 (a b u : Fin 8 → R) (ha : a 0 = 0) (hb : b 0 = 0) :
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
private theorem assocSquare_coord_1 (a b u : Fin 8 → R) (ha : a 0 = 0) (hb : b 0 = 0) :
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
private theorem assocSquare_coord_2 (a b u : Fin 8 → R) (ha : a 0 = 0) (hb : b 0 = 0) :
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
private theorem assocSquare_coord_3 (a b u : Fin 8 → R) (ha : a 0 = 0) (hb : b 0 = 0) :
    CayleyDickson.im (CayleyDickson.im (CayleyDickson.re (assocSquareLeft a b u))) =
      CayleyDickson.im (CayleyDickson.im (CayleyDickson.re (assocSquareRight a b u))) := by
  simp only [assocSquareLeft, assocSquareRight, associator, octOfCoords, oneCoords, mk_mul_mk,
    star_mk, mk_sub_mk, mk_add_mk, neg_mk, smul_mk, dot_mk, ofBase_mul, ofBase_add, ofBase_sub,
    ofBase_neg, star_ofBase, dot_ofBase, ofBase_smul, ha, hb]
  dsimp only [mk]
  rw [ofBase_inj]
  ring

set_option Elab.async false in
set_option maxHeartbeats 400000 in
-- `ring` closes this coordinate in 304516 heartbeats (Lean 4.38.0-rc2).
set_option linter.unusedSimpArgs false in
-- The rfl lemmas `ofBase_mul`, `ofBase_add`, `ofBase_sub`, `ofBase_neg` and `ofBase_smul` move
-- the level-0 arithmetic into `R`, and `linter.unusedSimpArgs` reports some of them as unused.
private theorem assocSquare_coord_4 (a b u : Fin 8 → R) (ha : a 0 = 0) (hb : b 0 = 0) :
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
private theorem assocSquare_coord_5 (a b u : Fin 8 → R) (ha : a 0 = 0) (hb : b 0 = 0) :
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
private theorem assocSquare_coord_6 (a b u : Fin 8 → R) (ha : a 0 = 0) (hb : b 0 = 0) :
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
private theorem assocSquare_coord_7 (a b u : Fin 8 → R) (ha : a 0 = 0) (hb : b 0 = 0) :
    CayleyDickson.im (CayleyDickson.im (CayleyDickson.im (assocSquareLeft a b u))) =
      CayleyDickson.im (CayleyDickson.im (CayleyDickson.im (assocSquareRight a b u))) := by
  simp only [assocSquareLeft, assocSquareRight, associator, octOfCoords, oneCoords, mk_mul_mk,
    star_mk, mk_sub_mk, mk_add_mk, neg_mk, smul_mk, dot_mk, ofBase_mul, ofBase_add, ofBase_sub,
    ofBase_neg, star_ofBase, dot_ofBase, ofBase_smul, ha, hb]
  dsimp only [mk]
  rw [ofBase_inj]
  ring

theorem associator_associator_coords (a b u : Fin 8 → R) (ha : a 0 = 0) (hb : b 0 = 0) :
    associator (octOfCoords a)
        (associator (octOfCoords a) (octOfCoords u) (octOfCoords b)) (octOfCoords b) =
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
          dot 3 (octOfCoords a) (octOfCoords b) * u 0)) • (octOfCoords a * octOfCoords b) := by
  change assocSquareLeft a b u = assocSquareRight a b u
  exact CayleyDickson.ext
    (CayleyDickson.ext
      (CayleyDickson.ext (assocSquare_coord_0 a b u ha hb) (assocSquare_coord_1 a b u ha hb))
      (CayleyDickson.ext (assocSquare_coord_2 a b u ha hb) (assocSquare_coord_3 a b u ha hb)))
    (CayleyDickson.ext
      (CayleyDickson.ext (assocSquare_coord_4 a b u ha hb) (assocSquare_coord_5 a b u ha hb))
      (CayleyDickson.ext (assocSquare_coord_6 a b u ha hb) (assocSquare_coord_7 a b u ha hb)))

theorem associator_associator_of_re_eq_zero (a b u : Tower R 3) (ha : re 3 a = 0)
    (hb : re 3 b = 0) :
    associator a (associator a u b) b =
      -(4 * (dot 3 a a * dot 3 b b - dot 3 a b ^ 2)) • u +
        (4 * (re 3 u * dot 3 a a * dot 3 b b + dot 3 a b * dot 3 u (a * b))) • 1 +
        (4 * (dot 3 b b * dot 3 u a - dot 3 a b * dot 3 u b)) • a +
        (4 * (dot 3 a a * dot 3 u b - dot 3 a b * dot 3 u a)) • b +
        (4 * (dot 3 u (a * b) + dot 3 a b * re 3 u)) • (a * b) := by
  obtain ⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ⟨⟨a4, a5⟩, ⟨a6, a7⟩⟩⟩ := a
  obtain ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩ := b
  obtain ⟨⟨⟨u0, u1⟩, ⟨u2, u3⟩⟩, ⟨⟨u4, u5⟩, ⟨u6, u7⟩⟩⟩ := u
  exact associator_associator_coords
    ![show R from a0, show R from a1, show R from a2, show R from a3, show R from a4,
      show R from a5, show R from a6, show R from a7]
    ![show R from b0, show R from b1, show R from b2, show R from b3, show R from b4,
      show R from b5, show R from b6, show R from b7]
    ![show R from u0, show R from u1, show R from u2, show R from u3, show R from u4,
      show R from u5, show R from u6, show R from u7] ha hb

theorem associator_sub_re_smul_one (a u b : Tower R 3) :
    associator (a - re 3 a • 1) u (b - re 3 b • 1) = associator a u b := by
  simp only [associator, sub_mul, mul_sub, smul_mul_assoc', mul_smul_comm', one_mul, mul_one]
  abel

end Coordinates

variable {K : Type*} [Field K] [StarRing K] [TrivialStar K]

theorem assocSpace_sub_re (a b : Tower K 3) :
    assocSpace K 3 (a - re 3 a • 1) (b - re 3 b • 1) = assocSpace K 3 a b := by
  ext u
  rw [mem_assocSpace_iff_associator, mem_assocSpace_iff_associator, associator_sub_re_smul_one]

theorem assocSpace_le_span (h2 : (2 : K) ≠ 0) {a b : Tower K 3} (ha : re 3 a = 0)
    (hb : re 3 b = 0) (hG : dot 3 a a * dot 3 b b - dot 3 a b ^ 2 ≠ 0) :
    assocSpace K 3 a b ≤ Submodule.span K (Set.range ![1, a, b, a * b]) := by
  intro u hu
  rw [mem_assocSpace_iff_associator] at hu
  have h := associator_associator_of_re_eq_zero a b u ha hb
  rw [hu] at h
  simp only [associator, mul_zero, zero_mul, sub_self] at h
  have hc : 4 * (dot 3 a a * dot 3 b b - dot 3 a b ^ 2) ≠ 0 :=
    mul_ne_zero (by rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2) hG
  have hsmul : (4 * (dot 3 a a * dot 3 b b - dot 3 a b ^ 2)) • u =
      (4 * (re 3 u * dot 3 a a * dot 3 b b + dot 3 a b * dot 3 u (a * b))) • 1 +
        (4 * (dot 3 b b * dot 3 u a - dot 3 a b * dot 3 u b)) • a +
        (4 * (dot 3 a a * dot 3 u b - dot 3 a b * dot 3 u a)) • b +
        (4 * (dot 3 u (a * b) + dot 3 a b * re 3 u)) • (a * b) := by
    linear_combination (norm := module) h
  have hu' : u = (4 * (dot 3 a a * dot 3 b b - dot 3 a b ^ 2))⁻¹ •
      ((4 * (dot 3 a a * dot 3 b b - dot 3 a b ^ 2)) • u) := by
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [hu', hsmul]
  refine Submodule.smul_mem _ _ (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, rfl⟩)

theorem finrank_assocSpace_le_four (h2 : (2 : K) ≠ 0) {a b : Tower K 3} (ha : re 3 a = 0)
    (hb : re 3 b = 0) (hG : dot 3 a a * dot 3 b b - dot 3 a b ^ 2 ≠ 0) :
    finrank K (assocSpace K 3 a b) ≤ 4 :=
  (Submodule.finrank_mono (assocSpace_le_span h2 ha hb hG)).trans
    ((finrank_range_le_card (R := K) _).trans_eq (by simp))

theorem finrank_ker_mulLeft_mk_le_four (h2 : (2 : K) ≠ 0) {a b : Tower K 3}
    (hN : dot 4 (mk a b) (mk a b) = 0) (ha : re 3 a ≠ 0)
    (hG : dot 3 (a - re 3 a • 1) (a - re 3 a • 1) * dot 3 (b - re 3 b • 1) (b - re 3 b • 1) -
      dot 3 (a - re 3 a • 1) (b - re 3 b • 1) ^ 2 ≠ 0) :
    finrank K (LinearMap.ker (mulLeft K 4 (mk a b))) ≤ 4 := by
  rw [finrank_ker_mulLeft_mk_eq_finrank_assocSpace h2 hN ha, ← assocSpace_sub_re]
  exact finrank_assocSpace_le_four h2 (re_sub_re_smul_one a) (re_sub_re_smul_one b) hG

end Tower

end CayleyDickson
