/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.AlbertAlgebra.Support.AlternativeRing
public import GororobaMath.CayleyDickson.OctonionAssociatorRows

/-!
# The octonion associator map vanishes on a zero-divisor pair's ideals

Convention: `Tower R 3` is the octonion level of `GororobaMath.CayleyDickson.Tower` over a
commutative ring `R` whose star is the identity, and `[x, u, z]` is the associator
`(x u) z - x (u z)`. For all octonions `x`, `v`, `z`,

    [x, x v, z] = [x, v, z] x,    [x, v, x z] = [x, v, z] x,
    [z, v x, x] = x [z, v, x],    [z x, v, x] = x [z, v, x],

The first is proved through its eight coordinate identities and `ring`. The third follows from
the first linearization identity of an alternative ring,
`TauCeti.AlternativeLaws.mul_associator_add_associator_mul_middle_eq_zero`, and the second and
fourth follow from the first and third by the skew symmetry of the associator. The first is the
mirror image of the third, and the library holds no mirrored linearization identity. When
`x y = 0` these give `[x, x v, y] = [x, v, x y] = 0` and `[x, v y, y] = [x y, v, y] = 0`. So the
map `u ↦ [x, u, y]` vanishes on the range of left multiplication by `x` and on the range of right
multiplication by `y`.

Pure `a`, `b` over a field, with `1`, `a`, `b` independent and `a b = l a + m b + r 1`, form the
row of nullity `6` of rows A5-794 and A5-798 of gororoba-quantum. Coefficient comparison there
gives `N(a) = -m ^ 2`, `N(b) = -l ^ 2` and `r = -m l` (`Tower.row_relations`). Then
`a' = a - m 1` and `b' = b - l 1` satisfy `a' b' = 0`, and the associator is unchanged when a
multiple of `1` is added to `a` or to `b`. Together these give
`span {1} ⊔ a' O ⊔ O b' ≤ assocSpace K 3 a b`. The first identity with `x = a`, `v = z = b` gives
`[a, a b, b] = 0`, so `span {1, a, b, a b} ≤ assocSpace K 3 a b` for all `a`, `b`; when those four
are independent the associator space has dimension at least `4`.

Over `F_7`, on 200 row pairs that `docs/archive/reviews/octonion-associator-kernel/checks.py`
samples, they had `dim (a' O + O b') = 5`, `dim (assocSpace K 3 a b) = 6`
and a range of `T u = [a, u, b]` of dimension `2`; over `F_2` the map `T` vanished on every sampled
row pair, while `dim (span {1} ⊔ a' O ⊔ O b')` stayed at most `5`. These are finite checks, not
proofs. The bound `6 ≤ finrank K (assocSpace K 3 a b)` would follow, when `2 ≠ 0`, from
`dim (span {1} ⊔ a' O ⊔ O b') ≥ 6`, which needs the rank of multiplication by a null octonion over
a general field and is not proved here; neither is the upper bound `4` at `G = 0`.

## Main results

* `Tower.associator_left_mul_middle_three`, `Tower.associator_left_mul_right_three`,
  `Tower.associator_right_mul_middle_three`, `Tower.associator_right_mul_left_three`: the four
  identities.
* `Tower.associator_left_mul_eq_zero_of_mul_eq_zero`,
  `Tower.associator_right_mul_eq_zero_of_mul_eq_zero`: for `x y = 0`, `[x, x v, y] = 0` and
  `[x, v y, y] = 0`.
* `Tower.row_relations`: `N(a) = -m ^ 2`, `N(b) = -l ^ 2` and `re (a b) = -m l` on the row of
  nullity `6`.
* `Tower.sub_smul_one_mul_sub_smul_one_eq_zero_of_row`: `(a - m 1) (b - l 1) = 0` there.
* `Tower.sup_le_assocSpace_of_row`: `span {1} ⊔ (a - m 1) O ⊔ O (b - l 1) ≤ assocSpace K 3 a b`.
* `Tower.mul_mem_assocSpace`, `Tower.span_four_le_assocSpace`: `span {1, a, b, a b}` lies in the
  associator space of `a` and `b`.
* `Tower.four_le_finrank_assocSpace`: its dimension is at least `4` when `1`, `a`, `b`, `a b` are
  independent.
-/

@[expose] public section

open Module

namespace CayleyDickson

namespace Tower

section Coordinates

variable {R : Type*} [CommRing R] [StarRing R] [TrivialStar R]

omit [CommRing R] [StarRing R] [TrivialStar R] in
theorem exists_octOfCoords (x : Tower R 3) : ∃ c : Fin 8 → R, octOfCoords c = x := by
  obtain ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩ := x
  exact ⟨![show R from x0, show R from x1, show R from x2, show R from x3, show R from x4,
    show R from x5, show R from x6, show R from x7], rfl⟩

set_option maxHeartbeats 400000 in
-- `ring` closes the eight coordinate identities in 291020 heartbeats (Lean 4.38.0-rc2).
set_option linter.unusedSimpArgs false in
-- The rfl lemmas `ofBase_mul`, `ofBase_add`, `ofBase_sub` and `ofBase_neg` move the level-0
-- arithmetic into `R`, and `linter.unusedSimpArgs` reports some of them as unused.
theorem associator_left_mul_middle_coords (x v z : Fin 8 → R) :
    associator (octOfCoords x) (octOfCoords x * octOfCoords v) (octOfCoords z) =
      associator (octOfCoords x) (octOfCoords v) (octOfCoords z) * octOfCoords x := by
  simp only [associator, octOfCoords, mk_mul_mk, star_mk, mk_sub_mk, mk_add_mk, neg_mk,
    ofBase_mul, ofBase_add, ofBase_sub, ofBase_neg, star_ofBase, mk_inj, ofBase_inj]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> ring

theorem associator_left_mul_middle_three (x v z : Tower R 3) :
    associator x (x * v) z = associator x v z * x := by
  obtain ⟨x, rfl⟩ := exists_octOfCoords x
  obtain ⟨v, rfl⟩ := exists_octOfCoords v
  obtain ⟨z, rfl⟩ := exists_octOfCoords z
  exact associator_left_mul_middle_coords x v z

theorem associator_left_mul_right_three (x v z : Tower R 3) :
    associator x v (x * z) = associator x v z * x := by
  rw [eq_neg_of_add_eq_zero_left (associator_add_swap_right_of_le_three le_rfl x v (x * z)),
    associator_left_mul_middle_three,
    eq_neg_of_add_eq_zero_left (associator_add_swap_right_of_le_three le_rfl x z v), neg_mul,
    neg_neg]

theorem alternativeLaws_three : TauCeti.AlternativeLaws (Tower R 3) :=
  TauCeti.alternativeLaws_iff.2 fun x y =>
    ⟨(left_alternative_three x y).symm, right_alternative_three x y⟩

omit [TrivialStar R] in
/-- The associator of this library agrees with Mathlib's `_root_.associator`, the one
`TauCeti.AlternativeLaws` states its identities for. -/
theorem associator_eq_root_associator (x y z : Tower R 3) :
    associator x y z = _root_.associator x y z := by
  simp only [associator, _root_.associator_apply]

theorem associator_right_mul_middle_three (x v z : Tower R 3) :
    associator z (v * x) x = x * associator z v x := by
  have hR := alternativeLaws_three (R := R)
  simp only [associator_eq_root_associator]
  rw [hR.associator_rev z (v * x) x, hR.associator_cyclic z v x]
  exact neg_eq_of_add_eq_zero_left (hR.mul_associator_add_associator_mul_middle_eq_zero x v z)

theorem associator_right_mul_left_three (x v z : Tower R 3) :
    associator (z * x) v x = x * associator z v x := by
  rw [eq_neg_of_add_eq_zero_left (associator_add_swap_left_of_le_three le_rfl (z * x) v x),
    associator_right_mul_middle_three,
    eq_neg_of_add_eq_zero_left (associator_add_swap_left_of_le_three le_rfl v z x), mul_neg,
    neg_neg]

theorem associator_left_mul_eq_zero_of_mul_eq_zero {x y : Tower R 3} (hxy : x * y = 0)
    (v : Tower R 3) : associator x (x * v) y = 0 := by
  rw [associator_left_mul_middle_three, ← associator_left_mul_right_three, hxy]
  simp only [associator, mul_zero, sub_self]

theorem associator_right_mul_eq_zero_of_mul_eq_zero {x y : Tower R 3} (hxy : x * y = 0)
    (v : Tower R 3) : associator x (v * y) y = 0 := by
  rw [associator_right_mul_middle_three, ← associator_right_mul_left_three, hxy]
  simp only [associator, zero_mul, sub_self]

theorem associator_sub_smul_one (a u b : Tower R 3) (c d : R) :
    associator (a - c • 1) u (b - d • 1) = associator a u b := by
  simp only [associator, sub_mul, mul_sub, smul_mul_assoc', mul_smul_comm', one_mul, mul_one]
  abel

end Coordinates

variable {K : Type*} [Field K] [StarRing K] [TrivialStar K]

omit [TrivialStar K] in
private theorem coeffs_eq_zero_three {x y z : Tower K 3} (hind : LinearIndependent K ![x, y, z])
    {c0 c1 c2 : K} (h : c0 • x + c1 • y + c2 • z = 0) : c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  have := Fintype.linearIndependent_iff.1 hind ![c0, c1, c2] (by simpa [Fin.sum_univ_three] using h)
  exact ⟨this 0, this 1, this 2⟩

theorem row_relations {a b : Tower K 3} (ha : re 3 a = 0) (hb : re 3 b = 0)
    (hind : LinearIndependent K ![1, a, b]) {l m : K}
    (hrow : a * b - re 3 (a * b) • 1 = l • a + m • b) :
    dot 3 a a = -m ^ 2 ∧ dot 3 b b = -l ^ 2 ∧ re 3 (a * b) = -(m * l) := by
  set r := re 3 (a * b)
  have hab : a * b = l • a + m • b + r • 1 := by rw [← hrow]; abel
  have hsa : a * a = (-dot 3 a a) • 1 := by
    rw [mul_self_eq_smul_sub, ha, mul_zero, zero_smul, zero_sub, neg_smul]
  have hsb : b * b = (-dot 3 b b) • 1 := by
    rw [mul_self_eq_smul_sub, hb, mul_zero, zero_smul, zero_sub, neg_smul]
  have h1 := left_alternative_three a b
  simp only [hab, hsa, mul_add, mul_smul_comm', smul_mul_assoc', mul_one, one_mul] at h1
  obtain ⟨-, e1, e2⟩ := coeffs_eq_zero_three hind (c0 := -(l * dot 3 a a) + m * r)
    (c1 := m * l + r) (c2 := m ^ 2 + dot 3 a a) (by linear_combination (norm := module) h1)
  have h2 := right_alternative_three b a
  simp only [hab, hsb, add_mul, smul_mul_assoc', mul_smul_comm', one_mul, mul_one] at h2
  obtain ⟨-, f1, -⟩ := coeffs_eq_zero_three hind (c0 := l * r - m * dot 3 b b)
    (c1 := l ^ 2 + dot 3 b b) (c2 := l * m + r) (by linear_combination (norm := module) h2)
  exact ⟨by linear_combination e2, by linear_combination f1, by linear_combination e1⟩

theorem sub_smul_one_mul_sub_smul_one_eq_zero_of_row {a b : Tower K 3} (ha : re 3 a = 0)
    (hb : re 3 b = 0) (hind : LinearIndependent K ![1, a, b]) {l m : K}
    (hrow : a * b - re 3 (a * b) • 1 = l • a + m • b) :
    (a - m • 1) * (b - l • 1) = 0 := by
  obtain ⟨-, -, hr⟩ := row_relations ha hb hind hrow
  have hab : a * b = l • a + m • b + (-(m * l)) • 1 := by rw [← hr, ← hrow]; abel
  simp only [sub_mul, mul_sub, smul_mul_assoc', mul_smul_comm', one_mul, mul_one]
  linear_combination (norm := module) hab

theorem sup_le_assocSpace_of_row {a b : Tower K 3} (ha : re 3 a = 0) (hb : re 3 b = 0)
    (hind : LinearIndependent K ![1, a, b]) {l m : K}
    (hrow : a * b - re 3 (a * b) • 1 = l • a + m • b) :
    Submodule.span K {(1 : Tower K 3)} ⊔ LinearMap.range (mulLeft K 3 (a - m • 1)) ⊔
        LinearMap.range (mulRight K 3 (b - l • 1)) ≤ assocSpace K 3 a b := by
  have hxy := sub_smul_one_mul_sub_smul_one_eq_zero_of_row ha hb hind hrow
  refine sup_le (sup_le ?_ ?_) ?_
  · exact (Submodule.span_singleton_le_iff_mem _ _).2 (one_mem_assocSpace a b)
  · rintro _ ⟨v, rfl⟩
    rw [mem_assocSpace_iff_associator, mulLeft_apply, ← associator_sub_smul_one a _ b m l]
    exact associator_left_mul_eq_zero_of_mul_eq_zero hxy v
  · rintro _ ⟨v, rfl⟩
    rw [mem_assocSpace_iff_associator, mulRight_apply, ← associator_sub_smul_one a _ b m l]
    exact associator_right_mul_eq_zero_of_mul_eq_zero hxy v

theorem mul_mem_assocSpace (a b : Tower K 3) : a * b ∈ assocSpace K 3 a b := by
  rw [mem_assocSpace_iff_associator, associator_left_mul_middle_three,
    associator_self_right_of_le_three le_rfl, zero_mul]

theorem span_four_le_assocSpace (a b : Tower K 3) :
    Submodule.span K (Set.range ![1, a, b, a * b]) ≤ assocSpace K 3 a b := by
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact one_mem_assocSpace a b
  · exact left_mem_assocSpace a b
  · exact right_mem_assocSpace a b
  · simpa using mul_mem_assocSpace a b

theorem four_le_finrank_assocSpace {a b : Tower K 3}
    (hind : LinearIndependent K ![1, a, b, a * b]) : 4 ≤ finrank K (assocSpace K 3 a b) := by
  have h := Submodule.finrank_mono (span_four_le_assocSpace a b)
  rw [finrank_span_eq_card hind, Fintype.card_fin] at h
  exact h

end Tower

end CayleyDickson
