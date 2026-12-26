/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.OctonionAssociatorSquare

/-!
# The octonion associator map on the row of nullity 6

Convention: `Tower K 3` is the octonion level of `GororobaMath.CayleyDickson.Tower` over a field
`K` whose star is the identity, `[a, u, b]` is the associator `(a u) b - a (u b)`, `T u = [a, u, b]`
and `assocSpace K 3 a b` is the kernel of `T`. By alternativity `1`, `a` and `b` lie in that
kernel. For pure `a` and `b` with `1`, `a`, `b` independent, the row of nullity `6` of rows
A5-794 and A5-798 of gororoba-quantum is the condition that the pure part of `a b` lies in the span
of `a` and `b`: `a b = l a + m b + r 1`. Expanding `a (a b) = (a a) b` and `(a b) b = a (b b)` and
comparing coefficients against `1`, `a`, `b` gives `m ^ 2 = -N(a)`, `l ^ 2 = -N(b)` and
`l m = -r`, and `re (a b) = -dot a b` for pure operands. Substituting `a b` and these relations
into the closed form `Tower.associator_associator_of_re_eq_zero`, its terms cancel in sum (no single
coefficient vanishes alone): `T ∘ T = 0` on that row, so the range of
`T` lies in its kernel and, by rank-nullity on the octonions, `dim assocSpace K 3 a b ≥ 4`. With
`Tower.finrank_ker_mulLeft_mk_eq_finrank_assocSpace` a null sedenion on that row with `re a ≠ 0` has
nullity at least `4`, when `2 ≠ 0`. With `G = N(a) N(b) - dot a b ^ 2`, the value `6`, the generic
row at `G = 0` and the operands with `re a = 0` (where an isotropic plane of pure parts gives
nullity `8`) are not proved here; `Tower.associator_associator_mem_span` records that at `G = 0`
the square of `T` lands in `span {1, a, b, a b}`.

## Main results

* `Tower.span_le_assocSpace`: `span {1, a, b} ≤ assocSpace K 3 a b`.
* `Tower.associator_associator_mem_span`: for pure `a`, `b` at `G = 0`,
  `T (T u) ∈ span {1, a, b, a b}`.
* `Tower.associator_associator_eq_zero_of_row`: `T ∘ T = 0` on the row of nullity 6.
* `Tower.four_le_finrank_assocSpace_of_row`: `dim assocSpace K 3 a b ≥ 4` on that row.
* `Tower.four_le_finrank_ker_mulLeft_of_row`: the nullity of a null sedenion on that row with
  `re a ≠ 0` and `2 ≠ 0` is at least `4`.
-/

@[expose] public section

open Module

namespace CayleyDickson

namespace Tower

variable {K : Type*} [Field K] [StarRing K] [TrivialStar K]

theorem one_mem_assocSpace (a b : Tower K 3) : 1 ∈ assocSpace K 3 a b := by
  rw [mem_assocSpace, mul_one, one_mul]

theorem left_mem_assocSpace (a b : Tower K 3) : a ∈ assocSpace K 3 a b := by
  rw [mem_assocSpace]
  exact (left_alternative_three a b).symm

theorem right_mem_assocSpace (a b : Tower K 3) : b ∈ assocSpace K 3 a b := by
  rw [mem_assocSpace]
  exact right_alternative_three b a

theorem span_le_assocSpace (a b : Tower K 3) :
    Submodule.span K (Set.range ![1, a, b]) ≤ assocSpace K 3 a b := by
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact one_mem_assocSpace a b
  · exact left_mem_assocSpace a b
  · exact right_mem_assocSpace a b

theorem associator_associator_mem_span (a b u : Tower K 3) (ha : re 3 a = 0) (hb : re 3 b = 0)
    (hG : dot 3 a a * dot 3 b b - dot 3 a b ^ 2 = 0) :
    associator a (associator a u b) b ∈ Submodule.span K (Set.range ![1, a, b, a * b]) := by
  rw [associator_associator_of_re_eq_zero a b u ha hb, hG, mul_zero, neg_zero, zero_smul,
    zero_add]
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, rfl⟩)

omit [TrivialStar K] in
private theorem coeffs_eq_zero {x y z : Tower K 3} (hind : LinearIndependent K ![x, y, z])
    {c0 c1 c2 : K} (h : c0 • x + c1 • y + c2 • z = 0) : c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  have := Fintype.linearIndependent_iff.1 hind ![c0, c1, c2] (by simpa [Fin.sum_univ_three] using h)
  exact ⟨this 0, this 1, this 2⟩

theorem associator_associator_eq_zero_of_row {a b : Tower K 3} (ha : re 3 a = 0)
    (hb : re 3 b = 0) (hind : LinearIndependent K ![1, a, b]) {l m : K}
    (hrow : a * b - re 3 (a * b) • 1 = l • a + m • b) (u : Tower K 3) :
    associator a (associator a u b) b = 0 := by
  set r := re 3 (a * b) with hr
  have hab : a * b = l • a + m • b + r • 1 := by rw [← hrow]; abel
  have hsa : a * a = (-dot 3 a a) • 1 := by
    rw [mul_self_eq_smul_sub, ha, mul_zero, zero_smul, zero_sub, neg_smul]
  have hsb : b * b = (-dot 3 b b) • 1 := by
    rw [mul_self_eq_smul_sub, hb, mul_zero, zero_smul, zero_sub, neg_smul]
  have h1 := left_alternative_three a b
  simp only [hab, hsa, mul_add, mul_smul_comm', smul_mul_assoc', mul_one, one_mul] at h1
  obtain ⟨-, e1, e2⟩ := coeffs_eq_zero hind (c0 := -(l * dot 3 a a) + m * r) (c1 := m * l + r)
    (c2 := m ^ 2 + dot 3 a a) (by linear_combination (norm := module) h1)
  have h2 := right_alternative_three b a
  simp only [hab, hsb, add_mul, smul_mul_assoc', mul_smul_comm', one_mul, mul_one] at h2
  obtain ⟨-, f1, -⟩ := coeffs_eq_zero hind (c0 := l * r - m * dot 3 b b) (c1 := l ^ 2 + dot 3 b b)
    (c2 := l * m + r) (by linear_combination (norm := module) h2)
  have hs : dot 3 a b = -r := by
    have h := re_mul_star a b
    rw [star_eq_smul_one_sub b, hb, mul_zero, zero_smul, zero_sub, mul_neg,
      show -(a * b) = (-1 : K) • (a * b) from (neg_one_smul K _).symm, ← dot_one_right,
      dot_smul_left, dot_one_right] at h
    rw [← h, hr]
    ring
  rw [associator_associator_of_re_eq_zero a b u ha hb, hab, dot_add_right, dot_add_right,
    dot_smul_right, dot_smul_right, dot_smul_right, dot_one_right, hs,
    show dot 3 a a = -m ^ 2 by linear_combination e2,
    show dot 3 b b = -l ^ 2 by linear_combination f1,
    show r = -(m * l) by linear_combination e1]
  module

theorem four_le_finrank_assocSpace_of_row {a b : Tower K 3} (ha : re 3 a = 0)
    (hb : re 3 b = 0) (hind : LinearIndependent K ![1, a, b]) {l m : K}
    (hrow : a * b - re 3 (a * b) • 1 = l • a + m • b) :
    4 ≤ finrank K (assocSpace K 3 a b) := by
  have hle : LinearMap.range (associatorMap K 3 a b) ≤ assocSpace K 3 a b := by
    rintro _ ⟨u, rfl⟩
    rw [mem_assocSpace_iff_associator]
    exact associator_associator_eq_zero_of_row ha hb hind hrow u
  have hrn := LinearMap.finrank_range_add_finrank_ker (associatorMap K 3 a b)
  rw [finrank_eq K 3] at hrn
  have hmono := Submodule.finrank_mono hle
  rw [assocSpace] at hmono ⊢
  norm_num at hrn
  omega

theorem four_le_finrank_ker_mulLeft_of_row (h2 : (2 : K) ≠ 0) {a b : Tower K 3}
    (hN : dot 4 (mk a b) (mk a b) = 0) (ha : re 3 a ≠ 0)
    (hind : LinearIndependent K ![1, a - re 3 a • 1, b - re 3 b • 1]) {l m : K}
    (hrow : (a - re 3 a • 1) * (b - re 3 b • 1) - re 3 ((a - re 3 a • 1) * (b - re 3 b • 1)) • 1 =
      l • (a - re 3 a • 1) + m • (b - re 3 b • 1)) :
    4 ≤ finrank K (LinearMap.ker (mulLeft K 4 (mk a b))) := by
  rw [finrank_ker_mulLeft_mk_eq_finrank_assocSpace h2 hN ha, ← assocSpace_sub_re]
  exact four_le_finrank_assocSpace_of_row (re_sub_re_smul_one a) (re_sub_re_smul_one b) hind hrow

end Tower

end CayleyDickson
