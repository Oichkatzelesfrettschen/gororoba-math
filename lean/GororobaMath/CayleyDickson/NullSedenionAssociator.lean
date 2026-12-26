/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.KernelSquareStar
public import GororobaMath.CayleyDickson.AssociatorSpace
public import GororobaMath.CayleyDickson.OctonionMoufangLoop

/-!
# The nullity of a null sedenion is the dimension of an octonion associator space

Convention: `Tower K k` is the Cayley-Dickson tower of `GororobaMath.CayleyDickson.Tower` over a
field `K` whose star is the identity, `L_x` is left multiplication by `x`, `[p, u, q]` is the
associator `(p u) q - p (u q)` and `assocSpace K 3 a b` is the octonion subspace on which
`[a, ·, b]` vanishes. For a sedenion `x = (a, b)` and `y = (c, d)`, the octonion identities
`a (a* c) = N(a) c` and `(c b*) b = N(b) c` give

    x (x* y) = N(x) y - ([a, d*, b], [b, c*, a]).

When `N(x) = 0`, the kernel `Y` of `L_x L_x*` is therefore the set of pairs `(c, d)` with
`[a, d*, b] = 0` and `[b, c*, a] = 0`. Since `u* = (2 re u) 1 - u` and `[p, 1, q] = 0`, the star
drops out of both conditions, and the octonion associator is alternating, so
`[b, c, a] = -[a, c, b]`: `Y` is `assocSpace K 3 a b × assocSpace K 3 a b` under the halves. With
`Tower.finrank_ker_mulLeft_comp_star`, this gives for a null sedenion with `re a ≠ 0`, over a field
with `2 ≠ 0`,

    dim ker L_x = dim assocSpace K 3 a b,

and for every null sedenion `dim ker L_x ≤ 2 dim assocSpace K 3 a b`, since `ker L_x ≤ Y`. Rows
A5-794 and A5-798 of gororoba-quantum record, as proved by hand, the nullity `4` on the generic row,
where the pure parts `a'`, `b'` and the pure part of `a' b'` are independent, and `6` on the row
where that pure part falls in the span of `a'` and `b'`; `NullSedenionRank.lean` proves the lower
bound `4`. When `re a ≠ 0` this module reduces both nullities to the dimension of
`assocSpace K 3 a b`, and bounds neither.

## Main results

* `Tower.mk_mul_star_mul_mk`: the closed form of `x (x* y)` on the two halves.
* `Tower.map_ker_mulLeft_comp_star_eq_prod`: `Y` is the square of the associator space.
* `Tower.finrank_ker_mulLeft_comp_star_mk`: `dim Y = 2 dim assocSpace K 3 a b` when `N(x) = 0`.
* `Tower.finrank_ker_mulLeft_mk_eq_finrank_assocSpace`: the nullity is `dim assocSpace K 3 a b`
  when `N(x) = 0`, `re a ≠ 0` and `2 ≠ 0`.
* `Tower.finrank_ker_mulLeft_mk_le_two_mul`: the nullity is at most `2 dim assocSpace K 3 a b`
  when `N(x) = 0`.
-/

@[expose] public section

open Module

namespace CayleyDickson

namespace Tower

variable {K : Type*} [Field K] [StarRing K] [TrivialStar K]

theorem mk_mul_star_mul_mk (a b c d : Tower K 3) :
    mk a b * (star (mk a b) * mk c d) =
      dot 4 (mk a b) (mk a b) • mk c d -
        mk (associator a (star d) b) (associator b (star c) a) := by
  have h1 := mul_star_mul_of_le_three (le_refl 3) a c
  have h2 := mul_star_mul_right_of_le_three (le_refl 3) b c
  have h3 := mul_star_mul_right_of_le_three (le_refl 3) a d
  have h4 := mul_star_mul_of_le_three (le_refl 3) b d
  rw [star_mk, mk_mul_mk, mk_mul_mk, dot_mk, smul_mk, mk_sub_mk, mk_inj]
  simp only [associator, star_add, star_mul, star_star, star_neg, mul_add, add_mul,
    mul_neg, neg_mul, sub_neg_eq_add, add_smul]
  constructor
  · linear_combination (norm := module) h1 + h2
  · linear_combination (norm := module) h3 + h4

theorem associator_star_middle (p u q : Tower K 3) :
    associator p (star u) q = -associator p u q := by
  rw [star_eq_smul_one_sub]
  simp only [associator, mul_sub, sub_mul, mul_smul_comm', smul_mul_assoc', mul_one, one_mul]
  abel

theorem associator_swap_outer (p u q : Tower K 3) : associator q u p = -associator p u q := by
  rw [associator_cyclic_of_le_three (le_refl 3) q u p]
  exact eq_neg_of_add_eq_zero_left (associator_add_swap_left_of_le_three (le_refl 3) u p q)

theorem mem_assocSpace_iff_associator {p q u : Tower K 3} :
    u ∈ assocSpace K 3 p q ↔ associator p u q = 0 := by
  rw [mem_assocSpace, associator, sub_eq_zero]

variable (K) in
/-- The halves of a sedenion as a linear equivalence. -/
def halvesLinearEquiv : Tower K 4 ≃ₗ[K] Tower K 3 × Tower K 3 where
  toFun x := (CayleyDickson.re x, CayleyDickson.im x)
  invFun p := mk p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The product of two submodules as the product of their types. -/
private def submoduleProdEquiv {M : Type*} [AddCommGroup M] [Module K M] (P Q : Submodule K M) :
    P.prod Q ≃ₗ[K] P × Q where
  toFun z := (⟨z.1.1, (Submodule.mem_prod.1 z.2).1⟩, ⟨z.1.2, (Submodule.mem_prod.1 z.2).2⟩)
  invFun w := ⟨(w.1.1, w.2.1), Submodule.mem_prod.2 ⟨w.1.2, w.2.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem map_ker_mulLeft_comp_star_eq_prod {a b : Tower K 3}
    (hN : dot 4 (mk a b) (mk a b) = 0) :
    (LinearMap.ker (mulLeft K 4 (mk a b) ∘ₗ mulLeft K 4 (star (mk a b)))).map
        (halvesLinearEquiv K : Tower K 4 →ₗ[K] Tower K 3 × Tower K 3) =
      (assocSpace K 3 a b).prod (assocSpace K 3 a b) := by
  ext ⟨c, d⟩
  rw [Submodule.mem_map_equiv, Submodule.mem_prod]
  change mk c d ∈ LinearMap.ker _ ↔ _
  rw [LinearMap.mem_ker, LinearMap.comp_apply, mulLeft_apply, mulLeft_apply, mk_mul_star_mul_mk,
    hN, zero_smul, zero_sub, neg_eq_zero, zero_eq_mk 3, mk_inj, associator_star_middle,
    associator_star_middle, neg_eq_zero, neg_eq_zero, associator_swap_outer a c b, neg_eq_zero,
    mem_assocSpace_iff_associator, mem_assocSpace_iff_associator]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

theorem finrank_ker_mulLeft_comp_star_mk {a b : Tower K 3} (hN : dot 4 (mk a b) (mk a b) = 0) :
    finrank K (LinearMap.ker (mulLeft K 4 (mk a b) ∘ₗ mulLeft K 4 (star (mk a b)))) =
      2 * finrank K (assocSpace K 3 a b) := by
  rw [← LinearEquiv.finrank_map_eq (halvesLinearEquiv K), map_ker_mulLeft_comp_star_eq_prod hN,
    LinearEquiv.finrank_eq (submoduleProdEquiv _ _), Module.finrank_prod, two_mul]

theorem finrank_ker_mulLeft_mk_eq_finrank_assocSpace (h2 : (2 : K) ≠ 0) {a b : Tower K 3}
    (hN : dot 4 (mk a b) (mk a b) = 0) (ha : re 3 a ≠ 0) :
    finrank K (LinearMap.ker (mulLeft K 4 (mk a b))) = finrank K (assocSpace K 3 a b) := by
  have h := finrank_ker_mulLeft_comp_star (k := 4) h2 (x := mk a b) (by rwa [re_mk])
  rw [finrank_ker_mulLeft_comp_star_mk hN] at h
  omega

theorem finrank_ker_mulLeft_mk_le_two_mul {a b : Tower K 3} (hN : dot 4 (mk a b) (mk a b) = 0) :
    finrank K (LinearMap.ker (mulLeft K 4 (mk a b))) ≤ 2 * finrank K (assocSpace K 3 a b) := by
  rw [← finrank_ker_mulLeft_comp_star_mk hN]
  refine Submodule.finrank_mono fun v hv => ?_
  rw [LinearMap.mem_ker, mulLeft_apply] at hv
  rw [LinearMap.mem_ker, LinearMap.comp_apply, mulLeft_apply, mulLeft_apply,
    star_mul_eq_smul_sub_mul, mul_sub, mul_smul_comm', hv, smul_zero, mul_zero, sub_zero]

end Tower

end CayleyDickson
