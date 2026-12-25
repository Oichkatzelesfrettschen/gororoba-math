/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.LevelFiveCriterion
public import GororobaMath.CayleyDickson.LevelFiveNormLaw

/-!
# Coordinate valuations of the four halves of a vanishing sedenion product

Convention: the product of `Tower K k` is the Cayley-Dickson product of
`GororobaMath.CayleyDickson.Tower`, `Tower.mk` builds a pair and `Tower.dot` is the trace form.
The field `K` is linearly ordered, its star is the identity, and the valuation `v` is monotone on
nonnegative elements (`Tower.ConvexVal`).

When `mk a b * mk c d = 0` for nonzero sedenions, the four octonion halves are pairwise orthogonal
and those of each factor have equal squared norm (`Tower.halves_of_mk_mul_mk_eq_zero`). Equal
squared norms bound each coordinate valuation of one half by one of the other. A vanishing trace
form is a vanishing sum of coordinate products, so the largest valuation of a product is attained
at two indices.

## Main results

* `Tower.pairVal_of_dot_eq_zero`: the condition on the coordinate valuations of two orthogonal
  elements.
* `Tower.val_halves_of_mk_mul_mk_eq_zero`: the conditions on the four halves of a vanishing product
  of nonzero sedenions. They are necessary and not sufficient: with `e i` the basis of the
  octonions, `(e 1, e 2)` and `(e 3, e 4)` satisfy them, and their product does not vanish.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

universe u w

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [StarRing K]
  {Γ : Type w} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Each nonzero product of the coordinate valuations of two orthogonal elements is at most the
product at another index. -/
theorem pairVal_of_dot_eq_zero {k : ℕ} {x y : Tower K k} (h : dot k x y = 0) (i : BitVec k)
    (hi : v ((basis K k).repr x i) * v ((basis K k).repr y i) ≠ 0) :
    ∃ j, j ≠ i ∧ v ((basis K k).repr x i) * v ((basis K k).repr y i) ≤
      v ((basis K k).repr x j) * v ((basis K k).repr y j) := by
  rw [dot_eq_sum_repr] at h
  simp only [← _root_.map_mul] at hi ⊢
  exact exists_ne_val_le_of_sum_eq_zero h hi

/-- **Coordinate valuations of a vanishing sedenion product.** For nonzero `mk a b` and `mk c d`
with product zero, the halves of each factor satisfy the condition of two orthogonal vectors of
equal norm, and each half of one factor satisfies the condition of orthogonality with each half of
the other. -/
theorem val_halves_of_mk_mul_mk_eq_zero [TrivialStar K] (hv : ConvexVal v) {a b c d : Tower K 3}
    (hu : (mk a b : Tower K 4) ≠ 0) (hw : (mk c d : Tower K 4) ≠ 0) (h : mk a b * mk c d = 0) :
    OrthoVal (fun i => v ((basis K 3).repr a i)) (fun i => v ((basis K 3).repr b i)) ∧
      OrthoVal (fun i => v ((basis K 3).repr c i)) (fun i => v ((basis K 3).repr d i)) ∧
      ∀ x ∈ ({a, b} : Set (Tower K 3)), ∀ y ∈ ({c, d} : Set (Tower K 3)), ∀ i,
        v ((basis K 3).repr x i) * v ((basis K 3).repr y i) ≠ 0 →
          ∃ j, j ≠ i ∧ v ((basis K 3).repr x i) * v ((basis K 3).repr y i) ≤
            v ((basis K 3).repr x j) * v ((basis K 3).repr y j) := by
  obtain ⟨-, ⟨hab, hac, had, hbc, hbd, hcd⟩, ⟨nab, -⟩, ncd, -⟩ :=
    halves_of_mk_mul_mk_eq_zero mul_self_nonneg hu hw h
  refine ⟨orthoVal_of_dot hv ⟨nab, hab⟩, orthoVal_of_dot hv ⟨ncd, hcd⟩, ?_⟩
  rintro x (rfl | rfl) y (rfl | rfl)
  exacts [pairVal_of_dot_eq_zero hac, pairVal_of_dot_eq_zero had, pairVal_of_dot_eq_zero hbc,
    pairVal_of_dot_eq_zero hbd]

end Tower

end CayleyDickson
