/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.LevelFiveCriterion
public import GororobaMath.CayleyDickson.LevelFiveNormLaw

/-!
# Coordinate valuations of the four halves of a vanishing sedenion product

Convention: the product of `Tower K k` is the Cayley-Dickson product of
`GororobaMath.CayleyDickson.Tower`, `(a, b) (c, d) = (a c - star d b, d a + b star c)`,
`Tower.mk` builds a pair, `Tower.dot` is the trace form, and `Tower.basis K k` is the basis of
units indexed by `BitVec k`, the index `0` for the unit `1`. The valuation `v` is multiplicative,
so the additive valuation of the literature is `-log v` and a minimum there is a maximum here.

When `mk a b * mk c d = 0` for nonzero sedenions over a field with nonnegative squares and trivial
star, the four octonion halves are imaginary and pairwise orthogonal, and those of each factor have
equal nonzero squared norm (`Tower.halves_of_mk_mul_mk_eq_zero`). For a convex valuation, equal
squared norms bound each coordinate valuation of one half by one of the other. A vanishing trace
form is a vanishing sum of coordinate products, so the largest valuation of a product is zero or
attained at two indices.

## Main results

* `Tower.exists_ne_val_mul_le_of_dot_eq_zero`: the condition on the coordinate valuations of two
  orthogonal elements, at every level and over every commutative ring.
* `Tower.val_halves_of_mk_mul_mk_eq_zero`: the conditions on the four halves of a vanishing product
  of nonzero sedenions. They are necessary and not sufficient: with `e i` the basis of the
  octonions, `(e 1, e 2)` and `(e 3, e 4)` satisfy them, and their product does not vanish.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

universe u w

variable {Γ : Type w} [LinearOrderedCommGroupWithZero Γ]

/-- Each nonzero product of the coordinate valuations of two orthogonal elements is at most the
product at another index. -/
theorem exists_ne_val_mul_le_of_dot_eq_zero {R : Type u} [CommRing R] [StarRing R]
    {v : Valuation R Γ} {k : ℕ} {x y : Tower R k} (h : dot k x y = 0) (i : BitVec k)
    (hi : v ((basis R k).repr x i) * v ((basis R k).repr y i) ≠ 0) :
    ∃ j, j ≠ i ∧ v ((basis R k).repr x i) * v ((basis R k).repr y i) ≤
      v ((basis R k).repr x j) * v ((basis R k).repr y j) := by
  rw [dot_eq_sum_repr] at h
  simp only [← _root_.map_mul] at hi ⊢
  exact exists_ne_val_le_of_sum_eq_zero h hi

/-- **Coordinate valuations of a vanishing sedenion product.** For nonzero `mk a b` and `mk c d`
with product zero, the real coordinates of the four halves vanish, `a` and `c` have a nonzero
coordinate, the halves of each factor satisfy the condition of two orthogonal vectors of equal
norm (`OrthoVal`), and for each half of one factor with each half of the other no product of
coordinate valuations exceeds all others. The halves `b` and `d` have a nonzero coordinate too, by
`OrthoVal`. -/
theorem val_halves_of_mk_mul_mk_eq_zero {K : Type u} [Field K] [StarRing K] [TrivialStar K]
    [PartialOrder K] [IsOrderedAddMonoid K] {v : Valuation K Γ} (hsq : ∀ x : K, 0 ≤ x * x)
    (hv : ConvexVal v) {a b c d : Tower K 3} (hu : (mk a b : Tower K 4) ≠ 0)
    (hw : (mk c d : Tower K 4) ≠ 0) (h : mk a b * mk c d = 0) :
    (∀ x ∈ ({a, b, c, d} : Set (Tower K 3)), v ((basis K 3).repr x 0#3) = 0) ∧
      ((∃ i, v ((basis K 3).repr a i) ≠ 0) ∧ ∃ i, v ((basis K 3).repr c i) ≠ 0) ∧
      OrthoVal (fun i => v ((basis K 3).repr a i)) (fun i => v ((basis K 3).repr b i)) ∧
      OrthoVal (fun i => v ((basis K 3).repr c i)) (fun i => v ((basis K 3).repr d i)) ∧
      ∀ x ∈ ({a, b} : Set (Tower K 3)), ∀ y ∈ ({c, d} : Set (Tower K 3)), ∀ i,
        v ((basis K 3).repr x i) * v ((basis K 3).repr y i) ≠ 0 →
          ∃ j, j ≠ i ∧ v ((basis K 3).repr x i) * v ((basis K 3).repr y i) ≤
            v ((basis K 3).repr x j) * v ((basis K 3).repr y j) := by
  obtain ⟨⟨ra, rb, rc, rd⟩, ⟨hab, hac, had, hbc, hbd, hcd⟩, ⟨nab, na⟩, ncd, nc⟩ :=
    halves_of_mk_mul_mk_eq_zero hsq hu hw h
  have hne : ∀ x : Tower K 3, dot 3 x x ≠ 0 → ∃ i, v ((basis K 3).repr x i) ≠ 0 := fun x hx => by
    by_contra! hcon
    exact hx (by simp only [dot_eq_sum_repr, v.zero_iff.1 (hcon _), mul_zero,
      Finset.sum_const_zero])
  have ho : ∀ x y : Tower K 3, dot 3 x x = dot 3 y y → dot 3 x y = 0 →
      OrthoVal (fun i => v ((basis K 3).repr x i)) fun i => v ((basis K 3).repr y i) :=
    fun x y h1 h2 => by
      rw [dot_eq_sum_repr, dot_eq_sum_repr] at h1
      exact ⟨exists_val_le_of_sum_sq_eq hsq hv h1, exists_val_le_of_sum_sq_eq hsq hv h1.symm,
        exists_ne_val_mul_le_of_dot_eq_zero h2⟩
  refine ⟨?_, ⟨hne a na, hne c nc⟩, ho a b nab hab, ho c d ncd hcd, ?_⟩
  · rintro x (rfl | rfl | rfl | rfl)
    all_goals rwa [← re_eq_repr_zero, v.zero_iff]
  · rintro x (rfl | rfl) y (rfl | rfl)
    exacts [exists_ne_val_mul_le_of_dot_eq_zero hac, exists_ne_val_mul_le_of_dot_eq_zero had,
      exists_ne_val_mul_le_of_dot_eq_zero hbc, exists_ne_val_mul_le_of_dot_eq_zero hbd]

end Tower

end CayleyDickson
