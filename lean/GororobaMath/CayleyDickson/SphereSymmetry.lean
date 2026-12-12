/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.SphereFormula

/-!
# Coordinate symmetries and sphere moments
-/

@[expose] public section

namespace GramLimit

variable {d : ℕ} {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
variable (E : A →L[ℝ] ℝ) (u : Fin d → A)

theorem odd_monomial (m : Fin d → ℕ) (i : Fin d) (hi : Odd (m i))
    (r : A →+* A) (inv : ∀ x, E (r x) = E x) (flip : r (u i) = -u i)
    (fix : ∀ j, j ≠ i → r (u j) = u j) :
    E (∏ j, u j ^ m j) = 0 := by
  have eq := inv (∏ j, u j ^ m j)
  rw [← Finset.mul_prod_erase _ (fun j => u j ^ m j) (Finset.mem_univ i),
    map_mul, map_pow, flip, hi.neg_pow, map_prod] at eq
  have restEq : (∏ j ∈ Finset.univ.erase i, r (u j ^ m j)) =
      ∏ j ∈ Finset.univ.erase i, u j ^ m j := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [map_pow, fix j (Finset.mem_erase.mp hj).1]
  rw [restEq, neg_mul, map_neg] at eq
  rw [← Finset.mul_prod_erase _ (fun j => u j ^ m j) (Finset.mem_univ i)]
  linarith

theorem rotates_of_symmetry
    (sym : ∀ i j, j ≠ i → ∀ t : ℝ, ∃ r : A →+* A,
      (∀ x, E (r x) = E x) ∧ r (u i) = rot (u i) (u j) t ∧
      r (u j) = rot (u j) (-u i) t ∧ ∀ l, l ≠ i → l ≠ j → r (u l) = u l)
    (b : Fin d → ℕ) : Rotates E u b := by
  intro i j hij t
  obtain ⟨r, inv, ri, rj, fix⟩ := sym i j hij t
  have hr : r (rest u b i j) = rest u b i j := by
    unfold rest
    rw [map_prod]
    refine Finset.prod_congr rfl fun l hl => ?_
    obtain ⟨lj, hl⟩ := Finset.mem_erase.mp hl
    rw [map_pow, fix l (Finset.mem_erase.mp hl).1 lj]
  simpa only [map_mul, map_pow, ri, rj, hr] using
    inv (u i ^ (2 * b i + 1) * u j ^ (2 * b j + 1) * rest u b i j)

end GramLimit
