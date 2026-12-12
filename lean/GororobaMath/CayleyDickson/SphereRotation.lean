/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.Ring
public import GororobaMath.CayleyDickson.GramTail

/-!
# Even sphere moments from coordinate rotations

Take coordinates in a normed algebra of real functions and an invariant continuous
linear expectation. The rotations act on two coordinates and fix the others.
-/

@[expose] public section

namespace GramLimit

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]

noncomputable def rot (x y : A) (t : ℝ) := Real.cos t • x - Real.sin t • y

theorem rot_deriv (x y : A) : HasDerivAt (rot x y) (-y) 0 := by
  unfold rot
  simpa only [Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, one_smul, zero_sub] using!
    (((Real.hasDerivAt_cos 0).smul_const x).fun_sub ((Real.hasDerivAt_sin 0).smul_const y))

theorem rotate_pair (E : A →L[ℝ] ℝ) (x y z : A) (a b : ℕ)
    (h : ∀ t, E (rot x y t ^ (a + 1) * rot y (-x) t ^ (b + 1) * z) =
      E (x ^ (a + 1) * y ^ (b + 1) * z)) :
    (b + 1 : ℝ) * E (x ^ a * y ^ b * z * x ^ 2) =
    (a + 1 : ℝ) * E (x ^ a * y ^ b * z * y ^ 2) := by
  have hd := (((rot_deriv x y).fun_pow (a + 1)).fun_mul
    ((rot_deriv y (-x)).fun_pow (b + 1))).mul_const z
  have ht := E.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  have he : (fun t => E (rot x y t ^ (a + 1) * rot y (-x) t ^ (b + 1) * z)) =
      fun _ : ℝ => E (x ^ (a + 1) * y ^ (b + 1) * z) := funext h
  simp only [Function.comp_def, he] at ht
  simp only [rot, Real.cos_zero, Real.sin_zero, zero_smul,
    one_smul, sub_zero, neg_neg, Nat.add_sub_cancel] at ht
  have hz := ht.unique (hasDerivAt_const (0 : ℝ) _)
  apply sub_eq_zero.mp
  change (b + 1 : ℝ) • E _ - (a + 1 : ℝ) • E _ = 0
  rw [← map_smul, ← map_smul, ← map_sub]
  convert hz using 2
  simp only [Algebra.smul_def, map_add, map_one, map_natCast, Nat.cast_add, Nat.cast_one]
  ring

variable {d : ℕ}

noncomputable def rest (u : Fin d → A) (b : Fin d → ℕ) (i j : Fin d) :=
  ∏ l ∈ (Finset.univ.erase i).erase j, u l ^ (2 * b l)

/-- Rotation invariance for the coordinate tests needed at multi-index b. -/
def Rotates (E : A →L[ℝ] ℝ) (u : Fin d → A) (b : Fin d → ℕ) : Prop :=
  ∀ i j, j ≠ i → ∀ t,
    E (rot (u i) (u j) t ^ (2 * b i + 1) * rot (u j) (-u i) t ^ (2 * b j + 1) *
      rest u b i j) = E (u i ^ (2 * b i + 1) * u j ^ (2 * b j + 1) * rest u b i j)

theorem sphere_even (E : A →L[ℝ] ℝ) (u : Fin d → A) (b : Fin d → ℕ) (i : Fin d)
    (unit : ∑ j, u j ^ 2 = 1) (rotates : Rotates E u b) :
    (d + 2 * ∑ j, (b j : ℝ)) * E ((∏ j, u j ^ (2 * b j)) * u i ^ 2) =
      (2 * (b i : ℝ) + 1) * E (∏ j, u j ^ (2 * b j)) := by
  refine sphereStep i (fun j => b j) (fun j => E ((∏ l, u l ^ (2 * b l)) * u j ^ 2))
    _ ?_ ?_
  · rw [← map_sum, ← Finset.mul_sum, unit, mul_one]
  intro j hj
  have hp := rotate_pair E (u i) (u j) (rest u b i j) (2 * b i) (2 * b j) (rotates i j hj)
  have prod : u i ^ (2 * b i) * u j ^ (2 * b j) * rest u b i j =
      ∏ l, u l ^ (2 * b l) := by
    unfold rest
    rw [mul_assoc]
    rw [Finset.mul_prod_erase _ (fun l => u l ^ (2 * b l)) (Finset.mem_erase.mpr
      ⟨hj, Finset.mem_univ j⟩)]
    exact Finset.mul_prod_erase _ (fun l => u l ^ (2 * b l)) (Finset.mem_univ i)
  simpa only [prod, Nat.cast_mul, Nat.cast_ofNat] using hp

end GramLimit
