/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.SphereRotation

/-!
# The even moment recurrence and its solution

Count the total degree in pairs. Clear the sphere denominator before induction.
-/

@[expose] public section

namespace GramLimit

variable {d : ℕ}

def inc (b : Fin d → ℕ) (i : Fin d) (j : Fin d) : ℕ :=
  b j + if j = i then 1 else 0

theorem inc_sum (b : Fin d → ℕ) (i : Fin d) :
    ∑ j, inc b i j = (∑ j, b j) + 1 := by
  simp [inc, Finset.sum_add_distrib]

theorem inc_prod {R : Type*} [CommMonoid R] (f : Fin d → ℕ → R)
    (w : Fin d → ℕ → R)
    (h : ∀ j m, f j (m + 1) = f j m * w j m) (b : Fin d → ℕ) (i : Fin d) :
    ∏ j, f j (inc b i j) = (∏ j, f j (b j)) * w i (b i) := by
  have eq (j : Fin d) : f j (inc b i j) =
      f j (b j) * (if j = i then w i (b i) else 1) := by
    by_cases hj : j = i
    · subst j
      simp [inc, h]
    · simp [inc, hj]
  simp only [eq, Finset.prod_mul_distrib]
  simp

theorem multi_induction (P : (Fin d → ℕ) → Prop)
    (base : P (fun _ => 0)) (step : ∀ b i, P b → P (inc b i)) (b : Fin d → ℕ) : P b := by
  suffices ∀ k : ℕ, ∀ c : Fin d → ℕ, (∑ j, c j) = k → P c from this _ b rfl
  intro k
  induction k with
  | zero =>
    intro c hc
    have hz : c = fun _ => 0 := by
      funext i
      exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := c)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq hc)
    rwa [hz]
  | succ k ih =>
    intro c hc
    have hex : ∃ i, c i ≠ 0 := by
      by_contra! h
      simp [h] at hc
    obtain ⟨i, hi⟩ := hex
    let a := fun j => c j - if j = i then 1 else 0
    have eq : inc a i = c := by
      funext j
      by_cases e : j = i
      · subst j
        simp [inc, a, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi)]
      · simp [inc, a, e]
    rw [← eq] at hc ⊢
    rw [inc_sum] at hc
    exact step a i (ih a (Nat.succ.inj hc))

noncomputable def pairCount : ℕ → ℝ
  | 0 => 1
  | m + 1 => pairCount m * (2 * (m : ℝ) + 1)

noncomputable def sphereDen (d : ℕ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => sphereDen d m * (d + 2 * (m : ℝ))

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]

theorem even_monomial (E : A →L[ℝ] ℝ) (u : Fin d → A) (unit : ∑ j, u j ^ 2 = 1)
    (hr : ∀ b, Rotates E u b) (b : Fin d → ℕ) :
    sphereDen d (∑ j, b j) * E (∏ j, u j ^ (2 * b j)) =
      E 1 * ∏ j, pairCount (b j) := by
  induction b using multi_induction with
  | base => simp [sphereDen, pairCount]
  | step b i ih =>
    have hu := inc_prod (fun j m => u j ^ (2 * m)) (fun j _ => u j ^ 2)
      (fun j m => by rw [Nat.mul_add, Nat.mul_one, pow_add]) b i
    have hc := inc_prod (fun _ => pairCount) (fun _ m => 2 * (m : ℝ) + 1)
      (fun _ m => by rw [pairCount]) b i
    rw [inc_sum, sphereDen, hu, hc, mul_assoc, Nat.cast_sum,
      sphere_even E u b i unit (hr b), mul_left_comm, ih]
    ring

end GramLimit
