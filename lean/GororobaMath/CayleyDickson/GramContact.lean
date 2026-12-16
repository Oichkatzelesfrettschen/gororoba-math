/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramQuadrature
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! # Positivity of the four lower weights from the first eight Gram moments -/

@[expose] public section
noncomputable section
open Finset
namespace GramLimit.Quadrature

/-- The moment functional applied to (r-X) times a squared monic cubic. -/
def form (r a b c : ℝ) :=
  (r - 1) * a^2 + (r - 2) * (2*a*b) + (2*r - 5) * (b^2 + 2*a*c) +
  (5*r - 2216/155) * (2*a + 2*b*c) +
  (r*(2216/155) - 87970/1953) * (c^2 + 2*b) +
  (r*(87970/1953) - 63332348/413385) * (2*c) +
  (r*(63332348/413385) - 5019681961/9035415)

theorem form22 (a b c : ℝ) : 0 < form 22 a b c := by
  have h : form 22 a b c =
      (21) * (a + (20/21) * b + (13/7) * c + (14834/3255)) ^ 2 +
      (419/21) * (b + (190614/64945) * c + (1741486/194835)) ^ 2 +
      (15970039657/634187925) * (c + (11001280574942/2028195036439)) ^ 2 +
      (290638593322426133319467/6627752827618546198575) := by
    unfold form
    ring
  rw [h]
  positivity

theorem form23 (a b c : ℝ) : 0 < form 23 a b c := by
  have h : form 23 a b c =
      (22) * (a + (21/22) * b + (41/22) * c + (1419/310)) ^ 2 +
      (461/22) * (b + (209943/71455) * c + (40314241/4501665)) ^ 2 +
      (18478502299/697758075) * (c + (12739887375262/2346769791973)) ^ 2 +
      (22310336801593834911597656/483134028157926606669075) := by
    unfold form
    ring
  rw [h]
  positivity

theorem form_pos (r a b c : ℝ) (lo : 22 ≤ r) (hi : r ≤ 23) :
    0 < form r a b c := by
  have h : form r a b c = (23-r) * form 22 a b c + (r-22) * form 23 a b c := by
    unfold form
    ring
  rw [h]
  rcases lo.eq_or_lt with e | e
  · rw [← e]
    linarith [form22 a b c]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hi) (form22 a b c).le)
    (mul_pos (sub_pos.mpr e) (form23 a b c))

variable {d : ℕ}

def moment (z w : Fin d → ℝ) (n : ℕ) := ∑ i, w i * z i ^ n

structure FirstEight (z w : Fin d → ℝ) : Prop where
  zero : moment z w 0 = 1
  one : moment z w 1 = 1
  two : moment z w 2 = 2
  three : moment z w 3 = 5
  four : moment z w 4 = 2216/155
  five : moment z w 5 = 87970/1953
  six : moment z w 6 = 63332348/413385
  seven : moment z w 7 = 5019681961/9035415

theorem form_sum (z w : Fin d → ℝ) (m : FirstEight z w) (r a b c : ℝ) :
    (∑ i, w i * (r-z i) * (a + b*z i + c*z i^2 + z i^3)^2) = form r a b c := by
  let s := fun n => r * moment z w n - moment z w (n+1)
  calc
    _ = s 0 * a^2 + s 1 * (2*a*b) + s 2 * (b^2 + 2*a*c) +
        s 3 * (2*a + 2*b*c) + s 4 * (c^2 + 2*b) + s 5 * (2*c) + s 6 := by
      simp only [s, moment, mul_sum, ← sum_sub_distrib, sum_mul, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [s, Nat.reduceAdd, m.zero, m.one, m.two, m.three, m.four, m.five, m.six,
        m.seven, form]
      ring

/-- Each test kills the other three low nodes and the high node. -/
theorem low_weight (z w : Fin d → ℝ) (m : FirstEight z w) (r : ℝ)
    (lo : 22 ≤ r) (hi : r ≤ 23) (i : Fin d) (below : z i < r)
    (u v t : ℝ) (other : ∀ j, j ≠ i → z j = r ∨ z j = u ∨ z j = v ∨ z j = t) :
    0 < w i := by
  have h := form_pos r (-(u*v*t)) (u*v + v*t + u*t) (-(u+v+t)) lo hi
  rw [← form_sum z w m, sum_eq_single i] at h
  · by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hn (sub_nonneg.mpr below.le)) (sq_nonneg _))) h
  · intro j _ hn
    rcases other j hn with e | e | e | e <;> rw [e] <;> ring
  · exact fun h => (h (mem_univ i)).elim

/-- The seventh-order witness forces positive mass at the unique high node. -/
theorem high_weight (z w : Fin d → ℝ) (m : FirstEight z w)
    (i : Fin d) (high : 4 < z i) (low : ∀ j, j ≠ i → z j ≤ 4 ∧ 0 ≤ w j) :
    0 < w i := by
  have h := form_sum z w m 4 0 2 (-3)
  have neg : form 4 0 2 (-3) < 0 := by norm_num [form]
  rw [← h] at neg
  by_contra! hn
  refine (not_lt_of_ge (sum_nonneg ?_)) neg
  intro j _
  apply mul_nonneg _ (sq_nonneg _)
  by_cases he : j = i
  · subst j
    exact mul_nonneg_of_nonpos_of_nonpos hn (sub_nonpos.mpr high.le)
  exact mul_nonneg (low j he).2 (sub_nonneg.mpr (low j he).1)

end GramLimit.Quadrature
