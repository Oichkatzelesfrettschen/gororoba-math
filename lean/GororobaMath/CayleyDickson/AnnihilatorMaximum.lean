/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.AnnihilatorBound

/-!
# Attainment of the real annihilator bound

The graph inclusion for (a, i a) raises nullity by at least the difference
of consecutive upper bounds. Equality propagates from level three.
-/

@[expose] public section

namespace CayleyDickson.Tower

open Module

/-- Each real level from the octonions onward has a nonzero maximizer
orthogonal to the distinguished complex line. -/
theorem exists_maximal_annihilator {j : ℕ} (hj : 2 ≤ j) :
    ∃ a : Tower ℝ (j + 1), a ≠ 0 ∧ dot (j + 1) a 1 = 0 ∧
      dot (j + 1) a (mk (0 : Tower ℝ j) 1) = 0 ∧
      finrank ℝ (LinearMap.ker (mulLeft ℝ (j + 1) a)) + 4 * (j + 1) =
        2 ^ (j + 1) + 4 := by
  induction j, hj using Nat.le_induction with
  | base =>
    let u : Tower ℝ 2 := mk (0 : Tower ℝ 1) 1
    have hu : u ≠ 0 := by
      intro h
      have e : (1 : Tower ℝ 1) = 0 := congrArg (imHalf ℝ 1) h
      have he := congrArg (re 1) e
      change (1 : ℝ) = 0 at he
      exact one_ne_zero he
    have ha : mk u 0 ≠ 0 := by
      exact fun h => hu (congrArg (reHalf ℝ 2) h)
    refine ⟨mk u 0, ha, ?_, ?_, ?_⟩
    · rw [dot_one_right, re_mk, ← dot_one_right]
      unfold u
      rw [dot_one_right, re_mk, ← dot_one_right, dot_zero_left]
    · rw [dot_mk, dot_zero_right, dot_zero_left, add_zero]
    · rw [finrank_ker_mulLeft_eq_zero_of_le_three (by decide) ha]
      decide
  | succ j hj ih =>
    obtain ⟨a, ha, h1, hi, hdim⟩ := ih
    let i : Tower ℝ (j + 1) := mk (0 : Tower ℝ j) 1
    have hb : mk a (i * a) ≠ 0 := by
      exact fun h => ha (congrArg (reHalf ℝ (j + 1)) h)
    refine ⟨_, hb, ?_, ?_, ?_⟩
    · rw [dot_one_right, re_mk, ← dot_one_right, h1]
    · have hs : star i = -i := by
        unfold i
        rw [star_mk, neg_mk, star_zero, neg_zero]
      rw [dot_mk, dot_zero_right, zero_add, dot_mul_left_of_star_eq_neg hs,
        mul_one, show dot (j + 1) a i = 0 from hi, neg_zero]
    · have lower := two_pow_sub_four_add_finrank_ker_le h1 hi
      have upper := finrank_ker_mulLeft_add_le (by omega) _ hb
      unfold i at upper ⊢
      rw [pow_succ 2 (j + 1)] at upper ⊢
      omega

/-- At zero the doubled kernel is the whole tower. The numerical
recursion for nonzero inputs would undercount it by four. -/
theorem zero_annihilator_gap {n : ℕ} (hn : 2 ≤ n) :
    2 ^ n - 4 + finrank ℝ (LinearMap.ker (mulLeft ℝ n 0)) + 4 =
      finrank ℝ (LinearMap.ker (mulLeft ℝ (n + 1) 0)) := by
  have full (k : ℕ) : LinearMap.ker (mulLeft ℝ k 0) = ⊤ := by
    apply top_unique
    intro x _
    change (0 : Tower ℝ k) * x = 0
    exact zero_mul x
  have h : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  rw [full, full, finrank_top, finrank_top, finrank_eq, finrank_eq, pow_succ]
  omega

end CayleyDickson.Tower
