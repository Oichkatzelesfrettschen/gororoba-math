/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Error accounting for two shifted block counts -/

@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace GramLimit.Cells

/-- The upper shift gives a lower tail estimate. The lower shift pays
the extra dimension lost to compression. -/
def left (high q e : ℝ) := high - q - e
def right (low q e d : ℝ) := low + q + e + d

theorem enclose (p high low hi₁ lo₁ hi₃ lo₃ hi₄ lo₄ q e d w : ℝ)
    (direct : hi₁ - e ≤ p ∧ p ≤ lo₁ + e + d)
    (upperShift : hi₃ - q ≤ high ∧ high ≤ hi₁ + q)
    (lowerShift : lo₁ - q ≤ low ∧ low ≤ lo₃ + q)
    (outer : hi₄ - e - d ≤ hi₃ ∧ lo₃ ≤ lo₄ + e)
    (window : lo₄ - hi₄ ≤ w) :
    left high q e ≤ p ∧ p ≤ right low q e d ∧
      right low q e d - left high q e ≤ w + 4 * q + 4 * e + 2 * d := by
  unfold left right
  constructor
  · linarith
  constructor <;> linarith

/-- The mesh uses t = 2⁻ⁿ, shift t³ and reciprocal dimension t¹². -/
theorem budget (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1 / 2) :
    48 * t ^ 2 + 4 * (2 * t ^ 3 + 3 * t ^ 12 / 2) + 4 * t ^ 6 + 2 * (2 * t ^ 12) ≤ 64 * t ^ 2 := by
  have h : t ≤ 1 := by linarith
  have h₁ := pow_le_pow_of_le_one ht h (show 6 ≤ 12 by decide)
  have h₂ := pow_le_pow_of_le_one ht h (show 3 ≤ 6 by decide)
  nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg t)]

theorem limit {p : ℝ} {a b : ℕ → ℝ}
    (h : ∀ n ≥ 1, a n ≤ p ∧ p ≤ b n ∧ b n - a n ≤ 64 * ((1 / 2 : ℝ) ^ n) ^ 2) :
    Tendsto a atTop (𝓝 p) ∧ Tendsto b atTop (𝓝 p) := by
  have z : Tendsto (fun n : ℕ => 64 * ((1 / 2 : ℝ) ^ n) ^ 2) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)).pow 2).const_mul 64
  have t : Tendsto (fun _ : ℕ => p) atTop (𝓝 p) := tendsto_const_nhds
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using t.sub z) t ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      change p - 64 * ((1 / 2 : ℝ) ^ n) ^ 2 ≤ a n
      linarith [h n hn]
    · exact (eventually_ge_atTop 1).mono fun n hn => (h n hn).1
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      t (by simpa only [add_zero] using t.add z) ?_ ?_
    · exact (eventually_ge_atTop 1).mono fun n hn => (h n hn).2.1
    · filter_upwards [eventually_ge_atTop 1] with n hn
      change b n ≤ p + 64 * ((1 / 2 : ℝ) ^ n) ^ 2
      linarith [h n hn]

/-- The dimension m = 1/(4t⁸) spends 4t² on each compression error.
The mesh t⁷ spends t⁸ on each midpoint comparison. -/
theorem reduced_budget (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1 / 2) :
    41 * t ^ 2 + 4 * (2 * t ^ 3 + 3 * t ^ 8 / 2) + 4 * (4 * t ^ 2) +
      2 * (8 * t ^ 8) ≤ 64 * t ^ 2 := by
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hu 6) (sq_nonneg t)
  nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg t)]

theorem window_cost (t : ℝ) (ht : 0 ≤ t) :
    16 * (4 * t ^ 3) ^ (2 / 3 : ℝ) ≤ 41 * t ^ 2 := by
  apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ 4 * t ^ 3),
    show (2 / 3 : ℝ) * (↑(3 : ℕ) : ℝ) = 2 by norm_num, Real.rpow_two]
  nlinarith [show 0 ≤ t ^ 6 by positivity]

end GramLimit.Cells
