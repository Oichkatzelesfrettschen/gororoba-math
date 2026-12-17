/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoHistory
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section
namespace GororobaMath.Cataldo

noncomputable def compactMoment (a : ℕ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, (n : ℝ) ^ k * a n * t ^ n

theorem summable_moment {a : ℕ → ℝ} {K : ℝ} (hK : ∀ n : ℕ, |a n| * (3 / 4 : ℝ) ^ n ≤ K)
    (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 3 / 4) :
    Summable fun n : ℕ => (n : ℝ) ^ k * a n * t ^ n := by
  have hr : ‖t / (3 / 4 : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg ht0 (by norm_num))]
    linarith
  refine Summable.of_norm_bounded
    ((summable_pow_mul_geometric_of_norm_lt_one k hr).mul_left K) fun n => ?_
  have ht_eq : t ^ n = (3 / 4 : ℝ) ^ n * (t / (3 / 4 : ℝ)) ^ n := by
    rw [← mul_pow]
    congr 1
    ring
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg ht0, ht_eq]
  have hre : (n : ℝ) ^ k * |a n| * ((3 / 4 : ℝ) ^ n * (t / (3 / 4 : ℝ)) ^ n) =
      (|a n| * (3 / 4 : ℝ) ^ n) * ((n : ℝ) ^ k * (t / (3 / 4 : ℝ)) ^ n) := by
    ring
  rw [hre]
  exact mul_le_mul_of_nonneg_right (hK n)
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) k)
      (pow_nonneg (div_nonneg ht0 (by norm_num)) n))

theorem hasDerivAt_moment {a : ℕ → ℝ} {K : ℝ} (hK : ∀ n : ℕ, |a n| * (3 / 4 : ℝ) ^ n ≤ K)
    (k : ℕ) {t : ℝ} (ht0 : 0 < t) (ht : t < 3 / 4) :
    HasDerivAt (compactMoment a k) (compactMoment a (k + 1) t / t) t := by
  let b : ℝ := (t + 3 / 4) / 2
  have hb0 : 0 < b := by unfold b; linarith
  have htb : t < b := by unfold b; linarith
  have hb : b < 3 / 4 := by unfold b; linarith
  have ht_mem : t ∈ Set.Ioo (t / 2) b := ⟨by linarith, htb⟩
  have hb_norm : ‖b / (3 / 4 : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hb0.le (by norm_num))]
    linarith
  have hu : Summable fun n : ℕ =>
      (K * (2 / t)) * ((n : ℝ) ^ (k + 1) * (b / (3 / 4 : ℝ)) ^ n) :=
    (summable_pow_mul_geometric_of_norm_lt_one (k + 1) hb_norm).mul_left (K * (2 / t))
  have hg : ∀ (n : ℕ) (y : ℝ), y ∈ Set.Ioo (t / 2) b →
      HasDerivAt (fun z : ℝ => (n : ℝ) ^ k * a n * z ^ n)
        ((n : ℝ) ^ (k + 1) * a n * y ^ n / y) y := by
    intro n y hy
    have hy0 : y ≠ 0 := by linarith [hy.1]
    have h1 : HasDerivAt (fun z : ℝ => (n : ℝ) ^ k * a n * z ^ n)
        ((n : ℝ) ^ k * a n * ((n : ℝ) * y ^ (n - 1))) y :=
      (hasDerivAt_pow n y).const_mul ((n : ℝ) ^ k * a n)
    convert! h1 using 1
    cases n with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel, pow_succ, pow_succ]
      field_simp [hy0]
  have hg' : ∀ (n : ℕ) (y : ℝ), y ∈ Set.Ioo (t / 2) b →
      ‖(n : ℝ) ^ (k + 1) * a n * y ^ n / y‖ ≤
        (K * (2 / t)) * ((n : ℝ) ^ (k + 1) * (b / (3 / 4 : ℝ)) ^ n) := by
    intro n y hy
    have hy0 : 0 < y := by linarith [hy.1]
    have hyb : y ≤ b := le_of_lt hy.2
    have hyinv : y⁻¹ ≤ 2 / t := by
      rw [le_div_iff₀ ht0]
      nlinarith [inv_mul_cancel₀ hy0.ne', inv_pos.mpr hy0, hy.1]
    calc
      ‖(n : ℝ) ^ (k + 1) * a n * y ^ n / y‖
          = (n : ℝ) ^ (k + 1) * |a n| * y ^ n * y⁻¹ := by
            rw [div_eq_mul_inv, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow,
              abs_inv, abs_of_nonneg (Nat.cast_nonneg n), abs_of_pos hy0]
      _ ≤ (n : ℝ) ^ (k + 1) * |a n| * b ^ n * (2 / t) := by
            gcongr
      _ = (|a n| * (3 / 4 : ℝ) ^ n) * (2 / t) *
            ((n : ℝ) ^ (k + 1) * (b / (3 / 4 : ℝ)) ^ n) := by
            have hb_eq : b ^ n = (3 / 4 : ℝ) ^ n * (b / (3 / 4 : ℝ)) ^ n := by
              rw [← mul_pow]
              congr 1
              ring
            rw [hb_eq]
            ring
      _ ≤ (K * (2 / t)) * ((n : ℝ) ^ (k + 1) * (b / (3 / 4 : ℝ)) ^ n) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hK n) (div_nonneg (by norm_num) ht0.le))
              (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) _)
                (pow_nonneg (div_nonneg hb0.le (by norm_num)) _))
  have hderiv :=
    hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg' ht_mem
      (summable_moment hK k ht0.le ht) ht_mem
  simp only [div_eq_mul_inv, tsum_mul_right] at hderiv
  rw [div_eq_mul_inv]
  exact hderiv

end GororobaMath.Cataldo
