/- SPDX-License-Identifier: Apache-2.0 -/
module
public import GororobaMath.CayleyDickson.GramClip

/-!
# Ordered sums for left multiplication

At level n + 3 the real operand has squared norm one. The Gram matrix
is the transpose of left multiplication times left multiplication in
the tower basis. The set s selects arbitrary eigenvalue indices.
Choosing indices of the largest values gives the descending partial
sum for any choice among equal values.
-/

@[expose] public section
open Finset Matrix CayleyDickson CayleyDickson.Tower
namespace GramClip

theorem cutoff (q j : ℕ) :
    model (q+j) (2^j) = (8 + 4 * q) * 2^j := by
  induction j with
  | zero => rw [pow_zero, Nat.add_zero, model_low _ (by norm_num)]
            norm_num
  | succ j ih =>
    rw [Nat.add_succ, model_high _ (le_self_pow₀ (by norm_num) (by omega)), pow_succ,
      mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0), ih]
    ring

theorem subset_bound (n : ℕ) (a : Tower ℝ (n + 3)) (ha : dot _ a a = 1)
    (s : Finset (BitVec (n + 3))) (t : ℝ) (ht : 0 ≤ t) :
    ∑ i ∈ s, (gram_isHermitian a).eigenvalues i ≤
      2^(n+3) - model n t + s.card * t := by
  let ev := (gram_isHermitian a).eigenvalues
  have hsum : ∑ i, ev i = 2 ^ (n+3) := by
    have h := (gram_isHermitian a).trace_eq_sum_eigenvalues
    rw [show (gram a).trace = 2 ^ (n+3) * dot _ a a from trace_transpose_mul_toMatrix_mulLeft a,
      ha, mul_one] at h
    simpa using h.symm
  have hh := all_levels n t ht a
  rw [ha, mul_one, mul_one] at hh
  change model n t ≤ ∑ i, min (ev i) t at hh
  have h : ∑ i ∈ s, (ev i - t) ≤ ∑ i, (ev i - min (ev i) t) := by
    apply le_trans (b := ∑ i ∈ s, (ev i - min (ev i) t))
    · exact sum_le_sum fun i _ => sub_le_sub_left (min_le_right _ _) _
    · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
        sub_nonneg.mpr (min_le_left _ _)
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, hsum] at h
  exact sub_le_iff_le_add.mp (h.trans (sub_le_sub_left hh _))

/-- The model lists four copies of each descending power of two, then
eight ones and zeros. Any selection satisfies the bound, including a
selection of the largest eigenvalues with ties broken arbitrarily. -/
theorem ordered (n : ℕ) (a : Tower ℝ (n + 3)) (ha : dot _ a a = 1)
    (s : Finset (BitVec (n + 3))) :
    let q := min n (s.card / 4)
    ∑ i ∈ s, (gram_isHermitian a).eigenvalues i ≤
      min (2^(n+3)) (2^(n+3) - 8 * 2^(n-q) + (s.card - 4*q : ℝ) * 2^(n-q)) := by
  intro q
  apply le_min
  · simpa [model_low n (by norm_num : (0:ℝ) ≤ 2)] using
      subset_bound n a ha s 0 le_rfl
  · have h := subset_bound n a ha s (2^(n-q)) (by positivity)
    have hc := cutoff q (n-q)
    rw [Nat.add_sub_of_le (min_le_left n (s.card / 4))] at hc
    rw [hc] at h
    convert h using 1
    ring

end GramClip
