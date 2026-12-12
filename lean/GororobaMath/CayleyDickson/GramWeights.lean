/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramCounting
public import GororobaMath.CayleyDickson.GramVariance

/-!
# Gaussian and spherical trace sums

An even word of length twice k has radial denominator D(d,k).
The trace average preserves addition and scalar multiplication.
-/

@[expose] public section

open GramLimit

noncomputable section

namespace CayleyDickson.Tower

variable {n d : ℕ} (e : BitVec n ≃ Fin d)

theorem visits_count (w : List (BitVec n)) (p : BitVec n) :
    visits e w (e p) = w.count p := by
  induction w with
  | nil => simp [visits]
  | cons q w ih =>
    by_cases h : q = p
    · subst q
      simp [visits, inc, ih]
    · simp [visits, inc, ih, h, Ne.symm h]

theorem visits_sum (w : List (BitVec n)) : ∑ i, visits e w i = w.length := by
  induction w with
  | nil => simp [visits]
  | cons p w ih => rw [visits, inc_sum, ih, List.length_cons]

theorem weight_wick (w : List (BitVec n)) (k : ℕ) (h : w.length = 2 * k) :
    wordWeight (visits e w) = (sphereDen d k)⁻¹ * wick w := by
  have eq : wick w = ∏ i, gaussian (visits e w i) := by
    rw [← Equiv.prod_comp e]
    simp only [visits_count, wick]
  rw [eq, wordWeight]
  split
  · rename_i he
    have hl : ∑ i, visits e w i / 2 = k := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      rw [Finset.mul_sum, ← h, ← visits_sum e w]
      exact Finset.sum_congr rfl fun i _ => by have := he i; omega
    simp [gaussian, he, hl, div_eq_inv_mul]
  · rename_i he
    push Not at he
    obtain ⟨i, hi⟩ := he
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [gaussian, hi]), mul_zero]

theorem words_total (k : ℕ) (f : List (BitVec n) → ℝ) :
    words n k f = total (2 * k) f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, words, total, ih]

theorem trace_congr (k : ℕ) {f g : List (BitVec n) → ℝ}
    (h : ∀ v, v.length = 2 * k → f v = g v) : traceSum k f = traceSum k g := by
  simp only [traceSum, words_total]
  congr 1
  exact Finset.sum_congr rfl fun j _ => total_congr _ fun v hv => by rw [h v hv]

theorem trace_sub (k : ℕ) (f g : List (BitVec n) → ℝ) :
    traceSum k (fun v => f v - g v) = traceSum k f - traceSum k g := by
  have diff (l : ℕ) (a b : List (BitVec n) → ℝ) :
      total l (fun v => a v - b v) = total l a - total l b := by
    induction l generalizing a b with
    | zero => rfl
    | succ l ih => simp only [total, ih, Finset.sum_sub_distrib]
  simp only [traceSum, words_total, sub_mul, diff, Finset.sum_sub_distrib, sub_div]

theorem trace_upper (k : ℕ) (f : List (BitVec n) → ℝ) (B : ℝ)
    (h : ∀ j, total (2 * k) (fun v => f v * signedWalk false j j v) ≤ B) :
    traceSum k f ≤ B := by
  simp only [traceSum, words_total]
  rw [div_le_iff₀ (by positivity), mul_comm B]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_congr BitVec.equivFin.toEquiv,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] using
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)

theorem mean_wick (k : ℕ) :
    meanSum e k = (sphereDen d k)⁻¹ * traceSum (n := n) k wick := by
  rw [← traceSum_scale]
  exact trace_congr k fun v hv => weight_wick e v k hv

theorem double_wick (k : ℕ) :
    (traceSum k fun v => traceSum k fun w => wordWeight (visits e (v ++ w))) =
      (sphereDen d (k + k))⁻¹ * traceSum (n := n) k (fun v =>
        traceSum k fun w => wick (v ++ w)) := by
  rw [← traceSum_scale]
  refine trace_congr k fun v hv => ?_
  rw [← traceSum_scale]
  exact trace_congr k fun w hw => weight_wick e _ _ (by rw [List.length_append, hv, hw, mul_add])

end CayleyDickson.Tower
