/- SPDX-License-Identifier: Apache-2.0 -/
module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! # Majorization of ordered quartet lists

Level n has dimension 8 · 2^n. Extend spectra by zeros. The compression
bound, base case, ordering, nonnegativity, compulsory one and trace
are inputs. The singleton model checks consistency independently of
realizability by multiplication operators. -/

@[expose] public section

namespace GramPrefix
open Finset
noncomputable section

def pref (x : ℕ → ℝ) (k : ℕ) := ∑ i ∈ range k, x i

def target (n i : ℕ) : ℝ :=
  if i < n then 2 ^ (n - i) else if i ≤ n + 1 then 1 else 0

theorem shift (n i : ℕ) : target (n + 1) (i + 1) = target n i := by
  simp [target]

theorem mass (n : ℕ) : pref (target n) n = 2 * 2 ^ n - 2 := by
  induction n with
  | zero => simp [pref]
  | succ n ih =>
    unfold pref at *
    rw [sum_range_succ', show target (n + 1) 0 = 2 ^ (n + 1) by simp [target]]
    simp_rw [shift]
    rw [ih, pow_succ]
    ring

theorem full (n k : ℕ) (hk : n + 2 ≤ k) : pref (target n) k = 2 * 2 ^ n := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h := mass n
    unfold pref at *
    rw [sum_range_succ, sum_range_succ, h]
    simp only [target, lt_self_iff_false, ↓reduceIte, le_add_iff_nonneg_right, zero_le,
      add_lt_iff_neg_left, not_lt_zero, Std.le_refl]
    ring
  | succ k hk ih =>
    unfold pref at *
    rw [sum_range_succ, ih, show target n k = 0 by simp [target, show ¬ k < n by omega,
      show ¬ k ≤ n + 1 by omega], add_zero]

theorem twice (n k : ℕ) (hk : k ≤ n + 1) :
    pref (target (n + 1)) k = 2 * pref (target n) k := by
  unfold pref
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  obtain h' | rfl := lt_or_eq_of_le (show i ≤ n by omega)
  · simp only [target, ite_eq_left h', ite_eq_left (show i < n + 1 by omega),
      show n + 1-i = (n - i) + 1 by omega, pow_succ, mul_comm]
  · simp [target]

theorem target_nonneg (n i : ℕ) : 0 ≤ target n i := by
  unfold target
  split_ifs <;> positivity

theorem target_desc (n : ℕ) : Antitone (target n) := by
  apply antitone_nat_of_succ_le
  intro i
  unfold target
  split_ifs with h g h' g' <;> try omega
  all_goals first
    | exact pow_le_pow_right₀ (by norm_num) (by omega)
    | exact one_le_pow₀ (by norm_num)
    | norm_num


theorem target_trace (n k : ℕ) : pref (target n) k ≤ 2 * 2 ^ n := by
  rw [← full n (max (n + 2) k) (le_max_left _ _)]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (le_max_right _ _))
    (fun i _ _ => target_nonneg n i)

/-- The singleton family realizes the induction inputs at every level. -/
theorem model : ∃ X : ℕ → (ℕ → ℝ) → Prop,
    (∀ n, X n (target n)) ∧
    (∀ x, X 0 x → ∀ k, pref x k ≤ pref (target 0) k) ∧
    (∀ n x, X n x → Antitone x) ∧
    (∀ n x, X n x → ∀ i, 0 ≤ x i) ∧
    (∀ n x, X n x → ∃ i, x i = 1) ∧
    (∀ n x, X n x → ∀ k, pref x k ≤ 2 * 2 ^ n) ∧
    (∀ n k b, k ≤ n + 1 → (∀ x, X n x → pref x k ≤ b) →
      ∀ y, X (n + 1) y → pref y k ≤ 2 * b) := by
  refine ⟨fun n x => x = target n, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ rfl _
    exact le_rfl
  · rintro n _ rfl
    exact target_desc n
  · rintro n _ rfl
    exact target_nonneg n
  · rintro n _ rfl
    exact ⟨n, by simp [target]⟩
  · rintro n _ rfl
    exact target_trace n
  · rintro n k b hk hb _ rfl
    rw [twice n k hk]
    exact mul_le_mul_of_nonneg_left (hb _ rfl) (by norm_num)

theorem majorization (X : ℕ → (ℕ → ℝ) → Prop)
    (base : ∀ x, X 0 x → ∀ k, pref x k ≤ pref (target 0) k)
    (desc : ∀ n x, X n x → Antitone x)
    (pos : ∀ n x, X n x → ∀ i, 0 ≤ x i)
    (fixed : ∀ n x, X n x → ∃ i, x i = 1)
    (trace : ∀ n x, X n x → ∀ k, pref x k ≤ 2 * 2 ^ n)
    (compression : ∀ n k b, k ≤ n + 1 → (∀ x, X n x → pref x k ≤ b) →
      ∀ y, X (n + 1) y → pref y k ≤ 2 * b) :
    ∀ n x, X n x → ∀ k, pref x k ≤ pref (target n) k := by
  intro n
  induction n with
  | zero => exact base
  | succ n ih =>
    intro x hx k
    have early (j : ℕ) (hj : j ≤ n + 1) : pref x j ≤ pref (target (n + 1)) j := by
      rw [twice n j hj]
      exact compression n j _ hj (fun y hy => ih y hy j) x hx
    by_cases h : k ≤ n + 1
    · exact early k h
    by_cases he : k = n + 2
    · subst k
      have prior := early (n + 1) le_rfl
      rw [mass] at prior
      have next (y : ℕ → ℝ) (i : ℕ) : pref y (i + 1) = pref y i + y i := sum_range_succ _ _
      rw [next, next (target _), mass, show target (n + 1) (n + 1) = 1 by simp [target]]
      obtain ⟨i, hi⟩ := fixed _ _ hx
      rcases le_or_gt i (n + 1) with hl | hl
      · linarith [desc _ _ hx hl]
      · have hm : pref x (n + 2) ≤ pref x i :=
          sum_le_sum_of_subset_of_nonneg (range_mono hl) (fun j _ _ => pos _ _ hx j)
        have ht := trace _ _ hx (i + 1)
        rw [next] at ht
        rw [next] at hm
        linarith
    rw [full _ _ (by omega)]
    exact trace _ _ hx k

theorem deficit (x b : ℕ → ℝ) (desc : Antitone x)
    (major : ∀ j, pref x j ≤ pref b j) (k : ℕ) :
    pref (fun i => x i ^ 2) k + pref (fun i => (b i - x i) ^ 2) k +
      2 * x k * (pref b k - pref x k) ≤ pref (fun i => b i ^ 2) k := by
  unfold pref at *
  induction k with
  | zero => simp
  | succ k ih =>
    have h := mul_nonneg (sub_nonneg.mpr (desc (Nat.le_succ k)))
      (sub_nonneg.mpr (major (k + 1)))
    simp only [sum_range_succ] at h ⊢
    linarith

theorem square_mass (n k : ℕ) (hk : n + 2 ≤ k) :
    12 * (4 * pref (fun i => target n i ^ 2) k) = (8 * 2 ^ n)^2 + 32 := by
  unfold pref
  induction n generalizing k with
  | zero =>
    induction k, hk using Nat.le_induction with
    | base =>
      rw [sum_range_succ, sum_range_succ]
      norm_num [target]
    | succ k hk ih =>
      rw [sum_range_succ, show target 0 k = 0 by simp [target, show ¬ k ≤ 1 by omega]]
      simpa using ih
  | succ n ih =>
    obtain _ | k := k
    · omega
    rw [sum_range_succ', show target (n + 1) 0 = 2 ^ (n + 1) by simp [target]]
    simp_rw [shift, pow_succ (2 : ℝ) n]
    linarith [ih k (by omega)]

theorem sharp (n k : ℕ) (hk : n + 2 ≤ k) (x : ℕ → ℝ) (desc : Antitone x)
    (pos : ∀ i, 0 ≤ x i) (major : ∀ j, pref x j ≤ pref (target n) j) :
    12 * (4 * pref (fun i => x i ^ 2) k) ≤ (8 * 2 ^ n)^2 + 32 ∧
    (12 * (4 * pref (fun i => x i ^ 2) k) = (8 * 2 ^ n)^2 + 32 ↔
      ∀ i < k, x i = target n i) := by
  rw [← square_mass n k hk]
  have hh := deficit _ _ desc major k
  have hp := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (pos k))
    (sub_nonneg.mpr (major k))
  have hz : 0 ≤ pref (fun i => (target n i - x i)^2) k :=
    sum_nonneg (fun _ _ => sq_nonneg _)
  refine ⟨by linarith, fun he i hi => ?_, fun he => ?_⟩
  · have hl : (target n i - x i)^2 ≤ pref (fun j => (target n j - x j)^2) k :=
      single_le_sum (f := fun j => (target n j - x j)^2)
        (fun _ _ => sq_nonneg _) (mem_range.mpr hi)
    nlinarith
  · have h : pref (fun i => x i ^ 2) k = pref (fun i => target n i ^ 2) k :=
      sum_congr rfl fun i hi => congrArg (· ^ 2) (he i (mem_range.mp hi))
    rw [h]

theorem doubling (d : ℝ) : ((2 * d)^2 + 32) / 12 = 4 * ((d^2 + 32) / 12) - 8 := by ring

end
end GramPrefix
