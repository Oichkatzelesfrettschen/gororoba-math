/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.SphereFormula

/-!
# Sums over words with one distinguished occurrence

The sum over a fixed length includes every word, with repetitions.
Erasing a marked occurrence leaves the other letters in their original
order. For symmetric tests, erasing the first equal letter gives the same value.
-/

@[expose] public section

namespace GramLimit

noncomputable section

variable {α : Type*} [Fintype α]

def total : ℕ → (List α → ℝ) → ℝ
  | 0, f => f []
  | k + 1, f => ∑ p, total k fun w => f (p :: w)

theorem total_mono (k : ℕ) (f g : List α → ℝ)
    (h : ∀ w, w.length = k → f w ≤ g w) : total k f ≤ total k g := by
  induction k generalizing f g with
  | zero => exact h [] rfl
  | succ k ih =>
    rw [total, total]
    exact Finset.sum_le_sum fun p _ => ih _ _ fun w hw => h _ (by simp [hw])

theorem total_congr (k : ℕ) {f g : List α → ℝ}
    (h : ∀ w, w.length = k → f w = g w) : total k f = total k g :=
  le_antisymm (total_mono k _ _ fun w hw => (h w hw).le)
    (total_mono k _ _ fun w hw => (h w hw).ge)

theorem total_scale (k : ℕ) (c : ℝ) (f : List α → ℝ) :
    total k (fun w => c * f w) = c * total k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => simp only [total, ih, Finset.mul_sum]

theorem total_add (k : ℕ) (f g : List α → ℝ) :
    total k (fun w => f w + g w) = total k f + total k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih => simp only [total, ih, Finset.sum_add_distrib]

theorem total_sum {ι : Type*} [Fintype ι] (k : ℕ) (f : ι → List α → ℝ) :
    total k (fun w => ∑ p, f p w) = ∑ p, total k (f p) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [total, ih]
    rw [Finset.sum_comm]

theorem total_append (k l : ℕ) (f : List α → ℝ) :
    total k (fun v => total l fun w => f (v ++ w)) = total (k + l) f := by
  induction k generalizing f with
  | zero => simp [total]
  | succ k ih =>
    simp only [Nat.succ_add, total, List.cons_append]
    exact Finset.sum_congr rfl fun p _ => ih (fun v => f (p :: v))

variable [DecidableEq α]

theorem mark (p : α) (k : ℕ) (f : List α → ℝ)
    (hf : ∀ v w, v.Perm w → f v = f w) :
    total (k + 1) (fun w => (w.count p : ℝ) * f (w.erase p)) =
      (k + 1 : ℝ) * total k f := by
  induction k generalizing f with
  | zero =>
    simp [total, List.count_cons]
  | succ k ih =>
    have eq (q : α) (w : List α) :
        ((q :: w).count p : ℝ) * f ((q :: w).erase p) =
        (if q = p then (1 : ℝ) else 0) * f w +
          (w.count p : ℝ) * f (q :: w.erase p) := by
      by_cases h : q = p
      · subst q
        by_cases hp : p ∈ w
        · simp [← hf _ _ (List.perm_cons_erase hp), add_mul, add_comm]
        · simp [List.count_eq_zero_of_not_mem hp]
      · simp [h]
    rw [total]
    simp only [eq, total_add, total_scale, Finset.sum_add_distrib]
    have aux (q : α) := ih (fun w => f (q :: w)) (fun v w h => hf _ _ (h.cons q))
    simp only [aux, ← Finset.mul_sum]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [total, Nat.cast_succ]
    ring

def gaussian (m : ℕ) : ℝ := if m % 2 = 0 then pairCount (m / 2) else 0

theorem gaussian_step (m : ℕ) : gaussian (m + 1) = m * gaussian (m - 1) := by
  by_cases h : m % 2 = 0
  · simp only [gaussian, show (m + 1) % 2 ≠ 0 by omega, ↓reduceIte, mul_ite, mul_zero,
      right_eq_ite_iff, zero_eq_mul, Nat.cast_eq_zero]
    by_cases hz : m = 0
    · simp [hz]
    · simp [show (m - 1) % 2 ≠ 0 by omega]
  · have hm : (m : ℝ) = 2 * (((m - 1) / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show m = 2 * ((m - 1) / 2) + 1 by omega)
    simp only [gaussian, show (m + 1) % 2 = 0 by omega, show (m - 1) % 2 = 0 by omega,
      ↓reduceIte, show (m + 1) / 2 = (m - 1) / 2 + 1 by omega, pairCount]
    rw [hm, mul_comm]

theorem gaussian_nonneg (m : ℕ) : 0 ≤ gaussian m := by
  have hp (k : ℕ) : 0 ≤ pairCount k := by
    induction k with
    | zero => simp [pairCount]
    | succ k ih => rw [pairCount]; positivity
  unfold gaussian
  split
  · exact hp _
  · exact le_rfl

def wick (w : List α) := ∏ p, gaussian (w.count p)

theorem wick_nonneg (w : List α) : 0 ≤ wick w :=
  Finset.prod_nonneg fun _ _ => gaussian_nonneg _

theorem wick_perm (v w : List α) (h : v.Perm w) : wick v = wick w := by
  simp only [wick, h.count_eq]

theorem wick_cons (p : α) (w : List α) :
    wick (p :: w) = w.count p * wick (w.erase p) := by
  have eq (q : α) : gaussian ((p :: w).count q) =
      (if q = p then (w.count p : ℝ) else 1) * gaussian ((w.erase p).count q) := by
    by_cases h : q = p
    · subst q
      simp [gaussian_step]
    · simp [h, Ne.symm h]
  simp only [wick, eq, Finset.prod_mul_distrib]
  simp

theorem wick_total (k : ℕ) :
    total (2 * k) (wick (α := α)) = (Fintype.card α : ℝ) ^ k * pairCount k := by
  induction k with
  | zero => simp [total, wick, gaussian, pairCount]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, total]
    simp only [wick_cons, mark _ _ wick wick_perm, ih, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, pow_succ, pairCount]
    ring

end

end GramLimit
