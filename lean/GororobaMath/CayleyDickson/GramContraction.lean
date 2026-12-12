/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramWeights

/-!
# Wick contraction with order-sensitive tests

Choose the partner position of the first letter and sum its shared
label over the entire alphabet. Insertion preserves the relative order
of all other positions. Coincident labels retain their multiplicities.
-/

@[expose] public section

noncomputable section

namespace GramLimit

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem mark_ordered (p : α) (k : ℕ) (g f : List α → ℝ)
    (hg : ∀ v w, v.Perm w → g v = g w) :
    total (k + 1) (fun w => (w.count p : ℝ) * g (w.erase p) * f w) =
      ∑ i : Fin (k + 1), total k fun w => g w * f (w.insertIdx i p) := by
  induction k generalizing g f with
  | zero => simp [total, List.count_cons]
  | succ k ih =>
    have eq (q : α) (w : List α) :
        ((q :: w).count p : ℝ) * g ((q :: w).erase p) * f (q :: w) =
        (if q = p then (1 : ℝ) else 0) * (g w * f (q :: w)) +
          (w.count p : ℝ) * g (q :: w.erase p) * f (q :: w) := by
      by_cases h : q = p
      · subst q
        by_cases hp : p ∈ w
        · simp [← hg _ _ (List.perm_cons_erase hp), add_mul, add_comm]
        · simp [List.count_eq_zero_of_not_mem hp]
      · simp [h]
    have aux (q : α) := ih (fun w => g (q :: w)) (fun w => f (q :: w))
      (fun v w h => hg _ _ (h.cons q))
    rw [total, Fin.sum_univ_succ]
    simp only [eq, total_add, total_scale, Finset.sum_add_distrib, aux, Fin.val_zero,
      List.insertIdx_zero]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    congr 1
    rw [Finset.sum_comm]
    simp only [total, Fin.val_succ, List.insertIdx_succ_cons]

def contractions (α : Type*) [Fintype α] : ℕ → (List α → ℝ) → ℝ
  | 0, f => f []
  | k + 1, f => ∑ p, ∑ i : Fin (2 * k + 1),
    contractions α k fun w => f (p :: w.insertIdx i p)

theorem wick_expansion (k : ℕ) (f : List α → ℝ) :
    total (2 * k) (fun w => wick w * f w) = contractions α k f := by
  induction k generalizing f with
  | zero => simp [total, wick, gaussian, pairCount, contractions]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, total, contractions]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [wick_cons]
    rw [mark_ordered p _ wick (fun w => f (p :: w)) wick_perm]
    exact Finset.sum_congr rfl fun i _ => ih (fun w => f (p :: w.insertIdx i p))

end GramLimit

namespace CayleyDickson.Tower

open GramLimit

theorem mean_contractions {d n : ℕ} (e : BitVec n ≃ Fin d) (k : ℕ) :
    meanSum e k = (sphereDen d k)⁻¹ *
      ((∑ j, contractions (BitVec n) k (signedWalk false j j)) / 2 ^ n) := by
  simp only [mean_wick, traceSum, words_total, wick_expansion]

end CayleyDickson.Tower
