/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramCounting
public import GororobaMath.CayleyDickson.GramCrossing

/-!
# A common letter in two closed words

The excess over independent Gaussian weights vanishes for disjoint
alphabets. Mark one occurrence in each word. Closure determines the
erased letter from the remaining letters of the first word.
-/

@[expose] public section

open GramLimit

namespace GramLimit

theorem gaussian_mul (m n : ℕ) : gaussian m * gaussian n ≤ gaussian (m + n) := by
  by_cases hm : m % 2 = 0
  · by_cases hn : n % 2 = 0
    · have hp (a b : ℕ) : pairCount a * pairCount b ≤ pairCount (a + b) := by
        have pos (k : ℕ) : 0 ≤ pairCount k := by
          induction k with
          | zero => simp [pairCount]
          | succ k ih => rw [pairCount]; positivity
        induction b with
        | zero => simp [pairCount]
        | succ b ih =>
          rw [Nat.add_succ, pairCount, ← mul_assoc]
          refine mul_le_mul ih ?_ (by positivity) (pos _)
          change (2 : ℝ) * b + 1 ≤ 2 * ((a + b : ℕ) : ℝ) + 1
          push_cast
          linarith
      simpa only [gaussian, hm, hn, show (m + n) % 2 = 0 by omega, ↓reduceIte,
        show (m + n) / 2 = m / 2 + n / 2 by omega] using hp (m / 2) (n / 2)
    · rw [show gaussian n = 0 by simp [gaussian, hn], mul_zero]
      exact gaussian_nonneg _
  · rw [show gaussian m = 0 by simp [gaussian, hm], zero_mul]
    exact gaussian_nonneg _

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem wick_mul (v w : List α) : wick v * wick w ≤ wick (v ++ w) := by
  unfold wick
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (gaussian_nonneg _) (gaussian_nonneg _))
    fun p _ => ?_
  rw [List.count_append]
  exact gaussian_mul _ _

theorem wick_separate (v w : List α) (h : ∀ p, p ∈ v → p ∉ w) :
    wick (v ++ w) = wick v * wick w := by
  unfold wick
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  have hz : gaussian 0 = 1 := by simp [gaussian, pairCount]
  rw [List.count_append]
  by_cases hp : p ∈ v
  · simp [List.count_eq_zero_of_not_mem (h p hp), hz]
  · simp [List.count_eq_zero_of_not_mem hp, hz]

theorem wick_marked (v w : List α) (p : α) (hv : p ∈ v) (hw : p ∈ w) :
    wick (v ++ w) ≤ (v.count p : ℝ) *
      (w.count p * wick (v.erase p ++ w.erase p)) := by
  have hp : (v ++ w).Perm (p :: p :: (v.erase p ++ w.erase p)) :=
    ((List.perm_cons_erase hv).append (List.perm_cons_erase hw)).trans
      ((List.perm_middle (l₁ := v.erase p) (l₂ := w.erase p) (a := p)).cons p)
  rw [wick_perm _ _ hp, wick_cons, List.erase_cons_head, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (wick_nonneg _)
  exact_mod_cast (show (p :: (v.erase p ++ w.erase p)).count p ≤ v.count p * w.count p by
    rw [List.count_cons_self, List.count_append, List.count_erase_self, List.count_erase_self]
    have h1 := List.count_pos_iff.mpr hv
    have h2 := List.count_pos_iff.mpr hw
    have aux (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : a - 1 + (b - 1) + 1 ≤ a * b := by
      cases a <;> cases b <;> simp_all only [Nat.lt_irrefl, Nat.add_sub_cancel]
      nlinarith
    exact aux _ _ h1 h2)

end GramLimit

namespace CayleyDickson.Tower

variable {n : ℕ}

theorem finish_perm (v w : List (BitVec n)) (h : v.Perm w) (j : BitVec n) :
    finish j v = finish j w := by
  induction h generalizing j with
  | nil => rfl
  | cons p h ih => exact ih _
  | swap p q w =>
    simp only [finish, ← BitVec.xor_assoc]
    rw [BitVec.xor_comm p q]
  | trans _ _ ih jh => exact (ih j).trans (jh j)

theorem forced_letter (v : List (BitVec n)) (p j : BitVec n) (hp : p ∈ v)
    (h : j = finish j v) : p = finish j (v.erase p).reverse ^^^ j := by
  rw [finish_perm _ _ (List.perm_cons_erase hp), finish] at h
  have eq := congrArg (fun x => finish x (v.erase p).reverse) h
  simp only [finish_reverse] at eq
  rw [eq, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

noncomputable section

def selected (j p : BitVec n) (v w : List (BitVec n)) : ℝ :=
  if p = finish j v.reverse ^^^ j then wick (v ++ w) else 0

def cover (j : BitVec n) (v w : List (BitVec n)) : ℝ :=
  ∑ p, (v.count p : ℝ) * (w.count p * selected j p (v.erase p) (w.erase p))

theorem term_bound (j l : BitVec n) (v w : List (BitVec n)) :
    (wick (v ++ w) - wick v * wick w) * signedWalk false l l w * signedWalk false j j v ≤
      cover j v w := by
  have pos (p : BitVec n) : 0 ≤ (v.count p : ℝ) *
      (w.count p * selected j p (v.erase p) (w.erase p)) := by
    apply mul_nonneg (by positivity)
    apply mul_nonneg (by positivity)
    unfold selected
    split
    · exact wick_nonneg _
    · exact le_rfl
  have hc : 0 ≤ cover j v w := Finset.sum_nonneg fun p _ => pos p
  by_cases hj : j = finish j v
  · by_cases h : ∀ p, p ∈ v → p ∉ w
    · rw [wick_separate v w h, sub_self, zero_mul, zero_mul]
      exact hc
    push Not at h
    obtain ⟨p, hv, hw⟩ := h
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (wick_mul v w))]
    refine (mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr (wick_mul v w)) (abs_nonneg _))
      (walk_le _ _ _ _)).trans ?_
    refine (mul_le_of_le_one_right (sub_nonneg.mpr (wick_mul v w)) (walk_le _ _ _ _)).trans ?_
    refine (sub_le_self _ (mul_nonneg (wick_nonneg _) (wick_nonneg _))).trans ?_
    refine le_trans ?_ (Finset.single_le_sum (fun p _ => pos p) (Finset.mem_univ p))
    rw [selected, ite_eq_left (forced_letter v p j hv hj)]
    exact wick_marked v w p hv hw
  · have hz := walk_abs false j j v
    rw [ite_eq_right hj, abs_eq_zero] at hz
    rwa [hz, mul_zero]

theorem cover_total (j : BitVec n) (m : ℕ) :
    total (m + 1) (fun v => total (m + 1) (cover j v)) =
      (m + 1 : ℝ) ^ 2 * total (m + m) (wick (α := BitVec n)) := by
  have second (p : BitVec n) (v : List (BitVec n)) :=
    mark p m (selected j p v) (fun a b h => by
      unfold selected
      rw [wick_perm _ _ ((List.Perm.refl v).append h)])
  have first (p : BitVec n) := mark p m
    (fun v => (m + 1 : ℝ) * total m (selected j p v)) (by
      intro a b h
      have eq : selected j p a = selected j p b := by
        funext w
        unfold selected
        have hr := (List.reverse_perm a).trans (h.trans (List.reverse_perm b).symm)
        rw [finish_perm _ _ hr, wick_perm _ _ (h.append (List.Perm.refl w))]
      rw [eq])
  unfold cover
  simp only [total_sum, total_scale, second, first]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have eq (v : List (BitVec n)) : (∑ p, total m (selected j p v)) =
      total m (fun w => wick (v ++ w)) := by
    rw [← total_sum m (fun p => selected j p v)]
    simp [selected]
  rw [← total_sum m (fun p v => total m (selected j p v))]
  simp only [eq, total_append m m wick, sq, mul_assoc]

end

end CayleyDickson.Tower
