/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramWalk
public import GororobaMath.CayleyDickson.SphereFormula

/-!
# Crossing labels in the product of two traces

Fix every label except one that appears once in each walk. Closing the
first walk fixes its only possible value. The estimate allows arbitrary
coincidences among the fixed labels.
-/

@[expose] public section

namespace CayleyDickson.Tower

variable {n : ℕ}

def finish (x : BitVec n) : List (BitVec n) → BitVec n
  | [] => x
  | p :: w => finish (p ^^^ x) w

theorem finish_append (x : BitVec n) (v w : List (BitVec n)) :
    finish x (v ++ w) = finish (finish x v) w := by
  induction v generalizing x with
  | nil => rfl
  | cons p v ih => simp only [List.cons_append, finish, ih]

theorem finish_reverse (x : BitVec n) (w : List (BitVec n)) :
    finish (finish x w) w.reverse = x := by
  induction w generalizing x with
  | nil => rfl
  | cons p w ih => rw [List.reverse_cons, finish_append, finish, finish, finish, ih, jump_twice]

theorem walk_abs (t : Bool) (j i : BitVec n) (w : List (BitVec n)) :
    |signedWalk t j i w| = if i = finish j w then 1 else 0 := by
  induction w generalizing t j with
  | nil => by_cases h : i = j <;> simp [signedWalk, finish, h]
  | cons p w ih =>
    rw [signedWalk, abs_mul, ih, finish]
    have h : |orient t p j| = 1 := by unfold orient sign; split <;> split <;> norm_num
    rw [h, one_mul]

theorem walk_le (t : Bool) (j i : BitVec n) (w : List (BitVec n)) :
    |signedWalk t j i w| ≤ 1 := by
  rw [walk_abs]
  split <;> norm_num

theorem crossing_sum (j l : BitVec n) (v w z y : List (BitVec n)) :
    |∑ p, signedWalk false j j (v ++ p :: w) *
      signedWalk false l l (z ++ p :: y)| ≤ 1 := by
  let q := finish j w.reverse ^^^ finish j v
  have pivot (p : BitVec n) (h : j = finish j (v ++ p :: w)) : p = q := by
    rw [finish_append, finish] at h
    have e := congrArg (fun x => finish x w.reverse) h
    simp only [finish_reverse] at e
    unfold q
    rw [e, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ p : BitVec n, if p = q then (1 : ℝ) else 0 := by
      refine Finset.sum_le_sum fun p _ => ?_
      rw [abs_mul]
      by_cases hp : p = q
      · rw [ite_eq_left hp]
        exact (mul_le_of_le_one_right (abs_nonneg _) (walk_le _ _ _ _)).trans (walk_le _ _ _ _)
      · rw [walk_abs, ite_eq_right (fun h => hp (pivot p h)), zero_mul, ite_eq_right hp]
    _ = 1 := by simp

end CayleyDickson.Tower

namespace GramLimit

theorem radial_nonneg (d k : ℕ) : 0 ≤ sphereDen d k := by
  induction k with
  | zero => simp [sphereDen]
  | succ k ih => rw [sphereDen]; positivity

theorem radial_mul (d k l : ℕ) :
    sphereDen d k * sphereDen d l ≤ sphereDen d (k + l) := by
  induction l with
  | zero => simp [sphereDen]
  | succ l ih =>
    rw [Nat.add_succ, sphereDen, ← mul_assoc]
    refine mul_le_mul ih ?_ (by positivity) (radial_nonneg _ _)
    change (d : ℝ) + 2 * l ≤ d + 2 * ((k + l : ℕ) : ℝ)
    push_cast
    linarith

theorem radial_power (d k : ℕ) : (d : ℝ) ^ k ≤ sphereDen d k := by
  induction k with
  | zero => simp [sphereDen]
  | succ k ih =>
    rw [pow_succ, sphereDen]
    exact mul_le_mul ih (by simp) (by positivity) (radial_nonneg _ _)

end GramLimit
