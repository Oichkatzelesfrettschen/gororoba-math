/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramEmpirical

/-!
# Signed walks of the left Gram operator

Read each word from the input column to the output row. A transposed
step evaluates the sign at its output. Labels can coincide or vanish.
-/

@[expose] public section

namespace CayleyDickson.Tower

open Matrix

variable {n : ℕ}

noncomputable section

abbrev leftMatrix (a : Tower ℝ n) :=
  LinearMap.toMatrix (basis ℝ n) (basis ℝ n) (mulLeft ℝ n a)

abbrev coefficient (a : Tower ℝ n) (p : BitVec n) := (basis ℝ n).repr a p

theorem left_entry (a : Tower ℝ n) (i j : BitVec n) :
    leftMatrix a i j = ∑ p, coefficient a p *
      ((sign n p j : ℝ) * if p ^^^ j = i then 1 else 0) := by
  have hy := (basis ℝ n).sum_repr a
  simp only [coe_basis] at hy
  have key : a * e ℝ n j = ∑ p, coefficient a p • (e ℝ n p * e ℝ n j) := by
    conv_lhs => rw [← hy]
    rw [Finset.sum_mul]
    simp [coefficient, smul_mul_assoc']
  rw [leftMatrix, LinearMap.toMatrix_apply, mulLeft_apply, basis_apply, key]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [e_mul_e, ← basis_apply, sign]
  by_cases h : p ^^^ j = i <;> split <;> simp [h]

def orient (t : Bool) (p j : BitVec n) : ℝ :=
  sign n p (if t then p ^^^ j else j)

theorem jump_twice (p j : BitVec n) : p ^^^ (p ^^^ j) = j := by
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

theorem step_entry (a : Tower ℝ n) (t : Bool) (i j : BitVec n) :
    (if t then (leftMatrix a)ᵀ else leftMatrix a) i j =
      ∑ p, coefficient a p * orient t p j * (if p ^^^ j = i then 1 else 0) := by
  cases t
  · simp [left_entry, orient]
  simp only [↓reduceIte, transpose_apply, left_entry]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : p ^^^ j = i
  · subst i
    simp [orient]
  have hn : p ^^^ i ≠ j := fun e => h (by rw [← e, jump_twice])
  simp [h, hn]

theorem right_step (a : Tower ℝ n) (M : Matrix (BitVec n) (BitVec n) ℝ)
    (t : Bool) (i j : BitVec n) :
    (M * (if t then (leftMatrix a)ᵀ else leftMatrix a)) i j =
      ∑ p, coefficient a p * orient t p j * M i (p ^^^ j) := by
  rw [Matrix.mul_apply]
  simp only [step_entry, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [← mul_assoc, mul_comm]

def signedWalk (t : Bool) (j i : BitVec n) : List (BitVec n) → ℝ
  | [] => if i = j then 1 else 0
  | p :: w => orient t p j * signedWalk (!t) (p ^^^ j) i w

theorem cancel_pair (t : Bool) (p i j : BitVec n) (w : List (BitVec n)) :
    signedWalk t j i (p :: p :: w) = signedWalk t j i w := by
  cases t <;> simp only [signedWalk, Bool.not_true, Bool.not_false, jump_twice, orient,
    Bool.false_eq_true, ↓reduceIte, sign] <;> split <;> simp

theorem cancel_inside (t : Bool) (p i j : BitVec n) (v w : List (BitVec n)) :
    signedWalk t j i (v ++ p :: p :: w) = signedWalk t j i (v ++ w) := by
  induction v generalizing t j with
  | nil => exact cancel_pair t p i j w
  | cons q v ih => simp only [List.cons_append, signedWalk, ih]

def words (n : ℕ) : ℕ → (List (BitVec n) → ℝ) → ℝ
  | 0, f => f []
  | k + 1, f => ∑ p, ∑ q, words n k fun w => f (p :: q :: w)

theorem words_scale (c : ℝ) (k : ℕ) (f : List (BitVec n) → ℝ) :
    words n k (fun w => c * f w) = c * words n k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => simp only [words, ih, Finset.mul_sum]

def monomial (a : Tower ℝ n) (w : List (BitVec n)) : ℝ :=
  (w.map (coefficient a)).prod

theorem gram_walk (a : Tower ℝ n) (k : ℕ) (i j : BitVec n) :
    (gram a ^ k) i j =
      words n k fun w => monomial a w * signedWalk false j i w := by
  induction k generalizing j with
  | zero => simp [words, monomial, signedWalk, Matrix.one_apply]
  | succ k ih =>
    have r := right_step a (gram a ^ k * (leftMatrix a)ᵀ) false i j
    have s := right_step a (gram a ^ k) true i
    simp only [Bool.false_eq_true, ↓reduceIte] at r s
    rw [pow_succ, show gram a ^ k * gram a = gram a ^ k * (leftMatrix a)ᵀ * leftMatrix a
      from (mul_assoc _ _ _).symm, r, words]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [s, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← mul_assoc, ih, ← words_scale]
    congr 1
    funext w
    simp only [monomial, List.map_cons, List.prod_cons, signedWalk, Bool.not_false, Bool.not_true]
    ring

theorem spectral_walk (a : Tower ℝ n) (k : ℕ) :
    (∫ y : ℝ, y ^ k ∂gramMeasure a) =
      (∑ j, words n k fun w => monomial a w * signedWalk false j j w) / 2 ^ n := by
  rw [gramMeasure_power, Matrix.trace]
  simp only [diag_apply, gram_walk]

end

end CayleyDickson.Tower
