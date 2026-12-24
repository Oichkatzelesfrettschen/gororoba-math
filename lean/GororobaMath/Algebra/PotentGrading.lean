/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# Eigenvectors of the commutator with a potent element

Let `X` and `N` be elements of an associative algebra over the complex numbers with `X ^ k = X`,
`k` at least 2, and `X N - N X = κ N` with `κ` nonzero. Then `N ^ 3 = 0`, and `N ^ 2 = 0` when
`k` is even.

The polynomials `f` with `N ^ m f(X) = 0` form an ideal. Moving the relation `p(X) = 0`,
`p = T ^ k - T`, across `N` puts `p(T + j κ)` into it for `j = 0, ..., m`. A common root would
give `m + 1` points in arithmetic progression in the union of the unit circle and its center. That
set holds no progression of four points, and its progressions of three points are `-ζ, 0, ζ`. For
even `k` the points `ζ` and `-ζ` are not both roots of `p`.
-/

@[expose] public section

namespace PotentGrading

open Polynomial

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The commutator relation moves `X` across `N` as a shift by `κ`. -/
theorem aeval_mul {X N : A} {κ : ℂ} (h : X * N - N * X = κ • N) (f : ℂ[X]) :
    aeval X f * N = N * aeval X (f.comp (Polynomial.X + C κ)) := by
  have hX : X * N = N * (X + algebraMap ℂ A κ) := by
    rw [mul_add, ← Algebra.commutes, ← Algebra.smul_def, ← h]
    abel
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, add_mul, hp, hq, add_comp, mul_add]
  | monomial n a =>
    have hn : X ^ n * N = N * (X + algebraMap ℂ A κ) ^ n := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, mul_assoc, hX, ← mul_assoc, ih, mul_assoc, ← pow_succ]
    simp only [aeval_monomial, monomial_comp, map_mul, map_pow, map_add, aeval_X, aeval_C]
    rw [mul_assoc, hn, ← mul_assoc, Algebra.commutes, mul_assoc]

/-- The polynomials that `M` annihilates after evaluation at `X`. -/
def annihilated (X M : A) : Ideal ℂ[X] where
  carrier := {f | M * aeval X f = 0}
  add_mem' := by
    intro f g hf hg
    simp only [Set.mem_ofPred_eq] at hf hg ⊢
    rw [map_add, mul_add, hf, hg, add_zero]
  zero_mem' := by simp
  smul_mem' := by
    intro c f hf
    simp only [Set.mem_ofPred_eq] at hf ⊢
    rw [smul_eq_mul, mul_comm, map_mul, ← mul_assoc, hf, zero_mul]

theorem mem_annihilated {X M : A} {f : ℂ[X]} : f ∈ annihilated X M ↔ M * aeval X f = 0 := Iff.rfl

/-- An ideal of complex polynomials with a nonzero element and no common root is the whole ring, so
the element `M` that defines it vanishes. -/
theorem eq_zero_of_no_common_root {X M : A} {p : ℂ[X]} (hp : p ≠ 0) (hmem : p ∈ annihilated X M)
    (hroot : ∀ z : ℂ, ∃ f ∈ annihilated X M, f.eval z ≠ 0) : M = 0 := by
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (annihilated X M)).principal
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [hg] at hmem
    exact hp (by simpa using hmem)
  have hunit : IsUnit g := by
    by_contra hnot
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root g (fun hd => hnot (isUnit_iff_degree_eq_zero.mpr hd))
    obtain ⟨f, hf, hne⟩ := hroot z
    rw [hg] at hf
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hf
    exact hne (by rw [eval_mul, hz.eq_zero, mul_zero])
  have htop : annihilated X M = ⊤ := by
    rw [hg]
    exact Ideal.span_singleton_eq_top.mpr hunit
  have h1 : (1 : ℂ[X]) ∈ annihilated X M := htop ▸ Submodule.mem_top
  simpa [mem_annihilated] using h1

theorem normSq_eq_zero_or_one {k : ℕ} (hk : 2 ≤ k) {z : ℂ} (hz : z ^ k = z) :
    Complex.normSq z = 0 ∨ Complex.normSq z = 1 := by
  by_cases h0 : z = 0
  · left; simp [h0]
  · right
    have h1 : z ^ (k - 1) = 1 := by
      have : z ^ (k - 1) * z = 1 * z := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega), hz, one_mul]
      exact mul_right_cancel₀ h0 this
    rw [Complex.normSq_eq_norm_sq, Complex.norm_eq_one_of_pow_eq_one h1 (by omega), one_pow]

/-- Three points in arithmetic progression, each on the unit circle or at its center, have the
center in the middle. -/
theorem middle_eq_zero {k : ℕ} (hk : 2 ≤ k) {z κ : ℂ} (hκ : κ ≠ 0) (h0 : z ^ k = z)
    (h1 : (z + κ) ^ k = z + κ) (h2 : (z + 2 * κ) ^ k = z + 2 * κ) : z + κ = 0 := by
  have hpos : 0 < Complex.normSq κ := Complex.normSq_pos.mpr hκ
  have hsum : Complex.normSq z + Complex.normSq (z + 2 * κ) =
      2 * Complex.normSq (z + κ) + 2 * Complex.normSq κ := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.re_ofNat, Complex.im_ofNat]
    ring
  rcases normSq_eq_zero_or_one hk h1 with h | h
  · exact Complex.normSq_eq_zero.mp h
  · rcases normSq_eq_zero_or_one hk h0 with a | a <;>
      rcases normSq_eq_zero_or_one hk h2 with b | b <;> rw [a, b, h] at hsum <;> linarith

variable {X N : A} {κ : ℂ} {k : ℕ}

theorem potent_ne_zero (hk : 2 ≤ k) : (Polynomial.X ^ k - Polynomial.X : ℂ[X]) ≠ 0 := by
  intro h
  have h2 : (2 : ℂ) ^ k = 2 := sub_eq_zero.mp (by simpa using congrArg (Polynomial.eval 2) h)
  have h3 : 2 ^ k = 2 ^ 1 := by exact_mod_cast h2
  have := Nat.pow_right_injective le_rfl h3
  omega

/-- `p(T + j κ)` lies in the ideal of `N ^ m` for `j ≤ m`. -/
theorem shift_mem (hX : X ^ k = X) (h : X * N - N * X = κ • N) {m j : ℕ} (hj : j ≤ m) :
    (Polynomial.X ^ k - Polynomial.X : ℂ[X]).comp (Polynomial.X + C (j * κ)) ∈
      annihilated X (N ^ m) := by
  have move : ∀ (i : ℕ) (f : ℂ[X]),
      aeval X f * N ^ i = N ^ i * aeval X (f.comp (Polynomial.X + C (i * κ))) := by
    intro i
    induction i with
    | zero => intro f; simp
    | succ i ih =>
      intro f
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, aeval_mul h, ← mul_assoc, comp_assoc]
      congr 3
      simp only [add_comp, X_comp, C_comp, Nat.cast_add, Nat.cast_one, add_mul, one_mul, C_add]
      ring
  rw [mem_annihilated, ← Nat.sub_add_cancel hj, pow_add, mul_assoc, ← move]
  simp [hX]

theorem eval_shift (z : ℂ) (j : ℕ) :
    ((Polynomial.X ^ k - Polynomial.X : ℂ[X]).comp (Polynomial.X + C (j * κ))).eval z =
      (z + j * κ) ^ k - (z + j * κ) := by
  simp

/-- An eigenvalue of the commutator with a `k`-potent element is a difference of two solutions of
`z ^ k = z`. -/
theorem exists_root_pair (hk : 2 ≤ k) (hN : N ≠ 0) (hX : X ^ k = X)
    (h : X * N - N * X = κ • N) : ∃ z : ℂ, z ^ k = z ∧ (z + κ) ^ k = z + κ := by
  by_contra hnone
  push Not at hnone
  have hp := shift_mem hX h (m := 1) (j := 0) (by omega)
  refine hN ?_
  rw [← pow_one N]
  refine eq_zero_of_no_common_root (potent_ne_zero hk) (by simpa using hp) fun z => ?_
  by_contra hno
  push Not at hno
  have root : ∀ j : ℕ, j ≤ 1 → (z + j * κ) ^ k = z + j * κ := fun j hj =>
    sub_eq_zero.mp (by rw [← eval_shift]; exact hno _ (shift_mem hX h hj))
  have r0 := root 0 (by omega)
  have r1 := root 1 (by omega)
  norm_num at r0 r1
  exact hnone z r0 r1

/-- An eigenvector of the commutator with a `k`-potent element has cube zero when its eigenvalue is
nonzero. -/
theorem pow_three_eq_zero (hk : 2 ≤ k) (hκ : κ ≠ 0) (hX : X ^ k = X)
    (h : X * N - N * X = κ • N) : N ^ 3 = 0 := by
  have hp := shift_mem hX h (m := 3) (j := 0) (by omega)
  refine eq_zero_of_no_common_root (potent_ne_zero hk) (by simpa using hp) fun z => ?_
  by_contra hno
  push Not at hno
  have root : ∀ j : ℕ, j ≤ 3 → (z + j * κ) ^ k = z + j * κ := fun j hj =>
    sub_eq_zero.mp (by rw [← eval_shift]; exact hno _ (shift_mem hX h hj))
  have r0 := root 0 (by omega)
  have r1 := root 1 (by omega)
  have r2 := root 2 (by omega)
  have r3 := root 3 (by omega)
  norm_num at r0 r1 r2 r3
  have a := middle_eq_zero hk hκ r0 r1 r2
  have b := middle_eq_zero hk hκ (z := z + κ) r1
    (by rw [show z + κ + κ = z + 2 * κ by ring]; exact r2)
    (by rw [show z + κ + 2 * κ = z + 3 * κ by ring]; exact r3)
  exact hκ (by linear_combination b - a)

/-- For even `k` the square vanishes already. -/
theorem sq_eq_zero_of_even (hk : 2 ≤ k) (heven : Even k) (hκ : κ ≠ 0) (hX : X ^ k = X)
    (h : X * N - N * X = κ • N) : N ^ 2 = 0 := by
  have hp := shift_mem hX h (m := 2) (j := 0) (by omega)
  refine eq_zero_of_no_common_root (potent_ne_zero hk) (by simpa using hp) fun z => ?_
  by_contra hno
  push Not at hno
  have root : ∀ j : ℕ, j ≤ 2 → (z + j * κ) ^ k = z + j * κ := fun j hj =>
    sub_eq_zero.mp (by rw [← eval_shift]; exact hno _ (shift_mem hX h hj))
  have r0 := root 0 (by omega)
  have r1 := root 1 (by omega)
  have r2 := root 2 (by omega)
  norm_num at r0 r1 r2
  have a := middle_eq_zero hk hκ r0 r1 r2
  have hz : z = -κ := by linear_combination a
  rw [hz, heven.neg_pow] at r0
  rw [hz, show -κ + 2 * κ = κ by ring] at r2
  exact hκ (by linear_combination (r0 - r2) / 2)

/-- The bound 3 is attained at every odd `k`: `X = diag(1, 0, -1)` satisfies `X ^ k = X`, and its
raising matrix has nonzero square. -/
theorem exists_sq_ne_zero (hodd : Odd k) : ∃ X N : Matrix (Fin 3) (Fin 3) ℂ,
    X ^ k = X ∧ X * N - N * X = (1 : ℂ) • N ∧ N ^ 2 ≠ 0 := by
  have cube : (!![1, 0, 0; 0, 0, 0; 0, 0, -1] : Matrix (Fin 3) (Fin 3) ℂ) ^ 3 =
      !![1, 0, 0; 0, 0, 0; 0, 0, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ]
  refine ⟨!![1, 0, 0; 0, 0, 0; 0, 0, -1], !![0, 1, 0; 0, 0, 1; 0, 0, 0], ?_, ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := hodd
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, pow_add, ih, ← pow_succ', cube]
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · intro h
    have := congrFun (congrFun h 0) 2
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three] at this

end PotentGrading
