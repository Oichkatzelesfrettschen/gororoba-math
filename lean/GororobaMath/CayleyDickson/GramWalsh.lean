/- SPDX-License-Identifier: Apache-2.0 -/
module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring

/-! # Character blocks and nested real projections -/

@[expose] public section

namespace GramLimit
open Finset Matrix

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem walshBlock (χ f g : G → ℂ) (h : ∀ a b, χ (a + b) = χ a * χ b) :
    ∑ x, χ x * (∑ u, f u * g (x - u)) =
      (∑ u, χ u * f u) * (∑ v, χ v * g v) := by
  rw [sum_mul]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [← Equiv.sum_comp (Equiv.addLeft u)]
  apply sum_congr rfl
  intro v _
  change χ (u + v) * (f u * g (u + v - u)) = _
  rw [add_sub_cancel_left, h]
  ring

theorem walshCancellation (χ : G → ℂ) (h : ∀ a b, χ (a + b) = χ a * χ b)
    (a : G) (ha : χ a ≠ 1) : ∑ v, χ v = 0 := by
  have ht := Equiv.sum_comp (Equiv.addLeft a) χ
  change (∑ v, χ (a + v)) = ∑ v, χ v at ht
  simp only [h, ← mul_sum] at ht
  exact (mul_eq_zero.mp (show (χ a - 1) * (∑ v, χ v) = 0 by
    rw [sub_mul, one_mul, ht, sub_self])).resolve_left (sub_ne_zero.mpr ha)

variable {ι : Type*} [Fintype ι]

theorem projectionTrace (L P Q : Matrix ι ι ℝ)
    (hp : Pᵀ = P) (hq : Qᵀ = Q) (pp : P * P = P) (qq : Q * Q = Q)
    (pq : P * Q = P) (qp : Q * P = P) :
    (L * P * Lᵀ).trace ≤ (L * Q * Lᵀ).trace := by
  have hi : (Q - P) * (Q - P) = Q - P := by
    rw [sub_mul, mul_sub, mul_sub, pp, qq, pq, qp, sub_self, sub_zero]
  let B := L * (Q - P)
  have h : 0 ≤ (B * Bᵀ).trace := by
    unfold Matrix.trace
    apply sum_nonneg
    intro i _
    simp only [diag_apply, Matrix.mul_apply, transpose_apply]
    exact sum_nonneg fun j _ => mul_self_nonneg _
  have he : B * Bᵀ = L * Q * Lᵀ - L * P * Lᵀ := by
    unfold B
    rw [transpose_mul, transpose_sub, hp, hq, ← Matrix.mul_assoc,
      Matrix.mul_assoc L, hi, mul_sub, sub_mul]
  rw [he, trace_sub] at h
  exact sub_nonneg.mp h

end GramLimit
