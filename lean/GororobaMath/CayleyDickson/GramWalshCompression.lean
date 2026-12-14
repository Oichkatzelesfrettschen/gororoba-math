/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramHigh
public import GororobaMath.CayleyDickson.GramBinary

/-!
# Walsh coordinates of the compressed signed convolution

The retained rows and columns have nonzero low index. Excluding the
zero low part of the left operand removes the diagonal in each block.
Only the vector transforms carry the inverse square root normalization.
-/

@[expose] public section
noncomputable section
open Finset Complex CayleyDickson.Tower
namespace GramLimit.High

variable {k h : ℕ}

theorem symmetric (u t : Bits h) : binaryChar t u = binaryChar u t := by
  apply prod_congr rfl
  intro i _
  simp [bitSign, or_comm]

theorem ortho (u v : Bits h) :
    ∑ t, binaryChar t u * binaryChar t v = if u = v then (2 : ℂ)^h else 0 := by
  simp_rw [show ∀ t, binaryChar t u = binaryChar u t from fun t => symmetric _ _,
    show ∀ t, binaryChar t v = binaryChar v t from fun t => symmetric _ _]
  split
  · subst v
    have eq (t : Bits h) : binaryChar u t * binaryChar u t = 1 := by
      unfold binaryChar
      rw [← prod_mul_distrib]
      exact prod_eq_one fun i _ => by unfold bitSign; split <;> simp
    simp [eq, ZMod.card]
  · exact binaryChar_orthogonal _ _ (by assumption)

def scale (h : ℕ) : ℂ := (Real.sqrt (2 ^ h) : ℝ)

theorem scale_sq (h : ℕ) : scale h * scale h = (2 : ℂ)^h := by
  rw [← sq, scale, ← ofReal_pow, Real.sq_sqrt (by positivity), ofReal_pow]
  norm_num

def walsh (f : Bits h → ℂ) (t : Bits h) := (∑ u, binaryChar t u * f u) / scale h

theorem involution (f : Bits h → ℂ) (v : Bits h) : walsh (walsh f) v = f v := by
  simp only [walsh, ← mul_div_assoc, ← sum_div]
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, symmetric _ v, ortho]
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
  have hn : scale h ≠ 0 := by simp [scale]
  rw [div_eq_iff hn, div_eq_iff hn, mul_assoc, scale_sq, mul_comm]

def slice (f g : BitVec k → Bits h → ℂ) (c : BitVec k) (x : Bits h) : ℂ :=
  ∑ b, if b = 0#k ∨ b = c then 0 else
    ∑ u, (sign (k + h) (idx (c ^^^ b) h u) (idx b h (x - u)) : ℂ) *
      f (c ^^^ b) u * g b (x - u)

def amplitude (f : BitVec k → Bits h → ℂ) (a : BitVec k) (t : Bits h) :=
  ∑ u, binaryChar t u * (phaseI h u * f a u)

theorem block_action (f g : BitVec k → Bits h → ℂ) (c : BitVec k) (hc : c ≠ 0#k)
    (t : Bits h) :
    walsh (fun x => slice f g c x / phaseI h x) t =
      ∑ b, if b = 0#k ∨ b = c then 0 else
        sign k (c ^^^ b) b * amplitude f (c ^^^ b) t *
          walsh (fun v => phaseI h v * g b v) t := by
  unfold walsh slice
  conv_lhs =>
    arg 1
    enter [2, x]
    dsimp only
    rw [sum_div, mul_sum]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun b _ => ?_
  by_cases hb : b = 0#k ∨ b = c
  · simp [hb]
  simp only [ite_eq_right hb]
  rw [not_or] at hb
  have ha : c ^^^ b ≠ 0#k := mt BitVec.xor_eq_zero_iff.mp (Ne.symm hb.2)
  have hab : c ^^^ b ≠ b := by
    intro e
    apply hc
    simpa using congrArg (fun x => x ^^^ b) e
  have eq := phase_block _ _ ha hb.1 hab _ (f (c ^^^ b)) (g b) (binaryChar_add t)
  unfold amplitude
  rw [eq, mul_div_assoc]

end GramLimit.High
end
