/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramHigh
public import GororobaMath.CayleyDickson.GramBinary

/-!
# Walsh coordinates of the compressed signed convolution

The retained rows and columns have nonzero low index. Excluding the
zero low part of the left operand removes the diagonal in each block.
Only the vector transforms carry the inverse square root normalization.
At k = 0 the output condition is empty. At k = 1 both inputs drop.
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

theorem adjoint (f g : Bits h → ℂ) :
    ∑ t, star (walsh f t) * g t = ∑ u, star (f u) * walsh g u := by
  have realChar (u t : Bits h) : star (binaryChar t u) = binaryChar u t := by
    rw [symmetric t u]
    unfold binaryChar
    rw [star_prod]
    exact prod_congr rfl fun i _ => by unfold bitSign; split <;> simp
  have realScale : star (scale h) = scale h := by simp [scale]
  simp only [walsh, star_div₀, star_sum, star_mul, realChar, realScale,
    sum_div, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun t _ => ?_
  ring

theorem parseval (f g : Bits h → ℂ) :
    ∑ t, star (walsh f t) * walsh g t = ∑ u, star (f u) * g u := by
  rw [adjoint]
  simp only [involution]

theorem amplitude_scale (f : BitVec k → Bits h → ℂ) (a : BitVec k) (t : Bits h) :
    amplitude f a t = walsh (fun u => phaseI h u * f a u) t * scale h := by
  exact (div_mul_cancel₀ _ (show scale h ≠ 0 by simp [scale])).symm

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

def block (f g : BitVec k → Bits h → ℂ) (c : BitVec k) (t : Bits h) :=
  ∑ b, if b = 0#k ∨ b = c then 0 else
    sign k (c ^^^ b) b * amplitude f (c ^^^ b) t *
      walsh (fun v => phaseI h v * g b v) t

theorem gram_form (f g q : BitVec k → Bits h → ℂ) (c : BitVec k) (hc : c ≠ 0#k) :
    ∑ t, star (block f g c t) * block f q c t =
      ∑ x, star (slice f g c x) * slice f q c x := by
  unfold block
  simp_rw [← block_action f g c hc, ← block_action f q c hc]
  rw [parseval]
  refine sum_congr rfl fun x _ => ?_
  have unit : star (phaseI h x) * phaseI h x = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, phase_norm]
    simp
  rw [star_div₀, div_mul_div_comm, unit, div_one]

end GramLimit.High
end
