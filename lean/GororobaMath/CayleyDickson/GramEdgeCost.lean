/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramFrequency
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Numerical consequences of a normalized edge loss at singular threshold two -/

@[expose] public section
noncomputable section
namespace GramLimit.Frequency

def active : ℝ :=
  Real.exp (-(2*16)) + Real.exp (-16) * (2*16 + 16^3/3 + 16^5/60)

theorem active_bounds :
    21239438735940729/10^19 < active ∧ active < 21239438735940730/10^19 := by
  have e := abs_le.mp Real.exp_one_near_20
  have l : (27182818284590452353/10^19 : ℝ) ≤ Real.exp 1 := by linarith
  have u : Real.exp 1 ≤ (27182818284590452355/10^19 : ℝ) := by linarith
  have id : Real.exp 16 = Real.exp 1 ^ 16 := by
    simpa only [Nat.cast_ofNat, mul_one] using Real.exp_natCast_mul 16 1
  have lo : (112535174719259114/10^24 : ℝ) < Real.exp (-16) := by
    rw [Real.exp_neg, id, lt_inv_comm₀ (by positivity) (by positivity)]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le u 16).trans_lt (by norm_num)
  have hi : Real.exp (-16) < (112535174719259115/10^24 : ℝ) := by
    rw [Real.exp_neg, id, inv_lt_comm₀ (by positivity) (by positivity)]
    exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) l 16)
  have eq : Real.exp (-(2*16)) = Real.exp (-16)^2 := by
    rw [show -(2*16 : ℝ) = -16 + -16 by norm_num, Real.exp_add, sq]
  unfold active
  rw [eq]
  constructor
  · linarith [pow_le_pow_left₀ (by norm_num) lo.le 2]
  · linarith [pow_le_pow_left₀ (Real.exp_pos _).le hi.le 2]

/-- The two premises isolate the probabilistic selection and the integral bound. -/
theorem edge_endpoint (p c : ℝ)
    (loss : active * (1 - c * active) / 4 ≤ p)
    (cost : c ≤ 376718911461384 / 10 ^ 14) :
    526737391303759/10^18 < p := by
  obtain ⟨lo,hi⟩ := active_bounds
  have hp := lt_trans (by norm_num : (0 : ℝ) < 21239438735940729/10^19) lo
  have h := (mul_le_mul_of_nonneg_right cost hp.le).trans
    (mul_le_mul_of_nonneg_left hi.le (by norm_num))
  have g := sub_le_sub_left h 1
  exact lt_of_lt_of_le (by norm_num)
    ((div_le_div_of_nonneg_right (mul_le_mul lo.le g (by norm_num) hp.le)
      (by norm_num : (0 : ℝ) ≤ 4)).trans loss)

end GramLimit.Frequency
