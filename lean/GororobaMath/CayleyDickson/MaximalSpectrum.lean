/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.EigenvalueInterval
public import GororobaMath.CayleyDickson.GramSplit

/-!
# The normalized Gram spectrum at maximal nullity

BCDI, arXiv 0905.2987v1, Theorem 8.2. Scaling preserves the kernel of
left multiplication and the normalized Gram operator. On the unit sphere,
maximal nullity gives the sharp second moment by GramSplit.
-/

@[expose] public section
namespace CayleyDickson.Tower

open Finset Module

theorem maximal_spectrum (n : ℕ) (a : Tower ℝ (n + 3)) (ha : a ≠ 0)
    (hk : finrank ℝ (LinearMap.ker (mulLeft ℝ (n + 3) a)) + (8 + 4 * n) = 2 ^ (n + 3))
    (v : ℝ) :
    finrank ℝ (Module.End.eigenspace (normalizedGram a) v) =
      if v = 0 then 2 ^ (n + 3) - (8 + 4 * n)
      else if v = 1 then 8
      else if ∃ j ∈ range n, (2 : ℝ) ^ (j + 1) = v then 4 else 0 := by
  classical
  have hp : 0 < dot _ a a :=
    lt_of_le_of_ne (dot_self_nonneg (fun r : ℝ => mul_self_nonneg r) _ a)
      (Ne.symm fun e => ha (eq_zero_of_dot_self_eq_zero (fun r : ℝ => mul_self_nonneg r) e))
  let d := Real.sqrt (dot _ a a)
  have hd : d ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hu : dot _ (d⁻¹ • a) (d⁻¹ • a) = 1 := by
    have hsq : d ^ 2 = dot _ a a := Real.sq_sqrt hp.le
    rw [dot_smul_left, dot_smul_right, ← hsq, sq, ← mul_assoc d⁻¹ d d,
      inv_mul_cancel₀ hd, one_mul, inv_mul_cancel₀ hd]
  have hker : LinearMap.ker (mulLeft ℝ (n + 3) (d⁻¹ • a)) =
      LinearMap.ker (mulLeft ℝ (n + 3) a) := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, mulLeft_apply, mulLeft_apply, smul_mul_assoc']
    exact smul_eq_zero_iff_right (inv_ne_zero hd)
  rw [← normalizedGram_scale a (inv_ne_zero hd)]
  have he := (GramExtremum.nullity_iff_maximum n _ hu).mp (by rwa [hker])
  rw [quartic_profile n _ hu he]
  by_cases hv : v = 0
  · simp [hv]
  rw [ite_eq_right hv, ite_eq_right hv]
  by_cases h : ∃ j ∈ range n, (2 : ℝ) ^ (j + 1) = v
  · rw [ite_eq_left h]
    obtain ⟨j, hj, rfl⟩ := h
    have hlt : (1 : ℝ) < 2 ^ (j + 1) := one_lt_pow₀ (by norm_num) (by omega)
    have hs : {i ∈ range n | (2 : ℝ) ^ (i + 1) = 2 ^ (j + 1)} = {j} := by
      ext i
      rw [mem_filter, mem_singleton, pow_right_inj₀ (by norm_num : (0 : ℝ) < 2) (by norm_num)]
      simp only [Nat.add_right_cancel_iff]
      exact ⟨And.right, fun e => ⟨e.symm ▸ hj, e⟩⟩
    rw [hs]; simp [hlt.ne, hlt.ne']
  · have hs : {i ∈ range n | (2 : ℝ) ^ (i + 1) = v} = ∅ := by
      ext i
      simp only [mem_filter, notMem_empty, iff_false]
      exact fun hi => h ⟨i, hi.1, hi.2⟩
    rw [hs, ite_eq_right h]; simp [eq_comm]

end CayleyDickson.Tower
