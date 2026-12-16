/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Clifford.RadonBound
public import Mathlib.GroupTheory.OrderOfElement

/-!
# The integer obstruction in Adams's vector field argument

Adams, Vector fields on spheres (1962), §8, Lemma 8.1, uses an even
exponent n = m/2. Writing n = (2a+1) 2^(f+1) makes that condition explicit.
The argument starts at 9 and doubles the exponent by squaring.
The congruence from the topological operations remains a separate obligation.
-/

@[expose] public section
namespace Clifford.AdamsArithmetic
open CayleyDickson.Tower

theorem factor (a f : ℕ) :
    ∃ z : ℤ, (3 : ℤ) ^ ((2 * a + 1) * 2 ^ (f + 1)) =
      1 + 2 ^ (f + 3) * (2 * z + 1) := by
  induction f with
  | zero =>
    induction a with
    | zero => exact ⟨0, by norm_num⟩
    | succ a ih =>
      obtain ⟨z, hz⟩ := ih
      refine ⟨81 * z + 45, ?_⟩
      rw [show (2 * (a + 1) + 1) * 2 ^ (0 + 1) =
        (2 * a + 1) * 2 ^ (0 + 1) + 4 by omega, pow_add, hz]
      ring
  | succ f ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨z + 2 ^ (f + 1) * (2 * z + 1) ^ 2, ?_⟩
    rw [pow_succ 2 (f + 1), ← mul_assoc, pow_mul, hz]
    ring

theorem obstruction (a f : ℕ) (N : ℤ) :
    ¬(2 : ℤ) ^ (f + 4) ∣
      (2 * N - 1) * (3 ^ ((2 * a + 1) * 2 ^ (f + 1)) - 1) := by
  obtain ⟨z, hz⟩ := factor a f
  rw [hz, add_sub_cancel_left, mul_left_comm, pow_succ 2 (f + 3)]
  intro h
  obtain ⟨t, ht⟩ := h
  rw [mul_assoc] at ht
  have e := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ (f + 3) ≠ 0) ht
  have u : 2 * (2 * N * z + N - z - t) = 1 := by linarith
  omega

theorem odd_control : ¬(4 : ℤ) ∣ 3 ^ 1 - 1 := by decide

theorem adams_index {n p q r : ℕ} (hn : 0 < n) (hp : Odd p) (h : 2 * n ∣ q * r)
    (hle : p * n < q * r) : hurwitzRadon (q * r - p * n) = hurwitzRadon n := by
  obtain ⟨s, hs⟩ := h
  have hr : q * r = (2 * s) * n := by rw [hs]; ring
  rw [hr] at hle ⊢
  have hs' := lt_of_mul_lt_mul_right hle (Nat.zero_le n)
  have hodd : Odd (2 * s - p) := by
    obtain ⟨a, ha⟩ := hp
    exact ⟨s - a - 1, by omega⟩
  have hz : (2 * s - p).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by
      rw [← even_iff_two_dvd]
      exact Nat.not_even_iff_odd.mpr hodd)
  rw [← Nat.sub_mul, hurwitzRadon, hurwitzRadon,
    Nat.factorization_mul (by omega) hn.ne', Finsupp.add_apply, hz, zero_add]

theorem operation_obstruction {A : Type*} [AddCommGroup A] (u v : A) (a f : ℕ)
    (N : ℤ) (ord : addOrderOf v = 2 ^ (f + 3)) :
    let c : ℤ := 3 ^ ((2 * a + 1) * 2 ^ (f + 1))
    c • (u + N • v) ≠ c • u + ((c - 1) / 2) • v + N • v := by
  intro c h
  rw [smul_add, add_assoc, add_left_cancel_iff, smul_smul, ← add_smul] at h
  have hd : (addOrderOf v : ℤ) ∣ c * N - ((c - 1) / 2 + N) := by
    rw [addOrderOf_dvd_iff_zsmul_eq_zero, sub_smul, h, sub_self]
  rw [ord, Nat.cast_pow, Nat.cast_ofNat] at hd
  have even : 2 * ((c - 1) / 2) = c - 1 := by
    obtain ⟨z, hz⟩ := factor a f
    unfold c
    rw [hz, add_sub_cancel_left, pow_succ 2 (f + 2), mul_right_comm]
    omega
  apply obstruction a f N
  change (2 : ℤ) ^ (f + 4) ∣ (2 * N - 1) * (c - 1)
  rw [pow_succ 2 (f + 3), show (2 * N - 1) * (c - 1) =
    (c * N - ((c - 1) / 2 + N)) * 2 by linear_combination even]
  obtain ⟨t, ht⟩ := hd
  exact ⟨t, by rw [ht]; ring⟩

theorem odd_exponent (a : ℕ) : ¬(4 : ℤ) ∣ 3 ^ (2 * a + 1) - 1 := by
  have h : ∃ z : ℤ, (3 : ℤ) ^ (2 * a + 1) = 4 * z + 3 := by
    induction a with
    | zero => exact ⟨0, by norm_num⟩
    | succ a ih =>
      obtain ⟨z, hz⟩ := ih
      refine ⟨9 * z + 6, ?_⟩
      rw [show 2 * (a + 1) + 1 = 2 * a + 1 + 2 by omega, pow_add, hz]
      ring
  obtain ⟨z, hz⟩ := h
  rw [hz]
  omega

end Clifford.AdamsArithmetic
