/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.AnnihilatorBound
public import GororobaMath.CayleyDickson.AlignedPairSpectrum
public import GororobaMath.CayleyDickson.TwoTermNullity

/-!
# The real annihilator spectrum

Two basis terms realize every admissible dimension below half the
ambient dimension. Isotropic doubling realizes the upper interval.
-/

@[expose] public section

namespace CayleyDickson.Tower

open Module

private theorem ne_zero_of_small_kernel {n : ℕ} {x : Tower ℝ n}
    (h : finrank ℝ (LinearMap.ker (mulLeft ℝ n x)) < 2 ^ n) : x ≠ 0 := by
  intro hx
  subst x
  have full : LinearMap.ker (mulLeft ℝ n 0) = ⊤ := by
    apply top_unique
    intro y _
    exact zero_mul y
  rw [full, finrank_top, finrank_eq] at h
  exact lt_irrefl _ h

/-- BDI Theorem 13.2 with the nonzero restriction explicit. -/
theorem exists_annihilator_finrank_iff_of_two_le {n d : ℕ} (hn : 2 ≤ n) :
    (∃ a : Tower ℝ n, a ≠ 0 ∧ finrank ℝ (LinearMap.ker (mulLeft ℝ n a)) = d) ↔
      4 ∣ d ∧ d + 4 * n ≤ 2 ^ n + 4 := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain _ | n := n
    · omega
    exact ⟨four_dvd_finrank_ker_mulLeft_of_ne_zero (by omega) ha,
      finrank_ker_mulLeft_add_le hn a ha⟩
  rintro ⟨hd, hb⟩
  induction n, hn using Nat.le_induction generalizing d with
  | base =>
    have hd0 : d = 0 := by norm_num at hb; omega
    have he : LinearMap.ker (mulLeft ℝ 2 1) = ⊥ :=
      LinearMap.ker_eq_bot'.2 fun y hy => (one_mul y).symm.trans hy
    have hz : finrank ℝ (LinearMap.ker (mulLeft ℝ 2 1)) = 0 := by rw [he, finrank_bot]
    exact ⟨1, ne_zero_of_small_kernel (by rw [hz]; decide), hz.trans hd0.symm⟩
  | succ n hn ih =>
    have hp : 4 ∣ 2 ^ n := pow_dvd_pow 2 hn
    rw [pow_succ] at hb
    by_cases h : d < 2 ^ n
    · obtain ⟨v, rfl⟩ := hd
      obtain ⟨i, j, -, -, -, eij⟩ := exists_alignedPairCount_eq (n + 1) v (by
        rw [Nat.add_sub_cancel]
        omega)
      have he := (finrank_ker_mulLeft_e_add_e_of_charZero (K := ℝ) (n + 1) i j).trans eij
      exact ⟨_, ne_zero_of_small_kernel (by rw [he, pow_succ]; omega), he⟩
    · let r := d - 2 ^ n + 4
      have hr : 4 ∣ r := by unfold r; omega
      obtain ⟨a, ha, he⟩ := ih hr (by unfold r; omega)
      obtain ⟨y, hy⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
        (show 0 < finrank ℝ (LinearMap.ker (mulLeft ℝ n a)) by rw [he]; unfold r; omega)
      obtain _ | n := n
      · omega
      obtain ⟨h1, hi⟩ := real_dot_one_eq_zero_and_dot_mk_zero_one_of_mul_eq_zero
        (show a * y.val = 0 from y.property) (fun h0 => hy (Subtype.ext h0))
      have hs := finrank_ker_isotropic (by omega) ha h1 hi
      rw [he] at hs
      refine ⟨mk a (mk (0 : Tower ℝ n) 1 * a), ?_, hs.trans ?_⟩
      · exact fun h0 => ha (congrArg (reHalf ℝ (n + 1)) h0)
      unfold r
      have : 4 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) hn
      omega

/-- The complete real spectrum for nonzero inputs, including the complex level. -/
theorem exists_annihilator_finrank_iff {n d : ℕ} (hn : 1 ≤ n) :
    (∃ a : Tower ℝ n, a ≠ 0 ∧ finrank ℝ (LinearMap.ker (mulLeft ℝ n a)) = d) ↔
      4 ∣ d ∧ d + 4 * n ≤ 2 ^ n + 4 := by
  rcases hn.eq_or_lt with rfl | h
  · constructor
    · rintro ⟨a, ha, rfl⟩
      rw [finrank_ker_mulLeft_eq_zero_of_le_three (by decide) ha]
      decide
    · rintro ⟨hd, hb⟩
      have hd0 : d = 0 := by norm_num at hb; omega
      have h1 : (1 : Tower ℝ 1) ≠ 0 := by
        intro h
        have he := congrArg (re 1) h
        change (1 : ℝ) = 0 at he
        exact one_ne_zero he
      exact ⟨1, h1, (finrank_ker_mulLeft_eq_zero_of_le_three (by decide) h1).trans hd0.symm⟩
  exact exists_annihilator_finrank_iff_of_two_le h

end CayleyDickson.Tower
