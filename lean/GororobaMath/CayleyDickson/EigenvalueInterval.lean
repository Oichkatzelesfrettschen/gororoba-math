/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GeneratedGram
public import GororobaMath.CayleyDickson.GramPower
public import GororobaMath.CayleyDickson.MulNormBound

/-!
# The real interval of normalized Gram eigenvalues

Biss, Christensen, Dugger and Isaksen, arXiv 0905.2987v1, Theorem 8.3.
An indicator test at quartic equality gives the upper endpoint.
Positive nullity gives zero. Mixing the pure operand with a scalar
moves either eigenvalue toward one without changing its eigenvector.
The multiplicity lemma assumes quartic equality. Applying it to every
maximal annihilator as in Theorem 8.2 requires the converse implication.
-/

@[expose] public section
namespace CayleyDickson.Tower

open Finset Module

theorem quartic_multiplicity (n : ℕ) (a : Tower ℝ (n + 3)) (hu : dot _ a a = 1)
    (he : 12 * (gram a * gram a).trace = (2 ^ (n + 3) : ℝ) ^ 2 + 32)
    (v : ℝ) (hv : v ≠ 0) :
    finrank ℝ (Module.End.eigenspace (gramEnd a) v) =
      (if 1 = v then 8 else 0) + 4 * #{j ∈ range n | (2 : ℝ) ^ (j + 1) = v} := by
  classical
  let ev := (gram_isHermitian a).eigenvalues
  have hm : #{i | ev i = v} = finrank ℝ (Module.End.eigenspace (gramEnd a) v) := by
    rw [← finrank_eigenspace_toEuclideanLin_gram,
      ← (Matrix.isSymmetric_toEuclideanLin_iff.mpr (gram_isHermitian a)).card_filter_eigenvalues_eq
        finrank_euclideanSpace v]
    refine Finset.card_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm fun i => ?_
    simp [ev, Matrix.IsHermitian.eigenvalues, Matrix.IsHermitian.eigenvalues₀]
  have h := GramClip.extremal_tests n a hu he
    (fun r => if r = v then (1 : ℝ) else 0) (ite_eq_right (Ne.symm hv))
  simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at h
  rw [← hm]
  split <;> rename_i h1
  · rw [ite_eq_left h1, mul_one] at h
    exact_mod_cast h
  · rw [ite_eq_right h1, mul_zero] at h
    exact_mod_cast h

theorem quartic_profile (n : ℕ) (a : Tower ℝ (n + 3)) (hu : dot _ a a = 1)
    (he : 12 * (gram a * gram a).trace = (2 ^ (n + 3) : ℝ) ^ 2 + 32) (v : ℝ) :
    finrank ℝ (Module.End.eigenspace (normalizedGram a) v) =
      if v = 0 then 2 ^ (n + 3) - (8 + 4 * n)
      else (if 1 = v then 8 else 0) + 4 * #{j ∈ range n | (2 : ℝ) ^ (j + 1) = v} := by
  rw [normalizedGram, hu, inv_one, one_smul]
  split <;> rename_i hv
  · subst v
    rw [Module.End.eigenspace_zero, ker_gramEnd, ← GramClip.nullity n a hu he,
      Nat.add_sub_cancel]
  · exact quartic_multiplicity n a hu he v hv

private theorem interpolate_gram {n : ℕ} (a : Tower ℝ n) (hu : dot n a a = 1)
    (hp : dot n a 1 = 0) (v : ℝ) (hv : 0 < finrank ℝ (Module.End.eigenspace (gramEnd a) v))
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ b : Tower ℝ n, dot n b b = 1 ∧
      Module.End.HasEigenvalue (normalizedGram b) (t * v + (1 - t)) := by
  let r := Real.sqrt t
  let s := Real.sqrt (1 - t)
  have hr : r ^ 2 = t := Real.sq_sqrt ht.1
  have hs : s ^ 2 = 1 - t := Real.sq_sqrt (sub_nonneg.mpr ht.2)
  let b := r • a + s • (1 : Tower ℝ n)
  have hb : dot n b b = 1 := by
    simp only [b, dot_add_left, dot_add_right, dot_smul_left, dot_smul_right,
      dot_comm n (1 : Tower ℝ n) a, hp, hu, GramExtremum.dot_one_one]
    nlinarith
  refine ⟨b, hb, ?_⟩
  have hne := Module.finrank_pos_iff.mp hv
  obtain ⟨x, hx⟩ := exists_ne (0 : Module.End.eigenspace (gramEnd a) v)
  apply Module.End.hasEigenvalue_of_hasEigenvector
  refine ⟨?_, show (x : Tower ℝ n) ≠ 0 from fun h => hx (Subtype.ext h)⟩
  have hx' := Module.End.mem_eigenspace_iff.mp x.property
  rw [dot_one_right] at hp
  have ha := star_eq_neg_of_re_eq_zero hp
  rw [gramEnd_apply, ha, neg_mul] at hx'
  rw [Module.End.mem_eigenspace_iff, normalizedGram, hb, inv_one, one_smul,
    ← hs, ← hr, gramEnd_apply]
  simp only [b, star_add, star_smul', ha, star_one, add_mul, mul_add, smul_mul_assoc',
    mul_smul_comm', one_mul, neg_mul]
  rw [neg_eq_iff_eq_neg.mp hx']
  module

theorem eigenvalue_interval (n : ℕ) (μ : ℝ) (hl : 0 ≤ μ) (hr : μ ≤ 2 ^ (n + 1)) :
    ∃ b : Tower ℝ (n + 4), dot _ b b = 1 ∧
      Module.End.HasEigenvalue (normalizedGram b) μ := by
  obtain ⟨a, hu, hp, _, he⟩ := GramExtremum.exists_witness (n + 1)
  rcases le_total μ 1 with h|h
  · have hd := GramClip.nullity (n + 1) a hu he
    have hpos : 8 + 4 * (n + 1) < 2 ^ (n + 4) := by
      clear * - n
      induction n with
      | zero => decide
      | succ n ih =>
        rw [pow_succ]
        omega
    have hv : 0 < finrank ℝ (Module.End.eigenspace (gramEnd a) 0) := by
      rw [Module.End.eigenspace_zero, ker_gramEnd]
      exact Nat.pos_of_ne_zero (fun e => by rw [e, zero_add] at hd; exact hpos.ne hd)
    simpa using interpolate_gram a hu hp 0 hv (1 - μ) ⟨by linarith, by linarith⟩
  · let m := (2 : ℝ) ^ (n + 1)
    have hm : 1 < m := one_lt_pow₀ (by norm_num) (by omega)
    have hv : 0 < finrank ℝ (Module.End.eigenspace (gramEnd a) m) := by
      rw [quartic_multiplicity (n + 1) a hu he m (by linarith)]
      have hc : 0 < #{j ∈ range (n+1) | (2 : ℝ) ^ (j+1) = m} :=
        card_pos.mpr ⟨n, mem_filter.mpr ⟨mem_range.mpr (by omega), rfl⟩⟩
      omega
    let t := (μ - 1) / (m - 1)
    have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr h) (by linarith),
        (div_le_one (by linarith : 0 < m - 1)).mpr (by change μ ≤ m at hr; linarith)⟩
    have eq : t * m + (1 - t) = μ := by
      have e : t * (m - 1) = μ - 1 := div_mul_cancel₀ _ (by linarith)
      linarith
    simpa only [eq] using interpolate_gram a hu hp m hv t ht

theorem unit_eigenvalue_iff (n : ℕ) (μ : ℝ) :
    (∃ b : Tower ℝ (n + 4), dot _ b b = 1 ∧
      Module.End.HasEigenvalue (normalizedGram b) μ) ↔ μ ∈ Set.Icc (0 : ℝ) (2 ^ (n + 1)) := by
  refine ⟨?_, fun h => eigenvalue_interval n μ h.1 h.2⟩
  rintro ⟨b, hb, he⟩
  obtain ⟨x, hx, hne⟩ := he.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff, normalizedGram, hb, inv_one, one_smul] at hx
  have hd : 0 < dot _ x x :=
    lt_of_le_of_ne (dot_self_nonneg (fun r : ℝ => mul_self_nonneg r) _ x)
      (Ne.symm fun e => hne (eq_zero_of_dot_self_eq_zero (fun r : ℝ => mul_self_nonneg r) e))
  have hl := dot_self_nonneg (fun r : ℝ => mul_self_nonneg r) _ (b * x)
  have hr := dot_mul_self_le (by omega) b x
  rw [dot_mul_self_eq_dot_gramEnd, hx, dot_smul_right] at hl hr
  rw [hb, one_mul] at hr
  exact ⟨nonneg_of_mul_nonneg_left hl hd, le_of_mul_le_mul_right hr hd⟩

theorem normalizedGram_scale {k : ℕ} (b : Tower ℝ k) {r : ℝ} (hr : r ≠ 0) :
    normalizedGram (r • b) = normalizedGram b := by
  apply LinearMap.ext
  intro x
  simp only [normalizedGram, LinearMap.smul_apply, gramEnd_apply, star_smul',
    smul_mul_assoc', mul_smul_comm', dot_smul_left, dot_smul_right, smul_smul]
  congr 1
  rw [mul_inv, mul_inv]
  calc
    _ = (r⁻¹ * r) * (r⁻¹ * r) * (dot k b b)⁻¹ := by ring
    _ = _ := by rw [inv_mul_cancel₀ hr, one_mul, one_mul]

theorem eigenvalue_iff (n : ℕ) (μ : ℝ) :
    (∃ b : Tower ℝ (n + 4), b ≠ 0 ∧
      Module.End.HasEigenvalue (normalizedGram b) μ) ↔ μ ∈ Set.Icc (0 : ℝ) (2 ^ (n + 1)) := by
  rw [← unit_eigenvalue_iff]
  constructor
  · rintro ⟨b, hb, he⟩
    have hp : 0 < dot _ b b :=
      lt_of_le_of_ne (dot_self_nonneg (fun r : ℝ => mul_self_nonneg r) _ b)
        (Ne.symm fun e => hb (eq_zero_of_dot_self_eq_zero (fun r : ℝ => mul_self_nonneg r) e))
    let d := Real.sqrt (dot _ b b)
    have hd : d ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
    refine ⟨d⁻¹ • b, ?_, by rw [normalizedGram_scale _ (inv_ne_zero hd)]; exact he⟩
    have hsq : d ^ 2 = dot _ b b := Real.sq_sqrt hp.le
    rw [dot_smul_left, dot_smul_right, ← hsq, sq, ← mul_assoc d⁻¹ d d,
      inv_mul_cancel₀ hd, one_mul, inv_mul_cancel₀ hd]
  · rintro ⟨b, hb, he⟩
    refine ⟨b, ?_, he⟩
    rintro rfl
    rw [dot_zero_left] at hb
    exact zero_ne_one hb

end CayleyDickson.Tower
