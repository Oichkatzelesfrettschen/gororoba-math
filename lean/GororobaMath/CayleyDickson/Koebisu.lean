/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GeneratedGram
public import GororobaMath.CayleyDickson.LeftMulDeterminant
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# The determinant of left multiplication at level five

Koebisu, arXiv 2608.08232v1, Definitions 3.1 and 3.3 and Theorem 5.3.
A multiset retains repeated eigenvalues, including zero. Each count is
divisible by four. Removing one copy of the squared norm after dividing
the counts leaves seven values. Newton's identities give their product
without a choice of ordering.
-/

@[expose] public section

namespace CayleyDickson.Tower.Koebisu

open Finset Matrix

private theorem quarter (s : Multiset ℝ) (h : ∀ v, 4 ∣ s.count v) :
    ∃ t : Multiset ℝ, s = 4 • t := by
  refine ⟨∑ v ∈ s.toFinset, (s.count v / 4) • ({v} : Multiset ℝ), ?_⟩
  have eq := Finset.sum_multiset_map_count s (fun v => ({v} : Multiset ℝ))
  rw [Multiset.sum_map_singleton] at eq
  rw [Finset.smul_sum]
  refine eq.trans (sum_congr rfl fun v _ => ?_)
  rw [smul_smul, Nat.mul_div_cancel' (h v)]

noncomputable def spectrum (a : Tower ℝ 5) : Multiset ℝ :=
  univ.val.map (gram_isHermitian a).eigenvalues

theorem multiplicity (a : Tower ℝ 5) (v : ℝ) :
    (spectrum a).count v = Module.finrank ℝ (Module.End.eigenspace (gramEnd a) v) := by
  classical
  rw [← finrank_eigenspace_toEuclideanLin_gram,
    ← (Matrix.isSymmetric_toEuclideanLin_iff.mpr (gram_isHermitian a)).card_filter_eigenvalues_eq
      finrank_euclideanSpace v, spectrum, Multiset.count_map]
  change #{i | v = (gram_isHermitian a).eigenvalues i} = _
  refine Finset.card_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm fun i => ?_
  rw [Finset.mem_filter, Finset.mem_filter]
  simp [Matrix.IsHermitian.eigenvalues, Matrix.IsHermitian.eigenvalues₀, eq_comm]

theorem reduce (a : Tower ℝ 5) : ∃ s : Multiset ℝ,
    s.card = 7 ∧ spectrum a = 4 • (dot 5 a a ::ₘ s) := by
  obtain ⟨t, ht⟩ := quarter (spectrum a) fun v => by
    rw [multiplicity]
    exact four_dvd_finrank_eigenspace_gramEnd (k := 4) (by decide) a v
  have hp : 0 < (spectrum a).count (dot 5 a a) := by
    rw [multiplicity, Module.finrank_pos_iff]
    have h1 : (1 : Tower ℝ 5) ≠ 0 := by
      intro e
      have he := congrArg (re 5) e
      rw [re_one, re_zero] at he
      exact one_ne_zero he
    have hm := gram_on_generated (k := 4) a (pairAlgebra_generators _ _).1
    exact ⟨⟨1, hm⟩, 0, fun e => h1 (congrArg Subtype.val e)⟩
  rw [ht, Multiset.count_nsmul] at hp
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem
    (Multiset.count_pos.mp (show 0 < t.count (dot 5 a a) by omega))
  refine ⟨s, ?_, ht⟩
  have hc := congrArg Multiset.card ht
  rw [spectrum, Multiset.card_map, ← Finset.card_def, card_univ,
    Fintype.card_congr BitVec.equivFin.toEquiv, Fintype.card_fin,
    Multiset.card_nsmul, Multiset.card_cons] at hc
  omega

noncomputable def newton (q : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 1 else
    ((-1 : ℝ) ^ (n + 1) *
      ∑ p ∈ antidiagonal n, if _h : p.1 < n then
        (-1 : ℝ) ^ p.1 * newton q p.1 * q p.2 else 0) / n
termination_by n

noncomputable def powerSum (s : Multiset ℝ) (n : ℕ) : ℝ :=
  (s.map (fun x => x ^ n)).sum

theorem newton_eval (s : Multiset ℝ) (n : ℕ) :
    newton (powerSum s) n =
      MvPolynomial.eval (fun i : s => (i : ℝ)) (MvPolynomial.esymm s ℝ n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [newton]
    split
    · subst n
      rw [MvPolynomial.esymm_zero, map_one]
    rename_i hn
    have he := congrArg (MvPolynomial.eval (fun i : s => (i : ℝ)))
      (MvPolynomial.mul_esymm_eq_sum s ℝ n)
    simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum] at he
    rw [div_eq_iff (by exact_mod_cast hn : (n : ℝ) ≠ 0), mul_comm _ (n : ℝ), he]
    congr 1
    rw [Finset.sum_filter]
    refine sum_congr rfl fun p _ => ?_
    split <;> rename_i h
    · rw [ih _ h, MvPolynomial.psum, map_sum]
      simp only [map_pow, MvPolynomial.eval_X]
      rw [powerSum, ← Multiset.map_univ]
      rfl
    · rfl

theorem newton_top (s : Multiset ℝ) :
    newton (powerSum s) s.card = s.prod := by
  classical
  rw [newton_eval, MvPolynomial.esymm, ← Multiset.card_coe s, ← Finset.card_univ,
    Finset.powersetCard_self, Finset.sum_singleton, map_prod]
  simp only [MvPolynomial.eval_X]
  exact s.prod_eq_prod_coe.symm

theorem trace_power (a : Tower ℝ 5) (n : ℕ) :
    (gram a ^ n).trace = powerSum (spectrum a) n := by
  have h := (gram_isHermitian a).spectral_theorem
  rw [h, ← map_pow, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← mul_assoc]
  simp only [SetLike.coe_mem, Unitary.star_mul_self_of_mem, RCLike.ofReal_real_eq_id,
    CompTriple.comp_eq, diagonal_pow, one_mul, trace_diagonal, powerSum, spectrum,
    Multiset.map_map]
  rfl

noncomputable def q (a : Tower ℝ 5) (n : ℕ) : ℝ :=
  (gram a ^ n).trace / 4 - dot 5 a a ^ n

noncomputable def D14 (a : Tower ℝ 5) : ℝ := newton (q a) 7

theorem identify (a : Tower ℝ 5) {s : Multiset ℝ}
    (hs : spectrum a = 4 • (dot 5 a a ::ₘ s)) : q a = powerSum s := by
  funext n
  rw [q, trace_power, hs, powerSum, Multiset.map_nsmul, Multiset.sum_nsmul,
    Multiset.map_cons, Multiset.sum_cons, powerSum]
  norm_num
  ring

theorem determinant (a : Tower ℝ 5) :
    LinearMap.det (mulLeft ℝ 5 a) = dot 5 a a ^ 2 * D14 a ^ 2 := by
  obtain ⟨s, hc, hs⟩ := reduce a
  have hd : D14 a = s.prod := by rw [D14, identify a hs, ← hc, newton_top]
  have he : LinearMap.det (mulLeft ℝ 5 a) ^ 2 = (spectrum a).prod := by
    have eq := (gram_isHermitian a).det_eq_prod_eigenvalues
    change (gram a).det = (spectrum a).prod at eq
    refine Eq.trans ?_ eq
    unfold Tower.gram
    rw [det_mul, det_transpose, LinearMap.det_toMatrix, sq]
  rw [hs, Multiset.prod_nsmul, Multiset.prod_cons, ← hd] at he
  have hp := det_mulLeft_nonneg (k := 4) a
  have hn := mul_nonneg (sq_nonneg (dot 5 a a)) (sq_nonneg (D14 a))
  rw [← sq_eq_sq₀ hp hn, he]
  ring

end CayleyDickson.Tower.Koebisu
