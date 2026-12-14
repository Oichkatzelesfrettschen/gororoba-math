/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.QuaternionPlane
public import GororobaMath.CayleyDickson.GramEigenspaceQuaternion
public import GororobaMath.CayleyDickson.AnnihilatorBound

/-!
# The quaternion contribution to Gram eigenspaces

A quaternion pair supplies four fixed directions for the Gram operator
of its first axis. Orthogonality separates the other eigenvalues.
For a unit with imaginary halves the adjoined unit supplies the second
axis. A pure complex scalar acts through a scalar Gram operator.
-/

@[expose] public section

namespace CayleyDickson.Tower.QuaternionPair

open Module

variable {k : ℕ} {a b : Tower ℝ k}

theorem gram_fixed (h : QuaternionPair a b) :
    LinearMap.range (embed a b) ≤ Module.End.eigenspace (gramEnd a) 1 := by
  intro x hx
  have ha : a ∈ LinearMap.range (embed a b) := ⟨e ℝ 2 1, by rw [embed_e]; rfl⟩
  rw [Module.End.mem_eigenspace_iff, gramEnd_apply, star_eq_neg_of_re_eq_zero h.left_pure,
    neg_mul, ← h.associative ha ha hx, mul_self_eq_neg_smul_of_re_eq_zero h.left_pure,
    h.left_unit, one_smul, neg_mul, one_mul, neg_neg, one_smul]

theorem fixed_split (h : QuaternionPair a b) :
    Module.End.eigenspace (gramEnd a) 1 =
      LinearMap.range (embed a b) ⊔ (Module.End.eigenspace (gramEnd a) 1 ⊓ perp a b) := by
  refine le_antisymm ?_ (sup_le h.gram_fixed inf_le_left)
  intro x hx
  have hm : x ∈ LinearMap.range (embed a b) ⊔ perp a b := by
    rw [h.complementary.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hm
  exact Submodule.mem_sup.mpr ⟨u, hu, v, ⟨by
    simpa using Submodule.sub_mem _ hx (h.gram_fixed hu), hv⟩, rfl⟩

theorem fixed_finrank (h : QuaternionPair a b) :
    finrank ℝ (Module.End.eigenspace (gramEnd a) 1) =
      4 + finrank ℝ (Module.End.eigenspace (gramEnd a) 1 ⊓ perp a b : Submodule ℝ _) := by
  have e := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (embed a b))
    (Module.End.eigenspace (gramEnd a) 1 ⊓ perp a b : Submodule ℝ _)
  rw [← h.fixed_split, (h.complementary.disjoint.mono_right inf_le_right).eq_bot,
    finrank_bot, add_zero, LinearMap.finrank_range_of_inj h.injective, finrank_eq] at e
  exact e

theorem adjoined {p q : Tower ℝ k} (hp : re k p = 0) (hq : re k q = 0)
    (hu : dot (k + 1) (Tower.mk p q) (Tower.mk p q) = 1) :
    QuaternionPair (Tower.mk p q) (Tower.mk (0 : Tower ℝ k) 1) := by
  have hi : re (k + 1) (Tower.mk (0 : Tower ℝ k) 1) = 0 := by
    rw [re_mk, ← dot_one_right, dot_zero_left]
  have ho : dot (k + 1) (Tower.mk p q) (Tower.mk (0 : Tower ℝ k) 1) = 0 := by
    rw [dot_mk, dot_zero_right, dot_one_right, hq, zero_add]
  refine ⟨hp, hi, hu, ?_, ho, ?_, ?_⟩
  · rw [dot_mk, dot_zero_left, zero_add, dot_one_right, re_one]
  · rw [mul_comm_neg_of_dot_eq_zero (show re (k+1) (Tower.mk p q) = 0 from hp) hi ho,
      mul_neg, mul_iota_mul_of_pure (star_eq_neg_of_re_eq_zero hp)
        (star_eq_neg_of_re_eq_zero hq), neg_neg,
      mul_self_eq_neg_smul_of_re_eq_zero (show re (k+1) (Tower.mk p q) = 0 from hp),
      hu, one_smul, mul_neg, mul_one]
  · simp only [mk_mul_mk, mul_zero, star_one, one_mul, zero_sub, star_zero,
      add_zero, neg_mk]

theorem away_perp (h : QuaternionPair a b) {μ : ℝ} (hne : μ ≠ 1) :
    Module.End.eigenspace (gramEnd a) μ ≤ perp a b := by
  intro x hx q
  have hq := h.gram_fixed (show embed a b q ∈ LinearMap.range (embed a b) from ⟨q, rfl⟩)
  rw [Module.End.mem_eigenspace_iff] at hx hq
  have eq : dot k (gramEnd a x) (embed a b q) = dot k x (gramEnd a (embed a b q)) := by
    rw [gramEnd_apply, gramEnd_apply, (dot_mul_adjoint k (star a) _ _).1, star_star,
      (dot_mul_adjoint k a x _).1]
  rw [hx, hq, one_smul, dot_smul_left] at eq
  exact (mul_eq_zero.mp (show (μ - 1) * dot k x (embed a b q) = 0 by
    rw [sub_mul, eq, one_mul, sub_self])).resolve_left (sub_ne_zero.mpr hne)

theorem perp_multiplicity {a b : Tower ℝ (k + 1)} (h : QuaternionPair a b)
    (hk : 1 ≤ k) (μ : ℝ) :
    4 ∣ finrank ℝ (Module.End.eigenspace (gramEnd a) μ ⊓ perp a b : Submodule ℝ _) := by
  have hd := four_dvd_finrank_eigenspace_gramEnd hk a μ
  by_cases he : μ = 1
  · subst μ
    rw [h.fixed_finrank] at hd
    omega
  · rw [inf_eq_left.mpr (h.away_perp he)]
    exact hd

theorem complex_gram (r s : ℝ) (x : Tower ℝ (k + 1)) :
    gramEnd (cs r s) x = (r ^ 2 + s ^ 2) • x := by
  have hz : star (0 : Tower ℝ k) = -0 := by rw [star_zero, neg_zero]
  have e := gramEnd_add_cs hz hz r s x
  rw [show Tower.mk (0 : Tower ℝ k) 0 = 0 from rfl, zero_add, gramEnd_apply 0,
    star_zero, zero_mul, zero_add] at e
  exact e

end CayleyDickson.Tower.QuaternionPair
