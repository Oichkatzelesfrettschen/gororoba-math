/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramPlane
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Spectral decomposition perpendicular to a quaternion pair

Moreno indexes the spaces by nonnegative square roots of the Gram
eigenvalues. The perpendicular spaces at zero and one recover the
left kernel and the restricted associator kernel respectively.
The adjoined pair specializes the decomposition to doubly pure units.
-/

@[expose] public section

namespace CayleyDickson.Tower

open Module

variable {k : ℕ} {a b x y : Tower ℝ k}

theorem gram_span (a : Tower ℝ k) :
    (⨆ μ : ℝ, Module.End.eigenspace (gramEnd a) μ) = ⊤ := by
  let φ : Tower ℝ k ≃ₗ[ℝ] EuclideanSpace ℝ (BitVec k) :=
    (basis ℝ k).equivFun.trans (WithLp.linearEquiv 2 ℝ (BitVec k → ℝ)).symm
  have hφ : ∀ y, Matrix.toEuclideanLin (gram a) (φ y) = φ (gramEnd a y) := by
    intro y
    simp only [φ, LinearEquiv.trans_apply, Module.Basis.equivFun_apply, Matrix.toLpLin_apply]
    rw [gramEnd_apply, ← gram_mulVec_repr]
    rfl
  have hs := Matrix.isSymmetric_toEuclideanLin_iff.mpr (gram_isHermitian a)
  have he := Submodule.orthogonal_eq_bot_iff.mp hs.orthogonalComplement_iSup_eigenspaces_eq_bot
  apply top_unique
  intro x _
  have aux : (⨆ μ : ℝ, Module.End.eigenspace (Matrix.toEuclideanLin (gram a)) μ) ≤
      (⨆ μ : ℝ, Module.End.eigenspace (gramEnd a) μ).comap φ.symm.toLinearMap := by
    refine iSup_le fun μ z hz => ?_
    apply Submodule.mem_comap.mpr
    apply (le_iSup (fun r => Module.End.eigenspace (gramEnd a) r) μ)
    rw [Module.End.mem_eigenspace_iff] at hz ⊢
    apply φ.injective
    change φ (gramEnd a (φ.symm z)) = φ (μ • φ.symm z)
    rw [← hφ, map_smul, LinearEquiv.apply_symm_apply, hz]
  rw [he] at aux
  simpa using Submodule.mem_comap.mp (aux (Submodule.mem_top (x := φ x)))

theorem gram_orthogonal {μ ν : ℝ} (hne : μ ≠ ν)
    (hx : x ∈ Module.End.eigenspace (gramEnd a) μ)
    (hy : y ∈ Module.End.eigenspace (gramEnd a) ν) : dot k x y = 0 := by
  rw [Module.End.mem_eigenspace_iff] at hx hy
  have eq : dot k (gramEnd a x) y = dot k x (gramEnd a y) := by
    rw [gramEnd_apply, gramEnd_apply, (dot_mul_adjoint k (star a) _ _).1, star_star,
      (dot_mul_adjoint k a x _).1]
  rw [hx, hy, dot_smul_left, dot_smul_right] at eq
  exact (mul_eq_zero.mp (show (μ - ν) * dot k x y = 0 by
    rw [sub_mul, eq, sub_self])).resolve_left (sub_ne_zero.mpr hne)

namespace QuaternionPair

noncomputable def morenoSpace (a b : Tower ℝ k) (t : ℝ) : Submodule ℝ (Tower ℝ k) :=
  Module.End.eigenspace (gramEnd a) (t ^ 2) ⊓ perp a b

theorem mem_moreno (h : QuaternionPair a b) (t : ℝ) :
    x ∈ morenoSpace a b t ↔ a * (a * x) = -(t ^ 2) • x ∧ x ∈ perp a b := by
  rw [morenoSpace, Submodule.mem_inf, Module.End.mem_eigenspace_iff, gramEnd_apply,
    star_eq_neg_of_re_eq_zero h.left_pure, neg_mul, neg_eq_iff_eq_neg, neg_smul]

theorem moreno_zero (h : QuaternionPair a b) :
    morenoSpace a b 0 = LinearMap.ker (mulLeft ℝ k a) := by
  rw [morenoSpace, zero_pow (by decide : 2 ≠ 0),
    inf_eq_left.mpr (h.away_perp zero_ne_one), Module.End.eigenspace_zero, ker_gramEnd]

theorem moreno_one (h : QuaternionPair a b) :
    x ∈ morenoSpace a b 1 ↔ a * a * x - a * (a * x) = 0 ∧ x ∈ perp a b := by
  rw [h.mem_moreno, one_pow, neg_smul, one_smul, sub_eq_zero,
    mul_self_eq_neg_smul_of_re_eq_zero h.left_pure, h.left_unit, one_smul,
    neg_mul, one_mul, eq_comm]

theorem moreno_independent (a b : Tower ℝ k) :
    iSupIndep (fun t : Set.Ici (0 : ℝ) => morenoSpace a b t) := by
  have hi : Function.Injective (fun t : Set.Ici (0 : ℝ) => (t : ℝ) ^ 2) := by
    intro u v he
    apply Subtype.ext
    have hu : 0 ≤ (u : ℝ) := u.property
    have hv : 0 ≤ (v : ℝ) := v.property
    change (u : ℝ) ^ 2 = (v : ℝ) ^ 2 at he
    nlinarith
  exact ((gramEnd a).eigenspaces_iSupIndep.comp hi).mono fun _ => inf_le_left

theorem moreno_span (h : QuaternionPair a b) :
    (⨆ t : Set.Ici (0 : ℝ), morenoSpace a b t) = perp a b := by
  let U := ⨆ t : Set.Ici (0 : ℝ), morenoSpace a b t
  let H := LinearMap.range (embed a b)
  have hu : U ≤ perp a b := iSup_le fun _ => inf_le_right
  have hs : (⊤ : Submodule ℝ (Tower ℝ k)) ≤ H ⊔ U := by
    rw [← gram_span a]
    apply iSup_le
    intro μ
    by_cases he : μ = 1
    · subst μ
      rw [h.fixed_split]
      refine sup_le_sup_left ?_ _
      have hl : morenoSpace a b 1 ≤ U :=
        le_iSup (fun t : Set.Ici (0 : ℝ) => morenoSpace a b t) ⟨1, zero_le_one⟩
      simpa only [morenoSpace, one_pow] using hl
    intro z hz
    by_cases h0 : z = 0
    · rw [h0]
      exact Submodule.zero_mem _
    have hp : 0 ≤ μ := by
      have hn := dot_self_nonneg (fun t : ℝ => mul_self_nonneg t) k (a * z)
      rw [dot_mul_self_eq_dot_gramEnd, Module.End.mem_eigenspace_iff.mp hz, dot_smul_right] at hn
      have hd := dot_self_nonneg (fun t : ℝ => mul_self_nonneg t) k z
      have hpos := lt_of_le_of_ne hd (Ne.symm (fun e =>
        h0 (eq_zero_of_dot_self_eq_zero (fun t : ℝ => mul_self_nonneg t) e)))
      exact nonneg_of_mul_nonneg_left hn hpos
    apply (show U ≤ H ⊔ U from le_sup_right)
    apply (le_iSup (fun t : Set.Ici (0 : ℝ) => morenoSpace a b t)
      ⟨Real.sqrt μ, Real.sqrt_nonneg μ⟩)
    simp only [morenoSpace, Real.sq_sqrt hp, Submodule.mem_inf]
    exact ⟨hz, h.away_perp he hz⟩
  refine le_antisymm hu ?_
  intro z hz
  obtain ⟨u, h1, v, h2, rfl⟩ := Submodule.mem_sup.mp (hs (Submodule.mem_top (x := z)))
  have h3 : u ∈ perp a b := by simpa using Submodule.sub_mem _ hz (hu h2)
  rw [Submodule.disjoint_def.mp h.complementary.disjoint u h1 h3, zero_add]
  exact h2

theorem moreno_multiplicity {a b : Tower ℝ (k + 1)} (h : QuaternionPair a b)
    (hk : 1 ≤ k) (t : ℝ) : 4 ∣ finrank ℝ (morenoSpace a b t) :=
  h.perp_multiplicity hk (t ^ 2)

theorem moreno_orthogonal {s t : Set.Ici (0 : ℝ)} (hne : s ≠ t)
    (hx : x ∈ morenoSpace a b s) (hy : y ∈ morenoSpace a b t) :
    dot k x y = 0 := by
  apply gram_orthogonal _ hx.1 hy.1
  intro e
  apply hne
  apply Subtype.ext
  have hs : 0 ≤ (s : ℝ) := s.property
  have ht : 0 ≤ (t : ℝ) := t.property
  nlinarith

end QuaternionPair
end CayleyDickson.Tower
