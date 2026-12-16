/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import GororobaMath.Clifford.SignedComposition

/-!
# Inertia of a real composition form

A vector of negative square yields an isometry to the negative form.
Sylvester inertia then forces equal positive and negative indices.
-/

@[expose] public section
noncomputable section
namespace Clifford.Inertia
open Module QuadraticForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

theorem split (Q : QuadraticForm ℝ V) (nd : Q.radical = ⊥)
    (L : V → V →ₗ[ℝ] V) (comp : ∀ a x, Q (L a x) = Q a * Q x)
    (a : V) (neg : Q a < 0) :
    QuadraticMap.Equivalent Q (-Q) ∧ sigPos Q = sigNeg Q ∧
      2 * sigPos Q = finrank ℝ V := by
  let u := (Real.sqrt (-Q a))⁻¹ • a
  have hu : Q u = -1 := by
    unfold u
    rw [QuadraticMap.map_smul, smul_eq_mul, ← mul_inv,
      Real.mul_self_sqrt (by linarith), inv_neg, neg_mul, inv_mul_cancel₀ neg.ne]
  have scale (x : V) : Q (L u x) = -Q x := by rw [comp, hu, neg_one_mul]
  have inj : Function.Injective (L u) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    suffices x ∈ Q.radical by simpa [nd] using this
    rw [QuadraticMap.mem_radical_iff']
    have e := scale x
    rw [hx, map_zero] at e
    refine ⟨by linarith, fun y => ?_⟩
    have h := scale (x + y)
    rw [map_add, hx, zero_add, scale] at h
    exact neg_injective h.symm
  let f := LinearEquiv.ofBijective (L u)
    ⟨inj, (LinearMap.injective_iff_surjective (f := L u)).mp inj⟩
  have eq : QuadraticMap.Equivalent Q (-Q) := by
    refine ⟨⟨f, fun x => ?_⟩⟩
    change -Q (L u x) = Q x
    rw [scale, neg_neg]
  have h : sigPos Q = sigNeg Q := eq.sigPos_eq.trans sigPos_neg
  have d := sigPos_add_sigNeg_add_radical (Q := Q)
  rw [nd, finrank_bot, add_zero, ← h, ← two_mul] at d
  exact ⟨eq, h, d⟩

theorem dichotomy (Q : QuadraticForm ℝ V) (nd : Q.radical = ⊥)
    (L : V → V →ₗ[ℝ] V) (comp : ∀ a x, Q (L a x) = Q a * Q x) :
    Q.PosDef ∨ (QuadraticMap.Equivalent Q (-Q) ∧ sigPos Q = sigNeg Q ∧
      2 * sigPos Q = finrank ℝ V) := by
  by_cases h : ∃ a, Q a < 0
  · obtain ⟨a, ha⟩ := h
    exact Or.inr (split Q nd L comp a ha)
  push Not at h
  left
  apply QuadraticMap.posDef_of_nonneg h
  intro x hx
  suffices x ∈ Q.radical by simpa [nd] using this
  rw [QuadraticMap.mem_radical_iff']
  refine ⟨hx, fun y => ?_⟩
  have e : QuadraticMap.polar Q x y = 0 := by
    by_contra p
    let t := (-Q y - 1) / QuadraticMap.polar Q x y
    have ht : t * QuadraticMap.polar Q x y = -Q y - 1 := div_mul_cancel₀ _ p
    have hp := Q.polar_smul_left t x y
    rw [smul_eq_mul, ht] at hp
    unfold QuadraticMap.polar at hp
    rw [QuadraticMap.map_smul, hx, smul_zero] at hp
    linarith [h (t • x + y)]
  unfold QuadraticMap.polar at e
  linarith

theorem dimensions {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B : LinearMap.BilinForm ℝ V) (L : V →ₗ[ℝ] End ℝ V)
    (symm : B.IsSymm) (nd : ∀ x, (∀ y, B x y = 0) → x = 0)
    (comp : ∀ a x, B (L a x) (L a x) = B a a * B x x)
    (e : V) (one : B e e = 1) (unit : L e = 1) :
    (finrank ℝ V = 1 ∨ finrank ℝ V = 2 ∨ finrank ℝ V = 4 ∨ finrank ℝ V = 8) ∧
    (B.toQuadraticMap.PosDef ∨
      (sigPos B.toQuadraticMap = sigNeg B.toQuadraticMap ∧
        (sigPos B.toQuadraticMap = 1 ∨ sigPos B.toQuadraticMap = 2 ∨
          sigPos B.toQuadraticMap = 4))) := by
  have d := SignedComposition.dimension B L symm nd comp e one unit
  refine ⟨d, ?_⟩
  have r : B.toQuadraticMap.radical = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨z, h⟩ := QuadraticMap.mem_radical_iff'.mp hx
    apply nd
    intro y
    change B x x = 0 at z
    specialize h y
    change B (x + y) (x + y) = B y y at h
    simp only [map_add, LinearMap.add_apply, symm.eq y x, z] at h
    linarith
  rcases dichotomy B.toQuadraticMap r L comp with hd | ⟨_, h, i⟩
  · exact Or.inl hd
  · exact Or.inr ⟨h, by omega⟩

end Clifford.Inertia
