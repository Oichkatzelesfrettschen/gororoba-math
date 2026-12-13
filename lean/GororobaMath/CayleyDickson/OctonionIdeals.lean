/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.OctonionRootPlanes
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Simplicity and scalar centroid of the real derivation tower

Pass to the quotient by an arbitrary ideal. Distinct eigenvalues
preserve independence of the weight vectors that survive. A single
vanishing weight vector forces both axes and every weight into the
ideal by the coroot brackets. Faithful scalar extension reflects
equality of real ideals.
-/

@[expose] public section

namespace CayleyDickson.Tower.RootPlane

open scoped TensorProduct
open LieAlgebra.ExtendScalars

noncomputable def coroot (r : Fin 6) : ComplexLie :=
  ((dual r).1 : ℂ) • lift (H ℝ false) + ((dual r).2 : ℂ) • lift (H ℝ true)

theorem lift_pair (r : Fin 6) :
    ⁅lift (X ℝ r false), lift (X ℝ r true)⁆ = (-2 : ℂ) • coroot r := by
  have hl (n : ℤ) (x : derivationLie ℝ 3) : lift (n • x) = (n : ℂ) • lift x := by
    rw [Int.cast_smul_eq_zsmul]
    exact map_zsmul (TensorProduct.mk ℝ ℂ (derivationLie ℝ 3) 1) _ _
  have ha (x y : derivationLie ℝ 3) : lift (x+y) = lift x + lift y := TensorProduct.tmul_add _ _ _
  rw [show ⁅lift (X ℝ r false), lift (X ℝ r true)⁆ = lift ⁅X ℝ r false, X ℝ r true⁆ by
    simp only [lift, bracket_tmul, one_mul], lie_pair, hl, ha, hl, hl, coroot, Int.cast_neg,
    Int.cast_ofNat]

theorem coroot_action (r : Fin 6) (p : Fin 6 × Bool) :
    ⁅coroot r, rootVector p⁆ =
      ((if p.2 then -Complex.I else Complex.I) * pairing r p.1) • rootVector p := by
  let z := if p.2 then -Complex.I else Complex.I
  have hz : z * z = -1 := by unfold z; split <;> simp
  have expand (a b : ℂ) (u v w : ComplexLie) :
      ⁅a • u + b • v, w⁆ = a • ⁅u, w⁆ + b • ⁅v, w⁆ := by
    exact (add_lie (a • u) (b • v) w).trans (congrArg₂ (· + ·) (smul_lie a u w) (smul_lie b v w))
  rw [coroot, rootVector, expand, eigen p.1 false hz, eigen p.1 true hz,
    smul_smul, smul_smul, ← add_smul]
  congr 1
  simp only [pairing, speed, Bool.false_eq_true, ↓reduceIte, Int.cast_add, Int.cast_mul, z]
  ring

variable (J : LieIdeal ℂ ComplexLie)

theorem coroot_mem {p : Fin 6 × Bool} (hp : rootVector p ∈ J) : coroot p.1 ∈ J := by
  have h : ⁅lift (X ℝ p.1 true), rootVector p⁆ ∈ J := J.lie_mem hp
  let z := if p.2 then -Complex.I else Complex.I
  have calcPair (u v : ComplexLie) : ⁅v, u + z • v⁆ = -⁅u, v⁆ := by
    have h₁ : ⁅v, u + z • v⁆ = ⁅v,u⁆ + z • ⁅v,v⁆ :=
      (lie_add v u (z • v)).trans (congrArg (⁅v, u⁆ + ·) (lie_smul z v v))
    rw [h₁, lie_self, smul_zero, add_zero, lie_skew]
  rw [rootVector, vector, calcPair _ _, lift_pair, neg_smul, neg_neg] at h
  simpa using J.smul_mem (2 : ℂ)⁻¹ h

theorem propagate {r : Fin 6} (hr : coroot r ∈ J) (p : Fin 6 × Bool)
    (hn : pairing r p.1 ≠ 0) : rootVector p ∈ J := by
  have h : ⁅rootVector p, coroot r⁆ ∈ J := J.lie_mem hr
  rw [← lie_skew, coroot_action, neg_mem_iff] at h
  have hz : (if p.2 then -Complex.I else Complex.I) * (pairing r p.1 : ℂ) ≠ 0 :=
    mul_ne_zero (by split <;> simp) (Int.cast_ne_zero.mpr hn)
  exact (J.toSubmodule.smul_mem_iff hz).mp h

theorem all_vectors {p : Fin 6 × Bool} (hp : rootVector p ∈ J) (q : Fin 6 × Bool) :
    rootVector q ∈ J := by
  obtain ⟨t, ht, hq⟩ := connected p.1 q.1
  exact propagate J (coroot_mem J (propagate J (coroot_mem J hp) (t,false) ht)) q hq

theorem eq_top_of_root {p : Fin 6 × Bool} (hp : rootVector p ∈ J) : J = ⊤ := by
  have hs : ⊤ ≤ J.toSubmodule := by
    rw [← exhaust]
    apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨q, rfl⟩
      exact all_vectors J hp q
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      have ha : coroot 4 ∈ J := coroot_mem J (p := (4,false)) (all_vectors J hp (4,false))
      have hb : coroot 3 ∈ J := coroot_mem J (p := (3,false)) (all_vectors J hp (3,false))
      fin_cases j
      · change lift (H ℝ false) ∈ J
        simpa [coroot, dual] using ha
      · change lift (H ℝ true) ∈ J
        simpa [coroot, dual] using hb
  exact top_unique fun _ _ => hs Submodule.mem_top

theorem disjoint_of_missing (h : ∀ p, rootVector p ∉ J) :
    Disjoint (Submodule.span ℂ (Set.range rootVector)) J.toSubmodule := by
  let U := J.toSubmodule
  have hu : U ≤ U.comap adRegular := fun _ hx => J.lie_mem hx
  let f : Module.End ℂ (ComplexLie ⧸ U) := U.mapQ U adRegular hu
  have hi : LinearIndependent ℂ (U.mkQ ∘ rootVector) := by
    apply f.eigenvectors_linearIndependent' (fun p => Complex.I * signedSpeed p)
    · intro p q he
      exact (separates p).2 q (Int.cast_injective (mul_left_cancel₀ Complex.I_ne_zero he))
    · intro p
      refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
      · change U.mkQ (adRegular (rootVector p)) = _ • U.mkQ (rootVector p)
        rw [show adRegular (rootVector p) = _ from regular_eigen p, map_smul]
      · intro he
        exact h p (Submodule.Quotient.mk_eq_zero U |>.mp he)
  change Disjoint _ U
  rw [← U.ker_mkQ]
  apply Submodule.disjoint_ker_of_finrank_le
  rw [Submodule.map_span, ← Set.range_comp, finrank_span_eq_card hi,
    finrank_span_eq_card independent]

theorem axis_expansion {x : ComplexLie} (hx : x ∈ Submodule.span ℂ (Set.range axes)) :
    ∃ a b : ℂ, x = a • lift (H ℝ false) + b • lift (H ℝ true) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    fin_cases j
    · exact ⟨1, 0, by rw [one_smul, zero_smul, add_zero]; rfl⟩
    · exact ⟨0, 1, by rw [zero_smul, one_smul, zero_add]; rfl⟩
  | zero => exact ⟨0, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,b,rfl⟩ := hx
    obtain ⟨c,d,rfl⟩ := hy
    exact ⟨a+c,b+d,by rw [add_smul, add_smul]; abel⟩
  | smul c x _ hx =>
    obtain ⟨a,b,rfl⟩ := hx
    exact ⟨c*a,c*b,by rw [smul_add, mul_smul, mul_smul]⟩

theorem missing_bot (h : ∀ p, rootVector p ∉ J) : J = ⊥ := by
  apply bot_unique
  intro x hx
  have hr : LinearMap.range adRegular = Submodule.span ℂ (Set.range rootVector) := by
    have he := adRegular.finrank_range_add_finrank_ker
    rw [centralizer, finrank_span_eq_card axes_independent, complex_dimension] at he
    apply Eq.symm
    apply Submodule.eq_of_le_of_finrank_eq vectors_in_range
    rw [finrank_span_eq_card independent]
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at he ⊢
    omega
  have hk : x ∈ LinearMap.ker adRegular := by
    apply LinearMap.mem_ker.mpr
    apply Submodule.disjoint_def.mp (disjoint_of_missing J h)
    · rw [← hr]
      exact ⟨x,rfl⟩
    · exact J.lie_mem hx
  rw [centralizer] at hk
  obtain ⟨a,b,rfl⟩ := axis_expansion hk
  have hz (r : Fin 6) : a * (Complex.I * speed r false) + b * (Complex.I * speed r true) = 0 := by
    have expand (u v w : ComplexLie) :
        ⁅a • u + b • v, w⁆ = a • ⁅u, w⁆ + b • ⁅v, w⁆ :=
      (add_lie (a • u) (b • v) w).trans (congrArg₂ (· + ·) (smul_lie a u w) (smul_lie b v w))
    have hm : ⁅vector r Complex.I, a • lift (H ℝ false) + b • lift (H ℝ true)⁆ ∈ J := J.lie_mem hx
    rw [← lie_skew, expand, eigen r false Complex.I_mul_I, eigen r true Complex.I_mul_I,
      smul_smul, smul_smul, ← add_smul, neg_mem_iff] at hm
    by_contra hn
    exact h (r,false) ((J.toSubmodule.smul_mem_iff hn).mp hm)
  have ha : a = 0 := by simpa [speed, weight] using hz 0
  have hb : b = 0 := by simpa [speed, weight] using hz 1
  change a • _ + b • _ = (0 : ComplexLie)
  rw [ha, hb, zero_smul, zero_smul, add_zero]

theorem complex_simple : LieAlgebra.IsSimple ℂ ComplexLie where
  eq_bot_or_eq_top I := by
    by_cases h : ∀ p, rootVector p ∉ I
    · exact Or.inl (missing_bot I h)
    push Not at h
    obtain ⟨p,hp⟩ := h
    exact Or.inr (eq_top_of_root I hp)
  non_abelian := by
    intro h
    have he := eigen 0 false Complex.I_mul_I
    rw [show speed 0 false = 1 by decide, Int.cast_one, mul_one, trivial_lie_zero] at he
    exact smul_ne_zero Complex.I_ne_zero (vector_ne 0 Complex.I_re) he.symm

noncomputable abbrev RealLie := derivationLie ℝ 3

theorem real_simple : LieAlgebra.IsSimple ℝ RealLie where
  eq_bot_or_eq_top I := by
    have inj (A B : LieIdeal ℝ RealLie) (he : A.baseChange ℂ = B.baseChange ℂ) : A = B := by
      rw [← LieSubmodule.toSubmodule_inj] at he ⊢
      exact Submodule.baseChange_injective (A := ℂ) he
    rcases complex_simple.eq_bot_or_eq_top (I.baseChange ℂ) with h | h
    · exact Or.inl (inj I ⊥ (by rw [LieSubmodule.baseChange_bot]; exact h))
    · exact Or.inr (inj I ⊤ (by rw [LieSubmodule.baseChange_top]; exact h))
  non_abelian := by
    intro h
    have he := eigen 0 false Complex.I_mul_I
    have hb (x y : RealLie) : ⁅lift x, lift y⁆ = 0 := by
      rw [lift, lift, bracket_tmul, trivial_lie_zero, TensorProduct.tmul_zero]
    have hzero (u v w : RealLie) : ⁅lift u, lift v + Complex.I • lift w⁆ = 0 := by
      have ha : ⁅lift u, lift v + Complex.I • lift w⁆ =
          ⁅lift u, lift v⁆ + Complex.I • ⁅lift u, lift w⁆ :=
        (lie_add (lift u) (lift v) (Complex.I • lift w)).trans
          (congrArg (⁅lift u, lift v⁆ + ·) (lie_smul Complex.I (lift u) (lift w)))
      rw [ha, hb, hb, smul_zero, add_zero]
    rw [show speed 0 false = 1 by decide, Int.cast_one, mul_one, vector, hzero] at he
    exact smul_ne_zero Complex.I_ne_zero (vector_ne 0 Complex.I_re) he.symm

theorem complex_centroid (f : Module.End ℂ ComplexLie)
    (hf : ∀ x y : ComplexLie, f ⁅x,y⁆ = ⁅x,f y⁆) : ∃ c : ℂ, ∀ x, f x = c • x := by
  have : Nontrivial ComplexLie := ⟨_, _, rootVector_ne (0,false)⟩
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue f
  let U : LieIdeal ℂ ComplexLie := {
    toSubmodule := f.eigenspace c
    lie_mem := by
      intro x y hy
      have h := Module.End.mem_eigenspace_iff.mp hy
      exact Module.End.mem_eigenspace_iff.mpr ((hf x y).trans
        ((congrArg (⁅x, ·⁆) h).trans (lie_smul c x y))) }
  refine ⟨c, fun x => Module.End.mem_eigenspace_iff.mp ?_⟩
  change x ∈ U
  rcases complex_simple.eq_bot_or_eq_top U with h|h
  · exact False.elim (hc (congrArg LieSubmodule.toSubmodule h))
  · rw [h]; trivial

theorem real_centroid (f : Module.End ℝ RealLie)
    (hf : ∀ x y : RealLie, f ⁅x,y⁆ = ⁅x,f y⁆) : ∃ c : ℝ, ∀ x, f x = c • x := by
  let g : Module.End ℂ ComplexLie := f.baseChange ℂ
  have hg (x y : ComplexLie) : g ⁅x,y⁆ = ⁅x,g y⁆ := by
    induction x using TensorProduct.inductionOn with
    | add a b ha hb => simp only [add_lie, map_add, ha, hb]
    | tmul a u =>
      induction y using TensorProduct.inductionOn with
      | add b c hb hc =>
        have addRight (x y z : ComplexLie) : ⁅x, y + z⁆ = ⁅x,y⁆ + ⁅x,z⁆ := lie_add x y z
        rw [addRight, map_add, map_add, addRight, hb, hc]
      | tmul b v => simp only [g, bracket_tmul, LinearMap.baseChange_tmul, hf]
  obtain ⟨c,hc⟩ := complex_centroid g hg
  refine ⟨c.re, fun x => ?_⟩
  let pr := (TensorProduct.lid ℝ RealLie).toLinearMap.comp
    (TensorProduct.map Complex.reLm (LinearMap.id : RealLie →ₗ[ℝ] RealLie))
  simpa [pr, g, lift, TensorProduct.smul_tmul'] using congrArg pr (hc (lift x))

theorem tower_simple (k : ℕ) (hk : 3 ≤ k) :
    LieAlgebra.IsSimple ℝ (derivationLie ℝ k) where
  eq_bot_or_eq_top I := by
    let e := derivationLieEquiv ℝ k hk
    let U := I.comap e.symm.toLieHom
    rcases real_simple.eq_bot_or_eq_top U with h|h
    · left
      apply bot_unique
      intro x hx
      have hu : e x ∈ U := by
        change e.symm (e x) ∈ I
        rwa [e.symm_apply_apply]
      rw [h] at hu
      exact e.injective (by rw [map_zero]; exact hu)
    · right
      apply top_unique
      intro x _
      have hu : e x ∈ U := by rw [h]; trivial
      change e.symm (e x) ∈ I at hu
      rwa [e.symm_apply_apply] at hu
  non_abelian := by
    intro h
    let e := derivationLieEquiv ℝ k hk
    apply real_simple.non_abelian
    constructor
    intro x y
    apply e.symm.injective
    rw [LieHom.map_lie, map_zero, trivial_lie_zero]

theorem tower_centroid (k : ℕ) (hk : 3 ≤ k) (f : Module.End ℝ (derivationLie ℝ k))
    (hf : ∀ x y : derivationLie ℝ k, f ⁅x,y⁆ = ⁅x,f y⁆) :
    ∃ c : ℝ, ∀ x, f x = c • x := by
  let e := derivationLieEquiv ℝ k hk
  let g := e.toLinearEquiv.toLinearMap.comp (f.comp e.symm.toLinearEquiv.toLinearMap)
  have hg (x y : RealLie) : g ⁅x,y⁆ = ⁅x,g y⁆ := by
    change e (f (e.symm ⁅x,y⁆)) = ⁅x,e (f (e.symm y))⁆
    rw [LieEquiv.map_lie, hf, LieEquiv.map_lie, e.apply_symm_apply]
  obtain ⟨c,hc⟩ := real_centroid g hg
  refine ⟨c, fun x => e.injective ?_⟩
  have h := hc (e x)
  change e (f (e.symm (e x))) = _ at h
  rwa [e.symm_apply_apply, ← map_smul] at h

end CayleyDickson.Tower.RootPlane
