/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.OctonionIdeals
public import Mathlib.Algebra.Lie.CartanSubalgebra
public import Mathlib.Algebra.Lie.Weights.Cartan

/-!
# The complex octonion derivation roots in simple coordinates

The span of the commuting axes normalizes only itself. Independence
of generalized weight spaces isolates each of the twelve lines
in the direct sum. The normalized opposite brackets give the
Cartan entries of type G₂.
-/

@[expose] public section

namespace CayleyDickson.Tower.RootPlane

open LieAlgebra.ExtendScalars
open scoped TensorProduct

theorem axes_commute_span {x y : ComplexLie} (hx : x ∈ Submodule.span ℂ (Set.range axes))
    (hy : y ∈ Submodule.span ℂ (Set.range axes)) : ⁅x,y⁆ = 0 := by
  have h : ⁅lift (H ℝ false), lift (H ℝ true)⁆ = 0 := by
    rw [lift, lift, bracket_tmul, lie_axes, TensorProduct.tmul_zero]
  have h' : ⁅lift (H ℝ true), lift (H ℝ false)⁆ = 0 := by rw [← lie_skew, h, neg_zero]
  obtain ⟨a,b,rfl⟩ := axis_expansion hx
  obtain ⟨c,d,rfl⟩ := axis_expansion hy
  have left (u v w : ComplexLie) :
      ⁅a • u + b • v, w⁆ = a • ⁅u, w⁆ + b • ⁅v, w⁆ :=
    (add_lie (a • u) (b • v) w).trans (congrArg₂ (· + ·) (smul_lie a u w) (smul_lie b v w))
  have right (u v w : ComplexLie) :
      ⁅w,c • u + d • v⁆ = c • ⁅w,u⁆ + d • ⁅w,v⁆ :=
    (lie_add w (c • u) (d • v)).trans (congrArg₂ (· + ·) (lie_smul c w u) (lie_smul d w v))
  simp only [left, right, h, h', lie_self, smul_zero, add_zero]

noncomputable def cartan : LieSubalgebra ℂ ComplexLie where
  toSubmodule := Submodule.span ℂ (Set.range axes)
  lie_mem' hx hy := by rw [axes_commute_span hx hy]; exact Submodule.zero_mem _

theorem regular_mem : regular ∈ cartan := by
  have h (i : Fin 2) : axes i ∈ cartan := Submodule.subset_span ⟨i,rfl⟩
  exact cartan.add_mem (h 0) (cartan.smul_mem (6 : ℂ) (h 1))

theorem range_eq_weights :
    LinearMap.range adRegular = Submodule.span ℂ (Set.range rootVector) := by
  have he := adRegular.finrank_range_add_finrank_ker
  rw [centralizer, finrank_span_eq_card axes_independent, complex_dimension] at he
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_eq vectors_in_range
  rw [finrank_span_eq_card independent]
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at he ⊢
  omega

theorem cartan_abelian : IsLieAbelian cartan := by
  constructor
  intro x y
  apply Subtype.ext
  exact axes_commute_span x.property y.property

instance : cartan.IsCartanSubalgebra where
  nilpotent := by
    have := cartan_abelian
    infer_instance
  self_normalizing := by
    apply le_antisymm _ cartan.le_normalizer
    intro x hx
    change x ∈ Submodule.span ℂ (Set.range axes)
    rw [← centralizer]
    apply LinearMap.mem_ker.mpr
    apply Submodule.disjoint_def.mp disjoint
    · rw [← range_eq_weights]
      exact ⟨x,rfl⟩
    · exact (cartan.mem_normalizer_iff' x).mp hx regular regular_mem

abbrev Row := Fin 6 × Bool

theorem eigenvalue_exists (p : Row) (x : cartan) :
    ∃ c : ℂ, ⁅x.val, rootVector p⁆ = c • rootVector p := by
  obtain ⟨a,b,h⟩ := axis_expansion (x := x.val) x.property
  let z := if p.2 then -Complex.I else Complex.I
  have hz : z * z = -1 := by unfold z; split <;> simp
  refine ⟨a * (z * speed p.1 false) + b * (z * speed p.1 true), ?_⟩
  have expand (u v w : ComplexLie) :
      ⁅a • u + b • v, w⁆ = a • ⁅u, w⁆ + b • ⁅v, w⁆ :=
    (add_lie (a • u) (b • v) w).trans (congrArg₂ (· + ·) (smul_lie a u w) (smul_lie b v w))
  rw [h, expand, rootVector, eigen p.1 false hz, eigen p.1 true hz, smul_smul, smul_smul, add_smul]

noncomputable def root (p : Row) (x : cartan) : ℂ := (eigenvalue_exists p x).choose

theorem root_eval (p : Row) (x : cartan) :
    ⁅x.val, rootVector p⁆ = root p x • rootVector p :=
  (eigenvalue_exists p x).choose_spec

theorem root_regular (p : Row) :
    root p ⟨regular, regular_mem⟩ = Complex.I * signedSpeed p :=
  smul_left_injective ℂ (rootVector_ne p)
    ((root_eval p ⟨regular,regular_mem⟩).symm.trans (regular_eigen p))

theorem root_ne (p : Row) : root p ≠ 0 := by
  intro h
  have he := root_regular p
  rw [h, Pi.zero_apply] at he
  exact (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr (separates p).1)) he.symm

theorem root_injective : Function.Injective root := by
  intro p q h
  have he := root_regular p
  rw [h, root_regular] at he
  exact (separates p).2 q (Int.cast_injective (mul_left_cancel₀ Complex.I_ne_zero he.symm))

noncomputable def space (χ : cartan → ℂ) : Submodule ℂ ComplexLie :=
  (LieAlgebra.rootSpace cartan χ).toSubmodule

theorem in_space (p : Row) : rootVector p ∈ space (root p) := by
  apply LieModule.weightSpace_le_genWeightSpace
  exact (LieModule.mem_weightSpace _ _).mpr (root_eval p)

theorem space_independent : iSupIndep space := by
  exact LieSubmodule.iSupIndep_toSubmodule.mpr
    (LieModule.iSupIndep_genWeightSpace ℂ cartan ComplexLie)

theorem zero_space : space 0 = Submodule.span ℂ (Set.range axes) := by
  unfold space
  rw [LieAlgebra.rootSpace_zero_eq]
  rfl

theorem space_le {χ : cartan → ℂ} (hn : χ ≠ 0) (S : Submodule ℂ ComplexLie)
    (hS : S ≤ space χ) (h : ∀ p, root p = χ → rootVector p ∈ S) : space χ ≤ S := by
  let W := ⨆ (ψ : cartan → ℂ) (_ : ψ ≠ χ), space ψ
  have cover : ⊤ ≤ S ⊔ W := by
    rw [← exhaust]
    apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨p, rfl⟩
      by_cases hp : root p = χ
      · exact Submodule.mem_sup_left (h p hp)
      · have hle : space (root p) ≤ W :=
          le_iSup_of_le (root p) (le_iSup_of_le hp le_rfl)
        exact Submodule.mem_sup_right (hle (in_space p))
    · rw [← zero_space]
      exact le_sup_of_le_right (le_iSup_of_le 0 (le_iSup_of_le (Ne.symm hn) le_rfl))
  intro x hx
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp (cover (Submodule.mem_top : x ∈ ⊤))
  have hm : v ∈ space χ := by simpa using (space χ).sub_mem hx (hS hu)
  have he := Submodule.disjoint_def.mp (space_independent χ) v hm hv
  rwa [he, add_zero]

theorem root_line (p : Row) : space (root p) = ℂ ∙ rootVector p := by
  have hl : ℂ ∙ rootVector p ≤ space (root p) :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (in_space p))
  refine le_antisymm (space_le (root_ne p) _ hl ?_) hl
  intro q h
  rw [root_injective h]
  exact Submodule.mem_span_singleton_self _

theorem roots_exact (χ : cartan → ℂ) :
    χ ≠ 0 ∧ space χ ≠ ⊥ ↔ ∃ p, root p = χ := by
  constructor
  · rintro ⟨hn,hs⟩
    by_contra h
    exact hs (bot_unique (space_le hn ⊥ bot_le fun p hp => False.elim (h ⟨p,hp⟩)))
  · rintro ⟨p,rfl⟩
    refine ⟨root_ne p, fun h => rootVector_ne p ?_⟩
    have hm := in_space p
    rwa [h, Submodule.mem_bot] at hm

noncomputable def axisH (t : Bool) : cartan :=
  ⟨-Complex.I • lift (H ℝ t), cartan.smul_mem _ (by
    cases t
    · exact (show axes 0 ∈ cartan from Submodule.subset_span ⟨0,rfl⟩)
    · exact (show axes 1 ∈ cartan from Submodule.subset_span ⟨1,rfl⟩))⟩

def coord (p : Row) (t : Bool) : ℤ := (if p.2 then -1 else 1) * speed p.1 t

theorem root_axis (p : Row) (t : Bool) :
    root p (axisH t) = (coord p t : ℂ) := by
  apply smul_left_injective ℂ (rootVector_ne p)
  dsimp only
  rw [← root_eval]
  let z := if p.2 then -Complex.I else Complex.I
  have hz : z * z = -1 := by unfold z; split <;> simp
  change ⁅-Complex.I • lift (H ℝ t), vector p.1 z⁆ = _ • vector p.1 z
  have hs (a : ℂ) (x y : ComplexLie) : ⁅a • x,y⁆ = a • ⁅x,y⁆ := smul_lie a x y
  rw [hs, eigen p.1 t hz, smul_smul, ← mul_assoc]
  congr 1
  unfold z coord
  split <;> simp

def short : Row := (0,false)
def long : Row := (4,true)

theorem coordinates_det :
    coord short false * coord long true - coord short true * coord long false = -1 := by
  rfl

noncomputable def dualH (p : Row) : cartan :=
  ⟨(if p.2 then Complex.I else -Complex.I) • coroot p.1, by
    apply cartan.smul_mem
    exact cartan.add_mem (cartan.smul_mem _ (show axes 0 ∈ cartan from
      Submodule.subset_span ⟨0,rfl⟩)) (cartan.smul_mem _ (show axes 1 ∈ cartan from
      Submodule.subset_span ⟨1,rfl⟩))⟩

theorem eval_dual (p q : Row) : root q (dualH p) =
    (if p.2 = q.2 then (1 : ℂ) else -1) * pairing p.1 q.1 := by
  apply smul_left_injective ℂ (rootVector_ne q)
  dsimp only
  rw [← root_eval]
  have hs (a : ℂ) (x y : ComplexLie) : ⁅a • x,y⁆ = a • ⁅x,y⁆ := smul_lie a x y
  change ⁅(if p.2 then Complex.I else -Complex.I) • coroot p.1, rootVector q⁆ = _
  rw [hs, coroot_action, smul_smul, ← mul_assoc]
  congr 1
  cases hp : p.2 <;> cases hq : q.2 <;> simp

theorem dual_normalization (p : Row) : root p (dualH p) = 2 := by
  simp [eval_dual, normalized]

theorem cartan_entries :
    root short (dualH short) = 2 ∧ root long (dualH short) = -3 ∧
    root short (dualH long) = -1 ∧ root long (dualH long) = 2 := by
  simp only [eval_dual]
  norm_num [short, long, pairing, dual, weight]

def simpleCoordinates (p : Row) : ℤ × ℤ :=
  (coord p false - 2 * coord p true, -coord p true)

def positive : Finset (ℤ × ℤ) :=
  {(1,0), (0,1), (1,1), (2,1), (3,1), (3,2)}

/-- Twelve signed rows against six positive pairs and their negatives take 42 ms
with Lean 4.35.0 and asynchronous elaboration disabled. -/
theorem coordinate_set :
    Finset.univ.image simpleCoordinates = positive ∪ positive.image (fun z => -z) := by
  decide +kernel

theorem root_formula (p : Row) (x : cartan) (a b : ℂ)
    (h : x.val = a • lift (H ℝ false) + b • lift (H ℝ true)) :
    root p x = Complex.I * (a * coord p false + b * coord p true) := by
  apply smul_left_injective ℂ (rootVector_ne p)
  dsimp only
  rw [← root_eval, h]
  let z := if p.2 then -Complex.I else Complex.I
  have hz : z * z = -1 := by unfold z; split <;> simp
  have expand (u v w : ComplexLie) :
      ⁅a • u + b • v, w⁆ = a • ⁅u, w⁆ + b • ⁅v, w⁆ :=
    (add_lie (a • u) (b • v) w).trans (congrArg₂ (· + ·) (smul_lie a u w) (smul_lie b v w))
  rw [expand, rootVector, eigen p.1 false hz, eigen p.1 true hz, smul_smul, smul_smul, ← add_smul]
  congr 1
  unfold coord z
  split <;> push_cast <;> ring

theorem root_coordinates (p : Row) :
    root p = (simpleCoordinates p).1 • root short + (simpleCoordinates p).2 • root long := by
  funext x
  obtain ⟨a,b,h⟩ := axis_expansion (x := x.val) x.property
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
  simp only [root_formula _ x a b h, simpleCoordinates,
    zsmul_eq_mul, show coord short false = 1 by rfl, show coord short true = 0 by rfl,
    show coord long false = -2 by rfl, show coord long true = -1 by rfl]
  push_cast
  ring

theorem g2_roots (χ : cartan → ℂ) :
    χ ≠ 0 ∧ space χ ≠ ⊥ ↔ ∃ z ∈ positive ∪ positive.image (fun z => -z),
      χ = z.1 • root short + z.2 • root long := by
  rw [roots_exact, ← coordinate_set]
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ p), root_coordinates p⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨p,root_coordinates p⟩

theorem opposite_bracket (p : Row) :
    ⁅rootVector p, rootVector (p.1, !p.2)⁆ = (-4 : ℂ) • (dualH p).val := by
  have expand (a b : ℂ) (u v : ComplexLie) :
      ⁅u + a • v,u + b • v⁆ = (b - a) • ⁅u,v⁆ := by
    have left (w : ComplexLie) : ⁅u + a • v,w⁆ = ⁅u,w⁆ + a • ⁅v,w⁆ :=
      (add_lie u (a • v) w).trans (congrArg (⁅u,w⁆ + ·) (smul_lie a v w))
    have right (w : ComplexLie) : ⁅w,u + b • v⁆ = ⁅w,u⁆ + b • ⁅w,v⁆ :=
      (lie_add w u (b • v)).trans (congrArg (⁅w,u⁆ + ·) (lie_smul b w v))
    rw [left, right, right, lie_self, lie_self, ← lie_skew u v, sub_smul]
    module
  simp only [rootVector, vector, expand, lift_pair, dualH, smul_smul]
  congr 1
  cases p.2 <;> simp <;> ring

theorem simple_independent : LinearIndependent ℂ ![root short, root long] := by
  rw [linearIndependent_fin2]
  refine ⟨root_ne long, ?_⟩
  intro a h
  change a • root long = root short at h
  have h₁ := congrFun h (axisH true)
  have h₂ := congrFun h (axisH false)
  rw [Pi.smul_apply, root_axis, root_axis, show coord long true = -1 by rfl,
    show coord short true = 0 by rfl] at h₁
  rw [Pi.smul_apply, root_axis, root_axis, show coord short false = 1 by rfl] at h₂
  have ha : a = 0 := by simpa using h₁
  simp [ha] at h₂

/-- The tensor extension of restriction identifies the entire tower with this model. -/
noncomputable def towerComplexEquiv (k : ℕ) (hk : 3 ≤ k) :
    (ℂ ⊗[ℝ] (derivationLie ℝ k)) ≃ₗ⁅ℂ⁆ ComplexLie :=
  { LinearEquiv.baseChange ℝ ℂ _ _ (derivationLieEquiv ℝ k hk).toLinearEquiv with
    map_lie' := by
      intro x y
      exact (LieAlgebra.ExtendScalars.map (AlgHom.id ℝ ℂ)
        (derivationLieEquiv ℝ k hk).toLieHom).map_lie x y }

/-- The complexified real tower has the twelve roots of type G₂ in an independent pair. -/
theorem tower_g2 (k : ℕ) (hk : 3 ≤ k) :
    Nonempty ((ℂ ⊗[ℝ] (derivationLie ℝ k)) ≃ₗ⁅ℂ⁆ ComplexLie) ∧
    cartan.IsCartanSubalgebra ∧ LinearIndependent ℂ ![root short, root long] ∧
    ∀ χ : cartan → ℂ, (χ ≠ 0 ∧ space χ ≠ ⊥ ↔ ∃ z ∈ positive ∪ positive.image (fun z => -z),
      χ = z.1 • root short + z.2 • root long) :=
  ⟨⟨towerComplexEquiv k hk⟩, inferInstance, simple_independent, g2_roots⟩

end CayleyDickson.Tower.RootPlane
