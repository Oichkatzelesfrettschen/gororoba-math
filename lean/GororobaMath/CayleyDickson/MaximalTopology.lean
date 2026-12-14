/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.LevelFive
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Unit maximal annihilators as disjoint copies of the Stiefel manifold

The topology is the finite-dimensional real module topology. The inverse
doubling map reads its discrete sign from a continuous real inner product.
The base map deletes the two zero scalar coordinates of the sedenion frame.
-/

@[expose] public section
noncomputable section
namespace CayleyDickson.Tower.ComplexAxis

scoped instance towerTopology (k : ℕ) : TopologicalSpace (Tower ℝ k) :=
  moduleTopology ℝ (Tower ℝ k)

scoped instance towerModuleTopology (k : ℕ) : IsModuleTopology ℝ (Tower ℝ k) := ⟨rfl⟩

scoped instance towerAdd (k : ℕ) : ContinuousAdd (Tower ℝ k) :=
  IsModuleTopology.toContinuousAdd ℝ _

/-- Unit vectors attaining the annihilator bound, with the real module topology. -/
abbrev TopLocus (k : ℕ) := {x : Tower ℝ k // Maximal x ∧ dot k x x = 1}

def root : ℝ := Real.sqrt 2
theorem root_sq : root * root = 2 := Real.mul_self_sqrt (by norm_num)
theorem root_ne : root ≠ 0 := by
  intro e
  have := root_sq
  rw [e, zero_mul] at this
  norm_num at this

theorem scale_max {k : ℕ} {x : Tower ℝ k} (h : Maximal x) {r : ℝ} (hr : r ≠ 0) :
    Maximal (r • x) := by
  have e : ann (r • x) = ann x := by
    ext z
    change r • x * z = 0 ↔ x * z = 0
    rw [smul_mul_assoc', smul_eq_zero, or_iff_right hr]
  exact ⟨smul_ne_zero hr h.1, by rw [e]; exact h.2⟩

theorem pair_cont {X : Type} [TopologicalSpace X] {k : ℕ} {f g : X → Tower ℝ k}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => mk (f x) (g x)) := by
  let p : Tower ℝ k × Tower ℝ k →ₗ[ℝ] Tower ℝ (k+1) :=
    { toFun := fun x => mk x.1 x.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (IsModuleTopology.continuous_of_linearMap p).comp (hf.prodMk hg)

theorem dot_cont {X : Type} [TopologicalSpace X] {k : ℕ} {f g : X → Tower ℝ k}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => dot k (f x) (g x)) := by
  let D : Tower ℝ k →ₗ[ℝ] Tower ℝ k →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (dot k) (dot_add_left k) (dot_smul_left k) (dot_add_right k)
      (dot_smul_right k)
  exact (IsModuleTopology.continuous_bilinear_of_finite_left D).comp (hf.prodMk hg)

variable {j : ℕ}

theorem turn_norm (a : Tower ℝ (j + 1)) : dot _ (I j * a) (I j * a) = dot _ a a := by
  have hs : star (I j) = -I j := by
    unfold I
    rw [star_mk, neg_mk, star_zero, neg_zero]
  rw [dot_mul_left_of_star_eq_neg hs, iota_mul_iota_mul, dot_neg_right, neg_neg]

theorem branch_norm (s : Bool) (a : Tower ℝ (j + 1)) :
    dot _ (branch s a) (branch s a) = 2 * dot _ a a := by
  cases s <;> simp [branch, dot_mk, dot_neg_left, dot_neg_right, turn_norm, two_mul]

def join (hj : 3 ≤ j) (p : Bool × TopLocus (j + 1)) : TopLocus (j + 2) :=
  ⟨branch p.1 (root⁻¹ • p.2.val), (maximal_iff_branch hj _).mpr
    ⟨_, _, scale_max p.2.property.1 (inv_ne_zero root_ne), rfl⟩, by
    rw [branch_norm, dot_smul_left, dot_smul_right, p.2.property.2, mul_one,
      ← mul_inv, root_sq]
    norm_num⟩

def lower (hj : 3 ≤ j) (x : TopLocus (j + 2)) : TopLocus (j + 1) :=
  ⟨root • reHalf ℝ (j + 1) x.val, by
    obtain ⟨a,s,ha,e⟩ := (maximal_iff_branch hj _).mp x.property.1
    have h := x.property.2
    rw [e, branch_norm] at h
    rw [e]
    change Maximal (root • a) ∧ dot _ (root • a) (root • a) = 1
    exact ⟨scale_max ha root_ne, by rw [dot_smul_left, dot_smul_right, ← mul_assoc, root_sq, h]⟩⟩

def reading (x : TopLocus (j + 2)) : ℝ :=
  dot _ (imHalf ℝ (j + 1) x.val) (I j * reHalf ℝ (j + 1) x.val)

theorem reading_join (hj : 3 ≤ j) (s : Bool) (x : TopLocus (j + 1)) :
    reading (join hj (s,x)) = if s then (2 : ℝ)⁻¹ else -(2 : ℝ)⁻¹ := by
  have e : dot _ (root⁻¹ • x.val) (root⁻¹ • x.val) = (2 : ℝ)⁻¹ := by
    rw [dot_smul_left, dot_smul_right, x.property.2, mul_one, ← mul_inv, root_sq]
  cases s <;> simp [reading, join, branch, reHalf_mk, imHalf_mk, dot_neg_left, turn_norm, e]

theorem join_surj (hj : 3 ≤ j) : Function.Surjective (join hj) := by
  intro x
  obtain ⟨a,s,_,e⟩ := (maximal_iff_branch hj _).mp x.property.1
  refine ⟨(s,lower hj x), Subtype.ext ?_⟩
  change branch s (root⁻¹ • root • reHalf ℝ (j + 1) x.val) = x.val
  rw [smul_smul, inv_mul_cancel₀ root_ne, one_smul, e]
  rfl

def side (x : TopLocus (j + 2)) : Bool := decide (0 < reading x)

theorem split_join (hj : 3 ≤ j) (p : Bool × TopLocus (j + 1)) :
    (side (join hj p), lower hj (join hj p)) = p := by
  obtain ⟨s,x⟩ := p
  refine Prod.ext ?_ (Subtype.ext ?_)
  · change side (join hj (s,x)) = s
    unfold side
    rw [reading_join]
    cases s <;> norm_num
  · change root • root⁻¹ • x.val = x.val
    rw [smul_smul, mul_inv_cancel₀ root_ne, one_smul]

theorem side_cont (hj : 3 ≤ j) : Continuous (side (j := j)) := by
  have h : Continuous (reading (j := j)) :=
    dot_cont ((IsModuleTopology.continuous_of_linearMap (imHalf ℝ (j + 1))).comp
      continuous_subtype_val)
      ((IsModuleTopology.continuous_of_linearMap (mulLeft ℝ (j + 1) (I j))).comp
        ((IsModuleTopology.continuous_of_linearMap (reHalf ℝ (j + 1))).comp continuous_subtype_val))
  rw [continuous_bool_rng true]
  have ht : side ⁻¹' {true} = {x : TopLocus (j + 2) | 0 < reading x} := by
    ext; simp [side]
  rw [ht]
  refine ⟨?_, isOpen_lt continuous_const h⟩
  rw [← isOpen_compl_iff]
  have he : {x : TopLocus (j + 2) | 0 < reading x}ᶜ = {x | reading x < 0} := by
    ext x
    obtain ⟨⟨s,y⟩,rfl⟩ := join_surj hj x
    cases s <;> norm_num [reading_join]
  rw [he]
  exact isOpen_lt h continuous_const

/-- The two signed copies are separated by the continuous reading ±1/2. -/
def splitHomeo (hj : 3 ≤ j) : TopLocus (j + 2) ≃ₜ Bool × TopLocus (j + 1) where
  toFun x := (side x, lower hj x)
  invFun := join hj
  left_inv x := by
    obtain ⟨p,rfl⟩ := join_surj hj x
    exact congrArg (join hj) (split_join hj p)
  right_inv := split_join hj
  continuous_toFun := by
    apply (side_cont hj).prodMk
    exact ((continuous_const (y := root)).smul
      ((IsModuleTopology.continuous_of_linearMap (reHalf ℝ (j + 1))).comp
        continuous_subtype_val)).subtype_mk _
  continuous_invFun := by
    rw [continuous_prod_of_discrete_left]
    intro s
    have h : Continuous (fun x : TopLocus (j + 1) => root⁻¹ • x.val) :=
      (continuous_const (y := root⁻¹)).smul continuous_subtype_val
    have t := (IsModuleTopology.continuous_of_linearMap (mulLeft ℝ (j + 1) (I j))).comp h
    cases s
    · have tn : Continuous (fun x : TopLocus (j + 1) => -(I j * (root⁻¹ • x.val))) := by
        exact (IsModuleTopology.continuous_of_linearMap
          (-(LinearMap.id : Tower ℝ (j + 1) →ₗ[ℝ] Tower ℝ (j + 1)))).comp t
      exact (pair_cont h tn).subtype_mk _
    · exact (pair_cont h t).subtype_mk _

abbrev Seven := Fin 7 → ℝ

def inner7 (u v : Seven) : ℝ := ∑ i, u i * v i

/-- The real Stiefel manifold of ordered orthonormal two-frames in seven coordinates. -/
abbrev Frames := {p : Seven × Seven //
  inner7 p.1 p.1 = 1 ∧ inner7 p.2 p.2 = 1 ∧ inner7 p.1 p.2 = 0}

def slots : BitVec 3 ≃ Fin 8 := BitVec.equivFin.toEquiv

def coords : Tower ℝ 3 ≃ₗ[ℝ] (Fin 8 → ℝ) :=
  (basis ℝ 3).equivFun.trans (LinearEquiv.funCongrLeft ℝ ℝ slots.symm)

theorem coords_re (a : Tower ℝ 3) : coords a 0 = re 3 a := by
  have e : (1 : Tower ℝ 3) = Tower.e ℝ 3 0#3 := by simp
  rw [← dot_one_right, e, dot_eq_sum_repr]
  simp only [repr_e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rfl

def tail7 (a : Tower ℝ 3) : Seven := fun i => coords a i.succ

theorem dot7 (a b : Tower ℝ 3) :
    dot 3 a b = re 3 a * re 3 b + inner7 (tail7 a) (tail7 b) := by
  have e : dot 3 a b = ∑ i, coords a i * coords b i := by
    rw [dot_eq_sum_repr]
    exact (Equiv.sum_comp slots.symm (fun i =>
      (basis ℝ 3).repr a i * (basis ℝ 3).repr b i)).symm
  rw [e, Fin.sum_univ_succ, coords_re, coords_re]
  rfl

def embed7 (u : Seven) : Tower ℝ 3 :=
  coords.symm (Fin.cons (α := fun _ => ℝ) 0 u)

theorem embed_re (u : Seven) : re 3 (embed7 u) = 0 := by
  rw [← coords_re, embed7, LinearEquiv.apply_symm_apply]; rfl

theorem tail_embed (u : Seven) : tail7 (embed7 u) = u := by
  funext i
  simp [tail7, embed7]

theorem embed_tail {a : Tower ℝ 3} (h : re 3 a = 0) : embed7 (tail7 a) = a := by
  apply coords.injective
  rw [embed7, LinearEquiv.apply_symm_apply]
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [coords_re, h]; rfl
  · simp [tail7]

theorem embed_dot (u v : Seven) : dot 3 (embed7 u) (embed7 v) = inner7 u v := by
  rw [dot7, embed_re, zero_mul, zero_add, tail_embed, tail_embed]

def pack (p : Frames) : TopLocus 4 := by
  let a := root⁻¹ • embed7 p.val.1
  let b := root⁻¹ • embed7 p.val.2
  have h : dot 3 a a = (2 : ℝ)⁻¹ := by
    rw [dot_smul_left, dot_smul_right, embed_dot, p.property.1, mul_one, ← mul_inv, root_sq]
  have g : dot 3 b b = (2 : ℝ)⁻¹ := by
    rw [dot_smul_left, dot_smul_right, embed_dot, p.property.2.1, mul_one, ← mul_inv, root_sq]
  have ne : mk a b ≠ 0 := by
    intro e
    have f : a = 0 := congrArg (reHalf ℝ 3) e
    rw [f, dot_zero_left] at h
    norm_num at h
  refine ⟨mk a b, ⟨ne, ?_⟩, by rw [dot_mk, h, g]; norm_num⟩
  have H : Module.finrank ℝ (ann (mk a b)) = 4 := by
    apply (finrank_ker_mulLeft_mk_eq_four_iff (fun r : ℝ => mul_self_nonneg r) ne).mpr
    refine ⟨?_, ?_, ?_, h.trans g.symm, by rw [h]; norm_num⟩
    · rw [← dot_one_right, dot_smul_left, dot_one_right, embed_re, mul_zero]
    · rw [← dot_one_right, dot_smul_left, dot_one_right, embed_re, mul_zero]
    · rw [dot_smul_left, dot_smul_right, embed_dot, p.property.2.2, mul_zero, mul_zero]
  rw [H]; decide

theorem base_data (x : TopLocus 4) :
    let a := reHalf ℝ 3 x.val
    let b := imHalf ℝ 3 x.val
    re 3 a = 0 ∧ re 3 b = 0 ∧ dot 3 a b = 0 ∧
      dot 3 a a = (2 : ℝ)⁻¹ ∧ dot 3 b b = (2 : ℝ)⁻¹ := by
  obtain ⟨⟨a,b⟩,⟨hne,hm⟩,hu⟩ := x
  change Module.finrank ℝ (ann (mk a b)) + 16 = 20 at hm
  change dot 4 (mk a b) (mk a b) = 1 at hu
  rw [dot_mk] at hu
  obtain ⟨ra,rb,hab,he,_⟩ := (finrank_ker_mulLeft_mk_eq_four_iff
    (fun r : ℝ => mul_self_nonneg r) (a := a) (b := b) hne).mp
      (show Module.finrank ℝ (ann (mk a b)) = 4 by omega)
  exact ⟨ra,rb,hab,show dot 3 a a = (2 : ℝ)⁻¹ by linarith,
    show dot 3 b b = (2 : ℝ)⁻¹ by linarith⟩

def unpack (x : TopLocus 4) : Frames :=
  ⟨(tail7 (root • reHalf ℝ 3 x.val), tail7 (root • imHalf ℝ 3 x.val)), by
    obtain ⟨ra,rb,hab,ha,hb⟩ := base_data x
    have h (a b : Tower ℝ 3) (r : re 3 a = 0) :
        inner7 (tail7 (root • a)) (tail7 (root • b)) = 2 * dot 3 a b := by
      have e := dot7 (root • a) (root • b)
      have f : re 3 (root • a) = 0 := by
        rw [← dot_one_right, dot_smul_left, dot_one_right, r, mul_zero]
      rw [f, zero_mul, zero_add, dot_smul_left, dot_smul_right, ← mul_assoc, root_sq] at e
      exact e.symm
    dsimp only
    rw [h _ _ ra, h _ _ rb, h _ _ ra, ha, hb, hab]
    norm_num⟩

theorem tail_cont : Continuous tail7 := by
  apply continuous_pi
  intro i
  exact (continuous_apply i.succ).comp
    (IsModuleTopology.continuous_of_linearMap coords.toLinearMap)

theorem embed_cont : Continuous embed7 := by
  apply (IsModuleTopology.continuous_of_linearMap coords.symm.toLinearMap).comp
    (f := fun u : Seven => Fin.cons (α := fun _ => ℝ) 0 u)
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_const
  · simpa using (continuous_apply (A := fun _ : Fin 7 => ℝ) j)

/-- Unit sedenion maximizers are ordered orthonormal frames in ℝ⁷. -/
def frameHomeo : TopLocus 4 ≃ₜ Frames where
  toFun := unpack
  invFun := pack
  left_inv x := by
    obtain ⟨ra,rb,_,_,_⟩ := base_data x
    have h (a : Tower ℝ 3) (ha : re 3 a = 0) :
        root⁻¹ • embed7 (tail7 (root • a)) = a := by
      have e : re 3 (root • a) = 0 := by
        rw [← dot_one_right, dot_smul_left, dot_one_right, ha, mul_zero]
      rw [embed_tail e, smul_smul, inv_mul_cancel₀ root_ne, one_smul]
    apply Subtype.ext
    dsimp only [unpack, pack]
    rw [h _ ra, h _ rb]
    rfl
  right_inv p := by
    apply Subtype.ext
    dsimp only [pack, unpack, reHalf_mk, imHalf_mk]
    simp only [smul_smul, mul_inv_cancel₀ root_ne, one_smul, tail_embed]
  continuous_toFun := by
    have h (f : Tower ℝ 4 →ₗ[ℝ] Tower ℝ 3) :
        Continuous (fun x : TopLocus 4 => tail7 (root • f x.val)) :=
      tail_cont.comp ((continuous_const (y := root)).smul
        ((IsModuleTopology.continuous_of_linearMap f).comp continuous_subtype_val))
    exact ((h (reHalf ℝ 3)).prodMk (h (imHalf ℝ 3))).subtype_mk _
  continuous_invFun := by
    have h := (continuous_const (y := root⁻¹)).smul embed_cont
    exact (pair_cont (h.comp (continuous_fst.comp continuous_subtype_val))
      (h.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _

/-- BDI Theorem 15.7. The finite discrete factor indexes the disjoint copies. -/
def maximalHomeo : (m : ℕ) → TopLocus (m + 4) ≃ₜ Fin (2 ^ m) × Frames
  | 0 => frameHomeo.trans (Homeomorph.uniqueProd (Fin 1) Frames).symm
  | m + 1 =>
    let e : Bool × Fin (2 ^ m) ≃ Fin (2 ^ (m + 1)) :=
      Fintype.equivOfCardEq (by simp [pow_succ, Nat.mul_comm])
    (splitHomeo (j := m + 3) (by omega)).trans
      ((Homeomorph.prodCongr (Homeomorph.refl Bool) (maximalHomeo m)).trans
        ((Homeomorph.prodAssoc _ _ _).symm.trans
          (Homeomorph.prodCongr e.toHomeomorphOfDiscrete (Homeomorph.refl Frames))))

end CayleyDickson.Tower.ComplexAxis
end
