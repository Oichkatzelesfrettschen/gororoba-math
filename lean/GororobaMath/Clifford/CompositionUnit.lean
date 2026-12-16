/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recovering a two-sided identity from a left identity

Right multiplication by the left identity is an isometry, even in
split signature. Undoing it in the first argument gives a unital
product. The original product retains this isometry as a twist.
-/

@[expose] public section
namespace Clifford.CompositionUnit

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

theorem normalize (B : LinearMap.BilinForm ℝ V) (L : V →ₗ[ℝ] Module.End ℝ V)
    (symm : B.IsSymm) (nd : ∀ x, (∀ y, B x y = 0) → x = 0)
    (comp : ∀ a x, B (L a x) (L a x) = B a a * B x x)
    (e : V) (one : B e e = 1) (unit : L e = 1) :
    ∃ (T : V ≃ₗ[ℝ] V) (U : V →ₗ[ℝ] Module.End ℝ V),
      T e = e ∧ (∀ x y, B (T x) (T y) = B x y) ∧
      U e = 1 ∧ (∀ x, U x e = x) ∧
      (∀ a x, B (U a x) (U a x) = B a a * B x x) ∧
      (∀ x, L x = U (T x)) := by
  let R := L.flip e
  have eval (x : V) : R x = L x e := rfl
  have norm (x : V) : B (R x) (R x) = B x x := by rw [eval, comp, one, mul_one]
  have iso (x y : V) : B (R x) (R y) = B x y := by
    have h := norm (x + y)
    simp only [map_add, LinearMap.add_apply, norm] at h
    have hs (u v : V) : B u v = B v u := symm.eq u v
    rw [hs (R y) (R x), hs y x] at h
    linarith
  have inj : Function.Injective R := by
    refine (injective_iff_map_eq_zero R).mpr fun x hx => nd x fun y => ?_
    rw [← iso, hx, map_zero, LinearMap.zero_apply]
  let T := LinearEquiv.ofInjectiveEndo R inj
  have te : T e = e := by change L e e = e; rw [unit]; rfl
  refine ⟨T, L.comp T.symm.toLinearMap, te, iso, ?_, ?_, ?_, ?_⟩
  · change L (T.symm e) = 1
    rw [show T.symm e = e from T.symm_apply_eq.mpr te.symm, unit]
  · intro x
    exact T.apply_symm_apply x
  · intro a x
    change B (L (T.symm a) x) (L (T.symm a) x) = _
    rw [comp]
    have h : B (T (T.symm a)) (T (T.symm a)) = B (T.symm a) (T.symm a) := iso _ _
    rw [T.apply_symm_apply] at h
    rw [← h]
  · intro x
    exact congrArg L (T.symm_apply_apply x).symm

/-- On the real plane the product is conjugation of the first
argument followed by complex multiplication. -/
noncomputable def twist : (ℝ × ℝ) →ₗ[ℝ] Module.End ℝ (ℝ × ℝ) :=
  LinearMap.mk₂ ℝ (fun x y => (x.1*y.1+x.2*y.2, x.1*y.2-x.2*y.1))
    (by intros; ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk] <;> ring)
    (by intros; ext <;>
      simp only [Prod.smul_fst, smul_eq_mul, Prod.smul_snd, Prod.smul_mk] <;> ring)
    (by intros; ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk] <;> ring)
    (by intros; ext <;>
      simp only [Prod.smul_fst, smul_eq_mul, Prod.smul_snd, Prod.smul_mk] <;> ring)

noncomputable def plane : LinearMap.BilinForm ℝ (ℝ × ℝ) :=
  LinearMap.mk₂ ℝ (fun x y => x.1*y.1+x.2*y.2)
    (by intros; simp only [Prod.fst_add, Prod.snd_add]; ring)
    (by intros; simp only [Prod.smul_fst, smul_eq_mul, Prod.smul_snd]; ring)
    (by intros; simp only [Prod.fst_add, Prod.snd_add]; ring)
    (by intros; simp only [Prod.smul_fst, smul_eq_mul, Prod.smul_snd]; ring)

theorem left_only :
    plane.IsSymm ∧ (∀ x, (∀ y, plane x y = 0) → x = 0) ∧
    (∀ a x, plane (twist a x) (twist a x) = plane a a * plane x x) ∧
    plane (1,0) (1,0) = 1 ∧ twist (1,0) = 1 ∧
    ¬∃ e, ∀ x, twist x e = x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    intro x y
    simp only [plane, LinearMap.mk₂_apply, RingHom.id_apply]
    ring
  · intro x h
    apply Prod.ext
    · simpa [plane] using h (1,0)
    · simpa [plane] using h (0,1)
  · intro a x
    simp only [plane, twist, LinearMap.mk₂_apply]
    ring
  · simp [plane]
  · apply LinearMap.ext; intro x; ext <;> simp [twist]
  · rintro ⟨e,h⟩
    have h₁ := congrArg Prod.fst (h (1,0))
    have h₂ := congrArg Prod.snd (h (0,1))
    simp only [twist, LinearMap.mk₂_apply, one_mul, zero_mul, add_zero, sub_zero,
      Prod.mk.eta, zero_add, zero_sub] at h₁ h₂
    linarith

/-- Even an equivalence of sets preserving multiplication would
transport a right identity back to the plane. -/
theorem no_unital_model {W : Type*} (op : W → W → W) (u : W)
    (hu : ∀ w, op w u = w) (f : (ℝ × ℝ) ≃ W) :
    ¬∀ x y, f (twist x y) = op (f x) (f y) := by
  intro h
  apply left_only.2.2.2.2.2
  refine ⟨f.symm u, fun x => f.injective ?_⟩
  rw [h, Equiv.apply_symm_apply, hu]

/-- Swapping the first factor in the coordinatewise product preserves
the split quadratic form Q(x) = x₁x₂. -/
noncomputable def swapped : (ℝ × ℝ) →ₗ[ℝ] Module.End ℝ (ℝ × ℝ) :=
  LinearMap.mk₂ ℝ (fun x y => (x.2*y.1, x.1*y.2))
    (by intros; ext <;> simp [add_mul]) (by intros; ext <;> simp [mul_assoc])
    (by intros; ext <;> simp [mul_add]) (by intros; ext <;> simp [mul_left_comm])

noncomputable def splitForm : LinearMap.BilinForm ℝ (ℝ × ℝ) :=
  LinearMap.mk₂ ℝ (fun x y => (x.1*y.2+x.2*y.1)/2)
    (by intros; simp only [Prod.fst_add, Prod.snd_add]; ring)
    (by intros; simp only [Prod.smul_fst, smul_eq_mul, Prod.smul_snd]; ring)
    (by intros; simp only [Prod.fst_add, Prod.snd_add]; ring)
    (by intros; simp only [Prod.smul_fst, smul_eq_mul, Prod.smul_snd]; ring)

theorem split_normalization :
    ∃ (T : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (U : (ℝ × ℝ) →ₗ[ℝ] Module.End ℝ (ℝ × ℝ)),
      (∀ x, T x = x.swap) ∧ (∀ x y, U x y = (x.1*y.1, x.2*y.2)) ∧
      (∀ x y, splitForm (T x) (T y) = splitForm x y) ∧
      (∀ x, swapped x = U (T x)) := by
  have symm : splitForm.IsSymm := by
    constructor
    intro x y
    simp only [splitForm, LinearMap.mk₂_apply, RingHom.id_apply]
    ring
  have nd (x : ℝ × ℝ) (h : ∀ y, splitForm x y = 0) : x = 0 := by
    apply Prod.ext
    · simpa [splitForm] using h (0,1)
    · simpa [splitForm] using h (1,0)
  have comp (a x : ℝ × ℝ) :
      splitForm (swapped a x) (swapped a x) = splitForm a a * splitForm x x := by
    simp only [splitForm, swapped, LinearMap.mk₂_apply]
    ring
  obtain ⟨T,U,_,iso,_,right,_,tw⟩ := normalize splitForm swapped symm nd comp (1,1)
    (by norm_num [splitForm]) (by apply LinearMap.ext; intro x; ext <;> simp [swapped])
  have t (x : ℝ × ℝ) : T x = x.swap := by
    have h := right (T x)
    rw [← tw] at h
    simpa [swapped, Prod.swap] using h.symm
  refine ⟨T,U,t,?_,iso,tw⟩
  intro x y
  have h := tw x.swap
  rw [t, Prod.swap_swap] at h
  rw [← h]
  rfl

end Clifford.CompositionUnit
