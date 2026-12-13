/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.DerivationProfile
public import Mathlib.Algebra.Lie.Classical

/-!
# Quaternion derivations act by infinitesimal rotations

A derivation kills the real part and commutes with conjugation.
Applying these facts to the trace form gives skewness at every level.
For quaternions the three entries above the diagonal determine the
entire restriction. Equal dimensions force surjectivity.
-/

@[expose] public section

namespace CayleyDickson.Tower

variable {K : Type*} [Field K] [StarRing K] [TrivialStar K] [NeZero (2 : K)]

theorem derivation_skew {k : ℕ} (D : derivationLie K k) (x y : Tower K k) :
    dot k (D.val x) y + dot k x (D.val y) = 0 := by
  let d : leibnizSubmodule K k := ⟨D.val, D.property⟩
  have h := re_derivation_eq_zero d (x * star y)
  rw [mem_leibnizSubmodule.mp d.property, derivation_star, re_add, re_mul_star, re_mul_star] at h
  exact h

namespace QuaternionRotations

open LieAlgebra.Orthogonal

abbrev Axis := Fin 3

def ix (i : Axis) : BitVec 2 := BitVec.ofNat 2 (i.val + 1)

omit [TrivialStar K] [NeZero (2 : K)] in
private theorem coord {k : ℕ} (x : Tower K k) (i : BitVec k) :
    dot k x (e K k i) = (basis K k).repr x i := by
  simp [dot_eq_sum_repr, repr_e]

theorem skew_entry {k : ℕ} (D : derivationLie K k) (i j : BitVec k) :
    (basis K k).repr (D.val (e K k j)) i = -(basis K k).repr (D.val (e K k i)) j := by
  have h := derivation_skew D (e K k j) (e K k i)
  rw [dot_comm k (e K k j), coord, coord] at h
  exact eq_neg_of_add_eq_zero_left h

noncomputable def entry (D : derivationLie K 2) : Matrix Axis Axis K :=
  fun i j => (basis K 2).repr (D.val (e K 2 (ix j))) (ix i)

noncomputable def restrict : derivationLie K 2 →ₗ[K] so Axis K where
  toFun D := ⟨entry D, by
    rw [mem_so]
    ext i j
    exact skew_entry D (ix j) (ix i)⟩
  map_add' D E := by
    apply Subtype.ext
    ext i j
    change (basis K 2).repr (D.val _ + E.val _) _ = _ + _
    rw [map_add, Finsupp.add_apply]
    rfl
  map_smul' c D := by
    apply Subtype.ext
    ext i j
    change (basis K 2).repr (c • D.val _) _ = c • _
    rw [map_smul, Finsupp.smul_apply]
    rfl

omit [StarRing K] [TrivialStar K] [NeZero (2 : K)] in
private theorem sum_axes (f : BitVec 2 → K) :
    ∑ i, f i = f 0#2 + ∑ i : Axis, f (ix i) := by
  have hu : (Finset.univ : Finset (BitVec 2)) = {0, 1, 2, 3} := by decide
  rw [hu, Fin.sum_univ_three]
  simp [ix, add_assoc]

omit [NeZero (2 : K)] in
private theorem composition (D E : derivationLie K 2) (i j : Axis) :
    (basis K 2).repr (D.val (E.val (e K 2 (ix j)))) (ix i) =
      (entry D * entry E) i j := by
  have hD : D.val 1 = 0 := derivation_one (⟨D.val,D.property⟩ : leibnizSubmodule K 2)
  conv_lhs => rw [← (basis K 2).sum_repr (E.val (e K 2 (ix j)))]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
    basis_apply]
  rw [sum_axes, e_zero, hD,
    map_zero, Finsupp.zero_apply, mul_zero, zero_add, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

noncomputable def rotationHom : derivationLie K 2 →ₗ⁅K⁆ so Axis K where
  toLinearMap := restrict
  map_lie' := by
    intro D E
    apply Subtype.ext
    ext i j
    change (basis K 2).repr (D.val (E.val (e K 2 (ix j))) -
      E.val (D.val (e K 2 (ix j)))) (ix i) =
      (entry D * entry E) i j - (entry E * entry D) i j
    rw [map_sub, Finsupp.sub_apply, composition, composition]

private theorem index_cases (i : BitVec 2) : i = 0#2 ∨ ∃ a : Axis, i = ix a := by
  revert i
  decide

theorem injective : Function.Injective (rotationHom (K := K)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro D h
  have hD : D.val 1 = 0 := derivation_one (⟨D.val,D.property⟩ : leibnizSubmodule K 2)
  apply Subtype.ext
  apply (basis K 2).ext
  intro j
  rw [basis_apply]
  change D.val (e K 2 j) = 0
  rcases index_cases j with rfl | ⟨b,rfl⟩
  · rwa [e_zero]
  apply (basis K 2).repr.injective
  ext i
  rw [map_zero, Finsupp.zero_apply]
  rcases index_cases i with rfl | ⟨a,rfl⟩
  · rw [skew_entry, e_zero, hD, map_zero, Finsupp.zero_apply, neg_zero]
  · have he := congrArg (fun A : so Axis K => A.val a b) h
    change entry D a b = (0 : Matrix Axis Axis K) a b at he
    exact he

omit [StarRing K] [TrivialStar K] in
private theorem upper_injective :
    Function.Injective (fun A : so Axis K => ![A.val 0 1, A.val 0 2, A.val 1 2]) := by
  intro A B h
  have h01 : A.val 0 1 = B.val 0 1 := congrFun h 0
  have h02 : A.val 0 2 = B.val 0 2 := congrFun h 1
  have h12 : A.val 1 2 = B.val 1 2 := congrFun h 2
  have skew (M : so Axis K) (i j : Axis) : M.val j i = -M.val i j :=
    congrArg (fun N : Matrix Axis Axis K => N i j) ((mem_so Axis K _).mp M.property)
  have diag (M : so Axis K) (i : Axis) : M.val i i = 0 := by
    apply (mul_eq_zero.mp (show 2 * M.val i i = 0 by
      rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact skew M i i)).resolve_left (NeZero.ne 2)
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    first
    | exact h01 | exact h02 | exact h12 | exact (diag A _).trans (diag B _).symm
    | rw [skew A, skew B]; exact congrArg Neg.neg (by first | exact h01 | exact h02 | exact h12)

noncomputable def upper : so Axis K →ₗ[K] (Axis → K) where
  toFun A := ![A.val 0 1, A.val 0 2, A.val 1 2]
  map_add' A B := by ext i; fin_cases i <;> rfl
  map_smul' c A := by ext i; fin_cases i <;> rfl

theorem bijective [NeZero (3 : K)] : Function.Bijective (rotationHom (K := K)) := by
  refine ⟨injective, ?_⟩
  let F := (upper (K := K)).comp rotationHom.toLinearMap
  have hi : Function.Injective F := upper_injective.comp injective
  have hd : Module.finrank K (derivationLie K 2) = Module.finrank K (Axis → K) := by
    change Module.finrank K (leibnizSubmodule K 2) = _
    simp [finrank_derivation_profile, Axis]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi
  intro A
  obtain ⟨D,hD⟩ := hs (upper A)
  exact ⟨D, upper_injective hD⟩

noncomputable def equiv (K : Type*) [Field K] [StarRing K] [TrivialStar K]
    [NeZero (2 : K)] [NeZero (3 : K)] :
    derivationLie K 2 ≃ₗ⁅K⁆ so Axis K := LieEquiv.ofBijective rotationHom bijective

theorem real_equiv : Nonempty (derivationLie ℝ 2 ≃ₗ⁅ℝ⁆ so (Fin 3) ℝ) := ⟨equiv ℝ⟩

end QuaternionRotations
end CayleyDickson.Tower
