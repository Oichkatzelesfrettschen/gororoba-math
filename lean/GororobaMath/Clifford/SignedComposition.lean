/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Clifford.CompositionDimension
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Composition algebras of arbitrary real signature

A negative direction gives a left multiplication of positive square.
A quarter-turn on the extra copy converts its square to minus one.
The quarter-turn on the two copies commutes with each diagonal action.
The doubled generators retain their anticommutation relations.
-/

@[expose] public section
namespace Clifford.SignedComposition
open Module CayleyDickson.Tower

private theorem growth (k : ℕ) : hurwitzRadon (2 ^ k) ≤ 2 * k + 2 := by
  rw [hurwitzRadon_two_pow]
  have h : k % 4 < 4 := by omega
  generalize he : k % 4 = r at *
  interval_cases r <;> norm_num <;> omega

theorem arithmetic (n : ℕ) (hn : n ≠ 0) (h : n ≤ hurwitzRadon (2 * n)) :
    n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 := by
  let b := n.factorization 2
  have e : hurwitzRadon (2 * n) = hurwitzRadon (2 ^ (b + 1)) := by
    rw [hurwitzRadon_two_pow, hurwitzRadon, Nat.factorization_mul (by decide) hn,
      _root_.add_apply, Nat.Prime.factorization_self Nat.prime_two, add_comm 1]
  rw [e] at h
  have l : 2 ^ b ≤ n := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n 2)
  have low : b < 4 := by
    by_contra! hb
    have strict : ∀ k : ℕ, 4 ≤ k → 2 * (k + 1) + 2 < 2 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => decide
      | succ k hk ih => rw [pow_succ]; omega
    have := strict b hb
    have := growth (b + 1)
    omega
  have nd : ¬ 2 ^ (b + 1) ∣ n := by
    rw [Nat.prime_two.pow_dvd_iff_le_factorization hn]
    change ¬ b + 1 ≤ b
    omega
  have dvd : 2 ^ b ∣ n := Nat.ordProj_dvd n 2
  rw [hurwitzRadon_two_pow] at h
  interval_cases b <;> norm_num at h dvd nd l <;> omega

variable {V : Type} [AddCommGroup V] [Module ℝ V]

private def double (a : End ℝ V) (s : Prop) [Decidable s] : End ℝ (V × V) :=
  if s then a.prodMap a else
    { toFun := fun x => (-a x.2, a x.1)
      map_add' := by intros; simp [add_comm]
      map_smul' := by intros; simp }

private theorem doubled (a : End ℝ V) (s : Prop) [Decidable s]
    (h : ∀ x, a (a x) = if s then -x else x) :
    double a s * double a s = -1 := by
  apply LinearMap.ext
  rintro ⟨x, y⟩
  by_cases hs : s <;> simp [double, hs, h]

private theorem changed (a b : End ℝ V) (s t : Prop) [Decidable s] [Decidable t]
    (h : ∀ x, a (b x) = -b (a x)) :
    RadonBound.anti (double a s) (double b t) := by
  unfold RadonBound.anti
  apply LinearMap.ext
  rintro ⟨x, y⟩
  by_cases hs : s <;> by_cases ht : t <;> simp [double, hs, ht, h]

variable (B : LinearMap.BilinForm ℝ V) (L : V →ₗ[ℝ] End ℝ V)

private theorem polar (symm : B.IsSymm) (comp : ∀ a x, B (L a x) (L a x) = B a a * B x x)
    (a b x y : V) :
    B (L a x) (L b y) + B (L b x) (L a y) = 2 * B a b * B x y := by
  have scale (u : V) : B (L u x) (L u y) = B u u * B x y := by
    have h := comp u (x + y)
    simp only [map_add, LinearMap.add_apply, comp, symm.eq y x, symm.eq (L u y) (L u x)] at h
    linarith
  have h := scale (a + b)
  simp only [map_add, LinearMap.add_apply, scale, symm.eq b a] at h
  linarith

theorem dimension [FiniteDimensional ℝ V] (symm : B.IsSymm)
    (nd : ∀ x, (∀ y, B x y = 0) → x = 0)
    (comp : ∀ a x, B (L a x) (L a x) = B a a * B x x)
    (e : V) (one : B e e = 1) (unit : L e = 1) :
    finrank ℝ V = 1 ∨ finrank ℝ V = 2 ∨ finrank ℝ V = 4 ∨ finrank ℝ V = 8 := by
  classical
  let W := LinearMap.ker (B e)
  have dim : 1 + finrank ℝ W = finrank ℝ V := by
    have sur : Function.Surjective (B e) := fun t => ⟨t • e, by simp [one]⟩
    have d := (B e).finrank_range_add_finrank_ker
    rwa [LinearMap.range_eq_top.mpr sur, finrank_top, finrank_self] at d
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  obtain ⟨v, orth⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (B := B.restrict W) ⟨fun x y => symm.eq x.val y.val⟩
  have nz (i) : B (v i).val (v i).val ≠ 0 := by
    intro h
    have zero : (B (v i).val).domRestrict W = 0 := by
      apply v.ext
      intro j
      by_cases he : i = j
      · subst j; exact h
      · exact orth he
    apply v.ne_zero i
    apply Subtype.ext
    apply nd
    intro y
    have hw : y - B e y • e ∈ W := by
      change B e (y - B e y • e) = 0
      simp [one]
    have t : B (v i).val (y - B e y • e) = 0 := DFunLike.congr_fun zero ⟨_, hw⟩
    have per : B e (v i).val = 0 := (v i).property
    simpa [symm.eq (v i).val e, per] using t
  let d := fun i => B (v i).val (v i).val
  let u := fun i => (Real.sqrt |d i|)⁻¹ • (v i).val
  have norm (i) : B (u i) (u i) = if 0 < d i then 1 else -1 := by
    have hp : 0 < |d i| := abs_pos.mpr (nz i)
    simp only [u, map_smul, LinearMap.smul_apply, smul_eq_mul]
    change (Real.sqrt |d i|)⁻¹ * ((Real.sqrt |d i|)⁻¹ * d i) = _
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hp.le]
    split
    · rename_i h
      rw [abs_of_pos h, inv_mul_cancel₀ h.ne']
    · rename_i h
      rw [abs_of_nonpos (not_lt.mp h), inv_neg, neg_mul, inv_mul_cancel₀ (nz i)]
  have per (i) : B e (u i) = 0 := by
    have h : B e (v i).val = 0 := (v i).property
    simp [u, h]
  have skew (i) (x y : V) : B (L (u i) x) y = -B x (L (u i) y) := by
    have z := polar B L symm comp e (u i) x y
    rw [unit, _root_.one_apply_eq_self, _root_.one_apply_eq_self, per, mul_zero, zero_mul] at z
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans z)
  have sq (i) (x : V) : L (u i) (L (u i) x) = if 0 < d i then -x else x := by
    apply sub_eq_zero.mp
    apply nd
    intro y
    have z := polar B L symm comp (u i) (u i) x y
    rw [norm] at z
    rw [map_sub, LinearMap.sub_apply, skew]
    split_ifs at z ⊢
    · rw [map_neg, LinearMap.neg_apply]; linarith
    · linarith
  have ac (i j) (ne : i ≠ j) (x : V) : L (u i) (L (u j) x) = -L (u j) (L (u i) x) := by
    apply eq_neg_iff_add_eq_zero.mpr
    apply nd
    intro y
    have ho : B (v i).val (v j).val = 0 := orth ne
    have hu : B (u i) (u j) = 0 := by simp [u, ho]
    have z := polar B L symm comp (u i) (u j) x y
    rw [hu, mul_zero, zero_mul] at z
    rw [map_add, LinearMap.add_apply, skew i _ y, skew j _ y]
    linarith
  have t := RadonBound.upper (V := V × V) (by rw [finrank_prod]; omega)
    (fun i => double (L (u i)) (0 < d i)) (fun i => doubled _ _ (sq i))
    (fun i j ne => changed _ _ _ _ (ac i j ne))
  rw [finrank_prod, ← two_mul] at t
  exact arithmetic _ (by omega) (by omega)

end Clifford.SignedComposition
