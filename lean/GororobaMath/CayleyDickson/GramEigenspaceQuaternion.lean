/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramSpectrumBound
public import GororobaMath.CayleyDickson.AnnihilatorBound
public import GororobaMath.CayleyDickson.ScaledPairAnnihilator
public import GororobaMath.CayleyDickson.QuaternionModule
public import GororobaMath.CayleyDickson.Kaplansky
public import Mathlib.Algebra.QuaternionBasis

/-!
# Eigenspaces of the Gram matrix of left multiplication are quaternion modules

Convention: `Tower ℝ (k + 1)` carries the Cayley-Dickson product of
`GororobaMath.CayleyDickson.Tower`, `ι = (0, 1)` is its adjoined unit, the complex line is
`C = ⟨1, ι⟩`, and `Tower.gramEnd a` is the map `x ↦ star a (a x)`, whose matrix in the basis of
`Tower.basis` is `Tower.gram a = (L_a)ᵀ L_a`.

Proposition 3.20 of Biss, Christensen, Dugger and Isaksen (arXiv 0905.2987): every eigenspace of
`M_a` has real dimension divisible by `4`. Write `a = a' + c` with `c = r + s ι` in the complex
line and `a'` orthogonal to it, so that `a'` has imaginary halves. Left multiplication by `a'`
anticommutes with left multiplication by `ι` (`Tower.mk_mul_iota_mul`), so the cross terms of
`star a (a x)` cancel and `M_a = M_(a') + (r ^ 2 + s ^ 2)` (Lemma 3.5): the eigenspaces of `a` are
those of `a'`, shifted. For `a'`:
- the eigenvalue `0` has the kernel of `L_(a')` as eigenspace (Lemma 3.8), whose dimension is
  divisible by `4` (`Tower.four_dvd_finrank_ker_mulLeft_of_ne_zero`);
- on the eigenspace of an eigenvalue `ν > 0`, `I = L_ι` and `J = L_(a') / √ν` square to `-1` and
  anticommute, so they make it a module over the quaternions, whose real dimension is divisible by
  `4` (`Module.four_dvd_finrank_of_quaternion`); BCDI phrase the same fact through a
  conjugate-linear anti-Hermitian automorphism (Lemma 3.18);
- a negative `ν` has eigenspace `0`, since `ν |x| ^ 2 = |a' x| ^ 2`.

## Main results

* `Tower.four_dvd_finrank_eigenspace_gramEnd`: every eigenspace of `x ↦ star a (a x)` at level
  `k + 1 ≥ 2` has dimension divisible by `4`.
* `Tower.trace_gram_mul_gram_le_of_unit`: `trace (M_a ^ 2) ≤ d ^ 2 / 8 - d + 8` for every unit `a`
  at level `n ≥ 3`, `d = 2 ^ n`, with no hypothesis left.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

open Module Matrix Quaternion

/-- The map `x ↦ star a (a x)`, the Gram operator `(L_a)ᵀ L_a`. -/
noncomputable def gramEnd {n : ℕ} (a : Tower ℝ n) : Module.End ℝ (Tower ℝ n) :=
  mulLeft ℝ n (star a) * mulLeft ℝ n a

theorem gramEnd_apply {n : ℕ} (a x : Tower ℝ n) : gramEnd a x = star a * (a * x) := rfl

theorem star_mk_of_pure {k : ℕ} {p : Tower ℝ k} (hp : star p = -p) (q : Tower ℝ k) :
    star (mk p q) = -mk p q := by
  rw [star_mk, hp, neg_mk]

/-- For `a` with imaginary halves, `L_a` commutes with `L_ι` up to sign on every vector. -/
theorem mul_iota_mul_of_pure {k : ℕ} {p q : Tower ℝ k} (hp : star p = -p) (hq : star q = -q)
    (x : Tower ℝ (k + 1)) :
    mk p q * (mk (0 : Tower ℝ k) 1 * x) = -(mk (0 : Tower ℝ k) 1 * (mk p q * x)) := by
  obtain ⟨y1, y2, rfl⟩ : ∃ y1 y2 : Tower ℝ k, x = mk y1 y2 := ⟨_, _, rfl⟩
  exact mk_mul_iota_mul hp hq y1 y2

/-- Lemma 3.5 of BCDI: adding `r + s ι` to an element with imaginary halves adds
`r ^ 2 + s ^ 2` to its Gram operator. -/
theorem gramEnd_add_cs {k : ℕ} {p q : Tower ℝ k} (hp : star p = -p) (hq : star q = -q) (r s : ℝ)
    (x : Tower ℝ (k + 1)) :
    gramEnd (mk p q + cs r s) x = gramEnd (mk p q) x + (r ^ 2 + s ^ 2) • x := by
  have hstar : star (mk p q + cs r s) = -mk p q + (r • 1 - s • mk (0 : Tower ℝ k) 1) := by
    rw [star_add, star_mk_of_pure hp q, cs, star_add, star_smul', star_smul', star_one, star_mk,
      star_zero, show mk (0 : Tower ℝ k) (-1) = -mk 0 1 by rw [neg_mk, neg_zero], smul_neg,
      ← sub_eq_add_neg]
  have h1 := mul_iota_mul_of_pure hp hq x
  have h2 := iota_mul_iota_mul (K := ℝ) (mk p q * x)
  have h3 := iota_mul_iota_mul (K := ℝ) x
  rw [gramEnd_apply, gramEnd_apply, hstar, star_mk_of_pure hp q, cs]
  simp only [add_mul, mul_add, sub_mul, neg_mul, smul_mul_assoc', mul_smul_comm', one_mul,
    smul_neg, h1, h3]
  module

/-- `|a x| ^ 2` is the quadratic form of the Gram operator. -/
theorem dot_mul_self_eq_dot_gramEnd {n : ℕ} (a x : Tower ℝ n) :
    dot n (a * x) (a * x) = dot n x (gramEnd a x) :=
  (dot_mul_adjoint n a x (a * x)).1

/-- The Gram operator and left multiplication have the same kernel (Lemma 3.8 of BCDI). -/
theorem ker_gramEnd {n : ℕ} (a : Tower ℝ n) :
    LinearMap.ker (gramEnd a) = LinearMap.ker (mulLeft ℝ n a) := by
  ext x
  simp only [LinearMap.mem_ker, gramEnd_apply, mulLeft_apply]
  constructor
  · intro h
    have h0 : dot n (a * x) (a * x) = 0 := by
      rw [dot_mul_self_eq_dot_gramEnd, gramEnd_apply, h, dot_zero_right]
    exact eq_zero_of_dot_self_eq_zero (fun r : ℝ => mul_self_nonneg r) h0
  · intro h
    rw [h, mul_zero]

theorem finrank_tower (n : ℕ) : finrank ℝ (Tower ℝ n) = 2 ^ n := by
  rw [Module.finrank_eq_card_basis (basis ℝ n), card_bitVec]

/-- Every eigenspace of the Gram operator of an element with imaginary halves, at level
`k + 1 ≥ 2`, has dimension divisible by `4`. -/
theorem four_dvd_finrank_eigenspace_of_pure {k : ℕ} (hk : 1 ≤ k) {p q : Tower ℝ k}
    (hp : star p = -p) (hq : star q = -q) (ν : ℝ) :
    4 ∣ finrank ℝ (Module.End.eigenspace (gramEnd (mk p q)) ν) := by
  have hsq : ∀ r : ℝ, 0 ≤ r * r := fun r => mul_self_nonneg r
  have h4 : 4 ∣ 2 ^ (k + 1) := by
    rw [show k + 1 = 2 + (k - 1) by omega, pow_add]
    exact dvd_mul_right _ _
  have hneg : ∀ x : Tower ℝ (k + 1), mk p q * (mk p q * x) = -gramEnd (mk p q) x := by
    intro x
    rw [gramEnd_apply, star_mk_of_pure hp q, neg_mul, neg_neg]
  by_cases ha : mk p q = 0
  · have h0 : gramEnd (mk p q) = 0 := by
      ext x
      rw [gramEnd_apply, ha, zero_mul, mul_zero, LinearMap.zero_apply]
    rw [h0]
    by_cases hν : ν = 0
    · have htop : Module.End.eigenspace (0 : Module.End ℝ (Tower ℝ (k + 1))) ν = ⊤ := by
        ext x
        simp [hν]
      rw [htop, finrank_top, finrank_tower]
      exact h4
    · have hbot : Module.End.eigenspace (0 : Module.End ℝ (Tower ℝ (k + 1))) ν = ⊥ := by
        ext x
        simp [hν, eq_comm]
      rw [hbot, finrank_bot]
      exact dvd_zero 4
  rcases lt_trichotomy ν 0 with hν | hν | hν
  · have hbot : Module.End.eigenspace (gramEnd (mk p q)) ν = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      rw [Module.End.mem_eigenspace_iff] at hx
      have h1 := dot_self_nonneg hsq (k + 1) (mk p q * x)
      have h2 := dot_self_nonneg hsq (k + 1) x
      rw [dot_mul_self_eq_dot_gramEnd, hx, dot_smul_right] at h1
      have h3 : dot (k + 1) x x = 0 := by nlinarith
      exact eq_zero_of_dot_self_eq_zero hsq h3
    rw [hbot, finrank_bot]
    exact dvd_zero 4
  · rw [hν, Module.End.eigenspace_zero, ker_gramEnd]
    exact four_dvd_finrank_ker_mulLeft_of_ne_zero hk ha
  · set a := mk p q with ha_def
    set V := Module.End.eigenspace (gramEnd a) ν
    have hI : ∀ x ∈ V, mulLeft ℝ (k + 1) (mk (0 : Tower ℝ k) 1) x ∈ V := by
      intro x hx
      rw [Module.End.mem_eigenspace_iff] at hx ⊢
      rw [mulLeft_apply, gramEnd_apply, star_mk_of_pure hp q, neg_mul,
        mul_iota_mul_of_pure hp hq, mul_neg, mul_iota_mul_of_pure hp hq, neg_neg, ← mul_neg,
        ← neg_mul, ← star_mk_of_pure hp q, ← gramEnd_apply, hx, mul_smul_comm']
    have hJ : ∀ x ∈ V, mulLeft ℝ (k + 1) a x ∈ V := by
      intro x hx
      rw [Module.End.mem_eigenspace_iff] at hx ⊢
      rw [mulLeft_apply, gramEnd_apply, star_mk_of_pure hp q, neg_mul, ← mul_neg, ← neg_mul,
        ← star_mk_of_pure hp q, ← gramEnd_apply, hx, mul_smul_comm']
    set c := (Real.sqrt ν)⁻¹
    have hc : c * c = ν⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hν.le]
    let I : Module.End ℝ V := (mulLeft ℝ (k + 1) (mk (0 : Tower ℝ k) 1)).restrict hI
    let J : Module.End ℝ V := c • (mulLeft ℝ (k + 1) a).restrict hJ
    let B : QuaternionAlgebra.Basis (Module.End ℝ V) (-1 : ℝ) 0 (-1) :=
      { i := I
        j := J
        k := I * J
        i_mul_i := by
          ext x
          simp [I, iota_mul_iota_mul]
        j_mul_j := by
          ext x
          have hx := Module.End.mem_eigenspace_iff.1 x.2
          simp only [J, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.restrict_apply,
            mulLeft_apply, SetLike.val_smul, mul_smul_comm', smul_smul, hc, hneg, hx, neg_smul,
            one_smul]
          rw [smul_neg, smul_smul, inv_mul_cancel₀ hν.ne', one_smul]
          simp
        i_mul_j := rfl
        j_mul_i := by
          ext x
          simp only [Algebra.smul_mul_assoc, LinearMap.smul_apply, End.mul_apply,
            LinearMap.restrict_apply, mulLeft_apply, SetLike.mk_smul_mk, zero_smul,
            Algebra.mul_smul_comm, zero_sub, LinearMap.neg_apply, NegMemClass.coe_neg, J, I]
          rw [ha_def, mul_iota_mul_of_pure hp hq, smul_neg] }
    let _ : Module ℍ[ℝ] V := Module.compHom V B.liftHom.toRingHom
    have : IsScalarTower ℝ ℍ[ℝ] V := ⟨fun r h v => by
      change (B.liftHom (r • h)) v = r • (B.liftHom h v)
      rw [map_smul, LinearMap.smul_apply]⟩
    exact Module.four_dvd_finrank_of_quaternion V

/-- Proposition 3.20 of BCDI: every eigenspace of the Gram operator at level `k + 1 ≥ 2` has
dimension divisible by `4`. -/
theorem four_dvd_finrank_eigenspace_gramEnd {k : ℕ} (hk : 1 ≤ k) (a : Tower ℝ (k + 1)) (μ : ℝ) :
    4 ∣ finrank ℝ (Module.End.eigenspace (gramEnd a) μ) := by
  obtain ⟨P, Q, rfl⟩ : ∃ P Q : Tower ℝ k, a = mk P Q := ⟨_, _, rfl⟩
  set r := re k P
  set s := re k Q
  have hp : star (P - r • 1) = -(P - r • 1) := by
    refine star_eq_neg_of_re_eq_zero ?_
    rw [re_sub, re_smul, re_one, mul_one, sub_self]
  have hq : star (Q - s • 1) = -(Q - s • 1) := by
    refine star_eq_neg_of_re_eq_zero ?_
    rw [re_sub, re_smul, re_one, mul_one, sub_self]
  have hsplit : mk P Q = mk (P - r • 1) (Q - s • 1) + cs r s := by
    rw [cs, one_eq_mk, smul_mk, smul_mk, add_mk, add_mk, smul_zero, smul_zero, add_zero,
      zero_add, sub_add_cancel, sub_add_cancel]
  have heig : Module.End.eigenspace (gramEnd (mk P Q)) μ =
      Module.End.eigenspace (gramEnd (mk (P - r • 1) (Q - s • 1))) (μ - (r ^ 2 + s ^ 2)) := by
    ext x
    rw [Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff, hsplit,
      gramEnd_add_cs hp hq, sub_smul, eq_sub_iff_add_eq]
  rw [heig]
  exact four_dvd_finrank_eigenspace_of_pure hk hp hq _

/-- The Gram matrix acts on coordinates as the Gram operator acts on the algebra. -/
theorem gram_mulVec_repr {n : ℕ} (a y : Tower ℝ n) :
    gram a *ᵥ (basis ℝ n).repr y = (basis ℝ n).repr (gramEnd a y) := by
  have hgram : gram a = LinearMap.toMatrix (basis ℝ n) (basis ℝ n) (mulLeft ℝ n (star a)) *
      LinearMap.toMatrix (basis ℝ n) (basis ℝ n) (mulLeft ℝ n a) := by
    rw [toMatrix_mulLeft_star]; rfl
  rw [hgram, ← Matrix.mulVec_mulVec, LinearMap.toMatrix_mulVec_repr,
    LinearMap.toMatrix_mulVec_repr]
  rfl

/-- The eigenspaces of the Gram matrix on Euclidean space and of the Gram operator on the algebra
have the same dimension. -/
theorem finrank_eigenspace_toEuclideanLin_gram {n : ℕ} (a : Tower ℝ n) (μ : ℝ) :
    finrank ℝ (Module.End.eigenspace (Matrix.toEuclideanLin (gram a)) μ) =
      finrank ℝ (Module.End.eigenspace (gramEnd a) μ) := by
  let φ : Tower ℝ n ≃ₗ[ℝ] EuclideanSpace ℝ (BitVec n) :=
    (basis ℝ n).equivFun.trans (WithLp.linearEquiv 2 ℝ (BitVec n → ℝ)).symm
  have hφ : ∀ y, Matrix.toEuclideanLin (gram a) (φ y) = φ (gramEnd a y) := by
    intro y
    simp only [φ, LinearEquiv.trans_apply, Module.Basis.equivFun_apply, Matrix.toLpLin_apply]
    rw [← gram_mulVec_repr]
    rfl
  have heq : Module.End.eigenspace (Matrix.toEuclideanLin (gram a)) μ =
      (Module.End.eigenspace (gramEnd a) μ).map
        (φ : Tower ℝ n →ₗ[ℝ] EuclideanSpace ℝ (BitVec n)) := by
    rw [Submodule.map_equiv_eq_comap_symm]
    ext z
    rw [Submodule.mem_comap, Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff]
    constructor
    · intro h
      apply φ.injective
      rw [← hφ, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, h, map_smul,
        LinearEquiv.apply_symm_apply]
    · intro h
      have h' := hφ (φ.symm z)
      rw [LinearEquiv.apply_symm_apply] at h'
      rw [h', LinearEquiv.coe_coe] at *
      rw [h, map_smul, LinearEquiv.apply_symm_apply]
  rw [heq, LinearEquiv.finrank_map_eq]

/-- The quartic moment bound for every unit at level `n ≥ 3`: `trace (M_a ^ 2) ≤ d ^ 2 / 8 - d + 8`
with `d = 2 ^ n`, the four BCDI facts all proved. -/
theorem trace_gram_mul_gram_le_of_unit {n : ℕ} (hn : 3 ≤ n) (a : Tower ℝ n) (ha : dot n a a = 1) :
    (gram a * gram a).trace ≤ ((2 : ℝ) ^ n) ^ 2 / 8 - 2 ^ n + 8 := by
  refine trace_gram_mul_gram_le hn a ha fun μ => ?_
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [finrank_eigenspace_toEuclideanLin_gram]
  exact four_dvd_finrank_eigenspace_gramEnd (by omega) a μ

end Tower

end CayleyDickson
