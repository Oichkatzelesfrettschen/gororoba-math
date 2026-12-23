/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.CommonKernelParity
public import GororobaMath.CayleyDickson.GramEigenspaceQuaternion
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap

/-!
# The characteristic polynomial of a skew operator with a quaternionic part

Convention: `Tower ℝ (k + 1)` carries the Cayley-Dickson product of
`GororobaMath.CayleyDickson.Tower`, `ι = (0, 1)` is its adjoined unit, `L_w` is left
multiplication by `w`, and `Tower.dot` is the coordinate inner product, which its own docstring
calls the trace form.

Let `V` be a finite-dimensional real inner product space of dimension divisible by `4`, `J` an
operator with `J ^ 2 = -1` and `D` a skew operator with `J D = -D J`. For real `c` the operator
`C = D + c J`, when skew, has characteristic polynomial `s (X ^ 2) ^ 2` with `s` monic.

The square `C ^ 2 = D ^ 2 - c ^ 2` is symmetric. An eigenspace of `D ^ 2` at `ν < 0` carries the
anticommuting complex structures `J` and `D / √(-ν)`, so `4` divides its dimension; at `ν > 0` it
is zero; and the dimension at `ν = 0` is the rest of `dim V`. Hence `charpoly (C ^ 2) = t ^ 4`.
Skewness gives `charpoly C (X) ^ 2 = charpoly (C ^ 2) (X ^ 2) = t (X ^ 2) ^ 4`, and the monic square
root is `charpoly C = t (X ^ 2) ^ 2`. A root `v` of `t` is an eigenvalue of `C ^ 2`, so
`v + c ^ 2` is an eigenvalue of `D ^ 2` and `v ≤ -c ^ 2`.

## Main results

* `KernelCompression.charpoly_sq`: `charpoly C ^ 2 = expand 2 (charpoly (C ^ 2))` for skew `C`.
* `KernelCompression.exists_charpoly_eq`: the law for `C = D + c J`, with the roots of `s` real and
  at most `-c ^ 2`.
* `KernelCompression.coeff_mem_of_sq`: over a field in which `2 ≠ 0`, a monic square root keeps
  its coefficients in every subfield that holds those of the square.
* `Tower.existsUnique_isCompression`: the compression of `L_w` to a subspace, for the trace form.
* `Tower.exists_charpoly_of_stable`: the law on every subspace that the doubling unit preserves, of
  dimension divisible by `4`.
* `Tower.exists_charpoly_compression`: the law for the compression of `L_w`, `w` pure, to
  `ker L_y`, for every `y` at every level `k + 1 ≥ 2`. For `y ≠ 0` it is statement 9 of
  `docs/evidence/a5-kernel-branching/README.md` of gororoba-quantum, row A5-773 of its findings
  ledger. At levels 2 and 3 a nonzero `y` has zero kernel, and the law reads `1 = 1`.
-/

@[expose] public section

namespace CayleyDickson

namespace KernelCompression

open Module Polynomial Quaternion
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A matrix over a commutative ring with `Mᵀ = -M` satisfies
`charpoly M ^ 2 = charpoly (M ^ 2) (X ^ 2)`. -/
theorem matrix_charpoly_sq {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (hM : M.transpose = -M) :
    M.charpoly ^ 2 = expand R 2 (M * M).charpoly := by
  have hneg : (-M).charpoly = M.charpoly := by rw [← hM, Matrix.charpoly_transpose]
  have hprod : M.charmatrix * (-M).charmatrix = (M * M).charmatrix.map (expand R 2) := by
    have hc : Matrix.scalar ι (X : R[X]) * M.map C = M.map C * Matrix.scalar ι (X : R[X]) :=
      (Matrix.scalar_commute _ (fun _ => Commute.all _ _) _).eq
    have hr : (M * M).charmatrix.map (expand R 2) =
        Matrix.scalar ι (X : R[X]) * Matrix.scalar ι (X : R[X]) - M.map C * M.map C := by
      have hmul : M.map C * M.map C = (M * M).map (C : R →+* R[X]) := Matrix.map_mul.symm
      rw [← map_mul]
      ext1 i j
      have hij : (M.map C * M.map C) i j = C ((M * M) i j) := congrFun (congrFun hmul i) j
      by_cases h : i = j
      · subst h
        simp [pow_two, hij]
      · simp [h, hij]
    have hn : (-M).charmatrix = Matrix.scalar ι (X : R[X]) + M.map C := by
      ext1 i j
      by_cases h : i = j
      · subst h
        simp
      · simp [h]
    rw [hr, hn, Matrix.charmatrix, sub_mul, mul_add, mul_add, hc]
    simp only [RingHom.mapMatrix_apply]
    abel
  calc M.charpoly ^ 2 = M.charpoly * (-M).charpoly := by rw [hneg, pow_two]
    _ = (M.charmatrix * (-M).charmatrix).det := by
      rw [Matrix.det_mul, Matrix.charpoly, Matrix.charpoly]
    _ = expand R 2 (M * M).charpoly := by
      rw [hprod, Matrix.charpoly]
      exact ((expand R 2).toRingHom.map_det _).symm

/-- A skew operator satisfies `charpoly C ^ 2 = charpoly (C ^ 2) (X ^ 2)`. -/
theorem charpoly_sq (C : End ℝ V) (hC : ∀ x y : V, ⟪C x, y⟫ = -⟪x, C y⟫) :
    LinearMap.charpoly C ^ 2 = expand ℝ 2 (LinearMap.charpoly (C * C)) := by
  let b := stdOrthonormalBasis ℝ V
  have hM : (LinearMap.toMatrix b.toBasis b.toBasis C).transpose =
      -LinearMap.toMatrix b.toBasis b.toBasis C := by
    ext i j
    rw [Matrix.transpose_apply, Matrix.neg_apply, LinearMap.toMatrix_apply,
      LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply, ← real_inner_comm, hC]
  have h := matrix_charpoly_sq _ hM
  rwa [← LinearMap.toMatrix_mul, LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix] at h

omit [FiniteDimensional ℝ V] in
/-- An eigenvalue of the square of a skew operator is at most `0`. -/
theorem eigenvalue_sq_nonpos {D : End ℝ V} (hD : ∀ x y : V, ⟪D x, y⟫ = -⟪x, D y⟫) {ν : ℝ} {x : V}
    (hx0 : x ≠ 0) (hx : D (D x) = ν • x) : ν ≤ 0 := by
  have h1 : ⟪D x, D x⟫ = -(ν * ⟪x, x⟫) := by rw [hD, hx, inner_smul_right]
  have h2 : 0 ≤ ⟪D x, D x⟫ := real_inner_self_nonneg
  have h3 : 0 < ⟪x, x⟫ := real_inner_self_pos.2 hx0
  by_contra h
  linarith [mul_pos (not_le.1 h) h3]

/-- Let `J ^ 2 = -1` and let `D` be skew with `J D = -D J`. Every eigenspace of `D ^ 2` at a nonzero
value has dimension divisible by `4`. -/
theorem four_dvd_finrank_eigenspace {J D : End ℝ V} (hJ : J * J = -1) (hJD : J * D = -(D * J))
    (hD : ∀ x y : V, ⟪D x, y⟫ = -⟪x, D y⟫) {ν : ℝ} (hν : ν ≠ 0) :
    4 ∣ finrank ℝ (End.eigenspace (D * D) ν) := by
  have aJ : ∀ x, J (J x) = -x := fun x => LinearMap.congr_fun hJ x
  have aJD : ∀ x, J (D x) = -D (J x) := fun x => LinearMap.congr_fun hJD x
  rcases lt_or_gt_of_ne hν with hν | hν
  · set W := End.eigenspace (D * D) ν
    have mem : ∀ x, x ∈ W ↔ D (D x) = ν • x := fun x => End.mem_eigenspace_iff
    have hI : ∀ x ∈ W, J x ∈ W := by
      intro x hx
      rw [mem] at hx ⊢
      rw [← neg_neg (D (J x)), ← aJD, map_neg, ← neg_neg (D (J (D x))), ← aJD, neg_neg, hx,
        map_smul]
    have hK : ∀ x ∈ W, D x ∈ W := by
      intro x hx
      rw [mem] at hx ⊢
      rw [hx, map_smul]
    set c := (Real.sqrt (-ν))⁻¹
    have hc : c * c = (-ν)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by linarith)]
    let I : End ℝ W := J.restrict hI
    let K : End ℝ W := c • D.restrict hK
    let B : QuaternionAlgebra.Basis (End ℝ W) (-1 : ℝ) 0 (-1) :=
      { i := I
        j := K
        k := I * K
        i_mul_i := by
          ext x
          simp [I, aJ]
        j_mul_j := by
          ext x
          have hx := (mem x).1 x.2
          simp only [K, _root_.mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.restrict_apply,
            SetLike.val_smul, map_smul, smul_smul, hc, hx]
          rw [inv_neg, neg_mul, inv_mul_cancel₀ hν.ne]
          simp
        i_mul_j := rfl
        j_mul_i := by
          ext x
          simp [I, K, aJD] }
    let _ : Module ℍ[ℝ] W := Module.compHom W B.liftHom.toRingHom
    have : IsScalarTower ℝ ℍ[ℝ] W := ⟨fun r h v => by
      change (B.liftHom (r • h)) v = r • (B.liftHom h v)
      rw [map_smul, LinearMap.smul_apply]⟩
    exact Module.four_dvd_finrank_of_quaternion W
  · have hbot : End.eigenspace (D * D) ν = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      by_contra hx0
      exact absurd (eigenvalue_sq_nonpos hD hx0 (End.mem_eigenspace_iff.1 hx)) (not_le.2 hν)
    rw [hbot, finrank_bot]
    exact dvd_zero 4

/-- A family in a commutative ring whose every value occurs a multiple of `m` times has
`∏ (X - x i) = t ^ m` with `t` a monic product of linear factors. -/
theorem exists_prod_eq_pow {R ι : Type*} [CommRing R] [DecidableEq R] [Fintype ι] {m : ℕ}
    (x : ι → R) (hm : ∀ v, m ∣ (Finset.univ.filter fun i => x i = v).card) :
    ∃ t : R[X], t.Monic ∧ t.Splits ∧ ∏ i, (X - C (x i)) = t ^ m := by
  refine ⟨∏ v ∈ Finset.univ.image x, (X - C v) ^ ((Finset.univ.filter fun i => x i = v).card / m),
    monic_prod_of_monic _ _ fun v _ => (monic_X_sub_C v).pow _,
    Splits.prod fun v _ => (Splits.X_sub_C v).pow _, ?_⟩
  rw [Finset.prod_comp (fun v => X - C v) x, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_mul, Nat.div_mul_cancel (hm v)]

/-- The law: a skew `C = D + c J`, with `J ^ 2 = -1`, `D` skew and `J D = -D J`, on a space of
dimension divisible by `4` has characteristic polynomial `s (X ^ 2) ^ 2` with `s` monic, and `s` is
a product of linear factors `X - v` with `v ≤ -c ^ 2`. -/
theorem exists_charpoly_eq (h4 : 4 ∣ finrank ℝ V) {J D : End ℝ V} (c : ℝ) (hJ : J * J = -1)
    (hJD : J * D = -(D * J)) (hD : ∀ x y : V, ⟪D x, y⟫ = -⟪x, D y⟫)
    (hC : ∀ x y : V, ⟪(D + c • J) x, y⟫ = -⟪x, (D + c • J) y⟫) :
    ∃ s : ℝ[X], s.Monic ∧ LinearMap.charpoly (D + c • J) = expand ℝ 2 s ^ 2 ∧ s.Splits ∧
      ∀ v, s.IsRoot v → v ≤ -c ^ 2 := by
  set A := D + c • J
  have hsq : A * A = D * D - (c * c) • 1 := by
    have e1 : (c • J) * (c • J) = -((c * c) • (1 : End ℝ V)) := by
      rw [smul_mul_smul_comm, hJ, smul_neg]
    have e2 : (c • J) * D = -(D * (c • J)) := by
      rw [smul_mul_assoc, hJD, mul_smul_comm, smul_neg]
    calc A * A = D * D + D * (c • J) + ((c • J) * D + (c • J) * (c • J)) := by
          simp only [A, add_mul, mul_add]
          abel
      _ = D * D - (c * c) • 1 := by
          rw [e1, e2]
          abel
  have hsymm : LinearMap.IsSymmetric (A * A) := by
    intro x y
    rw [_root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp, hC, hC, neg_neg]
  have heig : ∀ μ, End.eigenspace (A * A) μ = End.eigenspace (D * D) (μ + c * c) := by
    intro μ
    ext x
    rw [End.mem_eigenspace_iff, End.mem_eigenspace_iff, hsq, LinearMap.sub_apply,
      LinearMap.smul_apply, _root_.one_apply_eq_self, add_smul, sub_eq_iff_eq_add]
  have hcard : ∀ μ, (Finset.univ.filter fun i => hsymm.eigenvalues rfl i = μ).card =
      finrank ℝ (End.eigenspace (A * A) μ) := fun μ => hsymm.card_filter_eigenvalues_eq rfl μ
  have hne : ∀ μ, μ ≠ -(c * c) →
      4 ∣ (Finset.univ.filter fun i => hsymm.eigenvalues rfl i = μ).card := by
    intro μ hμ
    rw [hcard, heig]
    exact four_dvd_finrank_eigenspace hJ hJD hD fun h => hμ (by linarith)
  have hall : ∀ μ, 4 ∣ (Finset.univ.filter fun i => hsymm.eigenvalues rfl i = μ).card := by
    classical
    intro μ
    by_cases hμ : μ = -(c * c)
    · let s := insert μ (Finset.univ.image (hsymm.eigenvalues rfl))
      have htot := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := s)
        (f := hsymm.eigenvalues rfl) fun i _ => by simp [s]
      rw [Finset.card_univ, Fintype.card_fin,
        ← Finset.add_sum_erase s _ (Finset.mem_insert_self _ _)] at htot
      have hrest := Finset.dvd_sum (s := s.erase μ) (a := 4)
        (f := fun v => (Finset.univ.filter fun i => hsymm.eigenvalues rfl i = v).card)
        fun v hv => hne v (hμ ▸ Finset.ne_of_mem_erase hv)
      exact (Nat.dvd_add_left hrest).1 (htot ▸ h4)
    · exact hne μ hμ
  obtain ⟨t, ht, hsplits, hprod⟩ := exists_prod_eq_pow _ hall
  have hchar : LinearMap.charpoly (A * A) = t ^ 4 := by
    rw [hsymm.charpoly_eq rfl, ← hprod]
    rfl
  have hroot : ∀ v, t.IsRoot v → v ≤ -c ^ 2 := by
    intro v hv
    have hv4 : (LinearMap.charpoly (A * A)).IsRoot v := by
      rw [hchar, IsRoot.def, eval_pow, hv.eq_zero, zero_pow four_ne_zero]
    obtain ⟨x, hx⟩ := ((End.hasEigenvalue_iff_isRoot_charpoly _ v).2 hv4).exists_hasEigenvector
    have hx1 : x ∈ End.eigenspace (A * A) v := hx.1
    rw [heig] at hx1
    have := eigenvalue_sq_nonpos hD hx.2 (End.mem_eigenspace_iff.1 hx1)
    linarith [pow_two c]
  refine ⟨t, ht, ?_, hsplits, hroot⟩
  have h := charpoly_sq A hC
  rw [hchar, map_pow, show 4 = 2 * 2 by rfl, pow_mul] at h
  have hm1 : (LinearMap.charpoly A).Monic := LinearMap.charpoly_monic A
  have hm2 : (expand ℝ 2 t ^ 2).Monic := (ht.expand (by norm_num)).pow 2
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · exact h
  · exfalso
    have hl := congrArg leadingCoeff h
    rw [leadingCoeff_neg, hm1.leadingCoeff, hm2.leadingCoeff] at hl
    norm_num at hl

/-- Over a field in which `2 ≠ 0`, the coefficients of a monic `q` lie in every subfield that holds
the coefficients of `q ^ 2`: the coefficient of `q ^ 2` at `deg q + j` is `2 q_j` plus products of
coefficients above `j`. -/
theorem coeff_mem_of_sq {F : Type*} [Field F] (hF : (2 : F) ≠ 0) (S : Subfield F) {q : F[X]}
    (hq : q.Monic) (h : ∀ i, (q ^ 2).coeff i ∈ S) (i : ℕ) : q.coeff i ∈ S := by
  set d := q.natDegree with hd
  have hlead : q.coeff d = 1 := hq.coeff_natDegree
  have main : ∀ m j, j + m = d → q.coeff j ∈ S := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro j hj
      rcases Nat.eq_zero_or_pos m with hm | hm
      · rw [show j = d by omega, hlead]
        exact S.one_mem
      · have h1 : (d, j) ∈ Finset.HasAntidiagonal.antidiagonal (d + j) :=
          Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
        have h2 : (j, d) ∈ (Finset.HasAntidiagonal.antidiagonal (d + j)).erase (d, j) :=
          Finset.mem_erase.2 ⟨fun he => by
            have := congrArg Prod.fst he
            simp only at this
            omega, Finset.HasAntidiagonal.mem_antidiagonal.2 (add_comm j d)⟩
        have hc := h (d + j)
        rw [pow_two, coeff_mul, ← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ h2,
          hlead, one_mul, mul_one, ← add_assoc] at hc
        have hrest : ∑ x ∈
            ((Finset.HasAntidiagonal.antidiagonal (d + j)).erase (d, j)).erase (j, d),
            q.coeff x.1 * q.coeff x.2 ∈ S := by
          refine S.sum_mem fun x hx => ?_
          obtain ⟨hx1, hx2, hx3⟩ : x ≠ (j, d) ∧ x ≠ (d, j) ∧ x.1 + x.2 = d + j := by
            simpa only [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal, ne_eq] using hx
          by_cases ha : d < x.1
          · rw [coeff_eq_zero_of_natDegree_lt ha, zero_mul]
            exact S.zero_mem
          by_cases hb : d < x.2
          · rw [coeff_eq_zero_of_natDegree_lt hb, mul_zero]
            exact S.zero_mem
          have hn1 : x.1 ≠ j := fun he => hx1 (Prod.ext he (by omega))
          have hn2 : x.2 ≠ j := fun he => hx2 (Prod.ext (by omega) he)
          exact S.mul_mem (ih (d - x.1) (by omega) x.1 (by omega))
            (ih (d - x.2) (by omega) x.2 (by omega))
        have htwo : q.coeff j + q.coeff j ∈ S := by
          have := S.sub_mem hc hrest
          rwa [add_sub_cancel_right] at this
        have h2S : (2 : F) ∈ S := by
          rw [← one_add_one_eq_two]
          exact S.add_mem S.one_mem S.one_mem
        have := S.mul_mem (S.inv_mem h2S) htwo
        rwa [← two_mul, inv_mul_cancel_left₀ hF] at this
  by_cases hi : d < i
  · rw [coeff_eq_zero_of_natDegree_lt hi]
    exact S.zero_mem
  · exact main (d - i) i (by omega)

end KernelCompression

namespace Tower

open Module Polynomial KernelCompression

/-- The compression of left multiplication by `w` to a subspace `K` for the trace form: the operator
`T` of `K` with `dot (T u) v = dot (w u) v` for `u` and `v` in `K`. -/
def IsCompression {n : ℕ} (K : Submodule ℝ (Tower ℝ n)) (w : Tower ℝ n) (T : End ℝ K) : Prop :=
  ∀ u v : K, dot n (T u : Tower ℝ n) v = dot n (w * (u : Tower ℝ n)) v

/-- The trace form of a subspace as an inner product. -/
@[reducible]
noncomputable def dotCore {n : ℕ} (K : Submodule ℝ (Tower ℝ n)) :
    InnerProductSpace.Core ℝ K where
  inner u v := dot n (u : Tower ℝ n) v
  conj_inner_symm _ _ := dot_comm n _ _
  re_inner_nonneg _ := dot_self_nonneg (fun r : ℝ => mul_self_nonneg r) n _
  add_left _ _ _ := dot_add_left n _ _ _
  smul_left _ _ r := dot_smul_left n r _ _
  definite _ h := Subtype.ext (eq_zero_of_dot_self_eq_zero (fun r : ℝ => mul_self_nonneg r) h)

/-- Two vectors of `K` with the same trace form against `K` are equal. -/
theorem ext_dot {n : ℕ} {K : Submodule ℝ (Tower ℝ n)} {u u' : K}
    (h : ∀ v : K, dot n (u : Tower ℝ n) v = dot n (u' : Tower ℝ n) v) : u = u' := by
  have h0 := h (u - u')
  rw [← sub_eq_zero, ← dot_sub_left, ← Submodule.coe_sub] at h0
  exact sub_eq_zero.1 (Subtype.ext
    (eq_zero_of_dot_self_eq_zero (fun r : ℝ => mul_self_nonneg r) h0))

/-- The compression exists and is unique. -/
theorem existsUnique_isCompression {n : ℕ} (K : Submodule ℝ (Tower ℝ n)) (w : Tower ℝ n) :
    ∃! T : End ℝ K, IsCompression K w T := by
  let B : K →ₗ[ℝ] Dual ℝ K := LinearMap.mk₂ ℝ (fun u v : K => dot n (u : Tower ℝ n) v)
    (fun _ _ _ => dot_add_left n _ _ _) (fun _ _ _ => dot_smul_left n _ _ _)
    (fun _ _ _ => dot_add_right n _ _ _) (fun _ _ _ => dot_smul_right n _ _ _)
  let F : K →ₗ[ℝ] Dual ℝ K := LinearMap.mk₂ ℝ (fun u v : K => dot n (w * (u : Tower ℝ n)) v)
    (fun u u' v => by rw [Submodule.coe_add, mul_add, dot_add_left])
    (fun r u v => by rw [Submodule.coe_smul, mul_smul_comm', dot_smul_left, smul_eq_mul])
    (fun _ _ _ => dot_add_right n _ _ _) (fun _ _ _ => dot_smul_right n _ _ _)
  have hinj : Function.Injective B := fun u u' h => ext_dot fun v => LinearMap.congr_fun h v
  let e := LinearEquiv.ofInjectiveOfFinrankEq B hinj Subspace.dual_finrank_eq.symm
  refine ⟨e.symm.toLinearMap ∘ₗ F, fun u v => ?_, fun T hT => ?_⟩
  · exact LinearMap.congr_fun (e.apply_symm_apply (F u)) v
  · ext1 u
    refine ext_dot fun v => (hT u v).trans ?_
    exact (LinearMap.congr_fun (e.apply_symm_apply (F u)) v).symm

/-- Let `K` be a subspace of level `k + 1` that left multiplication by the doubling unit `(0, 1)`
preserves, of dimension divisible by `4`. For pure `w` the compression of left multiplication by `w`
to `K` has characteristic polynomial `s (X ^ 2) ^ 2` with `s` monic, and `s` has its coefficients in
every subfield that holds those of the characteristic polynomial. The polynomial `s` is a product of
linear factors `X - v` with `v ≤ -w_h ^ 2`, `w_h` the coordinate of `w` at the doubling unit. -/
theorem exists_charpoly_of_stable {k : ℕ} {K : Submodule ℝ (Tower ℝ (k + 1))}
    (hstab : ∀ x ∈ K, mulLeft ℝ (k + 1) (mk (0 : Tower ℝ k) 1) x ∈ K) (h4 : 4 ∣ finrank ℝ K)
    {w : Tower ℝ (k + 1)} (hw : star w = -w) {T : End ℝ K} (hT : IsCompression K w T) :
    ∃ s : ℝ[X], s.Monic ∧ LinearMap.charpoly T = expand ℝ 2 s ^ 2 ∧ s.Splits ∧
      (∀ v, s.IsRoot v → v ≤ -dot (k + 1) w (mk (0 : Tower ℝ k) 1) ^ 2) ∧
      ∀ S : Subfield ℝ, (∀ i, (LinearMap.charpoly T).coeff i ∈ S) → ∀ i, s.coeff i ∈ S := by
  set ι : Tower ℝ (k + 1) := mk (0 : Tower ℝ k) 1
  obtain ⟨a, b, rfl⟩ : ∃ a b : Tower ℝ k, w = mk a b := ⟨_, _, rfl⟩
  have ha : star a = -a := by
    rw [star_mk, neg_mk, mk_inj] at hw
    exact hw.1
  have hι : star ι = -ι := star_mk_of_pure (star_zero _ |>.trans neg_zero.symm) 1
  set c := re k b
  have hwh : dot (k + 1) (mk a b) ι = c := by
    rw [dot_mk, dot_zero_right, zero_add, dot_one_right]
  have hb : star (b - c • 1) = -(b - c • 1) := by
    refine star_eq_neg_of_re_eq_zero ?_
    rw [re_sub, re_smul, re_one, mul_one, sub_self]
  have hsplit : mk a b = mk a (b - c • 1) + c • ι := by
    rw [smul_mk, add_mk, smul_zero, add_zero, sub_add_cancel]
  have hw' : star (mk a (b - c • 1)) = -mk a (b - c • 1) := star_mk_of_pure ha _
  let J : End ℝ K := (mulLeft ℝ (k + 1) ι).restrict hstab
  let D : End ℝ K := T - c • J
  have hTD : D + c • J = T := sub_add_cancel T (c • J)
  have hD : ∀ u v : K, dot (k + 1) (D u : Tower ℝ (k + 1)) v =
      dot (k + 1) (mk a (b - c • 1) * (u : Tower ℝ (k + 1))) v := by
    intro u v
    change dot (k + 1) ((T u : Tower ℝ (k + 1)) - c • (ι * (u : Tower ℝ (k + 1)))) v = _
    rw [dot_sub_left, hT u v, hsplit, add_mul, dot_add_left, smul_mul_assoc',
      add_sub_cancel_right]
  have hJJ : J * J = -1 := by
    ext x
    exact iota_mul_iota_mul (K := ℝ) (x : Tower ℝ (k + 1))
  have hJD : J * D = -(D * J) := by
    ext1 u
    refine ext_dot fun v => ?_
    change dot (k + 1) (ι * (D u : Tower ℝ (k + 1))) v =
      dot (k + 1) (-(D (J u) : Tower ℝ (k + 1))) v
    rw [dot_mul_left_of_star_eq_neg hι, dot_neg_left, hD (J u) v]
    have h1 := hD u (J v)
    change dot (k + 1) (D u : Tower ℝ (k + 1)) (ι * (v : Tower ℝ (k + 1))) = _ at h1
    rw [h1]
    change -dot (k + 1) (mk a (b - c • 1) * (u : Tower ℝ (k + 1))) (ι * (v : Tower ℝ (k + 1))) =
      -dot (k + 1) (mk a (b - c • 1) * (ι * (u : Tower ℝ (k + 1)))) v
    rw [mul_iota_mul_of_pure ha hb, dot_neg_left, dot_mul_left_of_star_eq_neg hι, neg_neg]
  let core := dotCore K
  let _ : NormedAddCommGroup K := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ K := InnerProductSpace.ofCore core.toCore
  have skew : ∀ {z : Tower ℝ (k + 1)} (_ : star z = -z) (E : End ℝ K),
      (∀ u v : K, dot (k + 1) (E u : Tower ℝ (k + 1)) v =
        dot (k + 1) (z * (u : Tower ℝ (k + 1))) v) →
      ∀ u v : K, inner ℝ (E u) v = -inner ℝ u (E v) := by
    intro z hz E hE u v
    change dot (k + 1) (E u : Tower ℝ (k + 1)) v = -dot (k + 1) (u : Tower ℝ (k + 1)) (E v)
    rw [hE, dot_mul_left_of_star_eq_neg hz, dot_comm _ (u : Tower ℝ (k + 1)) (E v), hE v u,
      dot_comm _ (z * (v : Tower ℝ (k + 1)))]
  obtain ⟨s, hs, hc, hsplits, hroot⟩ := exists_charpoly_eq (V := K) h4 c hJJ hJD (skew hw' D hD)
    (by rw [hTD]; exact skew hw T hT)
  rw [hTD] at hc
  refine ⟨s, hs, hc, hsplits, by rwa [hwh], fun S hS i => ?_⟩
  have h := coeff_mem_of_sq two_ne_zero S (hs.expand (by norm_num : 0 < 2))
    (fun i => hc ▸ hS i) (2 * i)
  rwa [mul_comm, coeff_expand_mul (by norm_num : 0 < 2)] at h

/-- For every `y` at level `k + 1 ≥ 2` and pure `w`, the compression of left multiplication by `w`
to the kernel of left multiplication by `y` has characteristic polynomial `s (X ^ 2) ^ 2` with `s`
monic, and `s` has its coefficients in every subfield that holds those of the characteristic
polynomial. The polynomial `s` is a product of linear factors `X - v` with `v ≤ -w_h ^ 2`, `w_h` the
coordinate of `w` at the doubling unit. -/
theorem exists_charpoly_compression {k : ℕ} (hk : 1 ≤ k) {y w : Tower ℝ (k + 1)}
    (hw : star w = -w) {T : End ℝ (LinearMap.ker (mulLeft ℝ (k + 1) y))}
    (hT : IsCompression _ w T) :
    ∃ s : ℝ[X], s.Monic ∧ LinearMap.charpoly T = expand ℝ 2 s ^ 2 ∧ s.Splits ∧
      (∀ v, s.IsRoot v → v ≤ -dot (k + 1) w (mk (0 : Tower ℝ k) 1) ^ 2) ∧
      ∀ S : Subfield ℝ, (∀ i, (LinearMap.charpoly T).coeff i ∈ S) → ∀ i, s.coeff i ∈ S := by
  refine exists_charpoly_of_stable
    (fun _ hx => mul_iota_mul_eq_zero_of_mul_eq_zero (fun r : ℝ => mul_self_nonneg r) hx) ?_ hw hT
  by_cases hy : y = 0
  · have htop : LinearMap.ker (mulLeft ℝ (k + 1) y) = ⊤ := by
      rw [LinearMap.ker_eq_top, hy]
      ext1 x
      exact zero_mul x
    rw [htop, finrank_top, finrank_eq]
    exact pow_dvd_pow 2 (by omega : 2 ≤ k + 1)
  · exact four_dvd_finrank_ker_mulLeft_of_ne_zero hk hy

end Tower

end CayleyDickson
