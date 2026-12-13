/- SPDX-License-Identifier: Apache-2.0 -/
module
public import GororobaMath.CayleyDickson.GramSpectrumBound
public import GororobaMath.CayleyDickson.TwoTermRecursion
public import GororobaMath.CayleyDickson.GramKyFan

/-! # Coordinate images of a projection in the doubled Gram space -/

@[expose] public section
namespace GramPrefix
open Matrix
noncomputable section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem projectionRank [DecidableEq ι] (P : Matrix ι ι ℝ) (hp : P * P = P) :
    P.trace = (Module.finrank ℝ (LinearMap.range P.toEuclideanLin) : ℝ) := by
  have hh : P.toEuclideanLin.comp P.toEuclideanLin = P.toEuclideanLin := by
    rw [toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul, hp]
  have pr : LinearMap.IsProj (LinearMap.range P.toEuclideanLin) P.toEuclideanLin := by
    constructor
    · intro x; exact ⟨x, rfl⟩
    · rintro _ ⟨x, rfl⟩
      exact LinearMap.congr_fun hh x
  have ht : LinearMap.trace ℝ _ P.toEuclideanLin = P.trace := by
    rw [toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
  exact ht.symm.trans pr.trace

private def pick (f : ι → κ) : EuclideanSpace ℝ κ →ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun x := WithLp.toLp 2 (fun i => x (f i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem coordinate (P : Matrix κ κ ℝ) (hp : P * P = P) (f : ι → κ) :
    ∃ U : Matrix ι ι ℝ, Uᵀ = U ∧ U * U = U ∧ U.trace ≤ P.trace ∧
      ∀ x : κ → ℝ, U *ᵥ ((P *ᵥ x) ∘ f) = (P *ᵥ x) ∘ f := by
  classical
  let K := (LinearMap.range P.toEuclideanLin).map (pick f)
  let U : Matrix ι ι ℝ := Matrix.toEuclideanLin.symm K.starProjection.toLinearMap
  have hU : U.toEuclideanLin = K.starProjection.toLinearMap :=
    LinearEquiv.apply_symm_apply _ _
  have sym := K.starProjection_isSymmetric
  have hu : U.IsHermitian := Matrix.isSymmetric_toEuclideanLin_iff.mp (by rw [hU]; exact sym)
  have pr : LinearMap.IsProj K U.toEuclideanLin := by
    rw [hU]
    constructor
    · intro x
      exact (K.orthogonalProjectionOnto x).property
    · intro x hx
      exact Submodule.starProjection_eq_self_iff.mpr hx
  refine ⟨U, by simpa [Matrix.IsHermitian] using hu, ?_, ?_, ?_⟩
  · apply Matrix.toEuclideanLin.injective
    rw [toEuclideanLin_eq_toLin_orthonormal,
      Matrix.toLin_mul (v₂ := (EuclideanSpace.basisFun ι ℝ).toBasis)]
    rw [toEuclideanLin_eq_toLin_orthonormal] at pr
    exact LinearMap.ext (fun x => pr.2 _ (pr.1 x))
  · have he := pr.trace
    rw [toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq] at he
    rw [he, projectionRank _ hp]
    exact_mod_cast Submodule.finrank_map_le (pick f) (LinearMap.range P.toEuclideanLin)
  · intro x
    have hx : pick f (P.toEuclideanLin (WithLp.toLp 2 x)) ∈ K :=
      ⟨_, ⟨_, rfl⟩, rfl⟩
    exact congrArg (fun y : EuclideanSpace ℝ ι => y.ofLp) (pr.2 _ hx)

theorem coordinateCover (P : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (hp : P * P = P) :
    ∃ U V : Matrix ι ι ℝ, Uᵀ = U ∧ U * U = U ∧ U.trace ≤ P.trace ∧
      Vᵀ = V ∧ V * V = V ∧ V.trace ≤ P.trace ∧ fromBlocks U 0 0 V * P = P := by
  obtain ⟨U, hu, uu, tu, fu⟩ := coordinate P hp (Sum.inl : ι → ι ⊕ ι)
  obtain ⟨V, hv, vv, tv, fv⟩ := coordinate P hp (Sum.inr : ι → ι ⊕ ι)
  refine ⟨U, V, hu, uu, tu, hv, vv, tv, ?_⟩
  apply Matrix.mulVec_injective
  funext x
  rw [← mulVec_mulVec, fromBlocks_mulVec, zero_mulVec, zero_mulVec,
    add_zero, zero_add, fu, fv]
  funext i
  cases i <;> rfl

open CayleyDickson CayleyDickson.Tower

private def halves (n : ℕ) : BitVec n ⊕ BitVec n ≃ BitVec (n + 1) :=
  Equiv.trans
    (show BitVec n ⊕ BitVec n ≃ Bool × BitVec n from
      { toFun := Sum.elim (fun i => (false, i)) (fun i => (true, i))
        invFun := fun x => if x.1 then Sum.inr x.2 else Sum.inl x.2
        left_inv := by rintro (i | i) <;> rfl
        right_inv := by rintro ⟨_ | _, i⟩ <;> rfl })
    (consEquiv n)

private theorem reindexTrace (M : Matrix ι ι ℝ) (e : κ ≃ ι) :
    (M.submatrix e e).trace = M.trace := e.sum_comp (fun i => M i i)

theorem towerCompression {n : ℕ} (a : Tower ℝ (n + 1))
    (P : Matrix (BitVec (n + 1)) (BitVec (n + 1)) ℝ) (hs : Pᵀ = P) (hp : P * P = P) :
    ∃ U V : Matrix (BitVec n) (BitVec n) ℝ,
      Uᵀ = U ∧ U * U = U ∧ U.trace ≤ P.trace ∧
      Vᵀ = V ∧ V * V = V ∧ V.trace ≤ P.trace ∧
      (gram a * P).trace ≤
        ((gram a).submatrix (BitVec.cons false) (BitVec.cons false) * U).trace +
        ((gram a).submatrix (BitVec.cons true) (BitVec.cons true) * V).trace := by
  let e := halves n
  let Q := P.submatrix e e
  have hq : Q * Q = Q := by unfold Q; rw [submatrix_mul_equiv, hp]
  have sq : Qᵀ = Q := by unfold Q; rw [transpose_submatrix, hs]
  obtain ⟨U, V, hu, uu, tu, hv, vv, tv, hc⟩ := coordinateCover Q hq
  rw [show Q.trace = P.trace from reindexTrace P e] at tu tv
  refine ⟨U, V, hu, uu, tu, hv, vv, tv, ?_⟩
  let L := LinearMap.toMatrix (basis ℝ n.succ) (basis ℝ n.succ) (mulLeft ℝ n.succ a)
  let G := (gram a).submatrix e e
  have he : (L.submatrix e e)ᵀ * L.submatrix e e = G := by
    rw [transpose_submatrix, submatrix_mul_equiv]
    rfl
  have hc' := compressBlocks _ Q _ _ _ _ U V
    (he.trans G.fromBlocks_toBlocks.symm) sq hq hu uu hv vv hc
  rw [he, show G * Q = (gram a * P).submatrix e e from submatrix_mul_equiv _ _ _ _ _,
    reindexTrace] at hc'
  exact hc'


/-- Each diagonal compression may use a different spectral cutoff.
Both selections only need to cover the rank of the original projector. -/
theorem towerKyFan {n : ℕ} (a : Tower ℝ (n + 1))
    (P : Matrix (BitVec (n + 1)) (BitVec (n + 1)) ℝ) (hs : Pᵀ = P) (hp : P * P = P)
    (s : Bool → Finset (BitVec n)) (t : Bool → ℝ)
    (ht : ∀ b, 0 ≤ t b) (hcap : ∀ b, P.trace ≤ (s b).card)
    (large : ∀ b, ∀ i ∈ s b,
      t b ≤ ((gram_isHermitian a).submatrix (BitVec.cons b)).eigenvalues i)
    (small : ∀ b, ∀ i ∉ s b,
      ((gram_isHermitian a).submatrix (BitVec.cons b)).eigenvalues i ≤ t b) :
    (gram a * P).trace ≤
      (∑ i ∈ s false, ((gram_isHermitian a).submatrix (BitVec.cons false)).eigenvalues i) +
      ∑ i ∈ s true, ((gram_isHermitian a).submatrix (BitVec.cons true)).eigenvalues i := by
  obtain ⟨U, V, hu, uu, tu, hv, vv, tv, h⟩ := towerCompression a P hs hp
  exact h.trans (add_le_add
    (kyFan _ U ((gram_isHermitian a).submatrix (BitVec.cons false)) hu uu
      _ _ (ht false) (large false) (small false) (tu.trans (hcap false)))
    (kyFan _ V ((gram_isHermitian a).submatrix (BitVec.cons true)) hv vv
      _ _ (ht true) (large true) (small true) (tv.trans (hcap true))))

end
end GramPrefix
