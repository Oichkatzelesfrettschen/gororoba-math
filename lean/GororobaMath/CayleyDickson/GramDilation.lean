/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramRetained
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Data.Matrix.Block

/-! # Real symmetric dilation of retained Cayley-Dickson multiplication

The same embedding restricts both axes before the Walsh transform.
The two copies of the retained space account for the two signs.
At a nonzero signed value, the second component determines the first.
At zero the two components satisfy independent kernel equations.
-/

@[expose] public section
noncomputable section
open scoped Matrix
open CayleyDickson CayleyDickson.Tower Finset
namespace GramLimit.High

variable {k h : ℕ}

/-- Each retained index pairs a nonzero low label with high coordinates. -/
abbrev RetainedIdx (k h : ℕ) := {c : BitVec k // c ≠ 0#k} × Bits h

/-- Doubled index set for the real symmetric dilation. -/
abbrev DilationIdx (k h : ℕ) := RetainedIdx k h ⊕ RetainedIdx k h

/-- Embedding of a retained index into `BitVec (k + h)` via `idx`. -/
def retainedEmb (p : RetainedIdx k h) : BitVec (k + h) :=
  idx p.1.1 h p.2

theorem retainedEmb_injective (k h : ℕ) :
    Function.Injective (retainedEmb (k := k) (h := h)) := by
  rintro ⟨c,x⟩ ⟨b,y⟩ e
  have hxy : (c.val, x) = (b.val, y) := (index_bijective k h).1 e
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hxy))
    (congrArg (fun p : BitVec k × Bits h => p.2) hxy)

/-- Retained real submatrix of `leftMatrix a` at `idx` on both axes. -/
def retainedMatrix (a : Tower ℝ (k + h)) :
    Matrix (RetainedIdx k h) (RetainedIdx k h) ℝ :=
  (leftMatrix a).submatrix retainedEmb retainedEmb

/-- Real Gram matrix `Aᵀ A` of the retained multiplication operator. -/
def retainedGram (a : Tower ℝ (k + h)) :
    Matrix (RetainedIdx k h) (RetainedIdx k h) ℝ :=
  (retainedMatrix a).transpose * retainedMatrix a

/-- Real co-Gram matrix `A Aᵀ` of the retained multiplication operator. -/
def retainedCoGram (a : Tower ℝ (k + h)) :
    Matrix (RetainedIdx k h) (RetainedIdx k h) ℝ :=
  retainedMatrix a * (retainedMatrix a).transpose

/-- Real symmetric dilation `[[0, A], [Aᵀ, 0]]` on two copies of `RetainedIdx k h`. -/
def dilationMatrix (a : Tower ℝ (k + h)) :
    Matrix (DilationIdx k h) (DilationIdx k h) ℝ :=
  Matrix.fromBlocks 0 (retainedMatrix a) (retainedMatrix a).transpose 0

/-- Real linear operator on `EuclideanSpace ℝ (DilationIdx k h)` induced by `dilationMatrix a`. -/
def dilationLin (a : Tower ℝ (k + h)) :
    EuclideanSpace ℝ (DilationIdx k h) →ₗ[ℝ] EuclideanSpace ℝ (DilationIdx k h) :=
  Matrix.toEuclideanLin (dilationMatrix a)

/-- Restriction of a complex test function to the retained index set. -/
def restrictTest (g : BitVec k → Bits h → ℂ) (p : RetainedIdx k h) : ℂ :=
  g p.1.1 p.2

theorem card_bits (h : ℕ) : Fintype.card (Bits h) = 2 ^ h := by
  change Fintype.card (Fin h → ZMod 2) = 2 ^ h
  simp

theorem card_retainedIdx (k h : ℕ) :
    Fintype.card (RetainedIdx k h) = (2 ^ k - 1) * 2 ^ h := by
  rw [Fintype.card_prod, Fintype.card_subtype_compl (fun i => i = 0#k), card_bits,
    Fintype.card_congr BitVec.equivFin.toEquiv, Fintype.card_fin, Fintype.card_unique]

theorem card_dilationIdx (k h : ℕ) :
    Fintype.card (DilationIdx k h) = 2 * ((2 ^ k - 1) * 2 ^ h) := by
  rw [Fintype.card_sum, card_retainedIdx, two_mul]

theorem finrank_dilationSpace (k h : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (DilationIdx k h)) = 2 * ((2 ^ k - 1) * 2 ^ h) := by
  rw [finrank_euclideanSpace, card_dilationIdx]

/-- Both sides of the dilation delete the same low-zero labels. -/
theorem dilation_principal (a : Tower ℝ (k + h)) :
    dilationMatrix a =
      (Matrix.fromBlocks 0 (leftMatrix a) (leftMatrix a).transpose 0).submatrix
        (Sum.map retainedEmb retainedEmb) (Sum.map retainedEmb retainedEmb) := by
  ext (i | i) (j | j) <;> rfl

theorem dilation_codimension (k h : ℕ) :
    Fintype.card (DilationIdx k h) + 2 * 2 ^ h = 2 * 2 ^ (k + h) := by
  have hpos : 0 < (2 : ℕ)^k := by positivity
  rw [card_dilationIdx, pow_add, ← Nat.left_distrib, ← Nat.succ_mul,
    Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]

theorem dilationMatrix_transpose (a : Tower ℝ (k + h)) :
    (dilationMatrix a).transpose = dilationMatrix a := by
  simp [dilationMatrix, Matrix.fromBlocks_transpose]

theorem dilationMatrix_isSymm (a : Tower ℝ (k + h)) :
    (dilationMatrix a).IsSymm :=
  dilationMatrix_transpose a

theorem dilationMatrix_isHermitian (a : Tower ℝ (k + h)) :
    (dilationMatrix a).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact dilationMatrix_transpose a

theorem dilationLin_isSymmetric (a : Tower ℝ (k + h)) :
    (dilationLin a).IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr (dilationMatrix_isHermitian a)

theorem dilationMatrix_mulVec (a : Tower ℝ (k + h)) (u v : RetainedIdx k h → ℝ) :
    dilationMatrix a *ᵥ Sum.elim u v =
      Sum.elim (retainedMatrix a *ᵥ v) ((retainedMatrix a).transpose *ᵥ u) := by
  simp [dilationMatrix, Matrix.fromBlocks_mulVec]

theorem dilationMatrix_sq (a : Tower ℝ (k + h)) :
    dilationMatrix a * dilationMatrix a =
      Matrix.fromBlocks (retainedCoGram a) 0 0 (retainedGram a) := by
  simp [dilationMatrix, retainedCoGram, retainedGram, Matrix.fromBlocks_multiply]

theorem retainedMatrix_mulVec_complex (a : Tower ℝ (k + h)) (g : BitVec k → Bits h → ℂ)
    (c : BitVec k) (hc : c ≠ 0#k) (x : Bits h) :
    ((retainedMatrix a).map Complex.ofReal *ᵥ restrictTest g) (⟨c, hc⟩, x) =
      retained a g c x := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [Matrix.map_apply, retainedMatrix, Matrix.submatrix_apply, retainedEmb, restrictTest]
  let f : BitVec k → ℂ := fun b =>
    ∑ v, (leftMatrix a (idx c h x) (idx b h v) : ℂ) * g b v
  change (∑ b : {b : BitVec k // b ≠ 0#k}, f b.1) =
    ∑ b : BitVec k, if b = 0#k then 0 else f b
  have hfilt : (∑ b : BitVec k, if b = 0#k then 0 else f b) =
      ∑ b ∈ Finset.univ.filter (fun b : BitVec k => b ≠ 0#k), f b := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : b = 0#k <;> simp [hb]
  rw [hfilt]
  refine Finset.sum_bij (fun b _ => b.1) ?_ ?_ ?_ ?_
  · intro b _
    simp [b.2]
  · intro b₁ _ b₂ _ hEq
    exact Subtype.ext hEq
  · intro b hb
    exact ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩
  · intro _ _
    rfl

theorem dilationMatrix_mulVec_complex_inl (a : Tower ℝ (k + h)) (g : BitVec k → Bits h → ℂ)
    (u : RetainedIdx k h → ℂ) (c : BitVec k) (hc : c ≠ 0#k) (x : Bits h) :
    ((dilationMatrix a).map Complex.ofReal *ᵥ Sum.elim u (restrictTest g))
      (Sum.inl (⟨c, hc⟩, x)) = retained a g c x := by
  have hmap : (dilationMatrix a).map Complex.ofReal =
      Matrix.fromBlocks 0 ((retainedMatrix a).map Complex.ofReal)
        ((retainedMatrix a).transpose.map Complex.ofReal) 0 := by
    ext i j
    cases i <;> cases j <;> simp [dilationMatrix]
  rw [hmap, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, zero_add]
  exact retainedMatrix_mulVec_complex a g c hc x

/-- Bridge from the complexified dilation's top-block action to `slice` plus the zero-low summand,
via `GramLimit.High.retained_eq`. -/
theorem dilationMatrix_mulVec_complex_inl_eq_slice_add_zero_low
    (a : Tower ℝ (k + h)) (g : BitVec k → Bits h → ℂ)
    (u : RetainedIdx k h → ℂ) (c : BitVec k) (hc : c ≠ 0#k) (x : Bits h) :
    ((dilationMatrix a).map Complex.ofReal *ᵥ Sum.elim u (restrictTest g))
      (Sum.inl (⟨c, hc⟩, x)) =
      slice (coeff a) g c x +
        ∑ v, (sign (k + h) (idx 0#k h (x + v)) (idx c h v) : ℂ) *
          coeff a 0#k (x + v) * g c v := by
  rw [dilationMatrix_mulVec_complex_inl, retained_eq a g c hc x]

theorem dilationMatrix_eigenvector_of_gram (a : Tower ℝ (k + h)) {σ : ℝ} (hσ : σ ≠ 0)
    {v : RetainedIdx k h → ℝ} (hv : retainedGram a *ᵥ v = (σ ^ 2) • v) :
    dilationMatrix a *ᵥ Sum.elim (σ⁻¹ • (retainedMatrix a *ᵥ v)) v =
      σ • Sum.elim (σ⁻¹ • (retainedMatrix a *ᵥ v)) v := by
  rw [dilationMatrix_mulVec]
  funext x
  cases x with
  | inl p =>
    simp [mul_inv_cancel_left₀ hσ]
  | inr p =>
    have hbot : (retainedMatrix a).transpose *ᵥ (σ⁻¹ • (retainedMatrix a *ᵥ v)) = σ • v := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      change σ⁻¹ • (retainedGram a *ᵥ v) = σ • v
      rw [hv, smul_smul, sq, inv_mul_cancel_left₀ hσ]
    exact congrFun hbot p

theorem gram_eigenvector_of_dilationMatrix (a : Tower ℝ (k + h)) {μ : ℝ}
    {u v : RetainedIdx k h → ℝ}
    (hμ : dilationMatrix a *ᵥ Sum.elim u v = μ • Sum.elim u v) :
    retainedGram a *ᵥ v = (μ ^ 2) • v := by
  have htop : retainedMatrix a *ᵥ v = μ • u := by
    funext p
    have hp := congrFun hμ (Sum.inl p)
    simpa [dilationMatrix_mulVec] using hp
  have hbot : (retainedMatrix a).transpose *ᵥ u = μ • v := by
    funext p
    have hp := congrFun hμ (Sum.inr p)
    simpa [dilationMatrix_mulVec] using hp
  unfold retainedGram
  rw [← Matrix.mulVec_mulVec, htop, Matrix.mulVec_smul, hbot, smul_smul, sq]

private theorem sum_elim_ofLp (w : EuclideanSpace ℝ (DilationIdx k h)) :
    Sum.elim (fun p => WithLp.ofLp w (Sum.inl p)) (fun p => WithLp.ofLp w (Sum.inr p)) =
      WithLp.ofLp w := by
  funext x
  cases x <;> rfl

theorem mem_eigenspace_retainedGram_iff (a : Tower ℝ (k + h)) (μ : ℝ)
    (v : EuclideanSpace ℝ (RetainedIdx k h)) :
    v ∈ Module.End.eigenspace (retainedGram a).toEuclideanLin μ ↔
      retainedGram a *ᵥ WithLp.ofLp v = μ • WithLp.ofLp v := by
  rw [Module.End.mem_eigenspace_iff]
  exact ⟨fun h => congrArg WithLp.ofLp h, fun h => congrArg (WithLp.toLp 2) h⟩

theorem mem_eigenspace_dilationLin_iff (a : Tower ℝ (k + h)) (μ : ℝ)
    (w : EuclideanSpace ℝ (DilationIdx k h)) :
    w ∈ Module.End.eigenspace (dilationLin a) μ ↔
      retainedMatrix a *ᵥ (fun p => WithLp.ofLp w (Sum.inr p)) =
        μ • (fun p => WithLp.ofLp w (Sum.inl p)) ∧
      (retainedMatrix a).transpose *ᵥ (fun p => WithLp.ofLp w (Sum.inl p)) =
        μ • (fun p => WithLp.ofLp w (Sum.inr p)) := by
  rw [Module.End.mem_eigenspace_iff]
  constructor
  · intro h
    have hw : dilationMatrix a *ᵥ WithLp.ofLp w = μ • WithLp.ofLp w := congrArg WithLp.ofLp h
    rw [← sum_elim_ofLp w, dilationMatrix_mulVec] at hw
    exact ⟨funext fun p => congrFun hw (Sum.inl p), funext fun p => congrFun hw (Sum.inr p)⟩
  · rintro ⟨htop, hbot⟩
    apply congrArg (WithLp.toLp 2)
    change dilationMatrix a *ᵥ WithLp.ofLp w = μ • WithLp.ofLp w
    rw [← sum_elim_ofLp w, dilationMatrix_mulVec]
    funext x
    cases x with
    | inl p => exact congrFun htop p
    | inr p => exact congrFun hbot p

theorem mem_eigenspace_dilationLin_zero_iff (a : Tower ℝ (k + h))
    (w : EuclideanSpace ℝ (DilationIdx k h)) :
    w ∈ Module.End.eigenspace (dilationLin a) 0 ↔
      retainedMatrix a *ᵥ (fun p => WithLp.ofLp w (Sum.inr p)) = 0 ∧
      (retainedMatrix a).transpose *ᵥ (fun p => WithLp.ofLp w (Sum.inl p)) = 0 := by
  rw [mem_eigenspace_dilationLin_iff]
  simp

/-- Explicit real linear equivalence between the `σ^2`-eigenspace of `retainedGram a` and the
`σ`-eigenspace of `dilationLin a` for `σ ≠ 0`. -/
def eigenspaceDilationEquiv (a : Tower ℝ (k + h)) {σ : ℝ} (hσ : σ ≠ 0) :
    Module.End.eigenspace (retainedGram a).toEuclideanLin (σ ^ 2) ≃ₗ[ℝ]
      Module.End.eigenspace (dilationLin a) σ where
  toFun v :=
    ⟨WithLp.toLp 2 (Sum.elim (σ⁻¹ • (retainedMatrix a *ᵥ WithLp.ofLp v.1)) (WithLp.ofLp v.1)),
      Module.End.mem_eigenspace_iff.mpr <|
        congrArg (WithLp.toLp 2) <|
          dilationMatrix_eigenvector_of_gram a hσ
            ((mem_eigenspace_retainedGram_iff a (σ ^ 2) v.1).mp v.2)⟩
  map_add' v₁ v₂ := by
    apply Subtype.ext
    apply congrArg (WithLp.toLp 2)
    funext x
    cases x with
    | inl p =>
      change (σ⁻¹ • (retainedMatrix a *ᵥ (WithLp.ofLp v₁.1 + WithLp.ofLp v₂.1))) p =
        (σ⁻¹ • (retainedMatrix a *ᵥ WithLp.ofLp v₁.1)) p +
          (σ⁻¹ • (retainedMatrix a *ᵥ WithLp.ofLp v₂.1)) p
      rw [Matrix.mulVec_add, smul_add]
      rfl
    | inr p => rfl
  map_smul' c v := by
    apply Subtype.ext
    apply congrArg (WithLp.toLp 2)
    funext x
    cases x with
    | inl p =>
      change (σ⁻¹ • (retainedMatrix a *ᵥ (c • WithLp.ofLp v.1))) p =
        (c • (σ⁻¹ • (retainedMatrix a *ᵥ WithLp.ofLp v.1))) p
      rw [Matrix.mulVec_smul, smul_comm]
    | inr p => rfl
  invFun w :=
    ⟨WithLp.toLp 2 (fun p => WithLp.ofLp w.1 (Sum.inr p)), by
      rw [mem_eigenspace_retainedGram_iff]
      have hw : dilationMatrix a *ᵥ WithLp.ofLp w.1 = σ • WithLp.ofLp w.1 :=
        congrArg WithLp.ofLp (Module.End.mem_eigenspace_iff.mp w.2)
      rw [← sum_elim_ofLp w.1] at hw
      exact gram_eigenvector_of_dilationMatrix a hw⟩
  left_inv v := by
    apply Subtype.ext
    apply congrArg (WithLp.toLp 2)
    rfl
  right_inv w := by
    have htop := ((mem_eigenspace_dilationLin_iff a σ w.1).mp w.2).1
    apply Subtype.ext
    apply congrArg (WithLp.toLp 2)
    funext x
    cases x with
    | inl p =>
      change (σ⁻¹ • (retainedMatrix a *ᵥ fun q => WithLp.ofLp w.1 (Sum.inr q))) p =
        WithLp.ofLp w.1 (Sum.inl p)
      rw [htop, smul_smul, inv_mul_cancel₀ hσ, one_smul]
    | inr p => rfl

theorem finrank_eigenspace_dilationLin (a : Tower ℝ (k + h)) {σ : ℝ} (hσ : σ ≠ 0) :
    Module.finrank ℝ (Module.End.eigenspace (dilationLin a) σ) =
      Module.finrank ℝ (Module.End.eigenspace (retainedGram a).toEuclideanLin (σ ^ 2)) :=
  (eigenspaceDilationEquiv a hσ).symm.finrank_eq

end GramLimit.High
end
