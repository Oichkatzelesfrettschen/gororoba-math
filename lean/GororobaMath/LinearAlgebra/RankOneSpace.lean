/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Linear spaces of maps of rank at most one

Convention: `K` is a field, `V` and `W` are vector spaces over `K` of any dimension, and
`φ.smulRight w` is the map `v ↦ φ v • w` of a functional `φ` and a vector `w`. As a matrix it is
the outer product with column `w` and row `φ`.

A linear space of maps of rank at most one has a common column `w` or a common row `φ`. The proof
uses the sum of two members and no other combination, so it holds over every field, the field of two
elements included. The key step is `LinearMap.ker_le_ker_of_rank_add_le_one`: if `g` and `f + g`
have rank at most one, `f ≠ 0` and the range of `g` is not inside the range of `f`, then
`ker f ≤ ker g`.

The statement is classical; the module `CayleyDickson/NormMultiplicativeSubspace` holds the case of
matrices with two rows as `CayleyDickson.Tower.common_column_or_row`.

## Main results

* `LinearMap.rank_le_one_iff_exists_smulRight`: rank at most one means `f = φ.smulRight w`.
* `LinearMap.forall_rank_le_one_iff`: every member of a linear space of maps has rank at most one
  exactly when the space has a common column or a common row.
* `Matrix.forall_rank_le_one_iff`: the same for a linear space of matrices with finitely many
  columns and any index type of rows, with `Matrix.vecMulVec`.
-/

@[expose] public section

open Module Submodule

namespace LinearMap

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The range of a map of rank at most one is spanned by each of its nonzero values. -/
theorem range_le_span_of_rank_le_one {f : V →ₗ[K] W} (hf : f.rank ≤ 1) {v : V} (hv : f v ≠ 0) :
    range f ≤ K ∙ f v := by
  obtain ⟨w, hw⟩ := (rank_submodule_le_one_iff' (range f)).1 hf
  obtain ⟨c, hc⟩ := mem_span_singleton.1 (hw (mem_range_self f v))
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hv (by rw [← hc, zero_smul])
  refine hw.trans ((span_singleton_le_iff_mem _ _).2 (mem_span_singleton.2 ⟨c⁻¹, ?_⟩))
  rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]

/-- A map has rank at most one exactly when it is `v ↦ φ v • w`. -/
theorem rank_le_one_iff_exists_smulRight {f : V →ₗ[K] W} :
    f.rank ≤ 1 ↔ ∃ (φ : V →ₗ[K] K) (w : W), f = φ.smulRight w := by
  constructor
  · intro hf
    by_cases h0 : f = 0
    · exact ⟨0, 0, by rw [h0, smulRight_zero]⟩
    · obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
        by_contra hc
        push Not at hc
        exact h0 (LinearMap.ext hc)
      have hr : ∀ x, f x ∈ K ∙ f v := fun x =>
        range_le_span_of_rank_le_one hf hv (mem_range_self f x)
      refine ⟨(LinearEquiv.toSpanNonzeroSingleton K W (f v) hv).symm.toLinearMap ∘ₗ
        f.codRestrict (K ∙ f v) hr, f v, LinearMap.ext fun x => ?_⟩
      have := LinearEquiv.toSpanNonzeroSingleton_symm_apply_smul K W (f v) hv
        (f.codRestrict (K ∙ f v) hr x)
      exact this.symm
  · rintro ⟨φ, w, rfl⟩
    refine (rank_submodule_le_one_iff' _).2 ⟨w, ?_⟩
    rintro _ ⟨v, rfl⟩
    exact mem_span_singleton.2 ⟨φ v, rfl⟩

/-- **Key step.** If `g` and `f + g` have rank at most one, `f ≠ 0`, and the range of `g` is not
inside the range of `f`, then `g` vanishes wherever `f` does. -/
theorem ker_le_ker_of_rank_add_le_one {f g : V →ₗ[K] W} (hg : g.rank ≤ 1) (hfg : (f + g).rank ≤ 1)
    (hf0 : f ≠ 0) (hr : ¬ range g ≤ range f) : ker f ≤ ker g := by
  intro v hv
  rw [mem_ker] at hv ⊢
  by_contra hgv
  obtain ⟨u, hu⟩ : ∃ u, f u ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hf0 (LinearMap.ext hc)
  have hval : (f + g) v = g v := by rw [LinearMap.add_apply, hv, zero_add]
  -- the values of `f + g` and of `g` at `u` lie on the line of `g v`, so `f u` does
  have h1 : f u + g u ∈ K ∙ g v := by
    rw [← hval]
    exact range_le_span_of_rank_le_one hfg (by rwa [hval]) (mem_range_self (f + g) u)
  have h2 : g u ∈ K ∙ g v := range_le_span_of_rank_le_one hg hgv (mem_range_self g u)
  obtain ⟨c, hc⟩ := mem_span_singleton.1 ((add_mem_cancel_right h2).1 h1)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hu (by rw [← hc, zero_smul])
  refine hr ((range_le_span_of_rank_le_one hg hgv).trans
    ((span_singleton_le_iff_mem _ _).2 ⟨c⁻¹ • u, ?_⟩))
  rw [map_smul, ← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]

/-- A linear space of maps of rank at most one has a common line that holds every range or a common
functional whose kernel lies in every kernel. Of the closure properties of `M` the proof uses
closure under addition alone. -/
theorem common_range_or_common_ker (M : Submodule K (V →ₗ[K] W)) (h : ∀ f ∈ M, f.rank ≤ 1) :
    (∃ w : W, ∀ f ∈ M, range f ≤ K ∙ w) ∨ ∃ φ : V →ₗ[K] K, ∀ f ∈ M, ker φ ≤ ker f := by
  by_cases hzero : ∀ f ∈ M, f = 0
  · refine Or.inl ⟨0, fun f hf => ?_⟩
    rw [hzero f hf, range_zero]
    exact bot_le
  push Not at hzero
  obtain ⟨f₀, hf₀, hne₀⟩ := hzero
  obtain ⟨φ, w, hφ⟩ := rank_le_one_iff_exists_smulRight.1 (h f₀ hf₀)
  by_cases hcol : ∀ f ∈ M, range f ≤ range f₀
  · refine Or.inl ⟨w, fun f hf => (hcol f hf).trans ?_⟩
    rintro _ ⟨v, rfl⟩
    rw [hφ]
    exact mem_span_singleton.2 ⟨φ v, rfl⟩
  push Not at hcol
  obtain ⟨f₁, hf₁, hr₁⟩ := hcol
  have hne₁ : f₁ ≠ 0 := by
    rintro rfl
    exact hr₁ (by rw [range_zero]; exact bot_le)
  have key : ∀ f ∈ M, ker f₀ ≤ ker f := by
    intro f hf
    by_cases hr : range f ≤ range f₀
    · by_cases hf0 : f = 0
      · rw [hf0, ker_zero]
        exact le_top
      · obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
          by_contra hc
          push Not at hc
          exact hf0 (LinearMap.ext hc)
        -- the range of `f` is the line of `f₀`, which differs from the line of `f₁`
        have hr' : ¬ range f ≤ range f₁ := by
          intro hle
          obtain ⟨x, hx⟩ := hle (mem_range_self f v)
          have hx0 : f₁ x ≠ 0 := by rwa [hx]
          refine hr₁ ((range_le_span_of_rank_le_one (h f₁ hf₁) hx0).trans ?_)
          rw [hx]
          exact (span_singleton_le_iff_mem _ _).2 (hr (mem_range_self f v))
        exact (ker_le_ker_of_rank_add_le_one (h f₁ hf₁) (h _ (M.add_mem hf₀ hf₁)) hne₀ hr₁).trans
          (ker_le_ker_of_rank_add_le_one (h f hf) (h _ (M.add_mem hf₁ hf)) hne₁ hr')
    · exact ker_le_ker_of_rank_add_le_one (h f hf) (h _ (M.add_mem hf₀ hf)) hne₀ hr
  refine Or.inr ⟨φ, fun f hf => le_trans (fun v hv => ?_) (key f hf)⟩
  rw [mem_ker] at hv ⊢
  rw [hφ, smulRight_apply, hv, zero_smul]

/-- A map whose kernel holds the kernel of a functional `φ` is `v ↦ φ v • w`. -/
theorem exists_eq_smulRight_of_ker_le {φ : V →ₗ[K] K} {f : V →ₗ[K] W} (h : ker φ ≤ ker f) :
    ∃ w : W, f = φ.smulRight w := by
  by_cases hφ : ∃ u, φ u ≠ 0
  · obtain ⟨u, hu⟩ := hφ
    refine ⟨(φ u)⁻¹ • f u, LinearMap.ext fun v => ?_⟩
    have hv : v - (φ v * (φ u)⁻¹) • u ∈ ker φ := by
      rw [mem_ker, map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hu, mul_one, sub_self]
    have := h hv
    rw [mem_ker, map_sub, map_smul, sub_eq_zero] at this
    rw [smulRight_apply, this, smul_smul]
  · push Not at hφ
    refine ⟨0, LinearMap.ext fun v => ?_⟩
    rw [smulRight_apply, smul_zero]
    exact h (mem_ker.2 (hφ v))

/-- **The rank-one lemma.** Every member of a linear space of maps has rank at most one exactly
when the members share a column `w` or a row `φ`. The dimensions of `V` and `W` are arbitrary. -/
theorem forall_rank_le_one_iff (M : Submodule K (V →ₗ[K] W)) :
    (∀ f ∈ M, f.rank ≤ 1) ↔
      (∃ w : W, ∀ f ∈ M, ∃ φ : V →ₗ[K] K, f = φ.smulRight w) ∨
        ∃ φ : V →ₗ[K] K, ∀ f ∈ M, ∃ w : W, f = φ.smulRight w := by
  constructor
  · intro h
    rcases common_range_or_common_ker M h with ⟨w, hw⟩ | ⟨φ, hφ⟩
    · refine Or.inl ⟨w, fun f hf => ?_⟩
      obtain ⟨φ, x, hx⟩ := rank_le_one_iff_exists_smulRight.1 (h f hf)
      by_cases h0 : ∃ v, φ v ≠ 0
      · obtain ⟨v, hv⟩ := h0
        obtain ⟨c, hc⟩ := mem_span_singleton.1 (hw f hf (mem_range_self f v))
        refine ⟨((φ v)⁻¹ * c) • φ, LinearMap.ext fun u => ?_⟩
        have hxw : x = ((φ v)⁻¹ * c) • w := by
          rw [mul_smul, hc, hx, smulRight_apply, smul_smul, inv_mul_cancel₀ hv, one_smul]
        rw [hx, smulRight_apply, smulRight_apply, LinearMap.smul_apply, smul_eq_mul, mul_comm,
          mul_smul, ← hxw]
      · push Not at h0
        refine ⟨0, LinearMap.ext fun u => ?_⟩
        rw [hx, smulRight_apply, smulRight_apply, h0 u, zero_smul, LinearMap.zero_apply, zero_smul]
    · exact Or.inr ⟨φ, fun f hf => exists_eq_smulRight_of_ker_le (hφ f hf)⟩
  · rintro (⟨w, hw⟩ | ⟨φ, hφ⟩) f hf
    · obtain ⟨φ, h⟩ := hw f hf
      exact rank_le_one_iff_exists_smulRight.2 ⟨φ, w, h⟩
    · obtain ⟨w, h⟩ := hφ f hf
      exact rank_le_one_iff_exists_smulRight.2 ⟨φ, w, h⟩

end LinearMap

namespace Matrix

variable {K m n : Type*} [Field K] [Fintype n]

/-- The matrix of `v ↦ φ v • w` is the outer product of `w` and the values of `φ`. -/
theorem mulVecLin_eq_smulRight_iff [DecidableEq n] {A : Matrix m n K} {φ : (n → K) →ₗ[K] K}
    {w : m → K} :
    A.mulVecLin = φ.smulRight w ↔ A = vecMulVec w fun j => φ (Pi.single j 1) := by
  constructor
  · intro h
    ext i j
    have := congrFun (LinearMap.congr_fun h (Pi.single j 1)) i
    rw [mulVecLin_apply, mulVec_single_one, LinearMap.smulRight_apply, Pi.smul_apply,
      smul_eq_mul, mul_comm] at this
    exact this
  · intro h
    refine LinearMap.pi_ext' fun j => LinearMap.ext_ring (funext fun i => ?_)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.single_apply, mulVecLin_apply,
      mulVec_single_one, LinearMap.smulRight_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    exact congrFun (congrFun h i) j

/-- **The rank-one lemma for matrices.** Every member of a linear space of `m × n` matrices has
rank at most one exactly when the members share a column `u` or a row `v`. -/
theorem forall_rank_le_one_iff (M : Submodule K (Matrix m n K)) :
    (∀ A ∈ M, A.rank ≤ 1) ↔
      (∃ u : m → K, ∀ A ∈ M, ∃ v : n → K, A = vecMulVec u v) ∨
        ∃ v : n → K, ∀ A ∈ M, ∃ u : m → K, A = vecMulVec u v := by
  classical
  have hrank : ∀ A : Matrix m n K, A.rank ≤ 1 ↔ A.mulVecLin.rank ≤ 1 := fun A => by
    rw [← Matrix.finrank_range_mulVecLin, LinearMap.rank, ← finrank_eq_rank, Nat.cast_le_one]
  constructor
  · intro h
    have h' : ∀ f ∈ M.map (mulVecBilin K K : Matrix m n K →ₗ[K] _), f.rank ≤ 1 := by
      rintro _ ⟨A, hA, rfl⟩
      exact (hrank A).1 (h A hA)
    rcases (LinearMap.forall_rank_le_one_iff _).1 h' with ⟨w, hw⟩ | ⟨φ, hφ⟩
    · refine Or.inl ⟨w, fun A hA => ?_⟩
      obtain ⟨φ, hf⟩ := hw _ (Submodule.mem_map_of_mem hA)
      exact ⟨_, mulVecLin_eq_smulRight_iff.1 hf⟩
    · refine Or.inr ⟨fun j => φ (Pi.single j 1), fun A hA => ?_⟩
      obtain ⟨w, hf⟩ := hφ _ (Submodule.mem_map_of_mem hA)
      exact ⟨w, mulVecLin_eq_smulRight_iff.1 hf⟩
  · rintro (⟨u, hu⟩ | ⟨v, hv⟩) A hA
    · obtain ⟨v, rfl⟩ := hu A hA
      exact rank_vecMulVec_le u v
    · obtain ⟨u, rfl⟩ := hv A hA
      exact rank_vecMulVec_le u v

end Matrix
