/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramBlockScore
public import GororobaMath.CayleyDickson.GramRemainder

/-! # Complementary Gaussian coordinates and integrable spectral responses -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace GramLimit.High
variable {k h a b : ℕ}

abbrev Cell (k h : ℕ) := BitVec k × Bits (h + 1)

theorem flatten_law (k h : ℕ) :
    MeasurePreserving (MeasurableEquiv.curry (BitVec k) (Bits (h + 1)) ℝ).symm
      (arrayLaw k h) (Measure.pi (fun _ : Cell k h => gaussianReal 0 1)) := by
  let e := (MeasurableEquiv.curry (BitVec k) (Bits (h + 1)) ℝ).symm
  refine ⟨e.measurable, (Measure.pi_eq ?_).symm⟩
  intro s hs
  rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
  have he : e ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun i => Set.univ.pi (fun j => s (i, j))) := by
    ext x
    simp [Set.mem_pi, Prod.forall, e, MeasurableEquiv.curry]
  rw [he, Fintype.prod_prod_type]
  simp only [arrayLaw, normals, Measure.pi_pi]

def assemble (p : Fin a ⊕ Fin b ≃ Cell k h) :
    (Fin a → ℝ) × (Fin b → ℝ) ≃ᵐ Draw k h :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => ℝ)).symm.trans
    ((MeasurableEquiv.piCongrLeft (fun _ : Cell k h => ℝ) p).trans
      (MeasurableEquiv.curry _ _ _))

theorem assemble_law (p : Fin a ⊕ Fin b ≃ Cell k h) :
    MeasurePreserving (assemble p) ((normalVector a).prod (normalVector b)) (arrayLaw k h) :=
  ((MeasurePreserving.symm _ (flatten_law k h)).comp
    (measurePreserving_piCongrLeft (fun _ : Cell k h => gaussianReal 0 1) p)).comp
      (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin a ⊕ Fin b => gaussianReal 0 1))

theorem assemble_cell (p : Fin a ⊕ Fin b ≃ Cell k h)
    (y : Fin a → ℝ) (z : Fin b → ℝ) (i : Fin a ⊕ Fin b) :
    assemble p (y, z) (p i).1 (p i).2 = Sum.elim y z i := by
  let w := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => ℝ)).symm (y, z)
  change MeasurableEquiv.piCongrLeft (fun _ : Cell k h => ℝ) p w (p i) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  cases i <;> rfl

theorem assemble_add (p : Fin a ⊕ Fin b ≃ Cell k h)
    (y : Fin a → ℝ) (z : Fin b → ℝ) :
    assemble p (y, z) = assemble p (y, 0) + assemble p (0, z) := by
  suffices ∀ c : Cell k h, assemble p (y, z) c.1 c.2 =
      assemble p (y, 0) c.1 c.2 + assemble p (0, z) c.1 c.2 by
    exact funext fun i => funext fun j => this (i, j)
  intro c
  obtain ⟨i, rfl⟩ := p.surjective c
  rw [assemble_cell, assemble_cell, assemble_cell]
  cases i <;> simp

abbrev PairIndex (k : ℕ) := {i : BitVec k // i ≠ 0#k} × Bool

theorem pair_size (k : ℕ) : Fintype.card (PairIndex k) = 2 * (2^k - 1) := by
  rw [Fintype.card_prod, Fintype.card_subtype_compl (fun i => i = 0#k)]
  rw [Fintype.card_congr BitVec.equivFin.toEquiv, Fintype.card_fin,
    Fintype.card_unique, Fintype.card_bool]
  exact Nat.mul_comm _ _

def pairCell (t : Bits (h + 1)) (i : PairIndex k) : Cell k h :=
  (i.1.val, if i.2 then flip t else t)

theorem pair_injective (t : Bits (h + 1)) :
    Function.Injective (pairCell (k := k) t) := by
  have ne : flip t ≠ t := by
    intro e
    have he := congrFun e 0
    simp [flip] at he
  rintro ⟨i,b⟩ ⟨j,c⟩ e
  have hi : i = j := Subtype.ext (congrArg Prod.fst e)
  subst j
  cases b <;> cases c <;> simp_all [pairCell, Ne.symm ne]

theorem pair_partition (t : Bits (h + 1)) (k : ℕ) :
    ∃ p : Fin (Fintype.card (Cell k h) - 2 * (2^k - 1)) ⊕ Fin (2 * (2^k - 1)) ≃ Cell k h,
      ∀ i : PairIndex k, p (Sum.inr (Fintype.equivFinOfCardEq (pair_size k) i)) =
        pairCell t i := by
  classical
  let q := pairCell (k := k) t
  let s := Set.range q
  let e : PairIndex k ≃ s := Equiv.ofInjective q (pair_injective t)
  have hc : Fintype.card {x : Cell k h // x ∉ s} =
      Fintype.card (Cell k h) - 2 * (2^k - 1) := by
    rw [Fintype.card_subtype_compl (fun x => x ∈ s)]
    exact congrArg (Fintype.card (Cell k h) - ·) ((Fintype.card_congr e.symm).trans (pair_size k))
  let l := (Fintype.equivFinOfCardEq hc).symm
  let r := (Fintype.equivFinOfCardEq (pair_size k)).symm.trans e
  refine ⟨(Equiv.sumCongr l r).trans ((Equiv.sumComm _ _).trans
    (Equiv.sumCompl (fun x => x ∈ s))), ?_⟩
  intro i
  change q ((Fintype.equivFinOfCardEq (pair_size k)).symm
    (Fintype.equivFinOfCardEq (pair_size k) i)) = _
  rw [Equiv.symm_apply_apply]

abbrev pairDim (k : ℕ) := 2 * (2^k - 1)
abbrev restDim (k h : ℕ) := Fintype.card (Cell k h) - pairDim k

def pairOrder (t : Bits (h + 1)) (k : ℕ) :
    Fin (restDim k h) ⊕ Fin (pairDim k) ≃ Cell k h :=
  (pair_partition t k).choose

theorem pair_law (t : Bits (h + 1)) (k : ℕ) :
    MeasurePreserving (fun g : Draw k h =>
      (assemble (pairOrder t k)).symm (fun i => row i (g i)))
      (arrayLaw k h) ((normalVector (restDim k h)).prod (normalVector (pairDim k))) := by
  have hr : MeasurePreserving (fun g : Draw k h => fun i => row i (g i))
      (arrayLaw k h) (arrayLaw k h) :=
    ⟨Measurable.of_eval fun i => (row_law (h := h) i).measurable.comp
        (show Measurable (fun g : Draw k h => g i) from measurable_pi_apply i),
      array_law⟩
  exact (MeasurePreserving.symm _ (assemble_law (pairOrder t k))).comp hr

theorem pair_read (t : Bits (h + 1)) (g : Draw k h) (i : PairIndex k) :
    ((assemble (pairOrder t k)).symm g).2 (Fintype.equivFinOfCardEq (pair_size k) i) =
      g i.1.val (if i.2 then flip t else t) := by
  let p := pairOrder t k
  let w := (assemble p).symm g
  have he := assemble_cell p w.1 w.2 (Sum.inr (Fintype.equivFinOfCardEq (pair_size k) i))
  have e : p (Sum.inr (Fintype.equivFinOfCardEq (pair_size k) i)) =
      pairCell t i := (pair_partition t k).choose_spec i
  rw [e, Prod.mk.eta, MeasurableEquiv.apply_symm_apply] at he
  exact he.symm

def pairAmplitude (z : Fin (pairDim k) → ℝ) (i : {i : BitVec k // i ≠ 0#k}) : ℂ :=
  let e := Fintype.equivFinOfCardEq (pair_size k)
  ((z (e (i, false)) : ℂ) - Complex.I * z (e (i, true))) / scale (k + 1)

theorem amplitude_read (t : Bits (h + 1)) (ht : t 0 = 0) (g : Draw k h)
    (i : {i : BitVec k // i ≠ 0#k}) :
    amplitude (fun b u => (g b u : ℂ) / scale (k + (h + 1))) i.val t =
      pairAmplitude ((assemble (pairOrder t k)).symm (fun a => row a (g a))).2 i := by
  rw [scaled_pair g i.val i.property t ht]
  unfold pairAmplitude
  dsimp only
  rw [pair_read, pair_read]
  rfl

/-- The scaled coefficients for one representative frequency are independent of
all remaining transformed cells. Its partner uses the same real coordinates. -/
theorem amplitude_law (t : Bits (h + 1)) (ht : t 0 = 0) (k : ℕ) :
    MeasurePreserving (fun g : Draw k h =>
      (((assemble (pairOrder t k)).symm (fun a => row a (g a))).1,
       fun i : {i : BitVec k // i ≠ 0#k} =>
         amplitude (fun b u => (g b u : ℂ) / scale (k + (h + 1))) i.val t))
      (arrayLaw k h) ((normalVector (restDim k h)).prod
        ((normalVector (pairDim k)).map (pairAmplitude (k := k)))) := by
  have hm : Measurable (pairAmplitude (k := k)) := by
    unfold pairAmplitude
    fun_prop
  have hp : MeasurePreserving (pairAmplitude (k := k)) (normalVector (pairDim k))
      ((normalVector (pairDim k)).map (pairAmplitude (k := k))) := ⟨hm, rfl⟩
  simp_rw [amplitude_read t ht]
  exact ((MeasurePreserving.id (normalVector (restDim k h))).prod hp).comp (pair_law t k)

end GramLimit.High

open MeasureTheory ProbabilityTheory Finset Filter Topology Module
namespace GramLimit
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem measurable_slope (F : ℝ → V → ℝ) (g : V → ℝ)
    (hc : ∀ t, Continuous (F t))
    (hd : ∀ z, HasDerivAt (fun t => F t z) (g z) 0) : Measurable g := by
  refine measurable_of_tendsto_metrizable' (𝓝[≠] (0 : ℝ))
    (f := fun t z => t⁻¹ • (F (0+t) z - F 0 z)) (fun t => by fun_prop) ?_
  exact tendsto_pi_nhds.mpr fun z => hasDerivAt_iff_tendsto_slope_zero.mp (hd z)

/-- Difference quotients give measurability even when the eigenbasis jumps. -/
theorem response_integrable (μ : Measure V) (hv : Integrable (fun z => z) μ)
    (H T : V →ₗ[ℝ] E →ₗ[ℝ] E)
    (sym : ∀ z, (H z).IsSymmetric) (st : ∀ z, (T z).IsSymmetric)
    {f : ℝ → ℝ} {L : ℝ} (hf : Integrable f)
    (hL : 0 ≤ L) (lip : ∀ s t, |f t - f s| ≤ L * |t - s|) (unit : ∀ s, |f s| ≤ 1) :
    Integrable (fun z => response (sym z) f (T z)) μ := by
  have s (z : V) (t : ℝ) : (H z + t • T z).IsSymmetric :=
    (sym z).add ((st z).smul (by simp))
  let F (t : ℝ) (z : V) := primitiveSum (s z t) f
  have hc (t : ℝ) : Continuous (F t) := by
    let P := H + t • T
    have sp (z : V) : ((0 : E →ₗ[ℝ] E) + P z).IsSymmetric := by
      rw [zero_add]
      exact s z t
    have he : F t = fun z => primitiveSum (sp z) f := by
      funext z
      have aux {A B : E →ₗ[ℝ] E} (a : A.IsSymmetric) (b : B.IsSymmetric)
          (h : A = B) : primitiveSum a f = primitiveSum b f := by subst B; rfl
      exact aux _ _ (by rw [zero_add]; rfl)
    rw [he]
    exact primitive_continuous P sp hf hL lip
  have hd (z : V) : HasDerivAt (fun t => F t z) (response (sym z) f (T z)) 0 := by
    have aux {A B : E →ₗ[ℝ] E} (a : A.IsSymmetric) (b : B.IsSymmetric)
        (h : A = B) : response a f = response b f := by subst B; rfl
    rw [aux (sym z) (s z 0) (by rw [zero_smul, add_zero])]
    exact primitive_deriv _ _ (s z) hf hL lip 0
  have hm := measurable_slope F (fun z => response (sym z) f (T z)) hc hd
  let C : V →ₗ[ℝ] E →L[ℝ] E := LinearMap.toContinuousLinearMap.toLinearMap.comp T
  have hi : Integrable (fun z => ‖(T z).toContinuousLinearMap‖) μ :=
    (C.toContinuousLinearMap.integrable_comp hv).norm
  exact Integrable.mono' (integrable_finsetSum (univ : Finset (Fin (finrank ℝ E)))
    (fun _ _ => hi)) hm.aestronglyMeasurable (ae_of_all _ fun z => response_bound (sym z) unit _)

private theorem pi_second {ι F : Type*} [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ν : Measure F} [IsProbabilityMeasure ν]
    (h : MemLp id ((2 : ℕ) : ENNReal) ν) :
    MemLp id ((2 : ℕ) : ENNReal) (Measure.pi (fun _ : ι => ν)) := by
  classical
  let μ := fun _ : ι => ν
  have hs (i : ι) : MemLp (fun z : ι → F => (Pi.single i (z i) : ι → F))
      ((2 : ℕ) : ENNReal) (Measure.pi μ) :=
    (h.comp_measurePreserving (measurePreserving_eval μ i)).continuousLinearMap_comp
      (LinearMap.single ℝ (fun _ : ι => F) i).toContinuousLinearMap
  have hp := memLp_finsetSum univ (fun i _ => hs i)
  simp only [univ_sum_single] at hp
  exact hp

open High

theorem array_second (k h : ℕ) : MemLp id ((2 : ℕ) : ENNReal) (arrayLaw k h) := by
  classical
  exact pi_second (pi_second (memLp_id_gaussianReal' _ (by simp)))

omit [FiniteDimensional ℝ E] in
theorem gaussian_energy_integrable {κ : Type*} [Fintype κ] {k h : ℕ}
    (D : Draw k h →ₗ[ℝ] E →ₗ[ℝ] E) (U : κ → E) :
    Integrable (fun z => ∑ k, ‖D z (U k)‖ ^ 2) (arrayLaw k h) := by
  refine integrable_finsetSum _ fun j _ => ?_
  let C : Draw k h →ₗ[ℝ] E := (LinearMap.applyₗ (U j)).comp D
  exact ((array_second k h).continuousLinearMap_comp C.toContinuousLinearMap
    ).integrable_norm_pow (by decide)

/-- A coordinate partition reduces the product law and integrability requirements
to finite linear identities. The rank and energy bounds remain explicit. -/
theorem gaussian_mean_window {ι κ : Type*} [Fintype ι] [Fintype κ]
    {n k h a : ℕ}
    (H D : Draw k h →ₗ[ℝ] E →ₗ[ℝ] E) (sym : ∀ z, (H z).IsSymmetric)
    (sd : ∀ z, (D z).IsSymmetric) (U : OrthonormalBasis κ ℝ E)
    (T : ι → Draw k h →ₗ[ℝ] E →ₗ[ℝ] E)
    (st : ∀ i z, (T i z).IsSymmetric) (split : ∀ z, H z = D z + ∑ i, T i z)
    (p : ι → Fin a ⊕ Fin (n + 1) ≃ Cell k h)
    (P : ι → (Fin (n + 1) → ℝ) →ₗ[ℝ] E →ₗ[ℝ] E)
    (outside : ∀ i y, T i (assemble (p i) (y, 0)) = 0)
    (inside : ∀ i z, T i (assemble (p i) (0, z)) = P i z)
    (selected : ∀ i z, H (assemble (p i) (0, z)) = P i z)
    {m δ ρ N : ℝ} (hr : 0 ≤ ρ) (hw : ρ < δ) (hu : δ ≤ 1 / 2)
    (r : ι → ℕ) (rank : ∀ i z, finrank ℝ (P i z).range ≤ r i)
    (dim : (n : ℝ) + 1 ≤ 2 * m)
    (total : ∑ i, (r i : ℝ) ≤ N)
    (energy : ∫ z, ∑ k, ‖D z (U k)‖ ^ 2 ∂arrayLaw k h ≤ N / m) :
    ∃ G : Draw k h → ℝ, Measurable G ∧ Integrable G (arrayLaw k h) ∧
      (∀ᵐ z ∂arrayLaw k h,
        (∑ j, if |2 - (|(sym z).eigenvalues rfl j|)| ≤ ρ then (1 : ℝ) else 0) ≤ G z) ∧
      ∫ z, G z ∂arrayLaw k h ≤ 8 * δ * Real.sqrt m * N + N / m / 2 := by
  obtain ⟨hf, _, lip, unit, _⟩ := window_test hr hw hu
  have hL : 0 ≤ 2 / (δ - ρ) := div_nonneg (by norm_num) (sub_nonneg.mpr hw.le)
  have block (i y z) : T i (assemble (p i) (y, z)) = P i z := by
    rw [assemble_add, map_add, outside, inside, zero_add]
  have affine (i y z) : H (assemble (p i) (y, z)) =
      H (assemble (p i) (y, 0)) + P i z := by
    rw [assemble_add, map_add, selected]
  exact mean_window (arrayLaw k h) (normalVector a) H D sym sd U (fun i => T i)
    split (fun i => assemble (p i)) (fun i => assemble_law (p i)) P block affine
    hr hw hu r rank dim total (fun i =>
      response_integrable _ ((array_second k h).integrable (by norm_num))
        H (T i) sym (st i) hf hL lip unit) (gaussian_energy_integrable D U) energy

end GramLimit
end
