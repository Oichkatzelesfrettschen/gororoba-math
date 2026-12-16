/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.Basic
public import GororobaMath.ObservationFibers

/-!
# Observing dynamics, currents and finite records

The autonomous linear record allows any schedule, even an empty one. The testing
bound assumes equal priors and independent draws from two fixed finite laws.
-/

public section

namespace RecordObservability

open LinearMap
open scoped InnerProductSpace

section Dynamics
variable {K V U W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]

def record {ι : Type*} (F : V →ₗ[K] V) (H : V →ₗ[K] U) (t : ι → ℕ) :
    V →ₗ[K] (ι → U) :=
  LinearMap.pi fun i => H.comp (F ^ t i)

theorem observable {ι : Type*} (F : V →ₗ[K] V) (H : V →ₗ[K] U) (t : ι → ℕ)
    (L : V →ₗ[K] W) :
    ObservationFibers.Recovers (record F H t) L ↔
      ∀ x, (∀ i, H ((F ^ t i) x) = 0) → L x = 0 := by
  rw [ObservationFibers.linear_iff]
  constructor
  · intro h x hx
    exact mem_ker.mp (h (mem_ker.mpr (funext hx)))
  · intro h x hx
    exact mem_ker.mpr (h x (fun i => congrFun (mem_ker.mp hx) i))

end Dynamics

/-- The boundary subspace and the harmonic subspace exhaust the invisible
currents. The visible complement is the image of the adjoint. -/
theorem hodge {K X Y Z : Type*} [RCLike K]
    [NormedAddCommGroup X] [InnerProductSpace K X] [FiniteDimensional K X]
    [NormedAddCommGroup Y] [InnerProductSpace K Y] [FiniteDimensional K Y]
    [NormedAddCommGroup Z] [InnerProductSpace K Z] [FiniteDimensional K Z]
    (c : X →ₗ[K] Y) (d : Y →ₗ[K] Z) (chain : d.comp c = 0) :
    c.range ⊔ (c.adjoint.ker ⊓ d.ker) = d.ker ∧
    Disjoint c.range (c.adjoint.ker ⊓ d.ker) ∧ IsCompl d.ker d.adjoint.range := by
  have sub : c.range ≤ d.ker := by
    rintro _ ⟨x, rfl⟩
    exact mem_ker.mpr (LinearMap.congr_fun chain x)
  rw [← c.orthogonal_range, ← d.orthogonal_ker]
  exact ⟨Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection sub,
    Disjoint.mono_right inf_le_left c.range.orthogonal_disjoint,
    d.ker.isCompl_orthogonal⟩

/-- Two admissible explanations within the data tolerance cost at most twice
that tolerance times the inverse sensitivity. -/
theorem stable {X Y Z : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    (a : X → Y) (f : X → Z) (C ε : ℝ) (hc : 0 ≤ C)
    (modulus : ∀ x y, dist (f x) (f y) ≤ C * dist (a x) (a y))
    (x y : X) (z : Y) (hx : dist (a x) z ≤ ε) (hy : dist (a y) z ≤ ε) :
    dist (f x) (f y) ≤ C * (ε + ε) := by
  apply (modulus x y).trans
  apply mul_le_mul_of_nonneg_left _ hc
  rw [dist_comm (a y)] at hy
  exact (dist_triangle _ z _).trans (add_le_add hx hy)

section Testing
variable {ι : Type*} [Fintype ι]

/-- Sum the product mass over every ordered record, including the empty one. -/
theorem record_mass (p : ι → ℝ) (n : ℕ) :
    (∑ x : Fin n → ι, ∏ i, p (x i)) = (∑ a, p a) ^ n := by
  classical
  simpa using (Fintype.prod_sum (κ := fun _ : Fin n => ι) (fun _ a => p a)).symm

/-- The shared mass of iid records is at least the power of one-draw shared mass.
The decision rule may randomize after seeing the full ordered record. -/
theorem repeated (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1) (n : ℕ)
    (d : (Fin n → ι) → ℝ) (hd : ∀ x, 0 ≤ d x ∧ d x ≤ 1) :
    (∑ i, min (p i) (q i)) ^ n / 2 ≤
      (∑ x : Fin n → ι, ((∏ i, p (x i)) * d x + (∏ i, q (x i)) * (1 - d x))) / 2 := by
  have mass (r : ι → ℝ) (h : ∑ i, r i = 1) : (∑ x : Fin n → ι, ∏ i, r (x i)) = 1 := by
    rw [record_mass, h, one_pow]
  apply le_trans _ (ObservationFibers.testing _ _ d (mass p sp) (mass q sq) hd).2
  rw [← record_mass (fun i => min (p i) (q i))]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro x _
  have hn (i : Fin n) (_ : i ∈ Finset.univ) := le_min (hp (x i)) (hq (x i))
  exact le_min (Finset.prod_le_prod₀ hn (fun _ _ => min_le_left _ _))
    (Finset.prod_le_prod₀ hn (fun _ _ => min_le_right _ _))

end Testing
end RecordObservability
