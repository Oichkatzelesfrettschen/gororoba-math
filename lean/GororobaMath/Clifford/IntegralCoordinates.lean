/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Clifford.SphereFields

/-!
# Integral changes of coordinates in the sphere construction

The matrix transfer in OpenAI math, Beal/ProbeCalculus/TapMatrix,
uses finite sums and an inverse. Here a left inverse suffices, including
for rectangular maps. Each integral Clifford generator has left inverse
equal to its negative. This preserves all common divisors even
at a composite modulus.
-/

@[expose] public section
namespace Clifford.SphereFields
open Matrix

variable {R ι κ : Type} [CommRing R] [Fintype ι] [Fintype κ]

omit [Fintype κ] in
theorem carries (P : Ideal R) (M : Matrix κ ι R) (x : ι → R)
    (h : ∀ i, x i ∈ P) (j : κ) : (M *ᵥ x) j ∈ P :=
  P.sum_mem fun i _ => P.mul_mem_left _ (h i)

theorem transfer [DecidableEq ι] (P : Ideal R) (M : Matrix κ ι R) (N : Matrix ι κ R)
    (left : N * M = 1) (x : ι → R) : (∀ j, (M *ᵥ x) j ∈ P) ↔ ∀ i, x i ∈ P := by
  refine ⟨fun h => ?_, carries P M x⟩
  simpa only [mulVec_mulVec, left, one_mulVec] using carries P N _ h

theorem Relations.divisors {n r : ℕ} {A : Fin r → Square n}
    (h : Relations A) (i : Fin r) (m : ℤ) (x : Fin n → ℤ) :
    (∀ j, m ∣ (A i *ᵥ x) j) ↔ ∀ j, m ∣ x j := by
  have left : -A i * A i = 1 := by rw [neg_mul, h.square, neg_neg]
  simpa only [Ideal.mem_span_singleton] using transfer (Ideal.span {m}) _ _ left x

theorem singular_control :
    ∃ (M : Square 1) (x : Fin 1 → ℤ), (∀ i, 2 ∣ (M *ᵥ x) i) ∧ ¬∀ i, 2 ∣ x i := by
  refine ⟨0, fun _ => 1, ?_, fun h => ?_⟩
  · simp
  · exact (by decide : ¬ (2 : ℤ) ∣ 1) (h 0)

end Clifford.SphereFields
