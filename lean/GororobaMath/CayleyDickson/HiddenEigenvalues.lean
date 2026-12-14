/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.LeftMulDeterminant
public import GororobaMath.CayleyDickson.GramSpectrumBound

/-!
# Matrix eigenvalues and real Gram determinants under doubling

The left equation places the scalar before each vector entry. The right
equation places it after each entry. The complement sees right multiplication
by the matrix entries in both cases.
-/

@[expose] public section
namespace CayleyDickson.Tower

theorem gram_det {k : ℕ} (a : Tower ℝ k) :
    (gram a).det = LinearMap.det (mulLeft ℝ k a) ^ 2 := by
  rw [gram, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix, sq]

theorem gram_det_double {k : ℕ} (a : Tower ℝ k) :
    (gram (mk a 0)).det = (gram a).det ^ 2 := by
  rw [gram_det, gram_det, det_mulLeft_mk_zero]

namespace MatrixSpectrum

variable {R : Type*} [CommRing R] [StarRing R] {k : ℕ}
variable {ι : Type*} [Fintype ι]

inductive Side where
  | left
  | right

def equation (s : Side) (A : Matrix ι ι (Tower R k)) (c : Tower R k)
    (x : ι → Tower R k) : Prop :=
  ∀ i, ∑ j, A i j * x j = match s with
    | .left => c * x i
    | .right => x i * c

def complement (s : Side) (A : Matrix ι ι (Tower R k)) (c : Tower R k)
    (y : ι → Tower R k) : Prop :=
  ∀ i, ∑ j, y j * A i j = match s with
    | .left => y i * c
    | .right => y i * star c

private theorem sum_pair (x y : ι → Tower R k) :
    ∑ i, mk (x i) (y i) = mk (∑ i, x i) (∑ i, y i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, zero_eq_mk k]
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi, ih]
    rfl

theorem split (s : Side) (A : Matrix ι ι (Tower R k)) (c : Tower R k)
    (x y : ι → Tower R k) :
    equation s (A.map fun a => mk a 0) (mk c 0) (fun i => mk (x i) (y i)) ↔
      equation s A c x ∧ complement s A c y := by
  cases s <;> simp only [equation, complement, Matrix.map_apply, mk_mul_mk,
    star_zero, mul_zero, zero_mul, sub_zero, add_zero, zero_add, sum_pair, mk_inj,
    forall_and]

theorem hidden (s : Side) (A : Matrix ι ι (Tower R k)) (c : Tower R k)
    (base : ∀ x, equation s A c x → x = 0) (x y : ι → Tower R k) :
    (equation s (A.map fun a => mk a 0) (mk c 0) (fun i => mk (x i) (y i)) ∧
      (fun i => mk (x i) (y i)) ≠ 0) ↔ x = 0 ∧ y ≠ 0 ∧ complement s A c y := by
  rw [split]
  have zero : (fun i => mk (x i) (y i)) = 0 ↔ x = 0 ∧ y = 0 := by
    simp only [funext_iff, Pi.zero_apply, zero_eq_mk k, mk_inj, forall_and]
  rw [ne_eq, zero]
  constructor
  · rintro ⟨⟨h,g⟩,nz⟩
    exact ⟨base x h, fun hy => nz ⟨base x h,hy⟩,g⟩
  · rintro ⟨rfl,hy,g⟩
    exact ⟨⟨by cases s <;> simp [equation],g⟩,fun h => hy h.2⟩

theorem conjugate_complement (s : Side) (A : Matrix ι ι (Tower R k)) (c : Tower R k)
    (y : ι → Tower R k) :
    complement s A c y ↔ equation .left (A.map star)
      (match s with | .left => star c | .right => c) (fun i => star (y i)) := by
  cases s <;> unfold complement equation <;> apply forall_congr' <;> intro i <;>
    rw [← star_injective.eq_iff] <;> simp only [star_sum, star_mul, star_star, Matrix.map_apply]

end MatrixSpectrum
end CayleyDickson.Tower
