/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.AssociatorPhase
public import GororobaMath.CayleyDickson.BasisIsometry

/-!
# Complementary associator kernels for basis pairs

Convention: `Tower K k` uses the standard doubling sign and the identity star
on coefficients. The most significant bit selects the outer half, and
`assocPhase a c b` records whether the two bracketings differ in sign.

Biss, Dugger and Isaksen (arXiv:math/0511691v1, Definition 8.3) add the two
bracketings for the anti-associator. For basis operands each basis vector has
one output coordinate and two signs. Equal signs put the vector in the
associator kernel, opposite signs in the anti-associator kernel. Cancellation
of two and the basis isometries separate the kernels even for isotropic forms.

The mixed count below uses the independent bit recursion. Its equality with
the anti-associator dimension states the dimension part of Proposition 11.1
for distinct imaginary basis operands. The graph description is stronger.
-/

@[expose] public section

namespace CayleyDickson.Tower

open Module

variable {R : Type*} [CommRing R] [StarRing R] [TrivialStar R] {k : ℕ}

variable (R) in
/-- The kernel of the sum of the two bracketings in the middle variable. -/
def antiAssocSpace (k : ℕ) (a b : Tower R k) : Submodule R (Tower R k) :=
  LinearMap.ker (mulRight R k b ∘ₗ mulLeft R k a + mulLeft R k a ∘ₗ mulRight R k b)

theorem mem_antiAssocSpace {a b x : Tower R k} :
    x ∈ antiAssocSpace R k a b ↔ a * x * b + a * (x * b) = 0 := Iff.rfl

/-- Every basis vector belongs to at least one of the two kernels. -/
theorem assocSpace_sup_antiAssocSpace_e (a b : BitVec k) :
    assocSpace R k (e R k a) (e R k b) ⊔ antiAssocSpace R k (e R k a) (e R k b) = ⊤ := by
  apply top_unique
  rw [← (basis R k).span_eq, Submodule.span_le]
  rintro _ ⟨c, rfl⟩
  rw [SetLike.mem_coe, basis_apply]
  by_cases h : assocPhase a c b
  · apply Submodule.mem_sup_right
    rw [mem_antiAssocSpace, e_mul_e_mul_e, ite_eq_left h, add_neg_cancel]
  · apply Submodule.mem_sup_left
    rw [mem_assocSpace, e_mul_e_mul_e, ite_eq_right h]

/-- In the intersection both bracketings vanish. Pairing with the images of
basis vectors then recovers every input coordinate as zero. -/
theorem assocSpace_inf_antiAssocSpace_e (h2 : IsLeftRegular (2 : R)) (a b : BitVec k) :
    assocSpace R k (e R k a) (e R k b) ⊓ antiAssocSpace R k (e R k a) (e R k b) = ⊥ := by
  apply bot_unique
  intro x hx
  rw [Submodule.mem_inf, mem_assocSpace, mem_antiAssocSpace] at hx
  rw [Submodule.mem_bot]
  have hz := eq_zero_of_add_self_eq_zero h2 (by rw [← hx.1] at hx; exact hx.2 :
    e R k a * x * e R k b + e R k a * x * e R k b = 0)
  apply (basis R k).repr.injective
  ext i
  rw [map_zero, Finsupp.zero_apply, ← dot_e_right, ← dot_e_mul_e_mul a,
    ← dot_mul_e_mul_e b, hz, dot_zero_left]

variable {K : Type*} [Field K] [StarRing K] [TrivialStar K]

/-- The two kernel dimensions partition the full tower dimension. -/
theorem finrank_assocSpace_add_antiAssocSpace_e (h2 : IsLeftRegular (2 : K)) (a b : BitVec k) :
    finrank K (assocSpace K k (e K k a) (e K k b)) +
      finrank K (antiAssocSpace K k (e K k a) (e K k b)) = 2 ^ k := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, assocSpace_sup_antiAssocSpace_e,
    assocSpace_inf_antiAssocSpace_e h2, finrank_bot, add_zero, finrank_top, finrank_eq]

/-- A mixed sum of basis units has the anti-associator dimension of its low parts. -/
theorem finrank_ker_mixed_eq_antiAssocSpace (h2 : IsLeftRegular (2 : K))
    {a b : BitVec k}
    (ha : a ≠ 0#k) (hb : b ≠ 0#k) (hab : a ≠ b) :
    finrank K (LinearMap.ker (mulLeft K (k + 1)
      (e K (k + 1) (BitVec.cons false a) + e K (k + 1) (BitVec.cons true b)))) =
    finrank K (antiAssocSpace K k (e K k a) (e K k b)) := by
  have hd := finrank_assocSpace_add_antiAssocSpace_e h2 a b
  rw [finrank_assocSpace_e h2 ha hb hab] at hd
  have hc := alignedPairCount_succ_add (i := BitVec.cons false a) (j := BitVec.cons true b)
    (by simp) (by simpa using ha) (by simpa using hb) (by simpa using hab)
  simp only [BitVec.setWidth_cons] at hc
  rw [finrank_ker_mulLeft_e_add_e h2]
  omega

end CayleyDickson.Tower
