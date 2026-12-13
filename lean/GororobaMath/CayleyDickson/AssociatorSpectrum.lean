/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.AntiAssociatorGraph
public import GororobaMath.CayleyDickson.AlignedPairSpectrum

/-!
# Joint spectrum of the two associator kernels

Biss, Dugger and Isaksen (arXiv:math/0511691v1, Proposition 8.11) prescribe
either dimension up to half the ambient dimension. For distinct imaginary
basis units, the aligned-pair spectrum and complementarity determine both
dimensions simultaneously. The graph proof of Proposition 11.1 identifies
the second dimension with the nullity of the doubled pair.
-/

@[expose] public section

namespace CayleyDickson.Tower

open Module

variable {k : ℕ}

/-- Basis multiplication is skew and isometric, so its square is minus
the identity on both sides. No alternativity of the tower is required. -/
theorem basis_mul_square_neg {R : Type*} [CommRing R] [StarRing R] [TrivialStar R]
    {a : BitVec k} (ha : a ≠ 0#k) (x : Tower R k) :
    e R k a * (e R k a * x) = -x ∧ x * e R k a * e R k a = -x := by
  have hs : star (e R k a) = -e R k a := by rw [star_e, ite_eq_right ha]
  constructor
  · apply (basis R k).repr.injective
    ext i
    rw [← dot_e_right, ← dot_e_right, dot_mul_left_of_star_eq_neg hs, dot_e_mul_e_mul,
      dot_neg_left]
  · apply (basis R k).repr.injective
    ext i
    rw [← dot_e_right, ← dot_e_right, dot_mul_right_of_star_eq_neg hs, dot_mul_e_mul_e,
      dot_neg_left]

/-- Graph specialization independent of the mixed count recursion.
The two imaginary indices may coincide. -/
noncomputable def basisAntiGraph {a b : BitVec k} (ha : a ≠ 0#k) (hb : b ≠ 0#k) :
    antiAssocSpace ℝ k (e ℝ k a) (e ℝ k b) ≃ₗ[ℝ]
      LinearMap.ker (mulLeft ℝ (k + 1) (mk (e ℝ k a) (e ℝ k b))) :=
  antiGraphEquiv (by rw [star_e, ite_eq_right ha]) (by rw [star_e, ite_eq_right hb])
    (fun z => (basis_mul_square_neg ha z).1) (fun z => (basis_mul_square_neg hb z).2)

/-- The exact ordered dimension pairs for distinct imaginary basis units.
The two residues also force both dimensions to be positive. -/
theorem exists_joint_assoc_finrank_iff (K : Type*) [Field K] [StarRing K] [TrivialStar K]
    [NeZero (2 : K)] (hk : 3 ≤ k) (d f : ℕ) :
    (∃ a b : BitVec k, a ≠ 0#k ∧ b ≠ 0#k ∧ a ≠ b ∧
      finrank K (assocSpace K k (e K k a) (e K k b)) = d ∧
      finrank K (antiAssocSpace K k (e K k a) (e K k b)) = f) ↔
      d + f = 2 ^ k ∧ d % 8 = 4 ∧ f % 8 = 4 := by
  have h2 : IsLeftRegular (2 : K) := fun _ _ h => mul_left_cancel₀ (NeZero.ne 2) h
  have h8 : 8 ∣ 2 ^ k := pow_dvd_pow 2 hk
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl, rfl⟩
    have h := finrank_assocSpace_add_antiAssocSpace_e h2 a b
    have he := finrank_assocSpace_e h2 ha hb hab
    have hn := four_dvd_alignedPairCount k a b
    omega
  · rintro ⟨ht, hd, hf⟩
    have hp : 2 ^ k = 2 ^ (k - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    obtain ⟨a, b, ha, hb, hab, hn⟩ := exists_alignedPairCount_eq k (d / 8) (by omega)
    refine ⟨a, b, ha, hb, hab, ?_⟩
    have h := finrank_assocSpace_add_antiAssocSpace_e h2 a b
    have he := finrank_assocSpace_e h2 ha hb hab
    omega

/-- Recover the mixed nullity by projection from the graph. Coincident
low indices give the same conclusion. -/
theorem finrank_ker_mixed_of_graph {a b : BitVec k} (ha : a ≠ 0#k) (hb : b ≠ 0#k) :
    finrank ℝ (LinearMap.ker (mulLeft ℝ (k + 1)
      (e ℝ (k + 1) (BitVec.cons false a) + e ℝ (k + 1) (BitVec.cons true b)))) =
    finrank ℝ (antiAssocSpace ℝ k (e ℝ k a) (e ℝ k b)) := by
  rw [e_succ_of_not_msb (by simp : (BitVec.cons false a).msb = false),
    e_succ_of_msb (by simp : (BitVec.cons true b).msb = true),
    BitVec.setWidth_cons, BitVec.setWidth_cons, add_mk, add_zero, zero_add]
  exact (basisAntiGraph ha hb).finrank_eq.symm

/-- Proposition 8.11 with each dimension prescribed separately, up to
the largest possible value for distinct imaginary basis operands. -/
theorem exists_both_assoc_finrank (K : Type*) [Field K] [StarRing K] [TrivialStar K]
    [NeZero (2 : K)] (hk : 3 ≤ k) {d : ℕ} (hd : d % 8 = 4)
    (hle : d + 4 ≤ 2 ^ k) :
    (∃ a b : BitVec k, a ≠ 0#k ∧ b ≠ 0#k ∧ a ≠ b ∧
      finrank K (assocSpace K k (e K k a) (e K k b)) = d) ∧
    (∃ a b : BitVec k, a ≠ 0#k ∧ b ≠ 0#k ∧ a ≠ b ∧
      finrank K (antiAssocSpace K k (e K k a) (e K k b)) = d) := by
  have h8 : 8 ∣ 2 ^ k := pow_dvd_pow 2 hk
  obtain ⟨a, b, ha, hb, hab, h, -⟩ :=
    (exists_joint_assoc_finrank_iff K hk d (2 ^ k - d)).mpr (by omega)
  obtain ⟨u, v, hu, hv, huv, -, g⟩ :=
    (exists_joint_assoc_finrank_iff K hk (2 ^ k - d) d).mpr (by omega)
  exact ⟨⟨a, b, ha, hb, hab, h⟩, ⟨u, v, hu, hv, huv, g⟩⟩

/-- The dimension clauses of BDI Lemmas 8.7 to 8.10 for basis units.
The low-low and low-high lifts exchange the two parent dimensions.
The four-coordinate correction has opposite signs in the two kernels. -/
theorem assoc_finrank_lifts (K : Type*) [Field K] [StarRing K] [TrivialStar K]
    [NeZero (2 : K)] {a b : BitVec k} (ha : a ≠ 0#k) (hb : b ≠ 0#k)
    (hab : a ≠ b) :
    let A := fun {n : ℕ} (u v : BitVec n) =>
      finrank K (assocSpace K n (e K n u) (e K n v))
    let B := fun {n : ℕ} (u v : BitVec n) =>
      finrank K (antiAssocSpace K n (e K n u) (e K n v))
    let x := BitVec.cons false a
    let y := BitVec.cons false b
    let z := BitVec.cons true b
    A x y + 4 = 2 * A a b ∧ A x z = 2 * B a b + 4 ∧
    B x y = 2 * B a b + 4 ∧ B x z + 4 = 2 * A a b := by
  have h2 : IsLeftRegular (2 : K) := fun _ _ h => mul_left_cancel₀ (NeZero.ne 2) h
  have hx : BitVec.cons false a ≠ 0#(k + 1) := by
    intro t; exact ha (by simpa using congrArg (BitVec.setWidth k) t)
  have hy : BitVec.cons false b ≠ 0#(k + 1) := by
    intro t; exact hb (by simpa using congrArg (BitVec.setWidth k) t)
  have hz : BitVec.cons true b ≠ 0#(k + 1) := by simp
  have hxy : BitVec.cons false a ≠ BitVec.cons false b := by
    intro t; exact hab (by simpa using congrArg (BitVec.setWidth k) t)
  have hxz : BitVec.cons false a ≠ BitVec.cons true b := by
    intro t; exact hab (by simpa using congrArg (BitVec.setWidth k) t)
  have low := alignedPairCount_succ_of_msb_eq
    (i := BitVec.cons false a) (j := BitVec.cons false b) (by simp)
  have high := alignedPairCount_succ_add
    (i := BitVec.cons false a) (j := BitVec.cons true b)
    (by simp) (by simpa using ha) (by simpa using hb) (by simpa using hab)
  simp only [BitVec.setWidth_cons] at low high
  have h := finrank_assocSpace_add_antiAssocSpace_e h2 a b
  have l := finrank_assocSpace_add_antiAssocSpace_e h2 (BitVec.cons false a) (BitVec.cons false b)
  have r := finrank_assocSpace_add_antiAssocSpace_e h2 (BitVec.cons false a) (BitVec.cons true b)
  rw [pow_succ] at l r
  have h0 := finrank_assocSpace_e h2 ha hb hab
  have h1 := finrank_assocSpace_e h2 hx hy hxy
  have h2' := finrank_assocSpace_e h2 hx hz hxz
  dsimp only
  omega

end CayleyDickson.Tower
