/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.AssociatorPhaseNonzero

/-!
# A common basis witness for two associator positions

The new doubling unit suffices when the two lower indices are nonzero
and distinct. Otherwise a lower unit outside their line suffices.

The Rocq counterparts in `rocq/quantum/CdTowerAssociatorWitness.v` are
`AssociatorWitness.common_witness` and `AssociatorWitness.Products.common_failure`.
Read each BitVec by its unsigned value below 2^k. The most significant bit
selects the second half in both towers. Rocq's `associates k x y z = false`
reads as `assocPhase x z y = true`. The product statement specializes to a
commutative coefficient ring with identity involution. The same witness
works for both orders within each theorem. The proofs need no identification
of existential choices across provers.
-/

@[expose] public section

namespace CayleyDickson.Tower

variable {k : ℕ}

/-- At every level `k ≥ 2` each index `a` has a nonzero index distinct from it. -/
theorem other_axis (hk : 2 ≤ k) (a : BitVec k) :
    ∃ b : BitVec k, b ≠ 0 ∧ b ≠ a := by
  have h : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hlt : ({0, a} : Finset (BitVec k)).card < (Finset.univ : Finset (BitVec k)).card := by
    rw [Finset.card_univ, card_bitVec]
    have := Finset.card_insert_le (0 : BitVec k) {a}
    rw [Finset.card_singleton] at this
    omega
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨b, by simpa using hb⟩

theorem common_witness (hk : 3 ≤ k) (x y : BitVec k)
    (hx : x ≠ 0) (hy : y ≠ 0) (hne : x ≠ y) :
    ∃ z, assocPhase x z y = true ∧ assocPhase x y z = true := by
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨i, a, rfl⟩ : ∃ i a, x = BitVec.cons i (a : BitVec k) :=
      ⟨_, _, (BitVec.cons_msb_setWidth x).symm⟩
    obtain ⟨j, b, rfl⟩ : ∃ j b, y = BitVec.cons j (b : BitVec k) :=
      ⟨_, _, (BitVec.cons_msb_setWidth y).symm⟩
    by_cases ha : a = 0
    · subst a
      cases i
      · exact (hx (by simp)).elim
      have hb : b ≠ 0 := by
        rintro rfl
        cases j
        · exact hy (by simp)
        · exact hne rfl
      obtain ⟨c, hc, hcb⟩ := other_axis (by omega) b
      refine ⟨BitVec.cons false c, ?_⟩
      simp only [assocPhase_cons]
      simp only [BitVec.ofNat_eq_ofNat] at *
      simp [assocPhase_eq_false_of_dependent (Or.inl rfl),
        commPhase_eq, hc, hb, hcb, hcb.symm]
    by_cases hb : b = 0
    · subst b
      cases j
      · exact (hy (by simp)).elim
      obtain ⟨c, hc, hca⟩ := other_axis (by omega) a
      refine ⟨BitVec.cons false c, ?_⟩
      simp only [assocPhase_cons]
      simp only [BitVec.ofNat_eq_ofNat] at *
      simp [assocPhase_eq_false_of_dependent (Or.inr (Or.inr (Or.inl rfl))),
        assocPhase_eq_false_of_dependent (Or.inr (Or.inl rfl)), commPhase_eq, ha, hc, hca.symm]
    by_cases hab : a = b
    · subst b
      obtain ⟨c, hc, hca⟩ := other_axis (by omega) a
      refine ⟨BitVec.cons false c, ?_⟩
      have e1 : a ≠ c ^^^ a := fun h => hc (xor_right_eq_self_iff.mp h.symm)
      have e2 : a ≠ a ^^^ c := fun h => hc (xor_left_eq_self_iff.mp h.symm)
      cases i <;> cases j <;> try exact (hne rfl).elim
      all_goals simp only [assocPhase_cons]
      all_goals simp only [BitVec.ofNat_eq_ofNat] at *
      all_goals simp [commPhase_eq, hc, ha, hca, hca.symm, e1, e2,
        assocPhase_eq_false_of_dependent (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
        assocPhase_eq_false_of_dependent (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]
    refine ⟨BitVec.cons true 0, ?_⟩
    simp only [assocPhase_cons]
    simp only [BitVec.ofNat_eq_ofNat] at *
    simp [commPhase_eq, ha, hb, hab,
      assocPhase_eq_false_of_dependent (Or.inr (Or.inr (Or.inl rfl))),
      assocPhase_eq_false_of_dependent (Or.inr (Or.inl rfl))]

/-- One index obstructs reassociation in both positions. -/
theorem common_failure {R : Type*} [NonAssocRing R] [StarRing R]
    (h : (1 : R) ≠ -1) (hk : 3 ≤ k) (x y : BitVec k)
    (hx : x ≠ 0) (hy : y ≠ 0) (hne : x ≠ y) :
    ∃ z, (e R k x * e R k z) * e R k y ≠ e R k x * (e R k z * e R k y) ∧
      (e R k x * e R k y) * e R k z ≠ e R k x * (e R k y * e R k z) := by
  have h2 : (2 : R) ≠ 0 := by
    rw [one_add_one_eq_two.symm]
    exact fun he => h (eq_neg_of_add_eq_zero_left he)
  obtain ⟨z, hm, hl⟩ := common_witness hk x y hx hy hne
  refine ⟨z, ?_, ?_⟩
  · exact sub_ne_zero.mp ((associator_e_e_e_ne_zero_iff h2 x z y).2 hm)
  · exact sub_ne_zero.mp ((associator_e_e_e_ne_zero_iff h2 x y z).2 hl)

end CayleyDickson.Tower
