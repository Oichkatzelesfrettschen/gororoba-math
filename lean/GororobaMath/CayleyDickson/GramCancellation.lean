/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.AssociatorCensus
public import GororobaMath.CayleyDickson.SignedXorGram

/-!
# Associator phases in the pure Gram matrix

The ordered triple is (row label, multiplier, other row label). The two
multipliers giving the same unordered input coordinate differ by the XOR
of the row labels. A true associator phase cancels their contributions.
-/

@[expose] public section

namespace CayleyDickson.Tower

variable {k : ℕ}

/-- Distinct nonzero labels off a quaternion line. -/
def GramTriple (c w d : BitVec k) : Prop :=
  c ≠ 0#k ∧ w ≠ 0#k ∧ c ≠ w ∧ d ≠ 0#k ∧ c ≠ d ∧ w ≠ d ∧ c ^^^ w ≠ d

instance (c w d : BitVec k) : Decidable (GramTriple c w d) := by
  unfold GramTriple
  infer_instance

/-- Unit of a mixed symmetric coordinate, with both orientations present. -/
def gramUnit (a b i j : BitVec k) : ℤ :=
  (if i = a ∧ j = b then 1 else 0) + (if i = b ∧ j = a then 1 else 0)

theorem signedGram_pair {c w d : BitVec k} (h : GramTriple c w d) :
    signedGram (gramUnit (d ^^^ w) (c ^^^ w)) c d =
      sign k c w * sign k d w +
        sign k c (c ^^^ d ^^^ w) * sign k d (c ^^^ d ^^^ w) := by
  obtain ⟨_, hw, _, _, _, _, ht⟩ := h
  have a : c ≠ d ^^^ w := fun e => ht (by rw [e]; simp)
  have b : c ≠ c ^^^ w := fun e => hw (xor_left_eq_self_iff.mp e.symm)
  have swap (x : BitVec k) :
      (d ^^^ x = c ^^^ w ∧ c ^^^ x = d ^^^ w) ↔ x = c ^^^ d ^^^ w := by
    have l : d ^^^ (c ^^^ d ^^^ w) = c ^^^ w := by
      rw [BitVec.xor_comm c d, BitVec.xor_assoc]; simp
    have r : c ^^^ (c ^^^ d ^^^ w) = d ^^^ w := by rw [BitVec.xor_assoc]; simp
    exact ⟨fun e => (BitVec.xor_right_inj d).mp (e.1.trans l.symm), fun e => e ▸ ⟨l, r⟩⟩
  simp only [signedGram, gramUnit, swap, BitVec.xor_right_inj, and_self,
    a, b, false_and, ↓reduceIte, add_zero, sub_zero, mul_add, mul_ite, mul_one, mul_zero,
    Finset.sum_add_distrib]
  simp

/-- The nonzero coefficient has twice the sign of the first contribution. -/
theorem signedGram_phase {c w d : BitVec k} (h : GramTriple c w d) :
    signedGram (gramUnit (d ^^^ w) (c ^^^ w)) c d =
      if assocPhase c w d then 0 else 2 * sign k c w * sign k d w := by
  rw [signedGram_pair h, assocPhase_eq]
  obtain ⟨hc, hw, hcw, hd, _, hwd, ht⟩ := h
  have hx : c ^^^ w ≠ 0#k := mt BitVec.xor_eq_zero_iff.mp hcw
  have e : d ^^^ (c ^^^ w) = c ^^^ d ^^^ w := by
    rw [← BitVec.xor_assoc, BitVec.xor_comm d c]
  have f : c ^^^ (w ^^^ d) = c ^^^ d ^^^ w := by
    rw [BitVec.xor_comm w d, BitVec.xor_assoc]
  have l := negSign_xor_right k d (c ^^^ w)
  have r := negSign_xor_right k c (w ^^^ d)
  rw [e, negSign_swap_xor k (c ^^^ w) d] at l
  rw [f] at r
  unfold sign
  rw [l, r, negSign_swap_xor k w d]
  simp only [hc, hd, hw, hx, ht, hwd, ne_eq, not_false_eq_true, and_self,
    decide_true]
  cases negSign k c w <;> cases negSign k (c ^^^ w) d <;>
    cases negSign k w d <;> cases negSign k c (w ^^^ d) <;> rfl

/-- Reading a mixed coefficient recovers the phase without dividing a residue. -/
theorem signedGram_cancel_iff {c w d : BitVec k} (h : GramTriple c w d) :
    signedGram (gramUnit (d ^^^ w) (c ^^^ w)) c d = 0 ↔ assocPhase c w d = true := by
  rw [signedGram_phase h]
  cases assocPhase c w d <;> cases h₁ : negSign k c w <;> cases h₂ : negSign k d w <;>
    simp [sign, h₁, h₂]

/-- A cancelled ordered position uses two orientations of each coordinate. -/
def gramCancellations (k : ℕ) : ℕ :=
  (Finset.univ.filter fun t : BitVec k × BitVec k × BitVec k =>
    GramTriple t.1 t.2.1 t.2.2 ∧
    signedGram (gramUnit (t.2.2 ^^^ t.2.1) (t.1 ^^^ t.2.1)) t.1 t.2.2 = 0).card

theorem gramCancellations_eq (k : ℕ) :
    gramCancellations k = phaseCount k := by
  rw [← card_assocPhase_true_eq]
  unfold gramCancellations
  congr 1
  ext ⟨c, w, d⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h, hz⟩
    exact (signedGram_cancel_iff h).mp hz
  · intro hp
    have h : GramTriple c w d := by
      by_contra hn
      unfold GramTriple at hn
      have ht := assocPhase_eq_false_of_dependent (l := c) (m := w) (r := d) (by tauto)
      simp [ht] at hp
    exact ⟨h, (signedGram_cancel_iff h).mpr hp⟩

theorem gramCancellations_count (k : ℕ) :
    2 * (gramCancellations (k + 1) : ℤ) =
      (2 ^ (k + 1) - 2) * (2 ^ (k + 1) - 4) * (2 ^ (k + 1) + 6) := by
  rw [gramCancellations_eq, ← card_assocPhase_true_eq]
  exact card_assocPhase_true k

private theorem completions (c w : BitVec k) :
    (∑ d : BitVec k, if GramTriple c w d then (1 : ℤ) else 0) =
      (1 - if c = 0#k ∨ w = 0#k ∨ c = w then 1 else 0) * (2 ^ k - 4) := by
  by_cases deg : c = 0#k ∨ w = 0#k ∨ c = w
  · have none (d : BitVec k) : ¬GramTriple c w d := by unfold GramTriple; tauto
    simp [deg, none]
  obtain ⟨hc, hw, hcw⟩ : c ≠ 0#k ∧ w ≠ 0#k ∧ c ≠ w := by tauto
  have hx : c ^^^ w ≠ 0#k := mt BitVec.xor_eq_zero_iff.mp hcw
  have hl : c ^^^ w ≠ c := fun e => hw (xor_left_eq_self_iff.mp e)
  have hr : c ^^^ w ≠ w := by rw [BitVec.xor_comm]; exact fun e => hc (xor_left_eq_self_iff.mp e)
  let bad : Finset (BitVec k) := {c ^^^ w, c, w, 0#k}
  have size : bad.card = 4 := by simp [bad, hx, hl, hr, hc, hw, hcw]
  have part (d : BitVec k) : (if GramTriple c w d then (1 : ℤ) else 0) =
      1 - if d ∈ bad then 1 else 0 := by
    have ok : GramTriple c w d ↔ d ∉ bad := by
      simp only [GramTriple, bad, Finset.mem_insert, Finset.mem_singleton]
      grind
    simp only [ok]
    by_cases h : d ∈ bad <;> simp [h]
  simp only [part, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    card_bitVec, ite_eq_right deg]
  rw [← Finset.sum_filter]
  simp [size]

private theorem eligible_count (k : ℕ) :
    (∑ c : BitVec k, ∑ w : BitVec k, ∑ d : BitVec k,
      if GramTriple c w d then (1 : ℤ) else 0) =
        (2 ^ k - 1) * (2 ^ k - 2) * (2 ^ k - 4) := by
  have deg : (∑ c : BitVec k, ∑ w : BitVec k,
      if c = 0#k ∨ w = 0#k ∨ c = w then (1 : ℤ) else 0) = 3 * 2 ^ k - 2 := by
    have h := congrArg (Nat.cast : ℕ → ℤ) (sum_degenerate_pairs k)
    have bound : 2 ≤ 3 * 2 ^ k := by have := Nat.one_le_two_pow (n := k); omega
    push_cast [Nat.cast_sub bound] at h
    exact h
  simp only [completions, ← Finset.sum_mul, Finset.sum_sub_distrib, deg,
    Finset.sum_const, Finset.card_univ, card_bitVec, nsmul_eq_mul]
  push_cast
  ring

/-- Indicator for a nonzero paired position. -/
def gramSurvivor (c w d : BitVec k) : ℕ :=
  if GramTriple c w d ∧ signedGram (gramUnit (d ^^^ w) (c ^^^ w)) c d ≠ 0 then 1 else 0

/-- Ordered triples whose paired Gram entry survives. -/
def gramDoubles (k : ℕ) : ℕ :=
  ∑ c : BitVec k, ∑ w : BitVec k, ∑ d : BitVec k,
    gramSurvivor c w d

theorem gramDoubles_count (k : ℕ) :
    2 * (gramDoubles (k + 1) : ℤ) =
      (2 ^ (k + 1) - 2) * (2 ^ (k + 1) - 4) * (2 ^ (k + 1) - 8) := by
  have partition : (gramDoubles (k + 1) : ℤ) + phaseCount (k + 1) =
      (2 ^ (k + 1) - 1) * (2 ^ (k + 1) - 2) * (2 ^ (k + 1) - 4) := by
    rw [← eligible_count]
    unfold gramDoubles gramSurvivor phaseCount
    push_cast
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun w _ =>
      Finset.sum_congr rfl fun d _ => ?_
    by_cases h : GramTriple c w d
    · simp only [h, true_and, ne_eq, signedGram_cancel_iff h]
      cases assocPhase c w d <;> simp
    · have ht := assocPhase_eq_false_of_dependent (l := c) (m := w) (r := d)
        (by unfold GramTriple at h; tauto)
      simp [h, ht]
  have cancelled := gramCancellations_count k
  rw [gramCancellations_eq] at cancelled
  linear_combination 2 * partition - cancelled

private theorem flipRow {c w d : BitVec k} (h : GramTriple c w d) :
    GramTriple d w c := by
  obtain ⟨hc, hw, hcw, hd, hcd, hwd, ht⟩ := h
  refine ⟨hd, hw, hwd.symm, hc, hcd.symm, hcw.symm, fun e => ht ?_⟩
  rw [← e]; simp

private theorem flipTerm {c w d : BitVec k} (h : GramTriple c w d) :
    GramTriple c (c ^^^ d ^^^ w) d := by
  have ht := h.2.2.2.2.2.2
  obtain ⟨hc, hw, hcw, hd, hcd, hwd, _⟩ := h
  refine ⟨hc, ?_, ?_, hd, hcd, ?_, ?_⟩
  · rw [BitVec.xor_comm c d, BitVec.xor_assoc]
    exact fun e => ht (BitVec.xor_eq_zero_iff.mp e).symm
  · rw [BitVec.xor_assoc]
    exact fun e => hwd (BitVec.xor_eq_zero_iff.mp (xor_left_eq_self_iff.mp e.symm)).symm
  · rw [BitVec.xor_comm c d, BitVec.xor_assoc]
    exact fun e => hcw (BitVec.xor_eq_zero_iff.mp (xor_left_eq_self_iff.mp e))
  · rw [BitVec.xor_assoc]
    simpa using hw

private theorem survives_row (c w d : BitVec k) :
    gramSurvivor c w d = gramSurvivor d w c := by
  unfold gramSurvivor
  by_cases h : GramTriple c w d
  · simp only [h, flipRow h, true_and, signedGram_pair h, signedGram_pair (flipRow h),
      BitVec.xor_comm d c, mul_comm (sign k d _)]
  · simp [h, mt flipRow h]

private theorem survives_term (c w d : BitVec k) :
    gramSurvivor c w d = gramSurvivor c (c ^^^ d ^^^ w) d := by
  unfold gramSurvivor
  by_cases h : GramTriple c w d
  · simp only [h, flipTerm h, true_and, signedGram_pair h, signedGram_pair (flipTerm h)]
    rw [show c ^^^ d ^^^ (c ^^^ d ^^^ w) = w by simp, add_comm]
  · have bad : ¬GramTriple c (c ^^^ d ^^^ w) d := by
      intro e
      exact h (by simpa using flipTerm e)
    simp [h, bad]

private def rowWeight (c d : BitVec k) : ℕ := ∑ w, gramSurvivor c w d

/-- Keep the smaller of the two multipliers in each nontrivial orbit. -/
def gramHalfRow (c d : BitVec k) : ℕ :=
  ∑ w, if w.toNat < (c ^^^ d ^^^ w).toNat then gramSurvivor c w d else 0

private theorem row_double (c d : BitVec k) : rowWeight c d = 2 * gramHalfRow c d := by
  let t := c ^^^ d
  let e : BitVec k ≃ BitVec k := ⟨(t ^^^ ·), (t ^^^ ·), fun _ => by simp, fun _ => by simp⟩
  unfold rowWeight gramHalfRow
  rw [two_mul]
  conv_rhs =>
    lhs
    rw [← e.sum_comp (fun w =>
      if w.toNat < (c ^^^ d ^^^ w).toNat then gramSurvivor c w d else 0)]
  simp only [e, Equiv.coe_fn_mk, t]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have E : c ^^^ d ^^^ (c ^^^ d ^^^ w) = w := by simp
  rw [E, ← survives_term]
  rcases lt_trichotomy w.toNat (c ^^^ d ^^^ w).toNat with l | h | r
  · rw [ite_eq_left l, ite_eq_right (not_lt_of_ge l.le), zero_add]
  · have eq := BitVec.eq_of_toNat_eq h
    have z : c ^^^ d = 0#k := (BitVec.xor_left_inj w).mp (by simpa using eq.symm)
    have cd := BitVec.xor_eq_zero_iff.mp z
    simp [gramSurvivor, GramTriple, cd]
  · rw [ite_eq_left r, ite_eq_right (not_lt_of_ge r.le), add_zero]

/-- Count one entry for each increasing row and smaller multiplier in its pair.
The column is the unordered pair obtained by XOR with the two row labels. -/
def doubledGramEntries (k : ℕ) : ℕ :=
  ∑ c : BitVec k, ∑ d : BitVec k, if c.toNat < d.toNat then gramHalfRow c d else 0

theorem gramDoubles_four (k : ℕ) : gramDoubles k = 4 * doubledGramEntries k := by
  have symm (c d : BitVec k) : rowWeight c d = rowWeight d c :=
    Finset.sum_congr rfl fun w _ => survives_row c w d
  have cut (c d : BitVec k) :
      rowWeight c d = 2 * (if c.toNat < d.toNat then gramHalfRow c d else 0) +
        2 * (if d.toNat < c.toNat then gramHalfRow d c else 0) := by
    rcases lt_trichotomy c.toNat d.toNat with l | h | r
    · simp [l, not_lt_of_ge l.le, row_double]
    · have eq := BitVec.eq_of_toNat_eq h
      simp [eq, rowWeight, gramSurvivor, GramTriple]
    · rw [symm]
      simp [r, not_lt_of_ge r.le, row_double]
  calc
    gramDoubles k = ∑ c : BitVec k, ∑ d : BitVec k, rowWeight c d :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      simp only [cut, Finset.sum_add_distrib, ← Finset.mul_sum]
      unfold doubledGramEntries
      conv_lhs => rhs; rhs; rw [Finset.sum_comm]
      ring

/-- In symmetric-entry coordinates the number of magnitude-two positions
is (D-2)(D-4)(D-8)/8. The equality clears the denominator. -/
theorem doubledGramEntries_count (k : ℕ) :
    8 * (doubledGramEntries (k + 1) : ℤ) =
      (2 ^ (k + 1) - 2) * (2 ^ (k + 1) - 4) * (2 ^ (k + 1) - 8) := by
  rw [← gramDoubles_count, gramDoubles_four]
  push_cast
  ring

theorem signedGram_double_iff {c w d : BitVec k} (h : GramTriple c w d) :
    |signedGram (gramUnit (d ^^^ w) (c ^^^ w)) c d| = 2 ↔ assocPhase c w d = false := by
  rw [signedGram_phase h]
  cases assocPhase c w d <;> cases h₁ : negSign k c w <;> cases h₂ : negSign k d w <;>
    norm_num [sign, h₁, h₂]

/-- Two multipliers address the same unordered column precisely in the
two cases used by gramHalfRow. -/
theorem gramColumn_iff (c d v w : BitVec k) :
    ((d ^^^ v = d ^^^ w ∧ c ^^^ v = c ^^^ w) ∨
     (d ^^^ v = c ^^^ w ∧ c ^^^ v = d ^^^ w)) ↔ v = w ∨ v = c ^^^ d ^^^ w := by
  have l : d ^^^ (c ^^^ d ^^^ w) = c ^^^ w := by
    rw [BitVec.xor_comm c d, BitVec.xor_assoc]; simp
  have r : c ^^^ (c ^^^ d ^^^ w) = d ^^^ w := by rw [BitVec.xor_assoc]; simp
  have e : d ^^^ v = c ^^^ w ↔ v = c ^^^ d ^^^ w := by
    rw [← l, BitVec.xor_right_inj]
  simp only [BitVec.xor_right_inj, and_self, e]
  exact or_congr_right ⟨And.left, fun h => ⟨h, h ▸ r⟩⟩

theorem pathion_doubled_entries : doubledGramEntries 5 = 2520 := by
  have cancel : ∀ m : ℕ, 8 * (m : ℤ) = 20160 → m = 2520 := by intro m; omega
  exact cancel _ (doubledGramEntries_count 4)


/-- The same first two labels give opposite outcomes inside one level. -/
theorem gram_phase_witness :
    signedGram (gramUnit (14#4) (3#4)) (1#4) (12#4) = 2 ∧
    signedGram (gramUnit (6#4) (3#4)) (1#4) (4#4) = 0 := by
  constructor
  · exact (signedGram_phase (c := 1#4) (w := 2#4) (d := 12#4) (by decide)).trans (by decide)
  · exact (signedGram_phase (c := 1#4) (w := 2#4) (d := 4#4) (by decide)).trans (by decide)

end CayleyDickson.Tower
