/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.LeibnizShift
public import GororobaMath.CayleyDickson.AssociatorPhase
public import GororobaMath.CayleyDickson.AlignedPairSpectrum
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra

/-!
# Restriction of derivations along doubling

An associator witness obstructs mixing the two halves of the double.
-/

@[expose] public section

namespace CayleyDickson.Tower

variable {k : ℕ} {K : Type*} [Field K]

theorem exists_middle_phase (hk : 3 ≤ k) {a b : BitVec k}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    ∃ i, assocPhase a i b = true := by
  by_contra! h
  have all : ∀ i, associates a b i = true := by
    simpa [assocPhase] using h
  have count := card_associates ha hb hab
  simp only [all, Finset.filter_true, Finset.card_univ, card_bitVec] at count
  have bound := alignedPairCount_add_four_le_of_three_le hk a b
  have step : 2 ^ k = 2 ^ (k - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  omega

private theorem odd_row {p : BitVec k} {d : BitVec (k + 1) → K}
    (h : ShiftLeibniz (BitVec.cons true p) d) (i j : BitVec k) (hj : j ≠ 0) :
    (sign k i j : K) * d (BitVec.cons false (i ^^^ j)) =
      -(sign k (i ^^^ p) j : K) * d (BitVec.cons false i) +
      (sign k (j ^^^ p) i : K) * d (BitVec.cons false j) := by
  have e := h (BitVec.cons false i) (BitVec.cons false j)
  simp only [BitVec.cons_xor_cons, sign, negSign_cons, Bool.false_xor,
    Bool.false_and, Bool.true_and, Bool.xor_false] at e
  unfold sign
  rw [negSign_swap_xor k i (j ^^^ p)]
  split_ifs at * <;> simp_all

private theorem right_flip (i j : BitVec k) (hj : j ≠ 0) :
    negSign k (i ^^^ j) j = !negSign k i j := by
  have h := negSign_xor_left_right i j hj
  cases hi : negSign k i j <;> simp_all

private theorem paired_rows [NeZero (2 : K)] (u v w z : Bool) (a b c : K)
    (phase : (w ^^ (!v) ^^ u ^^ z) = true)
    (first : ((if u then -1 else 1 : ℤ) : K) * c =
      -((if v then -1 else 1 : ℤ) : K) * a + ((if w then -1 else 1 : ℤ) : K) * b)
    (second : ((if !u then -1 else 1 : ℤ) : K) * a =
      -((if !v then -1 else 1 : ℤ) : K) * c + ((if z then -1 else 1 : ℤ) : K) * b) :
    b = 0 := by
  have h2 := NeZero.ne (2 : K)
  cases u <;> cases v <;> cases w <;> cases z <;> norm_num at * <;> grind

theorem odd_off_axis [NeZero (2 : K)] (hk : 3 ≤ k) {p : BitVec k} {d : BitVec (k + 1) → K}
    (h : ShiftLeibniz (BitVec.cons true p) d) (hp : p ≠ 0) (j : BitVec k)
    (hj : j ≠ 0) (hjp : j ≠ p) : d (BitVec.cons false j) = 0 := by
  obtain ⟨i, phase⟩ := exists_middle_phase hk (a := j ^^^ p) (by simpa) hj
    (by simpa)
  have row := odd_row h (i ^^^ j) j hj
  have e : i ^^^ j ^^^ p = i ^^^ p ^^^ j := by
    rw [BitVec.xor_assoc, BitVec.xor_comm j p, BitVec.xor_assoc]
  rw [assocPhase_eq, BitVec.xor_comm (j ^^^ p) i, ← BitVec.xor_assoc, e,
    right_flip (i ^^^ p) j hj] at phase
  simp only [sign, e, BitVec.xor_assoc i j j, BitVec.xor_self, BitVec.xor_zero,
    right_flip i j hj, right_flip (i ^^^ p) j hj] at row
  exact paired_rows _ _ _ _ _ _ _ phase (odd_row h i j hj) row

private theorem outside_line (hk : 3 ≤ k) (i j : BitVec k) :
    ∃ x : BitVec k, x ≠ 0 ∧ x ≠ i ∧ x ≠ j ∧ x ≠ i ^^^ j := by
  have h : 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have lt : ({0, i, j, i ^^^ j} : Finset (BitVec k)).card <
      (Finset.univ : Finset (BitVec k)).card := by
    rw [Finset.card_univ, card_bitVec]
    exact lt_of_le_of_lt (Finset.card_insert_le _ _) (by
      have a := Finset.card_insert_le i ({j, i ^^^ j} : Finset (BitVec k))
      have b := Finset.card_insert_le j ({i ^^^ j} : Finset (BitVec k))
      rw [Finset.card_singleton] at b
      omega)
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  exact ⟨x, by simpa using hx⟩

private theorem line_zero [NeZero (2 : K)] [NeZero (3 : K)] (hk : 3 ≤ k) (f : BitVec k → K)
    (line : ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j → f (i ^^^ j) = -f i - f j)
    (i : BitVec k) (hi : i ≠ 0) : f i = 0 := by
  have same (j : BitVec k) (hj : j ≠ 0) (hne : i ≠ j) : f i = f j := by
    obtain ⟨x, hx, hxi, hxj, hxij⟩ := outside_line hk i j
    have l := line (i ^^^ x) j (by simp [Ne.symm hxi]) hj (by
      intro he
      apply hxij
      rw [← he, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor])
    have r := line i (x ^^^ j) hi (by simp [hxj]) (by
      intro he
      apply hxij
      rw [he, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero])
    rw [BitVec.xor_assoc, line i x hi hx hxi.symm] at l
    rw [line x j hx hj hxj] at r
    have h2 := NeZero.ne (2 : K)
    grind
  obtain ⟨j, hj, hji, _⟩ := outside_line hk i i
  have a := same j hj hji.symm
  have b := same (i ^^^ j) (by simp [hji.symm]) (by
    intro h; apply hj; simpa using congrArg (fun a => i ^^^ a) h.symm)
  rw [line i j hi hj hji.symm] at b
  have h3 := NeZero.ne (3 : K)
  grind

private theorem sign_unit (i j : BitVec k) : (sign k i j : K) ≠ 0 := by
  unfold sign
  split <;> simp

theorem odd_low_zero [NeZero (2 : K)] [NeZero (3 : K)] (hk : 3 ≤ k) {p : BitVec k}
    {d : BitVec (k + 1) → K} (h : ShiftLeibniz (BitVec.cons true p) d)
    (i : BitVec k) : d (BitVec.cons false i) = 0 := by
  by_cases hi : i = 0
  · subst i
    have e := h 0 0
    simp only [sign, BitVec.ofNat_eq_ofNat, negSign_zero_right, Bool.false_eq_true, ↓reduceIte,
      Int.cast_one, LawfulXor.xor_self, one_mul, BitVec.zero_xor, negSign_zero_left,
      left_eq_add] at e
    simpa using e
  by_cases hp : p = 0
  · subst p
    apply line_zero hk (fun x => d (BitVec.cons false x)) _ i hi
    intro x y hx hy hxy
    have row := odd_row h x y hy
    simp only [BitVec.ofNat_eq_ofNat, BitVec.xor_zero, neg_mul] at row
    unfold sign at row
    rw [negSign_swap_xor k x y] at row
    cases he : negSign k x y
    · simp only [he, Bool.false_eq_true, ↓reduceIte, Int.cast_one, one_mul, ne_eq, hxy,
        not_false_eq_true, and_true, Bool.decide_and, decide_not, Bool.false_bne, Bool.and_eq_true,
        Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, Int.reduceNeg, Int.cast_ite,
        Int.cast_neg, ite_mul, neg_mul] at row
      grind
    · simp only [he, ↓reduceIte, Int.reduceNeg, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
        neg_neg, ne_eq, hxy, not_false_eq_true, and_true, Bool.decide_and, decide_not,
        Bool.true_bne,
        Bool.not_and, Bool.not_not, Bool.or_eq_true, decide_eq_true_eq, Int.cast_ite,
        ite_mul] at row
      grind
  by_cases hip : i = p
  · subst i
    obtain ⟨j, hj, hjp, _⟩ := outside_line hk p p
    have row := odd_row h p j hj
    rw [odd_off_axis hk h hp j hj hjp, odd_off_axis hk h hp (p ^^^ j)
      (by simp [hjp.symm]) (by
        intro e
        apply hj
        simpa using congrArg (fun a => p ^^^ a) e), mul_zero, mul_zero, add_zero] at row
    exact (mul_eq_zero.mp row.symm).resolve_left (neg_ne_zero.mpr (sign_unit _ _))
  exact odd_off_axis hk h hp i hi hip


theorem odd_shift_zero [NeZero (2 : K)] [NeZero (3 : K)] (hk : 3 ≤ k) {p : BitVec k}
    {d : BitVec (k + 1) → K} (h : ShiftLeibniz (BitVec.cons true p) d) : d = 0 := by
  have hu : d 0#(k + 1) = 0 := by
    simpa [sign, negSign_zero_left, negSign_zero_right] using h 0 0
  have ht := h (BitVec.cons true p) (BitVec.cons true p)
  simp only [sign, Int.reduceNeg, Int.cast_ite, Int.cast_neg, Int.cast_one, LawfulXor.xor_self,
    BitVec.ofNat_eq_ofNat, hu, mul_zero, negSign_zero_left, Bool.false_eq_true, ↓reduceIte, one_mul,
    negSign_zero_right] at ht
  rw [← two_mul] at ht
  have hp := (mul_eq_zero.mp ht.symm).resolve_left (NeZero.ne 2)
  funext x
  obtain ⟨b, i, rfl⟩ : ∃ b i, x = BitVec.cons b i :=
    ⟨_, _, (BitVec.cons_msb_setWidth x).symm⟩
  cases b
  · exact odd_low_zero hk h i
  · have e := h (BitVec.cons false (i ^^^ p)) (BitVec.cons true p)
    rw [odd_low_zero hk h, hp, mul_zero, mul_zero, add_zero] at e
    have := (mul_eq_zero.mp e).resolve_left (sign_unit _ _)
    simpa [BitVec.cons_xor_cons, BitVec.xor_assoc] using this

private theorem even_row {p : BitVec k} {d : BitVec (k + 1) → K}
    (h : ShiftLeibniz (BitVec.cons false p) d)
    (low : ∀ i, d (BitVec.cons false i) = 0) (i j : BitVec k) :
    (sign k j i : K) * d (BitVec.cons true (j ^^^ i)) =
      (sign k (j ^^^ p) i : K) * d (BitVec.cons true j) := by
  have e := h (BitVec.cons false i) (BitVec.cons true j)
  rw [low, mul_zero, zero_add, BitVec.cons_xor_cons, BitVec.xor_comm i j] at e
  simpa only [BitVec.cons_xor_cons, sign, negSign_cons, Bool.false_and, Bool.true_and,
    Bool.xor_false, Bool.false_xor, negSign_swap_xor k i j,
    negSign_swap_xor k i (j ^^^ p)] using e

private theorem phase_last (hk : 3 ≤ k) {p j : BitVec k} (hp : p ≠ 0)
    (hj : j ≠ 0) (hpj : p ≠ j) : ∃ i, assocPhase p j i = true := by
  by_contra! h
  have ht := anfDegree_assocPhase hk hp hj hpj
  have he : assocPhase p j = fun _ => false := funext fun i => by simpa using h i
  rw [he] at ht
  simp only [anfDegree, anfCoeff, Bool.false_eq_true, and_false, Finset.filter_false,
    Finset.card_empty, Nat.not_odd_zero, decide_false, Finset.sup_empty, Nat.bot_eq_zero] at ht
  omega


private theorem phase_cancel [NeZero (2 : K)] (a b c d : Bool) (x : K)
    (h : (a ^^ b ^^ c ^^ d) = true)
    (e : ((if c then -1 else 1 : ℤ) : K) * (((if d then -1 else 1 : ℤ) : K) * x) =
      ((if b then -1 else 1 : ℤ) : K) * (((if a then -1 else 1 : ℤ) : K) * x)) :
    x = 0 := by
  have h2 := NeZero.ne (2 : K)
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num at * <;> grind

theorem even_shift_injective [NeZero (2 : K)] (hk : 3 ≤ k) {p : BitVec k}
    {d : BitVec (k + 1) → K} (h : ShiftLeibniz (BitVec.cons false p) d)
    (low : ∀ i, d (BitVec.cons false i) = 0) : d = 0 := by
  by_cases hp : p = 0
  · subst p
    apply ShiftLeibniz.zero_shift
    simpa using h
  have top (i : BitVec k) : d (BitVec.cons true i) =
      (sign k p i : K) * d (BitVec.cons true 0) := by
    simpa [sign, negSign_zero_left] using even_row h low i 0
  obtain ⟨j, hj, hjp, _⟩ := outside_line hk p p
  obtain ⟨i, phase⟩ := phase_last hk hp hj hjp.symm
  rw [assocPhase_eq] at phase
  have e := even_row h low i j
  rw [top (j ^^^ i), top j, BitVec.xor_comm j p] at e
  have ht := phase_cancel _ _ _ _ _ phase e
  funext x
  obtain ⟨b, l, rfl⟩ : ∃ b l, x = BitVec.cons b l :=
    ⟨_, _, (BitVec.cons_msb_setWidth x).symm⟩
  cases b
  · exact low l
  · rw [top, ht, mul_zero]
    rfl


private def lowShift (K : Type*) [Field K] (p : BitVec k) :
    shiftSpace K (BitVec.cons false p) →ₗ[K] shiftSpace K p where
  toFun d := ⟨fun i => d.val (BitVec.cons false i), by
    intro i j
    have h : ShiftLeibniz (BitVec.cons false p) d.val := d.property
    simpa [BitVec.cons_xor_cons, sign, negSign_cons] using
      h (BitVec.cons false i) (BitVec.cons false j)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [StarRing K] [TrivialStar K] [NeZero (2 : K)] [NeZero (3 : K)]

theorem finrank_derivations_step (hk : 3 ≤ k) :
    Module.finrank K (leibnizSubmodule K (k + 1)) =
      Module.finrank K (leibnizSubmodule K k) := by
  refine le_antisymm ?_ (LinearMap.finrank_le_finrank_of_injective extendDerivation_injective)
  rw [finrank_leibniz_eq_sum_shifts, finrank_leibniz_eq_sum_shifts,
    ← (consEquiv k).sum_comp, Fintype.sum_prod_type_right]
  apply Finset.sum_le_sum
  intro p _
  rw [Fintype.sum_bool]
  have : Subsingleton (shiftSpace K (BitVec.cons true p)) :=
    ⟨fun d f => Subtype.ext ((odd_shift_zero hk d.property).trans
      (odd_shift_zero hk f.property).symm)⟩
  change Module.finrank K (shiftSpace K (BitVec.cons true p)) +
    Module.finrank K (shiftSpace K (BitVec.cons false p)) ≤ _
  rw [Module.finrank_zero_of_subsingleton, zero_add]
  apply LinearMap.finrank_le_finrank_of_injective (f := lowShift K p)
  rw [injective_iff_map_eq_zero]
  intro d hd
  exact Subtype.ext (even_shift_injective hk d.property fun i =>
    congrArg (fun a : shiftSpace K p => a.val i) hd)

/-- Schafer's extension theorem for the standard tower with trivial base star
and nonzero two and three. -/
theorem extendDerivation_bijective (hk : 3 ≤ k) :
    Function.Bijective (extendDerivation K k) :=
  ⟨extendDerivation_injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (finrank_derivations_step hk).symm).mp extendDerivation_injective⟩

theorem finrank_derivations_of_three_le (hk : 3 ≤ k) :
    Module.finrank K (leibnizSubmodule K k) = 14 := by
  induction k, hk using Nat.le_induction with
  | base => exact finrank_octonion_derivations K
  | succ n hn ih => exact (finrank_derivations_step hn).trans ih

theorem finrank_real_derivations (hk : 3 ≤ k) :
    Module.finrank ℝ (leibnizSubmodule ℝ k) = 14 :=
  finrank_derivations_of_three_le hk


attribute [local instance 100] LieRing.ofAssociativeRing

/-- Linear derivations with the endomorphism commutator. -/
noncomputable def derivationLie (K : Type*) [Field K] [StarRing K] [TrivialStar K] (k : ℕ) :
    LieSubalgebra K (Module.End K (Tower K k)) where
  toSubmodule := leibnizSubmodule K k
  lie_mem' := by
    intro D E hD hE x y
    change ∀ a b, D (a * b) = D a * b + a * D b at hD
    change ∀ a b, E (a * b) = E a * b + a * E b at hE
    change D (E (x * y)) - E (D (x * y)) =
      (D (E x) - E (D x)) * y + x * (D (E y) - E (D y))
    rw [hE x y, hD x y, map_add, map_add, hD, hD, hE, hE, sub_mul, mul_sub]
    abel

omit [NeZero (2 : K)] [NeZero (3 : K)] in
theorem derivationLie_bracket (D E : derivationLie K k) (x : Tower K k) :
    (⁅D, E⁆ : derivationLie K k).val x = D.val (E.val x) - E.val (D.val x) := rfl

/-- Componentwise extension preserves composition and subtraction. -/
noncomputable def derivationLieStep (hk : 3 ≤ k) :
    derivationLie K k ≃ₗ⁅K⁆ derivationLie K (k + 1) :=
  LieEquiv.ofBijective
    { toLinearMap := extendDerivation K k
      map_lie' := by intro D E; rfl }
    (extendDerivation_bijective hk)

/-- The Lie equivalence clause of Schafer (1954), Theorem 4, for the standard tower
over fields with trivial star and characteristic other than two and three. -/
noncomputable def derivationLieEquiv (K : Type*) [Field K] [StarRing K] [TrivialStar K]
    [NeZero (2 : K)] [NeZero (3 : K)] (k : ℕ) (hk : 3 ≤ k) :
    derivationLie K k ≃ₗ⁅K⁆ derivationLie K 3 := by
  match k with
  | 0 | 1 | 2 => omega
  | 3 => exact LieEquiv.refl
  | n + 4 =>
    exact (derivationLieStep (by omega : 3 ≤ n + 3)).symm.trans
      (derivationLieEquiv K (n + 3) (by omega))


/-- The real Lie identification as an existence statement for theorem export. -/
theorem real_derivationLie_nonempty (hk : 3 ≤ k) :
    Nonempty (derivationLie ℝ k ≃ₗ⁅ℝ⁆ derivationLie ℝ 3) :=
  ⟨derivationLieEquiv ℝ k hk⟩

private def exceptional (i : BitVec 4) : ℤ :=
  if i.setWidth 3 = 0 then 0 else if i.msb then -1 else 1

/-- The 256 ordered pairs of four-bit indices take 185 ms in type checking
with asynchronous elaboration off on Lean 4.35. -/
private theorem exceptional_rows : ∀ i j : BitVec 4, 3 ∣
    sign 4 i j * exceptional (i ^^^ j) -
      (sign 4 (i ^^^ 8#4) j * exceptional i + sign 4 i (j ^^^ 8#4) * exceptional j) := by
  decide +kernel

/-- Characteristic three admits a nonzero shift between the two octonion halves. -/
theorem exceptional_shift (F : Type*) [Field F] [CharP F 3] :
    ∃ d : BitVec 4 → F, ShiftLeibniz (BitVec.cons true 0#3) d ∧ d 1#4 ≠ 0 := by
  refine ⟨fun i => (exceptional i : F), ?_, ?_⟩
  · intro i j
    obtain ⟨n, hn⟩ := exceptional_rows i j
    have he := congrArg (fun z : ℤ => (z : F)) hn
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_ofNat] at he
    rw [show (3 : F) = 0 from by simpa using CharP.cast_eq_zero F 3, zero_mul] at he
    exact sub_eq_zero.mp he
  · change (exceptional 1#4 : F) ≠ 0
    rw [show exceptional 1#4 = 1 from by decide]
    simp

/-- In characteristic three the extra upper entry prevents surjectivity already
from octonions to sedenions. -/
theorem extendDerivation_not_surjective_of_char_three (F : Type*) [Field F]
    [StarRing F] [TrivialStar F] [CharP F 3] [NeZero (2 : F)] :
    ¬ Function.Surjective (extendDerivation F 3) := by
  classical
  intro hs
  obtain ⟨d, hd, hn⟩ := exceptional_shift F
  let p := BitVec.cons true 0#3
  let g : (q : BitVec 4) → shiftSpace F q := Pi.single p ⟨d, hd⟩
  obtain ⟨D, hD⟩ := (leibnizEquivShifts F 4).surjective g
  obtain ⟨E, rfl⟩ := hs D
  have h := congrArg (fun u : shiftSpace F p => u.val 1#4) (congrFun hD p)
  have hg : g p = ⟨d, hd⟩ := by simp [g]
  rw [hg] at h
  change shiftEntry (extendDerivation F 3 E).val p 1#4 = d 1#4 at h
  apply hn
  rw [← h, shiftEntry, ← dot_e_right, e_succ_of_not_msb (by decide : (1#4).msb = false),
    e_succ_of_msb (by unfold p; decide : (1#4 ^^^ p).msb = true)]
  change dot 4 (mk (E.val _) (E.val 0)) (mk 0 _) = 0
  rw [map_zero, dot_mk, dot_zero_right, dot_zero_left, add_zero]

end CayleyDickson.Tower
