/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.TwoTermRecursion

/-!
# The second Gram moment of a two-term operand

Convention: `Tower R k` is the tower of `GororobaMath.CayleyDickson.Tower` over a commutative ring
whose star is the identity,
`Tower.basis` its standard basis `e p` indexed by `BitVec k`, and the signs are `Tower.negSign`,
the convention of `gororoba_quantum/cd_core.py` (`cd_sign`). `Tower.twoTerm i j s` is
`e i + e j` for `s = false` and `e i - e j` for `s = true`.

For `i ≠ j`, left multiplication by `twoTerm i j s` sends `e c` to
`s_i(c) e (i ^^^ c) ± s_j(c) e (j ^^^ c)` with `s_i(c) = ±1` the sign of `negSign k i c`, so each
column of its matrix has two entries `±1` in two distinct rows. Two columns share rows only when
they are equal or partners (`partner i j c = c ^^^ i ^^^ j`), so the Gram entry
`Tower.twoTermGram i j s c d` (the sum over rows of the products of the entries in columns `c`
and `d`) is `2` at `d = c`, `±(s_i(c) s_j(p) + s_j(c) s_i(p))` at `d = p = partner i j c`, and
`0` elsewhere. The partner entry squares to `4` on an aligned pair and to `0` on a misaligned one,
so

    ∑ c, ∑ d, twoTermGram i j s c d ^ 2 = 4 * 2 ^ k + 8 * alignedPairCount k i j.

Over a nontrivial such ring in which `2` is left regular, the alignedPairCount is the nullity `N`
of left multiplication
(`Tower.finrank_ker_mulLeft_e_add_e`, `Tower.finrank_ker_mulLeft_e_sub_e`). Over a field of
characteristic zero at level 5 the normalized second moment `tr ((G / 4) ^ 2) / 32` is
`(N + 16) / 64`, the identity `N = 64 p_2 - 16` of the two-term moment estimator; on one coset pair
the moment `tr ((G / 4) ^ 2) / 2` is `1 / 2` aligned and `1 / 4` misaligned, the quantity the
`pathion_gram_moment` group of gororoba-quantum measures. The normalized corollaries are arithmetic
on this identity and carry no Lean statement here.

## Main results

* `Tower.twoTermGram_self`, `Tower.twoTermGram_partner`, `Tower.twoTermGram_eq_zero`: the three
  kinds of Gram entry.
* `Tower.sum_sq_twoTermGram`: `∑ c, ∑ d, twoTermGram i j s c d ^ 2 =
  4 * 2 ^ k + 8 * alignedPairCount k i j` for `i ≠ j` and either sign.
* `Tower.sum_sq_twoTermGram_eq_finrank`: the same with the nullity of left multiplication.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

universe u

variable {R : Type u} [CommRing R] [StarRing R] [TrivialStar R] {k : ℕ}

/-- The sign `±1` of a sign bit. -/
def bsign (b : Bool) : R := if b then -1 else 1

omit [StarRing R] [TrivialStar R] in
private theorem bsign_sq (b : Bool) : bsign b * bsign b = (1 : R) := by
  cases b <;> simp [bsign]

/-- The two-term operand `e i + e j` (`s = false`) or `e i - e j` (`s = true`). -/
def twoTerm (i j : BitVec k) (s : Bool) : Tower R k := e R k i + (bsign s : R) • e R k j

/-- The coordinates of `twoTerm i j s * e c`. -/
theorem repr_twoTerm_mul_e (i j c r : BitVec k) (s : Bool) :
    (basis R k).repr (twoTerm i j s * e R k c) r =
      (if r = i ^^^ c then bsign (negSign k i c) else 0) +
        (if r = j ^^^ c then bsign s * bsign (negSign k j c) else 0) := by
  have h : ∀ (p : BitVec k) (b : Bool),
      (basis R k).repr (if b then -e R k p else e R k p) r = if r = p then bsign b else 0 := by
    intro p b
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, map_neg, Finsupp.neg_apply, repr_e,
      bsign] <;> by_cases hp : r = p <;> simp [hp, eq_comm]
  rw [twoTerm, add_mul, smul_mul_assoc', map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
    e_mul_e, e_mul_e, h, h, smul_eq_mul, mul_ite, mul_zero]

/-- Entry `(c, d)` of the Gram matrix of left multiplication by `twoTerm i j s` in the standard
basis: the sum over rows of the products of the entries in columns `c` and `d`. -/
noncomputable def twoTermGram (i j : BitVec k) (s : Bool) (c d : BitVec k) : R :=
  ∑ r, (basis R k).repr (twoTerm i j s * e R k c) r * (basis R k).repr (twoTerm i j s * e R k d) r

omit [StarRing R] [TrivialStar R] in
private theorem sum_ite_and (u v : BitVec k) (x : R) :
    ∑ r : BitVec k, (if r = u ∧ r = v then x else 0) = if u = v then x else 0 := by
  by_cases h : u = v
  · subst h
    simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun r _ => ?_
    split_ifs with hr
    · exact absurd (hr.1.symm.trans hr.2) h
    · rfl

theorem twoTermGram_eq (i j : BitVec k) (s : Bool) (c d : BitVec k) :
    twoTermGram (R := R) i j s c d =
      ((if i ^^^ c = i ^^^ d then bsign (negSign k i c) * bsign (negSign k i d) else 0) +
        (if i ^^^ c = j ^^^ d then bsign (negSign k i c) * (bsign s * bsign (negSign k j d))
          else 0)) +
      ((if j ^^^ c = i ^^^ d then bsign s * bsign (negSign k j c) * bsign (negSign k i d) else 0) +
        (if j ^^^ c = j ^^^ d then
          bsign s * bsign (negSign k j c) * (bsign s * bsign (negSign k j d)) else 0)) := by
  unfold twoTermGram
  simp only [repr_twoTerm_mul_e]
  simp only [add_mul, mul_add, ite_zero_mul_ite_zero, Finset.sum_add_distrib, sum_ite_and]
  abel

private theorem xor_inj (i c d : BitVec k) : i ^^^ c = i ^^^ d ↔ c = d := by
  constructor
  · intro h
    have := congrArg (i ^^^ ·) h
    simpa only [xor_xor_cancel_left] using this
  · rintro rfl
    rfl

private theorem xor_eq_xor_iff (i j c d : BitVec k) : i ^^^ c = j ^^^ d ↔ d = partner i j c := by
  rw [← xor_xor_eq_partner]
  constructor
  · intro h
    rw [h, xor_xor_cancel_left]
  · rintro rfl
    rw [xor_xor_cancel_left]

private theorem xor_eq_xor_iff' (i j c d : BitVec k) : j ^^^ c = i ^^^ d ↔ d = partner i j c := by
  have hp : partner i j c = partner j i c := by
    unfold partner
    rw [BitVec.xor_assoc, BitVec.xor_comm i j, ← BitVec.xor_assoc]
  rw [hp]
  exact xor_eq_xor_iff j i c d

theorem twoTermGram_self {i j : BitVec k} (hij : i ≠ j) (s : Bool) (c : BitVec k) :
    twoTermGram (R := R) i j s c c = 2 := by
  have h1 : ¬ i ^^^ c = j ^^^ c := fun h => hij ((xor_inj c i j).1 (by
    rw [BitVec.xor_comm c i, BitVec.xor_comm c j]; exact h))
  have h2 : ¬ j ^^^ c = i ^^^ c := fun h => h1 h.symm
  rw [twoTermGram_eq, ite_eq_left rfl, ite_eq_right h1, ite_eq_right h2, ite_eq_left rfl]
  cases s <;> cases negSign k i c <;> cases negSign k j c <;> norm_num [bsign]

/-- The off-diagonal Gram entry at the partner. -/
theorem twoTermGram_partner {i j : BitVec k} (hij : i ≠ j) (s : Bool) (c : BitVec k) :
    twoTermGram (R := R) i j s c (partner i j c) =
      bsign s * (bsign (negSign k i c) * bsign (negSign k j (partner i j c)) +
        bsign (negSign k j c) * bsign (negSign k i (partner i j c))) := by
  have hne : partner i j c ≠ c := fun h => hij ((partner_eq_self_iff i j c).1 h)
  have h1 : ¬ i ^^^ c = i ^^^ partner i j c := fun h => hne ((xor_inj i c _).1 h).symm
  have h4 : ¬ j ^^^ c = j ^^^ partner i j c := fun h => hne ((xor_inj j c _).1 h).symm
  rw [twoTermGram_eq, ite_eq_right h1, ite_eq_left ((xor_eq_xor_iff i j c _).2 rfl),
    ite_eq_left ((xor_eq_xor_iff' i j c _).2 rfl), ite_eq_right h4]
  ring

theorem twoTermGram_eq_zero (i j : BitVec k) (s : Bool) (c d : BitVec k) (hc : d ≠ c)
    (hp : d ≠ partner i j c) : twoTermGram (R := R) i j s c d = 0 := by
  have h1 : ¬ i ^^^ c = i ^^^ d := fun h => hc ((xor_inj i c d).1 h).symm
  have h4 : ¬ j ^^^ c = j ^^^ d := fun h => hc ((xor_inj j c d).1 h).symm
  have h2 : ¬ i ^^^ c = j ^^^ d := fun h => hp ((xor_eq_xor_iff i j c d).1 h)
  have h3 : ¬ j ^^^ c = i ^^^ d := fun h => hp ((xor_eq_xor_iff' i j c d).1 h)
  rw [twoTermGram_eq, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
  ring

omit [StarRing R] [TrivialStar R] in
/-- `(±(s_i(c) s_j(p) + s_j(c) s_i(p))) ^ 2` is `4` when the two pair relations agree and `0`
otherwise. -/
theorem sq_bsign_sum_products (s a b c d : Bool) :
    (bsign s * (bsign a * bsign b + bsign c * bsign d)) ^ 2 =
      if xor a b = xor d c then (4 : R) else 0 := by
  cases s <;> cases a <;> cases b <;> cases c <;> cases d <;> norm_num [bsign]

theorem sum_sq_twoTermGram_row {i j : BitVec k} (hij : i ≠ j) (s : Bool) (c : BitVec k) :
    ∑ d, twoTermGram (R := R) i j s c d ^ 2 =
      4 + if pairSign i j c = pairSign i j (partner i j c) then (4 : R) else 0 := by
  have hne : partner i j c ≠ c := fun h => hij ((partner_eq_self_iff i j c).1 h)
  rw [Fintype.sum_eq_add c (partner i j c) hne.symm (fun d ⟨hc, hp⟩ => by
    rw [twoTermGram_eq_zero i j s c d hc hp]; ring), twoTermGram_self hij, twoTermGram_partner hij,
    sq_bsign_sum_products]
  unfold pairSign
  rw [partner_partner]
  norm_num

/-- The sum of the squared Gram entries of left multiplication by `e i ± e j`, `i ≠ j`. -/
theorem sum_sq_twoTermGram {i j : BitVec k} (hij : i ≠ j) (s : Bool) :
    ∑ c, ∑ d, twoTermGram (R := R) i j s c d ^ 2 =
      4 * 2 ^ k + 8 * (alignedPairCount k i j : R) := by
  have hσ : ∀ x, partner i j (partner i j x) = x := partner_partner i j
  have hne : ∀ x, partner i j x ≠ x := fun x h => hij ((partner_eq_self_iff i j x).1 h)
  have hcard : (Finset.univ.filter fun x => pairSign i j x = pairSign i j (partner i j x)).card =
      2 * alignedPairCount k i j := by
    rw [alignedPairCount_eq_card hij]
    simp only [aligned_iff_pairSign]
    rw [card_agree_eq_two_mul hσ hne (fun _ _ h => BitVec.eq_of_toNat_eq h),
      Nat.mul_div_cancel_left _ two_pos]
  simp_rw [sum_sq_twoTermGram_row hij s]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_bitVec, Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.sum_const, hcard, nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-- With the nullity of left multiplication in place of the alignedPairCount. -/
theorem sum_sq_twoTermGram_eq_finrank [Nontrivial R] (h2 : IsLeftRegular (2 : R))
    {i j : BitVec k} (hij : i ≠ j) (s : Bool) :
    ∑ c, ∑ d, twoTermGram (R := R) i j s c d ^ 2 =
      4 * 2 ^ k + 8 * (Module.finrank R (LinearMap.ker (mulLeft R k (twoTerm i j s))) : R) := by
  rw [sum_sq_twoTermGram hij]
  cases s
  · have h : twoTerm (R := R) i j false = e R k i + e R k j := by simp [twoTerm, bsign]
    rw [h, finrank_ker_mulLeft_e_add_e h2 k i j]
  · have h : twoTerm (R := R) i j true = e R k i - e R k j := by
      simp [twoTerm, bsign, sub_eq_add_neg]
    rw [h, finrank_ker_mulLeft_e_sub_e h2 k hij]

end Tower

end CayleyDickson
