/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.TwoTermGramMoment

/-!
# The anticommutator of two left multiplications counts the nullity

Convention: `Tower R k` is the tower of `GororobaMath.CayleyDickson.Tower` over a commutative ring
whose star is the identity, `Tower.basis` its standard basis `e p` indexed by `BitVec k`, and the
signs are `Tower.negSign`, the convention of `gororoba_quantum/cd_core.py` (`cd_sign`).

`Tower.anticommEntry i j c d` is entry `(d, c)` of the matrix of `L_i L_j + L_j L_i` in the
standard basis, where `L_p` is left multiplication by `e p`: the coordinate at `e d` of
`e i * (e j * e c) + e j * (e i * e c)`. Both products are `±e (partner i j c)`, so column `c`
holds one entry, `σ₁ + σ₂` with `σ₁` and `σ₂` the signs of the two products, at the row
`partner i j c = c ^^^ i ^^^ j` (`Tower.anticommEntry_eq`). For `i` and `j` both nonzero,
`Tower.negSign_xor_right` turns the signs at the partner into the signs of the two products, so
`σ₁ = σ₂` exactly when the pair `{c, partner i j c}` is aligned (`Tower.misaligned` is `false`),
and the entry squares to `4` on an aligned index and to `0` otherwise. Summing,

    ∑ c, ∑ d, anticommEntry i j c d ^ 2 = 8 * alignedPairCount k i j

over every commutative ring whose star is the identity: the sum of the squared entries of
`L_i L_j + L_j L_i` is eight times the aligned-pair count. Over `ℝ` that sum is the squared
Frobenius norm and the count is the dimension of the kernel of left multiplication by `e i + e j`
(`Tower.sum_sq_anticommEntry_eq_finrank`), so `L_i` and `L_j` anticommute, the relation of
distinct Clifford generators, exactly when `e i + e j` has no nonzero right factor `x` with
`(e i + e j) * x = 0`. Over a ring in which `2` is a zero divisor the reading fails: over
`ZMod 2` every entry of the anticommutator vanishes, while the aligned pairs still give a kernel.
The nonzero hypotheses matter: over `ℝ` at `i = 0`, `L_0` is the identity and the sum is
`4 * 2 ^ k`.

## Main results

* `Tower.anticommEntry_eq`: the single entry of each column.
* `Tower.sum_sq_anticommEntry`: `∑ c, ∑ d, anticommEntry i j c d ^ 2 = 8 * alignedPairCount k i j`
  for distinct nonzero `i` and `j`.
* `Tower.sum_sq_anticommEntry_eq_finrank`: the same with the nullity of left multiplication by
  `e i + e j`.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

universe u

variable {R : Type u} [CommRing R] [StarRing R] [TrivialStar R] {k : ℕ}

omit [TrivialStar R] in
/-- The product of three basis elements, associated to the right, with its sign. -/
private theorem e_mul_e_mul_e_signed (p q c : BitVec k) :
    e R k p * (e R k q * e R k c) =
      if xor (negSign k q c) (negSign k p (q ^^^ c)) then -e R k (p ^^^ (q ^^^ c))
      else e R k (p ^^^ (q ^^^ c)) := by
  rw [e_mul_e k q c]
  cases h1 : negSign k q c <;> cases h2 : negSign k p (q ^^^ c) <;>
    simp [mul_neg, e_mul_e, h2]

/-- Entry `(d, c)` of the matrix of `L_i L_j + L_j L_i`. -/
noncomputable def anticommEntry (i j c d : BitVec k) : R :=
  (basis R k).repr (e R k i * (e R k j * e R k c) + e R k j * (e R k i * e R k c)) d

omit [TrivialStar R] in
private theorem repr_signed (p r : BitVec k) (b : Bool) :
    (basis R k).repr (if b then -e R k p else e R k p) r = if r = p then bsign b else 0 := by
  by_cases hp : r = p
  · subst hp
    cases b <;> simp [bsign, repr_e]
  · have hp' : ¬p = r := fun h => hp h.symm
    cases b <;> simp [repr_e, hp, hp']

omit [TrivialStar R] in
theorem anticommEntry_eq (i j c d : BitVec k) :
    anticommEntry (R := R) i j c d =
      if d = partner i j c then
        bsign (xor (negSign k j c) (negSign k i (j ^^^ c))) +
          bsign (xor (negSign k i c) (negSign k j (i ^^^ c)))
      else 0 := by
  have h1 : i ^^^ (j ^^^ c) = partner i j c := by rw [xor_xor_eq_partner, partner_comm]
  have h2 : j ^^^ (i ^^^ c) = partner i j c := xor_xor_eq_partner i j c
  unfold anticommEntry
  rw [e_mul_e_mul_e_signed, e_mul_e_mul_e_signed, h1, h2, map_add, Finsupp.add_apply, repr_signed,
    repr_signed]
  by_cases hd : d = partner i j c <;> simp [hd]

omit [StarRing R] [TrivialStar R] in
private theorem sq_bsign_add (a b : Bool) :
    (bsign a + bsign b : R) ^ 2 = if a = b then 4 else 0 := by
  cases a <;> cases b <;> norm_num [bsign]

/-- For nonzero `i` and `j` the two products have equal signs exactly on the aligned indices. -/
theorem xor_signs_eq_iff {i j : BitVec k} (hi : i ≠ 0#k) (hj : j ≠ 0#k) (c : BitVec k) :
    (xor (negSign k j c) (negSign k i (j ^^^ c)) = xor (negSign k i c) (negSign k j (i ^^^ c))) ↔
      misaligned k i j c = false := by
  have h1 : partner i j c = i ^^^ (j ^^^ c) := by rw [xor_xor_eq_partner, partner_comm]
  have h2 : partner i j c = j ^^^ (i ^^^ c) := (xor_xor_eq_partner i j c).symm
  unfold misaligned
  rw [h1, negSign_xor_right k i, ← h1, h2, negSign_xor_right k j]
  simp only [ne_eq, hi, hj, not_false_eq_true, decide_true]
  cases negSign k i c <;> cases negSign k j c <;> cases negSign k i (j ^^^ c) <;>
    cases negSign k j (i ^^^ c) <;> decide

omit [TrivialStar R] in
theorem sum_sq_anticommEntry_column {i j : BitVec k} (hi : i ≠ 0#k) (hj : j ≠ 0#k)
    (c : BitVec k) :
    ∑ d, anticommEntry (R := R) i j c d ^ 2 =
      if misaligned k i j c = false then (4 : R) else 0 := by
  simp_rw [anticommEntry_eq]
  rw [Fintype.sum_eq_single (partner i j c) (fun d hd => by rw [ite_eq_right hd]; ring),
    ite_eq_left rfl, sq_bsign_add]
  exact if_congr (xor_signs_eq_iff hi hj c) rfl rfl

omit [TrivialStar R] in
/-- The squared Frobenius norm of `L_i L_j + L_j L_i` for distinct nonzero `i` and `j`. -/
theorem sum_sq_anticommEntry {i j : BitVec k} (hij : i ≠ j) (hi : i ≠ 0#k) (hj : j ≠ 0#k) :
    ∑ c, ∑ d, anticommEntry (R := R) i j c d ^ 2 = 8 * (alignedPairCount k i j : R) := by
  simp_rw [sum_sq_anticommEntry_column hi hj]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have h := alignedCount_eq_two_mul hij
  unfold alignedCount at h
  rw [h]
  push_cast
  ring

/-- With the nullity of left multiplication by `e i + e j` in place of the alignedPairCount. -/
theorem sum_sq_anticommEntry_eq_finrank [Nontrivial R] (h2 : IsLeftRegular (2 : R))
    {i j : BitVec k} (hij : i ≠ j) (hi : i ≠ 0#k) (hj : j ≠ 0#k) :
    ∑ c, ∑ d, anticommEntry (R := R) i j c d ^ 2 =
      8 * (Module.finrank R (LinearMap.ker (mulLeft R k (e R k i + e R k j))) : R) := by
  rw [sum_sq_anticommEntry hij hi hj, finrank_ker_mulLeft_e_add_e h2 k i j]

end Tower

end CayleyDickson
