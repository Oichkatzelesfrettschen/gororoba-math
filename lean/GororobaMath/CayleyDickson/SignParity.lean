/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.CzMatrix
public import GororobaMath.CayleyDickson.SignCode

/-!
# The parity law of the signs over a pair of parallel flats

Convention: `Tower.negSign n a b` is the Boolean sign of `e a * e b = ± e (a ^^^ b)`, `true` meaning
`-1`, for indices `a b : BitVec n` of `GororobaMath.CayleyDickson.Tower`; `Tower.sign`
reads it as `±1`, and `PythonSign.cdSign_eq_sign` identifies that with the value of
`cd_core.cd_sign`.
`Tower.boolInd` reads a sign as an element of `ZMod 2`. A set `H` of indices is xor-closed when
`u ^^^ v ∈ H` for `u, v ∈ H`; a nonempty one contains `0` and has a power of two as its size, so
`2 < H.card` says that `H` has at least four elements. The flat of `H` through `o` is the set of the
`o ^^^ u`, `u ∈ H`.

## The law

Left multiplication by an element supported on the flat `o + H` sends the span of the `e b`,
`b ∈ c + H`, to the span of the `e r`, `r ∈ o + c + H`. The entry of this block at `(r, b)` is
`sign (r + b) b` times the coordinate of the element at `r + b`. The number of pairs `(a, b)` of
`(o + H) × (c + H)` with a negative sign is even at every level once `H` has at least four elements.

The proof is an induction on the level through `Tower.negSign_cons`. Modulo 2 the correction of
the top bit is `P (d(q) + Q) + Q d(p) d(q) d(p + q)` for top bits `P`, `Q` and low parts `p`, `q`,
with `d` the indicator of the nonzero indices, and
`d(p) d(q) d(p + q) = 1 + δ(p) + δ(q) + δ(p + q)` with `δ` the indicator of `0`. Every sum over the
two flats then splits into products of two sums, and one factor of each product vanishes: a sum
over `H` of a function invariant under one nonzero `t ∈ H` is `0`, and at least four elements leave
such a `t` on which the top bit vanishes. The induction runs over an arbitrary xor-additive map
`φ` out of `H`, injective or not, so that dropping the top bit stays inside the statement.

## Main results

* `Tower.boolInd_negSign_eq_sum`, `Tower.negSign_eq_decide_odd`: the closed form of the sign, one
  term `Tower.signTerm` for each bit.
* `Tower.sum_boolInd_negSign_eq_zero`: the parity law for the images of two parallel flats under a
  xor-additive map.
* `Tower.even_card_negSign`, `Tower.even_card_negSign_flat`: the number of negative signs on a pair
  of parallel flats is even; `Tower.prod_sign_flat` states that the signs multiply to `1`.
* `Tower.prod_block_eq_pow`, `Tower.prod_block_eq_one`: the entries of a block of left
  multiplication multiply to a power of the product of the coordinates on the flat, and to `1` when
  these coordinates are `1` or `-1`.
* `Tower.odd_card_negSign_two_elements`, `Tower.odd_card_negSign_two_subgroups`: the law fails for a
  subgroup of two elements at level 1, and for two different subgroups of four elements at level 4.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

/-! ### The closed form -/

/-- The term of bit `i` in the closed form of the sign: `a_i (d(b|i) + b_i)` plus
`b_i d(a|i) d(b|i) d(a|i + b|i)`, where `a|i` is the index of the bits of `a` below `i` and `d` is
the indicator of the nonzero indices. It is the summand of `twist` in
`docs/evidence/cd-block-sign-parity/sign_parity.py` of gororoba-quantum; `boolInd_negSign_eq_sum`
ties the sum to `negSign`, which `ci/compare_signs.sh` compares with `cd_sign`. -/
def signTerm {n : ℕ} (a b : BitVec n) (i : ℕ) : Bool :=
  (a.getLsbD i && (decide (b.setWidth i ≠ 0#i) ^^ b.getLsbD i)) ^^
    (b.getLsbD i &&
      decide (a.setWidth i ≠ 0#i ∧ b.setWidth i ≠ 0#i ∧ a.setWidth i ≠ b.setWidth i))

theorem signTerm_cons_self {n : ℕ} (P Q : Bool) (p q : BitVec n) :
    signTerm (BitVec.cons P p) (BitVec.cons Q q) n =
      ((P && (decide (q ≠ 0#n) ^^ Q)) ^^ (Q && decide (p ≠ 0#n ∧ q ≠ 0#n ∧ p ≠ q))) := by
  simp only [signTerm, BitVec.getLsbD_cons, ↓reduceIte, BitVec.setWidth_cons]

theorem signTerm_cons_of_lt {n i : ℕ} (hi : i < n) (P Q : Bool) (p q : BitVec n) :
    signTerm (BitVec.cons P p) (BitVec.cons Q q) i = signTerm p q i := by
  have hw : ∀ (B : Bool) (x : BitVec n), (BitVec.cons B x).setWidth i = x.setWidth i := by
    intro B x
    rw [← BitVec.setWidth_setWidth_of_le (BitVec.cons B x) hi.le, BitVec.setWidth_cons]
  simp only [signTerm, BitVec.getLsbD_cons, hi.ne, ↓reduceIte, hw]

/-- The closed form of the sign: modulo 2 the exponent of `e a * e b = ± e (a ^^^ b)` is the sum of
one term for each bit. -/
theorem boolInd_negSign_eq_sum : ∀ (n : ℕ) (a b : BitVec n),
    boolInd (negSign n a b) = ∑ i ∈ Finset.range n, boolInd (signTerm a b i)
  | 0, _, _ => rfl
  | n + 1, a, b => by
    obtain ⟨P, p, rfl⟩ : ∃ P p, a = BitVec.cons P p := ⟨_, _, (BitVec.cons_msb_setWidth a).symm⟩
    obtain ⟨Q, q, rfl⟩ : ∃ Q q, b = BitVec.cons Q q := ⟨_, _, (BitVec.cons_msb_setWidth b).symm⟩
    rw [Finset.sum_range_succ, signTerm_cons_self, negSign_cons, Bool.xor_assoc, boolInd_xor,
      boolInd_negSign_eq_sum n p q]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [signTerm_cons_of_lt (Finset.mem_range.1 hi)]

theorem sum_boolInd_eq_card {ι : Type*} (s : Finset ι) (f : ι → Bool) :
    ∑ i ∈ s, boolInd (f i) = ((s.filter fun i => f i = true).card : ZMod 2) := by
  simp only [boolInd, Finset.sum_boole]

theorem boolInd_eq_zero_iff (b : Bool) : boolInd b = 0 ↔ b = false := by
  cases b <;> decide

/-- The closed form as a parity: the product `e a * e b` carries the sign `-1` exactly when an odd
number of bits has a term `1`. -/
theorem negSign_eq_decide_odd (n : ℕ) (a b : BitVec n) :
    negSign n a b =
      decide (Odd ((Finset.range n).filter fun i => signTerm a b i = true).card) := by
  have h := boolInd_negSign_eq_sum n a b
  rw [sum_boolInd_eq_card] at h
  have h0 := boolInd_eq_zero_iff (negSign n a b)
  rw [h, ZMod.natCast_eq_zero_iff_even] at h0
  by_cases ho : Odd ((Finset.range n).filter fun i => signTerm a b i = true).card
  · rw [decide_eq_true ho]
    rw [← Nat.not_even_iff_odd, h0] at ho
    simpa using ho
  · rw [decide_eq_false ho]
    exact h0.1 (Nat.not_odd_iff_even.1 ho)

/-! ### Sums over a xor-closed set -/

section Sums

variable {m : ℕ} {H : Finset (BitVec m)}

/-- A sum over a xor-closed set of a function invariant under one nonzero element of the set
vanishes modulo 2. -/
theorem sum_eq_zero_of_xor_invariant (hH : ∀ u ∈ H, ∀ v ∈ H, u ^^^ v ∈ H) {t : BitVec m}
    (ht : t ∈ H) (ht0 : t ≠ 0#m) {f : BitVec m → ZMod 2} (hf : ∀ u, f (u ^^^ t) = f u) :
    ∑ u ∈ H, f u = 0 := by
  refine Finset.sum_involution (fun u _ => u ^^^ t) (fun u _ => ?_) (fun u _ _ h => ht0 ?_)
    (fun u hu => hH u hu t ht) (fun u _ => ?_)
  · rw [hf]
    exact CharTwo.add_self_eq_zero _
  · rw [← xor_xor_cancel_left u t, h, BitVec.xor_self]
  · exact xor_xor_cancel_right' u t

/-- Translation by an element of a xor-closed set permutes the set. -/
theorem sum_xor_mem {M : Type*} [AddCommMonoid M] (hH : ∀ u ∈ H, ∀ v ∈ H, u ^^^ v ∈ H)
    {v : BitVec m} (hv : v ∈ H) (f : BitVec m → M) : ∑ u ∈ H, f (u ^^^ v) = ∑ u ∈ H, f u :=
  Finset.sum_nbij' (fun u => u ^^^ v) (fun u => u ^^^ v) (fun u hu => hH u hu v hv)
    (fun u hu => hH u hu v hv) (fun u _ => xor_xor_cancel_right' u v)
    (fun u _ => xor_xor_cancel_right' u v) (fun _ _ => rfl)

/-- A xor-additive bit vanishes on a nonzero element of a xor-closed set with more than two
elements. -/
theorem exists_ne_zero_of_two_lt_card (hH : ∀ u ∈ H, ∀ v ∈ H, u ^^^ v ∈ H) (h2 : 2 < H.card)
    {g : BitVec m → Bool} (hg : ∀ u v, g (u ^^^ v) = (g u ^^ g v)) :
    ∃ t ∈ H, t ≠ 0#m ∧ g t = false := by
  have h1 : 1 < (H.erase 0#m).card := by
    have := Finset.card_sub_one_le_card_erase (s := H) (a := 0#m)
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h1
  rw [Finset.mem_erase] at ha hb
  cases hga : g a
  · exact ⟨a, ha.2, ha.1, hga⟩
  cases hgb : g b
  · exact ⟨b, hb.2, hb.1, hgb⟩
  · exact ⟨a ^^^ b, hH a ha.2 b hb.2, fun h => hab (BitVec.xor_eq_zero_iff.1 h),
      by rw [hg, hga, hgb]; rfl⟩

/-- A xor-closed set with more than two elements has an even number of elements. -/
theorem card_eq_zero_zmod_two (hH : ∀ u ∈ H, ∀ v ∈ H, u ^^^ v ∈ H) (h2 : 2 < H.card) :
    (H.card : ZMod 2) = 0 := by
  obtain ⟨t, ht, ht0, -⟩ := exists_ne_zero_of_two_lt_card hH h2 (g := fun _ => false)
    (fun _ _ => rfl)
  have h := sum_eq_zero_of_xor_invariant hH ht ht0 (f := fun _ => 1) (fun _ => rfl)
  simpa using h

end Sums

/-! ### The parity law -/

/-- The product of the three indicators of the nonzero indices is a sum of indicators of `0`. -/
theorem boolInd_ne_and_ne_and_ne {n : ℕ} (p q : BitVec n) :
    boolInd (decide (p ≠ 0#n ∧ q ≠ 0#n ∧ p ≠ q)) =
      1 + boolInd (decide (p = 0#n)) + boolInd (decide (q = 0#n)) +
        boolInd (decide (p ^^^ q = 0#n)) := by
  have hx : p ^^^ q = 0#n ↔ p = q := BitVec.xor_eq_zero_iff
  simp only [hx]
  by_cases hp : p = 0#n
  · subst hp
    by_cases hq : q = 0#n
    · subst hq
      simp only [ne_eq, not_true_eq_false, false_and, decide_false, decide_true]
      decide
    · simp only [ne_eq, not_true_eq_false, false_and, decide_false, decide_true, hq, Ne.symm hq]
      decide
  · by_cases hq : q = 0#n
    · subst hq
      simp only [ne_eq, not_true_eq_false, false_and, and_false, decide_false, decide_true, hp]
      decide
    · by_cases hpq : p = q
      · simp only [ne_eq, hpq, hq, not_true_eq_false, and_false, decide_false, decide_true]
        decide
      · simp only [ne_eq, hp, hq, hpq, not_false_eq_true, and_true, decide_false, decide_true]
        decide

/-- The parity law: for a xor-closed set `H` with more than two elements and a xor-additive map `φ`
from its indices to the indices of level `n`, injective or not, the signs over the images of two
parallel flats sum to `0` modulo 2. -/
theorem sum_boolInd_negSign_eq_zero {m : ℕ} {H : Finset (BitVec m)}
    (hH : ∀ u ∈ H, ∀ v ∈ H, u ^^^ v ∈ H) (h2 : 2 < H.card) :
    ∀ (n : ℕ) (φ : BitVec m → BitVec n) (_ : ∀ u v, φ (u ^^^ v) = φ u ^^^ φ v) (o c : BitVec n),
      ∑ u ∈ H, ∑ v ∈ H, boolInd (negSign n (o ^^^ φ u) (c ^^^ φ v)) = 0
  | 0, _, _, _, _ => by simp [negSign, boolInd]
  | n + 1, φ, hφ, o, c => by
    have ih := sum_boolInd_negSign_eq_zero hH h2 n (fun u => (φ u).setWidth n)
      (fun u v => by rw [hφ, BitVec.setWidth_xor]) (o.setWidth n) (c.setWidth n)
    have hcard := card_eq_zero_zmod_two hH h2
    -- the top bit of a flat is `1` an even number of times
    have hmsb : ∀ x : BitVec (n + 1), ∑ u ∈ H, boolInd (x ^^^ φ u).msb = 0 := by
      intro x
      obtain ⟨t, ht, ht0, hgt⟩ := exists_ne_zero_of_two_lt_card hH h2 (g := fun u => (φ u).msb)
        (fun u v => by rw [hφ, BitVec.msb_xor])
      refine sum_eq_zero_of_xor_invariant hH ht ht0 fun u => ?_
      rw [hφ, BitVec.msb_xor, BitVec.msb_xor, BitVec.msb_xor, hgt, Bool.xor_false]
    let p : BitVec m → BitVec n := fun u => o.setWidth n ^^^ (φ u).setWidth n
    let q : BitVec m → BitVec n := fun v => c.setWidth n ^^^ (φ v).setWidth n
    let s : BitVec m → ZMod 2 := fun u =>
      boolInd (decide (o.setWidth n ^^^ c.setWidth n ^^^ (φ u).setWidth n = 0#n))
    let P : BitVec m → ZMod 2 := fun u => boolInd (o ^^^ φ u).msb
    let Q : BitVec m → ZMod 2 := fun v => boolInd (c ^^^ φ v).msb
    have key : ∀ u v, boolInd (negSign (n + 1) (o ^^^ φ u) (c ^^^ φ v)) =
        boolInd (negSign n (p u) (q v)) + P u * (boolInd (decide (q v ≠ 0#n)) + Q v) +
          Q v * (1 + boolInd (decide (p u = 0#n)) + boolInd (decide (q v = 0#n)) +
            s (u ^^^ v)) := by
      intro u v
      have hs : s (u ^^^ v) = boolInd (decide (p u ^^^ q v = 0#n)) := by
        have hpq : o.setWidth n ^^^ c.setWidth n ^^^ (φ (u ^^^ v)).setWidth n = p u ^^^ q v := by
          simp only [p, q, hφ, BitVec.setWidth_xor]
          ac_rfl
        simp only [s, hpq]
      rw [hs, ← boolInd_ne_and_ne_and_ne, ← boolInd_xor, ← boolInd_and, ← boolInd_and,
        ← boolInd_xor, ← boolInd_xor, ← negSign_cons]
      simp only [p, q, ← BitVec.setWidth_xor, BitVec.cons_msb_setWidth]
    have hlow : ∑ u ∈ H, ∑ v ∈ H, boolInd (negSign n (p u) (q v)) = 0 := ih
    have hleft : ∑ u ∈ H, ∑ v ∈ H, P u * (boolInd (decide (q v ≠ 0#n)) + Q v) = 0 := by
      rw [← Finset.sum_mul_sum, hmsb o, zero_mul]
    have hright : ∑ u ∈ H, ∑ v ∈ H, Q v * (1 + boolInd (decide (p u = 0#n)) +
        boolInd (decide (q v = 0#n)) + s (u ^^^ v)) = 0 := by
      rw [Finset.sum_comm]
      have hv : ∀ v ∈ H, ∑ u ∈ H, Q v * (1 + boolInd (decide (p u = 0#n)) +
          boolInd (decide (q v = 0#n)) + s (u ^^^ v)) =
            Q v * (∑ u ∈ H, boolInd (decide (p u = 0#n)) + ∑ u ∈ H, s u) := by
        intro v hv
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_add_distrib, sum_xor_mem hH hv s, Finset.sum_const, Finset.sum_const,
          nsmul_eq_mul, nsmul_eq_mul, hcard, zero_mul, zero_mul, zero_add, add_zero]
      rw [Finset.sum_congr rfl hv, ← Finset.sum_mul, hmsb c, zero_mul]
    simp only [key, Finset.sum_add_distrib]
    rw [hlow, hleft, zero_add, zero_add]
    simpa only [Finset.sum_add_distrib] using hright

section Flats

variable {n : ℕ} {H : Finset (BitVec n)}

/-- The number of negative signs on a pair of parallel flats of at least four elements is even, at
every level. -/
theorem even_card_negSign (hH : ∀ u ∈ H, ∀ v ∈ H, u ^^^ v ∈ H) (h2 : 2 < H.card)
    (o c : BitVec n) :
    Even ((H ×ˢ H).filter fun w => negSign n (o ^^^ w.1) (c ^^^ w.2) = true).card := by
  rw [← ZMod.natCast_eq_zero_iff_even, ← sum_boolInd_eq_card, Finset.sum_product]
  exact sum_boolInd_negSign_eq_zero hH h2 n id (fun _ _ => rfl) o c

/-- The parity law on the flats as sets: the number of `(a, b)` in `(o + H) × (c + H)` with
`e a * e b = -e (a ^^^ b)` is even. -/
theorem even_card_negSign_flat (hH : ∀ u ∈ H, ∀ v ∈ H, u ^^^ v ∈ H) (h2 : 2 < H.card)
    (o c : BitVec n) :
    Even (((H.image (o ^^^ ·)) ×ˢ (H.image (c ^^^ ·))).filter fun w =>
      negSign n w.1 w.2 = true).card := by
  have hinj : ∀ x : BitVec n, Function.Injective (x ^^^ ·) := fun x => (xorEquiv x).injective
  rw [← ZMod.natCast_eq_zero_iff_even, ← sum_boolInd_eq_card, Finset.sum_product,
    Finset.sum_image (hinj o).injOn]
  simp only [Finset.sum_image (hinj c).injOn]
  exact sum_boolInd_negSign_eq_zero hH h2 n id (fun _ _ => rfl) o c

/-- The signs over a pair of parallel flats of at least four elements multiply to `1`. -/
theorem prod_sign_flat (hH : ∀ u ∈ H, ∀ v ∈ H, u ^^^ v ∈ H) (h2 : 2 < H.card)
    (o c : BitVec n) : ∏ u ∈ H, ∏ v ∈ H, sign n (o ^^^ u) (c ^^^ v) = 1 := by
  rw [← Finset.prod_product']
  simp only [sign, Finset.prod_ite, Finset.prod_const, one_pow, mul_one]
  exact (even_card_negSign hH h2 o c).neg_one_pow

end Flats

/-! ### Blocks of left multiplication -/

section Blocks

universe u

variable {R : Type u} [CommRing R] [StarRing R] [TrivialStar R] {k : ℕ} {H : Finset (BitVec k)}

/-- The entries of the block of left multiplication by `y` with rows `o + c + H` and columns
`c + H` multiply to the `H.card`-th power of the product of the coordinates of `y` on the flat
`o + H`: the signs leave the product. -/
theorem prod_block_eq_pow (hH : ∀ u ∈ H, ∀ v ∈ H, u ^^^ v ∈ H) (h2 : 2 < H.card)
    (o c : BitVec k) (y : Tower R k) :
    ∏ v ∈ H, ∏ r ∈ H, (basis R k).repr (y * e R k (c ^^^ v)) (o ^^^ c ^^^ r) =
      (∏ u ∈ H, (basis R k).repr y (o ^^^ u)) ^ H.card := by
  have hcol : ∀ v ∈ H, ∏ r ∈ H, (basis R k).repr (y * e R k (c ^^^ v)) (o ^^^ c ^^^ r) =
      (∏ u ∈ H, (sign k (o ^^^ u) (c ^^^ v) : R)) * ∏ u ∈ H, (basis R k).repr y (o ^^^ u) := by
    intro v hv
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_nbij' (fun r => r ^^^ v) (fun r => r ^^^ v) (fun r hr => hH r hr v hv)
      (fun r hr => hH r hr v hv) (fun r _ => xor_xor_cancel_right' r v)
      (fun r _ => xor_xor_cancel_right' r v) (fun r _ => ?_)
    have hi : o ^^^ c ^^^ r ^^^ (c ^^^ v) = o ^^^ (r ^^^ v) := by
      calc o ^^^ c ^^^ r ^^^ (c ^^^ v) = (c ^^^ c) ^^^ (o ^^^ (r ^^^ v)) := by ac_rfl
        _ = o ^^^ (r ^^^ v) := by rw [BitVec.xor_self, BitVec.zero_xor]
    rw [repr_mul_e, hi]
  have hs : (∏ v ∈ H, ∏ u ∈ H, (sign k (o ^^^ u) (c ^^^ v) : R)) = 1 := by
    rw [Finset.prod_comm]
    exact_mod_cast congrArg (Int.cast : ℤ → R) (prod_sign_flat hH h2 o c)
  rw [Finset.prod_congr rfl hcol, Finset.prod_mul_distrib, hs, one_mul, Finset.prod_const]

/-- The entries of a block of left multiplication by an element whose coordinates on the flat are
`1` or `-1` multiply to `1`, at every level and for every block of the flat. -/
theorem prod_block_eq_one (hH : ∀ u ∈ H, ∀ v ∈ H, u ^^^ v ∈ H) (h2 : 2 < H.card)
    (o c : BitVec k) {y : Tower R k}
    (hy : ∀ u ∈ H, (basis R k).repr y (o ^^^ u) = 1 ∨ (basis R k).repr y (o ^^^ u) = -1) :
    ∏ v ∈ H, ∏ r ∈ H, (basis R k).repr (y * e R k (c ^^^ v)) (o ^^^ c ^^^ r) = 1 := by
  obtain ⟨j, hj⟩ := ZMod.natCast_eq_zero_iff_even.1 (card_eq_zero_zmod_two hH h2)
  rw [prod_block_eq_pow hH h2, hj, ← two_mul, pow_mul, ← Finset.prod_pow,
    Finset.prod_eq_one, one_pow]
  intro u hu
  rcases hy u hu with h | h <;> rw [h] <;> ring

end Blocks

/-! ### Both hypotheses are used -/

/-- Two elements are too few: on the subgroup `{0, 1}` of level 1 one sign of four is negative. -/
theorem odd_card_negSign_two_elements :
    (∀ u ∈ ({0#1, 1#1} : Finset (BitVec 1)), ∀ v ∈ ({0#1, 1#1} : Finset (BitVec 1)),
      u ^^^ v ∈ ({0#1, 1#1} : Finset (BitVec 1))) ∧
    Odd ((({0#1, 1#1} : Finset (BitVec 1)) ×ˢ {0#1, 1#1}).filter fun w =>
      negSign 1 w.1 w.2 = true).card := by
  decide

/-- The two flats must be parallel: on the subgroups `{0, 1, 2, 3}` and `{0, 4, 8, 12}` of level 4
an odd number of the 16 signs is negative. -/
theorem odd_card_negSign_two_subgroups :
    (∀ u ∈ ({0#4, 1#4, 2#4, 3#4} : Finset (BitVec 4)),
      ∀ v ∈ ({0#4, 1#4, 2#4, 3#4} : Finset (BitVec 4)),
        u ^^^ v ∈ ({0#4, 1#4, 2#4, 3#4} : Finset (BitVec 4))) ∧
    (∀ u ∈ ({0#4, 4#4, 8#4, 12#4} : Finset (BitVec 4)),
      ∀ v ∈ ({0#4, 4#4, 8#4, 12#4} : Finset (BitVec 4)),
        u ^^^ v ∈ ({0#4, 4#4, 8#4, 12#4} : Finset (BitVec 4))) ∧
    Odd ((({0#4, 1#4, 2#4, 3#4} : Finset (BitVec 4)) ×ˢ {0#4, 4#4, 8#4, 12#4}).filter fun w =>
      negSign 4 w.1 w.2 = true).card := by
  decide

end Tower

end CayleyDickson
