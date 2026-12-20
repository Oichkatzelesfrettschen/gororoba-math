/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.AssociatorCensus
public import GororobaMath.CayleyDickson.TwoTermRecursion

/-!
# Bentness and row sums of the Cayley-Dickson sign table

`Tower.negSign k p q` is a Boolean function of the `2k` bits of the index pair `(p, q)`. Its
two-dimensional Walsh transform

  `Tower.signWalsh k a b = ∑ p q, (-1)^(negSign k p q + a·p + b·q)`

squares to `4^k` at every frequency `(a, b)` (`Tower.signWalsh_sq`): the sign table is a bent
function of `2k` variables. A consequence this file does not state as a theorem: every affine
Boolean function of `(p, q)` disagrees with it on `(4^k - 2^k) / 2` or `(4^k + 2^k) / 2` of the
`4^k` index pairs.

The proof is an induction on `k` through `Tower.negSign_cons`. Splitting both indices at their
top bits writes the transform at order `k + 1` as `±2` times the transform at order `k`, taken at
`(a, b)` or at the exchanged `(b, a)`, plus `0` or `±4` times the character sum
`∑ p, (-1)^(a·p)` (`Tower.signWalsh_cons`). The character sum is `2^k` at `a = 0` and `0`
elsewhere (`Tower.parSum_eq`), and the transform equals `2^k` along both axes `a = 0` and
`b = 0`, which the induction carries and which closes the correction terms.

The row sums of the table along the translates `q = r ^^^ p` are `2 - 2^k` at `r = 0` and `2`
elsewhere (`Tower.rowSum_zero`, `Tower.rowSum_of_ne`). On the diagonal the squares of the
units other than `1` are `-1`. Off it, the anticommuting pairs `(p, r ^^^ p)`, `(r ^^^ p, p)`
cancel, and the two terms `p = 0` and `p = r`, products with the unit `1`, each contribute `+1`.

## Main results

* `Tower.signWalsh_cons`: the transform through one doubling.
* `Tower.signWalsh_values`: the transform is `±2^k` everywhere and `2^k` on both axes.
* `Tower.signWalsh_cons_of_ne`, `Tower.signWalsh_cons_zero`: the signs of the transform, the dual
  bent function, through one doubling.
* `Tower.signWalsh_sq`: `signWalsh k a b ^ 2 = 4 ^ k` for every `a b`.
* `Tower.shiftWalsh_eq`, `Tower.shiftWalsh_sq`: the translate table `sign k p (r ^^^ p)` has the
  transform of the sign table at `(a ^^^ b, a)`, so it is bent too.
* `Tower.rowSum_zero`, `Tower.rowSum_of_ne`: the translate row sums.
* `Tower.sum_abs_rowSum`: for `k ≥ 1` their absolute values add up to `3 · 2^k - 4`.
* `Tower.sum_intSign_assocPhase`: the basis associator signs at order `k + 1` add up to
  `28 · 2^(k+1) - 48`, a corollary of `Tower.card_assocPhase_true`.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

open Finset

/-- The parity of the bitwise product `a · p`, top bit first like `negSign`. -/
def parity : (k : ℕ) → BitVec k → BitVec k → Bool
  | 0, _, _ => false
  | k + 1, a, p => (a.msb && p.msb) ^^ parity k (a.setWidth k) (p.setWidth k)

theorem parity_cons (k : ℕ) (A P : Bool) (a p : BitVec k) :
    parity (k + 1) (BitVec.cons A a) (BitVec.cons P p) = ((A && P) ^^ parity k a p) := by
  simp [parity]

theorem parity_zero_right : ∀ (k : ℕ) (a : BitVec k), parity k a 0#k = false
  | 0, _ => rfl
  | k + 1, a => by
    rw [← BitVec.cons_msb_setWidth a, show (0#(k + 1)) = BitVec.cons false 0#k by
      rw [← BitVec.cons_msb_setWidth (0#(k + 1))]; simp]
    rw [parity_cons, parity_zero_right k]
    simp

/-- `(-1) ^ b` as an integer. -/
def intSign (b : Bool) : ℤ := if b then -1 else 1

@[simp] theorem intSign_false : intSign false = 1 := rfl

@[simp] theorem intSign_true : intSign true = -1 := rfl

theorem intSign_xor (x y : Bool) : intSign (x ^^ y) = intSign x * intSign y := by
  cases x <;> cases y <;> simp [intSign]

theorem sign_eq_intSign (k : ℕ) (p q : BitVec k) : sign k p q = intSign (negSign k p q) := rfl

/-- The two-dimensional Walsh transform of the sign table at the frequency `(a, b)`. -/
def signWalsh (k : ℕ) (a b : BitVec k) : ℤ :=
  ∑ p : BitVec k, ∑ q : BitVec k,
    intSign (negSign k p q) * intSign (parity k a p) * intSign (parity k b q)

/-- The character sum `∑ p, (-1)^(a·p)`. -/
def parSum (k : ℕ) (a : BitVec k) : ℤ := ∑ p : BitVec k, intSign (parity k a p)

theorem sum_bitVec_cons_split {M : Type*} [AddCommMonoid M] (k : ℕ) (f : BitVec (k + 1) → M) :
    ∑ x, f x = ∑ x, f (BitVec.cons false x) + ∑ x, f (BitVec.cons true x) := by
  rw [← (consEquiv k).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

theorem parSum_cons (k : ℕ) (A : Bool) (a : BitVec k) :
    parSum (k + 1) (BitVec.cons A a) = (if A then 0 else 2) * parSum k a := by
  unfold parSum
  rw [sum_bitVec_cons_split]
  simp only [parity_cons, intSign_xor, ← mul_sum]
  cases A <;> simp only [Bool.and_self, intSign_false, one_mul, Bool.and_true, Bool.false_eq_true,
      ↓reduceIte, Bool.and_false, intSign_true, Int.reduceNeg, neg_mul, add_neg_cancel, zero_mul]
  ring

theorem zero_eq_cons (k : ℕ) : (0#(k + 1)) = BitVec.cons false 0#k := by
  rw [← BitVec.cons_msb_setWidth (0#(k + 1))]
  simp

/-- The character sum is `2^k` at the zero frequency and `0` elsewhere. -/
theorem parSum_eq : ∀ (k : ℕ) (a : BitVec k), parSum k a = if a = 0#k then 2 ^ k else 0
  | 0, a => by
    simp [parSum, parity, Fintype.sum_subsingleton _ (0#0), Subsingleton.elim a 0#0]
  | k + 1, a => by
    obtain ⟨A, a', rfl⟩ : ∃ A a', a = BitVec.cons A a' :=
      ⟨a.msb, a.setWidth k, (BitVec.cons_msb_setWidth a).symm⟩
    rw [parSum_cons, parSum_eq k]
    simp only [cons_eq_zero_iff]
    cases A <;> by_cases h : a' = 0#k <;> simp only [Bool.false_eq_true, ↓reduceIte, h, and_self,
        pow_succ, mul_zero, and_false, zero_mul, Bool.true_eq_false, and_true]
    ring

/-- One doubling of the transform. -/
theorem signWalsh_cons (k : ℕ) (A B : Bool) (a b : BitVec k) :
    signWalsh (k + 1) (BitVec.cons A a) (BitVec.cons B b) =
      signWalsh k a b + intSign A * (2 * parSum k a - signWalsh k a b) +
        intSign B * signWalsh k b a -
          intSign A * intSign B * (2 * parSum k a - signWalsh k b a) := by
  have hW : signWalsh k b a = ∑ p : BitVec k, ∑ q : BitVec k,
      intSign (negSign k q p) * intSign (parity k a p) * intSign (parity k b q) := by
    rw [signWalsh, Finset.sum_comm]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
  have hP : parSum k a = ∑ p : BitVec k, ∑ q : BitVec k,
      (if q = 0#k then intSign (parity k a p) else 0) := by
    simp [parSum]
  have hpt : ∀ p q : BitVec k,
      intSign (negSign (k + 1) (BitVec.cons false p) (BitVec.cons false q)) *
            intSign (parity (k + 1) (BitVec.cons A a) (BitVec.cons false p)) *
            intSign (parity (k + 1) (BitVec.cons B b) (BitVec.cons false q)) +
          intSign (negSign (k + 1) (BitVec.cons false p) (BitVec.cons true q)) *
            intSign (parity (k + 1) (BitVec.cons A a) (BitVec.cons false p)) *
            intSign (parity (k + 1) (BitVec.cons B b) (BitVec.cons true q)) +
          (intSign (negSign (k + 1) (BitVec.cons true p) (BitVec.cons false q)) *
            intSign (parity (k + 1) (BitVec.cons A a) (BitVec.cons true p)) *
            intSign (parity (k + 1) (BitVec.cons B b) (BitVec.cons false q)) +
          intSign (negSign (k + 1) (BitVec.cons true p) (BitVec.cons true q)) *
            intSign (parity (k + 1) (BitVec.cons A a) (BitVec.cons true p)) *
            intSign (parity (k + 1) (BitVec.cons B b) (BitVec.cons true q))) =
        intSign (negSign k p q) * intSign (parity k a p) * intSign (parity k b q) +
          intSign A * (2 * (if q = 0#k then intSign (parity k a p) else 0) -
            intSign (negSign k p q) * intSign (parity k a p) * intSign (parity k b q)) +
          intSign B * (intSign (negSign k q p) * intSign (parity k a p) * intSign (parity k b q)) -
          intSign A * intSign B * (2 * (if q = 0#k then intSign (parity k a p) else 0) -
            intSign (negSign k q p) * intSign (parity k a p) * intSign (parity k b q)) := by
    intro p q
    simp only [negSign_cons, parity_cons, intSign_xor, negSign_swap_xor k p q]
    by_cases hq : q = 0#k
    · subst hq
      simp only [negSign_zero_right, intSign_false, ne_eq, not_true_eq_false, decide_false,
          bne_self_eq_false, Bool.and_self, mul_one, false_and, and_false, Bool.and_false, one_mul,
          parity_zero_right, Bool.bne_true, Bool.not_false, Bool.and_true, intSign_true,
          Int.reduceNeg, mul_neg, neg_mul, ↓reduceIte]
      ring
    · simp only [ne_eq, hq, not_false_eq_true, decide_true, Bool.bne_false, Bool.and_true,
        intSign_false, mul_one, true_and, Bool.decide_and, decide_not, Bool.false_and,
        Bool.and_false, one_mul, bne_self_eq_false, Bool.and_self, Bool.true_and, intSign_true,
        Int.reduceNeg, mul_neg, neg_mul, ↓reduceIte, mul_zero, zero_sub, sub_neg_eq_add]
      ring
  rw [hW, hP]
  simp only [signWalsh]
  simp_rw [sum_bitVec_cons_split]
  simp only [← sum_add_distrib]
  refine (sum_congr rfl fun p _ => sum_congr rfl fun q _ => hpt p q).trans ?_
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]

private theorem two_mul_pm {k : ℕ} {x : ℤ} (hx : x = 2 ^ k ∨ x = -2 ^ k) :
    (2 * x = 2 ^ (k + 1) ∨ 2 * x = -2 ^ (k + 1)) ∧
      (-2 * x = 2 ^ (k + 1) ∨ -2 * x = -2 ^ (k + 1)) := by
  rw [pow_succ]
  rcases hx with rfl | rfl
  · exact ⟨Or.inl (by ring), Or.inr (by ring)⟩
  · exact ⟨Or.inr (by ring), Or.inl (by ring)⟩

/-- The transform is `2^k` along both axes and `± 2^k` everywhere. -/
theorem signWalsh_values : ∀ k : ℕ,
    (∀ b, signWalsh k 0#k b = 2 ^ k) ∧ (∀ b, signWalsh k b 0#k = 2 ^ k) ∧
      ∀ a b, signWalsh k a b = 2 ^ k ∨ signWalsh k a b = -2 ^ k
  | 0 => by
    have h : ∀ a b : BitVec 0, signWalsh 0 a b = 1 := fun a b => by
      simp [signWalsh, negSign, parity, Fintype.sum_subsingleton _ (0#0)]
    exact ⟨fun b => by simp [h], fun b => by simp [h], fun a b => Or.inl (by simp [h])⟩
  | k + 1 => by
    obtain ⟨h0l, h0r, hpm⟩ := signWalsh_values k
    have split : ∀ x : BitVec (k + 1), ∃ X x', x = BitVec.cons X x' :=
      fun x => ⟨x.msb, x.setWidth k, (BitVec.cons_msb_setWidth x).symm⟩
    refine ⟨fun b' => ?_, fun a' => ?_, fun a' b' => ?_⟩
    · obtain ⟨B, b, rfl⟩ := split b'
      rw [zero_eq_cons, signWalsh_cons, parSum_eq, h0l, h0r, pow_succ]
      simp only [↓reduceIte]
      cases B <;> simp only [intSign_false, one_mul, add_sub_cancel, mul_one, add_sub_sub_cancel,
          intSign_true, Int.reduceNeg, neg_mul, mul_neg, neg_sub] <;> ring
    · obtain ⟨A, a, rfl⟩ := split a'
      rw [zero_eq_cons, signWalsh_cons, h0l, h0r, pow_succ]
      cases A <;> simp only [intSign_false, one_mul, add_sub_cancel, mul_one, add_sub_sub_cancel,
          intSign_true, Int.reduceNeg, neg_mul, neg_sub] <;> ring
    · obtain ⟨A, a, rfl⟩ := split a'
      obtain ⟨B, b, rfl⟩ := split b'
      rw [signWalsh_cons, parSum_eq]
      by_cases ha : a = 0#k
      · subst ha
        rw [h0l, h0r, pow_succ]
        simp only [↓reduceIte]
        cases A <;> cases B <;> simp only [intSign_false, one_mul, add_sub_cancel, mul_one,
            add_sub_sub_cancel, intSign_true, Int.reduceNeg, neg_mul, mul_neg, neg_sub,
            add_neg_cancel_comm, neg_neg]
        · left; ring
        · left; ring
        · left; ring
        · right; ring
      · simp only [ha, ↓reduceIte]
        cases A <;> cases B <;> simp only [intSign_false, mul_zero, zero_sub, mul_neg, one_mul,
            add_neg_cancel, zero_add, mul_one, sub_neg_eq_add, intSign_true, Int.reduceNeg, neg_mul,
            neg_neg, add_sub_cancel_right, neg_add_cancel_right]
        · have := (two_mul_pm (hpm b a)).1
          convert this using 2 <;> ring
        · have := (two_mul_pm (hpm b a)).2
          convert this using 2 <;> ring
        · have := (two_mul_pm (hpm a b)).1
          convert this using 2 <;> ring
        · have := (two_mul_pm (hpm a b)).1
          convert this using 2 <;> ring

/-- The dual of the bent sign table through one doubling, off the axis `x = 0`: the character
sum vanishes, and the transform is twice the order-`k` transform at `(x, y)` when the top bit
`A` is set, or `2 · intSign B` times it at the exchanged `(y, x)` otherwise. -/
theorem signWalsh_cons_of_ne (k : ℕ) (A B : Bool) (x y : BitVec k) (hx : x ≠ 0#k) :
    signWalsh (k + 1) (BitVec.cons A x) (BitVec.cons B y) =
      if A then 2 * signWalsh k x y else 2 * intSign B * signWalsh k y x := by
  rw [signWalsh_cons, parSum_eq]
  cases A <;> cases B <;>
    simp only [hx, ↓reduceIte, intSign_false, intSign_true, Bool.false_eq_true] <;> ring

/-- On the axis `x = 0` the transform through one doubling is `2^(k+1)` with the sign of
`A && B`. -/
theorem signWalsh_cons_zero (k : ℕ) (A B : Bool) (y : BitVec k) :
    signWalsh (k + 1) (BitVec.cons A 0#k) (BitVec.cons B y) = 2 ^ (k + 1) * intSign (A && B) := by
  obtain ⟨h0l, h0r, -⟩ := signWalsh_values k
  rw [signWalsh_cons, parSum_eq, h0l, h0r]
  cases A <;> cases B <;>
    simp only [↓reduceIte, intSign_false, intSign_true, Bool.and_self, Bool.and_false,
      Bool.and_true] <;> ring

/-- Bentness: every coefficient of the transform has square `4^k`. -/
theorem signWalsh_sq (k : ℕ) (a b : BitVec k) : signWalsh k a b ^ 2 = 4 ^ k := by
  have h4 : (4 : ℤ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  rcases (signWalsh_values k).2.2 a b with h | h <;> rw [h, h4] <;> ring

/-- The parity is additive in its frequency. -/
theorem parity_xor_left : ∀ (k : ℕ) (a b p : BitVec k),
    parity k (a ^^^ b) p = (parity k a p ^^ parity k b p)
  | 0, _, _, _ => rfl
  | k + 1, a, b, p => by
    obtain ⟨A, a', rfl⟩ : ∃ A a', a = BitVec.cons A a' :=
      ⟨a.msb, a.setWidth k, (BitVec.cons_msb_setWidth a).symm⟩
    obtain ⟨B, b', rfl⟩ : ∃ B b', b = BitVec.cons B b' :=
      ⟨b.msb, b.setWidth k, (BitVec.cons_msb_setWidth b).symm⟩
    obtain ⟨P, p', rfl⟩ : ∃ P p', p = BitVec.cons P p' :=
      ⟨p.msb, p.setWidth k, (BitVec.cons_msb_setWidth p).symm⟩
    rw [BitVec.cons_xor_cons, parity_cons, parity_cons, parity_cons, parity_xor_left k]
    generalize parity k a' p' = x
    generalize parity k b' p' = y
    cases A <;> cases B <;> cases P <;> cases x <;> cases y <;> rfl

/-- The parity is additive in its index. -/
theorem parity_xor_right : ∀ (k : ℕ) (a p q : BitVec k),
    parity k a (p ^^^ q) = (parity k a p ^^ parity k a q)
  | 0, _, _, _ => rfl
  | k + 1, a, p, q => by
    obtain ⟨A, a', rfl⟩ : ∃ A a', a = BitVec.cons A a' :=
      ⟨a.msb, a.setWidth k, (BitVec.cons_msb_setWidth a).symm⟩
    obtain ⟨P, p', rfl⟩ : ∃ P p', p = BitVec.cons P p' :=
      ⟨p.msb, p.setWidth k, (BitVec.cons_msb_setWidth p).symm⟩
    obtain ⟨Q, q', rfl⟩ : ∃ Q q', q = BitVec.cons Q q' :=
      ⟨q.msb, q.setWidth k, (BitVec.cons_msb_setWidth q).symm⟩
    rw [BitVec.cons_xor_cons, parity_cons, parity_cons, parity_cons, parity_xor_right k]
    generalize parity k a' p' = x
    generalize parity k a' q' = y
    cases A <;> cases P <;> cases Q <;> cases x <;> cases y <;> rfl

theorem intSign_mul_self (x : Bool) : intSign x * intSign x = 1 := by
  cases x <;> rfl

/-- The Walsh transform of the translate table `S k r p = sign k p (r ^^^ p)`, row `r` and
column `p`, at the frequency `(a, b)`. -/
def shiftWalsh (k : ℕ) (a b : BitVec k) : ℤ :=
  ∑ r : BitVec k, ∑ p : BitVec k,
    intSign (negSign k p (r ^^^ p)) * intSign (parity k a r) * intSign (parity k b p)

/-- The substitution `q = r ^^^ p` carries the translate table's transform to the sign table's,
taken at the frequency `(a ^^^ b, a)`. -/
theorem shiftWalsh_eq (k : ℕ) (a b : BitVec k) : shiftWalsh k a b = signWalsh k (a ^^^ b) a := by
  unfold shiftWalsh signWalsh
  rw [Finset.sum_comm]
  refine sum_congr rfl fun p _ => ?_
  have hinv : Function.Involutive (fun q : BitVec k => p ^^^ q) := fun q => by
    change p ^^^ (p ^^^ q) = q
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  refine Fintype.sum_bijective (fun r => p ^^^ r) hinv.bijective _ _ fun r => ?_
  rw [BitVec.xor_comm r p, parity_xor_left, parity_xor_right, intSign_xor, intSign_xor]
  linear_combination (-(intSign (negSign k p (p ^^^ r)) * intSign (parity k a r) *
    intSign (parity k b p))) * intSign_mul_self (parity k a p)

/-- The translate table is bent: its transform squares to `4^k` at every frequency. -/
theorem shiftWalsh_sq (k : ℕ) (a b : BitVec k) : shiftWalsh k a b ^ 2 = 4 ^ k := by
  rw [shiftWalsh_eq]
  exact signWalsh_sq k _ _

/-- The sum of the signs along the translate `q = r ^^^ p`. -/
def rowSum (k : ℕ) (r : BitVec k) : ℤ := ∑ p : BitVec k, sign k p (r ^^^ p)

/-- The diagonal row: `1` once and `-1` at each of the other `2^k - 1` units. -/
theorem rowSum_zero (k : ℕ) : rowSum k 0#k = 2 - 2 ^ k := by
  have hcard : ∑ _p : BitVec k, (1 : ℤ) = 2 ^ k := by
    simp [card_bitVec]
  have hpt : ∀ p : BitVec k, sign k p (0#k ^^^ p) = 2 * (if p = 0#k then 1 else 0) - 1 := by
    intro p
    rw [BitVec.zero_xor, sign_eq_intSign, negSign_self_eq]
    by_cases h : p = 0#k <;> simp [h]
  simp only [rowSum, hpt, sum_sub_distrib, ← mul_sum, hcard]
  simp

/-- An off-diagonal row: the anticommuting pairs cancel and the two unit factors leave `2`. -/
theorem rowSum_of_ne (k : ℕ) (r : BitVec k) (hr : r ≠ 0#k) : rowSum k r = 2 := by
  have hinv : ∀ p : BitVec k, r ^^^ (r ^^^ p) = p := fun p => by
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  have hzero : ∀ p : BitVec k, r ^^^ p = 0#k ↔ p = r := fun p => by
    constructor
    · intro h
      rw [← hinv p, h, BitVec.xor_zero]
    · rintro rfl
      exact BitVec.xor_self
  let f : BitVec k → ℤ := fun p =>
    sign k p (r ^^^ p) - (if p = 0#k then 1 else 0) - (if p = r then 1 else 0)
  have hf : ∑ p, f p = 0 := by
    refine sum_involution (fun p _ => r ^^^ p) (fun p _ => ?_) (fun p _ _ => ?_)
      (fun p _ => mem_univ _) (fun p _ => hinv p)
    · simp only [f, hinv, sign_eq_intSign]
      by_cases h0 : p = 0#k
      · subst h0
        simp [hr, Ne.symm hr, negSign_zero_left, negSign_zero_right, BitVec.xor_zero]
      by_cases hpr : p = r
      · subst hpr
        simp [hr, Ne.symm hr, negSign_zero_left, negSign_zero_right]
      have hx0 : r ^^^ p ≠ 0#k := fun h => hpr ((hzero p).1 h)
      have hxr : r ^^^ p ≠ r := fun h => h0 (by rw [← hinv p, h, BitVec.xor_self])
      have hne : p ≠ r ^^^ p := fun h => hr (by
        have e : (r ^^^ p) ^^^ p = r := by
          rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
        rw [← h, BitVec.xor_self] at e
        exact e.symm)
      rw [negSign_swap k p (r ^^^ p) h0 hx0 hne]
      simp only [h0, ↓reduceIte, sub_zero, hpr, hx0, hxr]
      cases negSign k p (r ^^^ p) <;> simp
    · intro h
      apply hr
      have e : (r ^^^ p) ^^^ p = r := by
        rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
      rw [h, BitVec.xor_self] at e
      exact e.symm
  have hs : rowSum k r = ∑ p, f p + ∑ p : BitVec k, ((if p = 0#k then 1 else 0) +
      (if p = r then 1 else 0) : ℤ) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun p _ => by simp only [f]; ring
  rw [hs, hf, sum_add_distrib]
  simp

/-- The absolute row sums add up to `3 · 2^k - 4` for `k ≥ 1`. -/
theorem sum_abs_rowSum (k : ℕ) (hk : 1 ≤ k) : ∑ r : BitVec k, |rowSum k r| = 3 * 2 ^ k - 4 := by
  have h2 : (2 : ℤ) ≤ 2 ^ k := by
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hpt : ∀ r : BitVec k, |rowSum k r| = 2 + (if r = 0#k then 2 ^ k - 4 else 0) := by
    intro r
    by_cases h : r = 0#k
    · subst h
      rw [rowSum_zero, abs_of_nonpos (by linarith)]
      simp only [↓reduceIte]
      ring
    · simp [h, rowSum_of_ne k r h]
  simp only [hpt, sum_add_distrib]
  simp only [sum_const, card_univ, card_bitVec, Int.nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      sum_ite_eq', mem_univ, ↓reduceIte]
  ring

/-- The mean basis associator sign. Over the `n^3` ordered basis triples at order `k + 1`, with
`n = 2^(k+1)`, the signs `(-1)^(assocPhase)` add up to `28 n - 48`, so their mean is
`(28 n - 48) / n^3`, which is `(7 · 2^(m-2) - 3) / 2^(3m-4)` with `m = k + 1` doublings. -/
theorem sum_intSign_assocPhase (k : ℕ) :
    ∑ t : BitVec (k + 1) × BitVec (k + 1) × BitVec (k + 1),
      intSign (assocPhase t.1 t.2.1 t.2.2) = 28 * 2 ^ (k + 1) - 48 := by
  have hb : ∀ b : Bool, intSign b = 1 - 2 * (if b = true then 1 else 0) := by
    intro b
    cases b <;> rfl
  have hcard : (Fintype.card (BitVec (k + 1) × BitVec (k + 1) × BitVec (k + 1)) : ℤ) =
      (2 ^ (k + 1)) ^ 3 := by
    rw [Fintype.card_prod, Fintype.card_prod, card_bitVec]
    push_cast
    ring
  simp only [hb, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
  linear_combination (-1 : ℤ) * card_assocPhase_true k

end Tower

end CayleyDickson
