/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.TowerModule

/-!
# The quadratic law of a sign table on `(Z/2)^n`

A sign table is a function `s : BitVec n → BitVec n → R` into a commutative ring. It defines the
product of coordinate vectors `BitVec n → R` with `e i * e j = s i j • e (i ^^^ j)`, that is,
`(x * y) w = ∑ i, s i (i ^^^ w) * x i * y (i ^^^ w)`. The hypotheses `IsSignTable s` are
`s 0 j = s i 0 = 1`, `s i i = -1` for `i ≠ 0` and `s i j = -s j i` for distinct nonzero `i`, `j`.
No associativity and no invertibility of `2` is assumed. The product is `SignTable.mul`; the
pointwise product `*` of `BitVec n → R` is a different operation.

Prior source. The three hypotheses make `x ↦ 2 x₀ - x` a scalar involution, and Flaut and Baias
(arXiv 2403.18645v2, eq. (1.)) derive the quadratic law for every algebra with one. Their
Remark 3(iv) gives the index 2 of a nilpotent for the Cayley-Dickson algebras over `ℤ_p` with every
parameter `-1`; the argument uses the law and the multiplicativity of `N` on the powers of `x`, and
it carries over to every table.

## Main results

* `SignTable.mul_self`: `x x = (2 x₀) x - N(x) 1` with `N x = ∑ i, x i ^ 2`.
* `SignTable.lpow_eq_rpow`: the left powers and the right powers of `x` agree, and both lie in the
  span of `1` and `x` (`SignTable.exists_pow_eq`).
* `SignTable.mul_self_eq_zero_of_lpow_eq_zero`, `SignTable.mul_self_eq_zero_of_rpow_eq_zero`: over a
  field of any characteristic a vanishing left or right power of `x` forces `x x = 0`; iterated
  squares are in `SignTableCounts`, and other bracketings of a power are not stated.
* `SignTable.flipped_mul_self_ne`: the quaternion table with the entry at `(1, 2)` negated keeps
  every hypothesis but anticommutation and breaks the quadratic law.
* `SignTable.isSignTable_towerSign`, `SignTable.repr_mul`: the sign of `CayleyDickson.Tower` is a
  sign table, and its product is the tower product in the basis `Tower.basis`.
-/

@[expose] public section

namespace CayleyDickson

namespace SignTable

section Ring

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The hypotheses on a sign table: `e 0` is a two-sided unit, each other basis vector squares to
`-e 0`, and distinct such vectors anticommute. -/
structure IsSignTable (s : BitVec n → BitVec n → R) : Prop where
  zero_left : ∀ j, s 0#n j = 1
  zero_right : ∀ i, s i 0#n = 1
  self : ∀ i, i ≠ 0#n → s i i = -1
  anticomm : ∀ i j, i ≠ 0#n → j ≠ 0#n → i ≠ j → s i j = -s j i

/-- The product of coordinate vectors given by the table `s`. -/
def mul (s : BitVec n → BitVec n → R) (x y : BitVec n → R) : BitVec n → R :=
  fun w => ∑ i, s i (i ^^^ w) * x i * y (i ^^^ w)

/-- The basis vector of index `0`. -/
def one : BitVec n → R := Pi.single 0#n 1

/-- The sum of the squares of the coordinates. -/
def normSq (x : BitVec n → R) : R := ∑ i, x i ^ 2

theorem xor_xor_self_right (i w : BitVec n) : i ^^^ w ^^^ w = i := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem xor_eq_zero_iff (i w : BitVec n) : i ^^^ w = 0#n ↔ i = w := by
  constructor
  · intro h
    rw [← xor_xor_self_right i w, h, BitVec.zero_xor]
  · rintro rfl
    exact BitVec.xor_self

variable (s : BitVec n → BitVec n → R)

theorem mul_add (x y z : BitVec n → R) : mul s x (y + z) = mul s x y + mul s x z := by
  funext w
  simp only [mul, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem add_mul (x y z : BitVec n → R) : mul s (x + y) z = mul s x z + mul s y z := by
  funext w
  simp only [mul, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem mul_smul (r : R) (x y : BitVec n → R) : mul s x (r • y) = r • mul s x y := by
  funext w
  simp only [mul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem smul_mul (r : R) (x y : BitVec n → R) : mul s (r • x) y = r • mul s x y := by
  funext w
  simp only [mul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

variable {s}

theorem one_mul (h : IsSignTable s) (x : BitVec n → R) : mul s one x = x := by
  funext w
  rw [mul, Finset.sum_eq_single 0#n]
  · simp [one, h.zero_left]
  · intro i _ hi
    simp [one, hi]
  · simp

theorem mul_one (h : IsSignTable s) (x : BitVec n → R) : mul s x one = x := by
  funext w
  rw [mul, Finset.sum_eq_single w]
  · simp [one, h.zero_right]
  · intro i _ hi
    have : i ^^^ w ≠ 0#n := fun e => hi ((xor_eq_zero_iff i w).1 e)
    simp [one, this]
  · simp

/-- The table is read off the product: `e i * e j = s i j • e (i ^^^ j)`. -/
theorem mul_single (s : BitVec n → BitVec n → R) (i j : BitVec n) :
    mul s (Pi.single i 1) (Pi.single j 1) = s i j • Pi.single (i ^^^ j) 1 := by
  funext w
  rw [mul, Finset.sum_eq_single i]
  · by_cases hw : w = i ^^^ j
    · subst hw
      have : i ^^^ (i ^^^ j) = j := by
        rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
      simp [this]
    · have : i ^^^ w ≠ j := fun e => hw (by
        rw [← e, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor])
      simp [this, hw]
  · intro k _ hk
    simp [hk]
  · simp

/-- The quadratic law `x x = (2 x₀) x - N(x) 1` of every sign table. -/
theorem mul_self (h : IsSignTable s) (x : BitVec n → R) :
    mul s x x = (2 * x 0#n) • x - normSq x • one := by
  funext w
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hw : w = 0#n
  · subst hw
    have term : ∀ i, s i (i ^^^ 0#n) * x i * x (i ^^^ 0#n) =
        (if i = 0#n then 2 * x 0#n * x 0#n else 0) - x i ^ 2 := by
      intro i
      rw [BitVec.xor_zero]
      split_ifs with hi
      · subst hi
        rw [h.zero_left]; ring
      · rw [h.self i hi]; ring
    simp only [mul, term, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      normSq, one, Pi.single_eq_same, _root_.mul_one]
  · rw [one, Pi.single_eq_of_ne hw, mul_zero, sub_zero]
    let f : BitVec n → R := fun i =>
      s i (i ^^^ w) * x i * x (i ^^^ w) - (if i = 0#n then x 0#n * x w else 0) -
        (if i = w then x 0#n * x w else 0)
    have h0 : f 0#n = 0 := by
      simp only [f, BitVec.zero_xor, h.zero_left, ite_true, ite_eq_right (Ne.symm hw)]
      ring
    have h1 : f w = 0 := by
      simp only [f, BitVec.xor_self, h.zero_right, ite_true, ite_eq_right hw]
      ring
    have hsum : ∑ i, f i = 0 := by
      refine Finset.sum_involution (fun i _ => i ^^^ w) ?_ ?_ (fun _ _ => Finset.mem_univ _)
        (fun i _ => xor_xor_self_right i w)
      · intro i _
        by_cases hi0 : i = 0#n
        · subst hi0
          rw [BitVec.zero_xor, h0, h1, add_zero]
        by_cases hiw : i = w
        · subst hiw
          rw [BitVec.xor_self, h0, h1, add_zero]
        have hj0 : i ^^^ w ≠ 0#n := fun e => hiw ((xor_eq_zero_iff i w).1 e)
        have hjw : i ^^^ w ≠ w := fun e => hi0 (by
          rw [← xor_xor_self_right i w, e, BitVec.xor_self])
        have hij : i ≠ i ^^^ w := fun e => hw (by
          have := congrArg (i ^^^ ·) e
          simpa [← BitVec.xor_assoc] using this.symm)
        simp only [f, ite_eq_right hi0, ite_eq_right hiw, ite_eq_right hj0, ite_eq_right hjw,
          sub_zero, xor_xor_self_right]
        rw [h.anticomm i (i ^^^ w) hi0 hj0 hij]
        ring
      · intro i _ _ e
        apply hw
        have := congrArg (i ^^^ ·) e
        simpa [← BitVec.xor_assoc] using this
    simp only [f, Finset.sum_sub_distrib,
      sub_sub, sub_eq_zero] at hsum
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
    rw [mul, hsum]
    ring

/-- The left powers: `x ^ (k + 1) = x (x ^ k)`. -/
def lpow (s : BitVec n → BitVec n → R) (x : BitVec n → R) : ℕ → BitVec n → R
  | 0 => one
  | k + 1 => mul s x (lpow s x k)

/-- The right powers: `x ^ (k + 1) = (x ^ k) x`. -/
def rpow (s : BitVec n → BitVec n → R) (x : BitVec n → R) : ℕ → BitVec n → R
  | 0 => one
  | k + 1 => mul s (rpow s x k) x

theorem mul_span (h : IsSignTable s) (x : BitVec n → R) (a b : R) :
    mul s x (a • one + b • x) = (-(normSq x) * b) • one + (a + 2 * x 0#n * b) • x := by
  rw [mul_add, mul_smul, mul_smul, mul_one h, mul_self h]
  module

theorem span_mul (h : IsSignTable s) (x : BitVec n → R) (a b : R) :
    mul s (a • one + b • x) x = (-(normSq x) * b) • one + (a + 2 * x 0#n * b) • x := by
  rw [add_mul, smul_mul, smul_mul, one_mul h, mul_self h]
  module

/-- Each power lies in the span of `1` and `x`, with one pair of coefficients for the left power and
the right power. -/
theorem exists_pow_eq (h : IsSignTable s) (x : BitVec n → R) (k : ℕ) :
    ∃ a b : R, lpow s x k = a • one + b • x ∧ rpow s x k = a • one + b • x := by
  induction k with
  | zero => exact ⟨1, 0, by simp [lpow], by simp [rpow]⟩
  | succ k ih =>
    obtain ⟨a, b, hl, hr⟩ := ih
    refine ⟨-(normSq x) * b, a + 2 * x 0#n * b, ?_, ?_⟩
    · rw [lpow, hl, mul_span h]
    · rw [rpow, hr, span_mul h]

theorem lpow_eq_rpow (h : IsSignTable s) (x : BitVec n → R) (k : ℕ) :
    lpow s x k = rpow s x k := by
  obtain ⟨a, b, hl, hr⟩ := exists_pow_eq h x k
  rw [hl, hr]

end Ring

section Field

variable {F : Type*} [Field F] {n : ℕ} {s : BitVec n → BitVec n → F}

/-- Over a field of any characteristic, a vanishing left power of `x` forces `x x = 0`. The
exponent is positive, since the power of exponent `0` is `1 ≠ 0`. -/
theorem mul_self_eq_zero_of_lpow_eq_zero (h : IsSignTable s) (x : BitVec n → F) (k : ℕ)
    (hk : lpow s x k = 0) : mul s x x = 0 := by
  have hone : (one : BitVec n → F) ≠ 0 := fun e => by
    have := congrFun e 0#n
    simp [one] at this
  by_cases hx : ∃ c : F, x = c • one
  · obtain ⟨c, rfl⟩ := hx
    have hpow : ∀ m, lpow s (c • one) m = c ^ m • one := by
      intro m
      induction m with
      | zero => simp [lpow]
      | succ m ih => rw [lpow, ih, smul_mul, mul_smul, one_mul h, smul_smul, pow_succ']
    rw [hpow] at hk
    have hc : c = 0 := eq_zero_of_pow_eq_zero ((smul_eq_zero.1 hk).resolve_right hone)
    rw [hc, zero_smul]
    simpa using smul_mul s (0 : F) 0 0
  have hx0 : x ≠ 0 := fun e => hx ⟨0, by rw [e, zero_smul]⟩
  have indep : ∀ a b : F, a • one + b • x = 0 → a = 0 ∧ b = 0 := by
    intro a b e
    have hb : b = 0 := by
      by_contra hb
      refine hx ⟨b⁻¹ * -a, ?_⟩
      rw [← _root_.smul_smul, neg_smul, ← eq_neg_of_add_eq_zero_right e, inv_smul_smul₀ hb]
    rw [hb, zero_smul, add_zero] at e
    exact ⟨(smul_eq_zero.1 e).resolve_right hone, hb⟩
  have hN : normSq x = 0 := by
    by_contra hN
    have never : ∀ m, lpow s x m ≠ 0 := by
      intro m
      induction m with
      | zero => exact hone
      | succ m ih =>
        intro e
        obtain ⟨a, b, hl, -⟩ := exists_pow_eq h x m
        rw [lpow, hl, mul_span h] at e
        obtain ⟨e1, e2⟩ := indep _ _ e
        have hb : b = 0 := (mul_eq_zero.1 e1).resolve_left (neg_ne_zero.2 hN)
        rw [hb, mul_zero, add_zero] at e2
        exact ih (by rw [hl, e2, hb, zero_smul, zero_smul, add_zero])
    exact never k hk
  have hsq : mul s x x = (2 * x 0#n) • x := by
    rw [mul_self h, hN, zero_smul, sub_zero]
  cases k with
  | zero => exact absurd hk hone
  | succ m =>
    have hpow : ∀ j, lpow s x (j + 1) = (2 * x 0#n) ^ j • x := by
      intro j
      induction j with
      | zero => rw [lpow, lpow, mul_one h, pow_zero, one_smul]
      | succ j ih => rw [lpow, ih, mul_smul, hsq, _root_.smul_smul, ← pow_succ]
    rw [hpow] at hk
    have ht : 2 * x 0#n = 0 := eq_zero_of_pow_eq_zero ((smul_eq_zero.1 hk).resolve_right hx0)
    rw [hsq, ht, zero_smul]

/-- The same statement for the right powers. -/
theorem mul_self_eq_zero_of_rpow_eq_zero (h : IsSignTable s) (x : BitVec n → F) (k : ℕ)
    (hk : rpow s x k = 0) : mul s x x = 0 :=
  mul_self_eq_zero_of_lpow_eq_zero h x k (by rw [lpow_eq_rpow h, hk])

end Field

section Tower

variable (R : Type*) [CommRing R]

/-- The sign of `CayleyDickson.Tower` is a sign table over every commutative ring. -/
theorem isSignTable_towerSign (n : ℕ) :
    IsSignTable (fun i j : BitVec n => (Tower.sign n i j : R)) where
  zero_left j := by simp [Tower.sign, Tower.negSign_zero_left]
  zero_right i := by simp [Tower.sign, Tower.negSign_zero_right]
  self i hi := by simp [Tower.sign, Tower.negSign_self n i hi]
  anticomm i j hi hj hij := by
    simp only [Tower.sign, Tower.negSign_swap n i j hi hj hij]
    cases Tower.negSign n i j <;> simp

variable {R} [StarRing R] [TrivialStar R]

/-- In the basis `Tower.basis`, the product of `Tower R n` is the product of the table
`Tower.sign n`. -/
theorem repr_mul (n : ℕ) (x y : Tower R n) :
    ⇑((Tower.basis R n).repr (x * y)) =
      mul (fun i j : BitVec n => (Tower.sign n i j : R)) ⇑((Tower.basis R n).repr x)
        ⇑((Tower.basis R n).repr y) := by
  funext w
  conv_lhs => rw [← (Tower.basis R n).sum_repr x]
  simp only [Finset.sum_mul, Tower.smul_mul_assoc', Tower.basis_apply, map_sum, map_smul,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Tower.repr_e_mul, mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold Tower.sign
  split_ifs <;> push_cast <;> ring

end Tower

section Control

/-- The quaternion table of `Tower.sign 2` with the one entry at `(1, 2)` negated. -/
def flipped (i j : BitVec 2) : ℤ :=
  if i = 1#2 ∧ j = 2#2 then -Tower.sign 2 i j else Tower.sign 2 i j

/-- The negated table keeps the unit and square hypotheses, and at `x = e 1 + e 2` it breaks the
quadratic law: the coordinate of `x x` at `3` is nonzero. The table has 16 entries. -/
theorem flipped_mul_self_ne :
    (∀ j, flipped 0#2 j = 1) ∧ (∀ i, flipped i 0#2 = 1) ∧ (∀ i, i ≠ 0#2 → flipped i i = -1) ∧
      mul flipped (Pi.single 1#2 1 + Pi.single 2#2 1) (Pi.single 1#2 1 + Pi.single 2#2 1) ≠
        (2 * (Pi.single 1#2 1 + Pi.single 2#2 1 : BitVec 2 → ℤ) 0#2) •
            (Pi.single 1#2 1 + Pi.single 2#2 1) -
          normSq (Pi.single 1#2 1 + Pi.single 2#2 1 : BitVec 2 → ℤ) • one := by
  refine ⟨by decide, by decide, by decide, fun e => ?_⟩
  exact absurd (congrFun e 3#2) (by decide)

/-- The negated table is not a sign table. -/
theorem not_isSignTable_flipped : ¬ IsSignTable flipped := fun h =>
  flipped_mul_self_ne.2.2.2 (mul_self h _)

end Control

end SignTable

end CayleyDickson
