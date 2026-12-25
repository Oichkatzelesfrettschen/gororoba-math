/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.DoublingUnit
public import GororobaMath.CayleyDickson.NewestLiftOperator
public import GororobaMath.CayleyDickson.ScalarMutation
public import GororobaMath.CayleyDickson.StiefelEveryDimension
public import GororobaMath.CayleyDickson.StiefelRealZeroDivisor
public import GororobaMath.CayleyDickson.ZeroDivisors

/-!
# Stiefel elements on at most four coordinates are zero divisors at every level

`Tower R (k + 1)` is the `(k + 1)`-fold Cayley-Dickson double of `R`, and `mk p q` is an element of
the next level. It is a Stiefel element when `p` and `q` are pure, orthogonal and of equal nonzero
norm; the zero-divisor theorems below also hold for `p = q = 0`, which they do not exclude.
`Tower.stiefel_zero_divisor_of_card_le_four` states that a real Stiefel element is a zero divisor
at every level from 4 on when at most four basis indices carry a nonzero coordinate of `p` or
`q`. `Tower.exists_stiefel_invertible_real` of
`GororobaMath.CayleyDickson.StiefelEveryDimension` gives, at every level from 6 on, a Stiefel
element that is no zero divisor. Every annihilator below stands on the right; over the reals
`Tower.mul_eq_zero_rev` makes the same element an annihilator on the left.

Mechanism. Let `i` be the newest unit of the level of `p` and `q`.

* Neither half has a coordinate at `i` (`stiefel_zero_divisor_of_perp`, with no bound on the number
  of coordinates). Then `mk p q` is a sum `A + B` with `A = mk a (i a)` and `B = mk b (-(i b))`,
  where `a` and `b` are orthogonal over the span of `1` and `i`. Both products `A * B` and
  `B * A` vanish, the square of a pure element is minus its norm, and `|B|² A - |A|² B` is the
  annihilator; when `a` or `b` is zero, a summand of the other shape annihilates the remaining one.
  This is the Stiefel case of Theorem 1.5 of Biss, Christensen, Dugger and Isaksen,
  *Large annihilators in Cayley-Dickson algebras II* (math/0702075).
* A half has a coordinate at `i`. Over the complexification `p + ι q = ζ i + u` with `ζ ≠ 0` and
  `u` on three basis elements. A nonzero `x` with `u (u x) = ζ² x`, orthogonal to `u` over the
  span of `1` and `i`, gives `w = ζ x + i (u x)` with `(p + ι q) w = 0`, and `w` gives an
  annihilator of `mk p q`. On the span of the three basis elements `u (u x) - ζ² x` is a multiple
  of one basis element, so `x` solves two linear equations in three unknowns
  (`three_units_square`). When two of the three basis elements differ by `i`, the product of one
  of them and the third is a solution (`Perp.pair_square`).

## Main results

* `Tower.stiefel_zero_divisor_of_perp`: real Stiefel elements orthogonal to the newest unit.
* `Tower.exists_annihilator_of_square`: the annihilator from a solution of `u (u x) = ζ² x`, over
  every field with `2 ≠ 0` and a square root of `-1`.
* `Tower.stiefel_zero_divisor_of_card_le_four`: real Stiefel elements on at most four coordinates.
* `Tower.isLeast_card_stiefel_regular`: five is the least number of basis indices of a real Stiefel
  element that is no zero divisor, at every level from 6 on.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

universe u

section Newest

variable {R : Type u} [CommRing R] [StarRing R] {k : ℕ}

variable (R k) in
/-- The newest doubling unit `(0, 1)` of level `k + 1`. -/
def newest : Tower R (k + 1) := mk 0 1

/-- Orthogonality to `1` and to the newest doubling unit. -/
def Perp (x : Tower R (k + 1)) : Prop := re (k + 1) x = 0 ∧ dot (k + 1) (newest R k) x = 0

theorem newest_mul_newest_mul (z : Tower R (k + 1)) :
    newest R k * (newest R k * z) = -z := unit_mul_unit_mul z

variable [TrivialStar R]

omit [TrivialStar R] in
theorem perp_iff_halves {a b : Tower R k} : Perp (mk a b) ↔ re k a = 0 ∧ re k b = 0 := by
  rw [Perp, re_mk, newest, dot_mk, dot_zero_left, zero_add, dot_comm, dot_one_right]

omit [TrivialStar R] in
theorem re_newest : re (k + 1) (newest R k) = 0 := by
  rw [newest, re_mk, re_zero]

theorem star_newest : star (newest R k) = -newest R k := star_eq_neg_of_re_eq_zero re_newest

/-- Left multiplication by an element orthogonal to `1` and to the newest unit anticommutes with
left multiplication by that unit. -/
theorem Perp.mul_newest_mul {x : Tower R (k + 1)} (hx : Perp x) (z : Tower R (k + 1)) :
    x * (newest R k * z) = -(newest R k * (x * z)) := by
  obtain ⟨a, b, rfl⟩ : ∃ a b : Tower R k, x = mk a b := by
    rcases x with ⟨a, b⟩
    exact ⟨a, b, rfl⟩
  obtain ⟨ha, hb⟩ := perp_iff_halves.1 hx
  exact eq_neg_of_add_eq_zero_right (unit_mul_mul_add_mul_unit_mul a b
    (star_eq_neg_of_re_eq_zero ha) (star_eq_neg_of_re_eq_zero hb) z)

/-- The newest unit moves out of the left factor when the factors are orthogonal over its span. -/
theorem Perp.newest_mul_mul {x y : Tower R (k + 1)} (hx : Perp x) (hy : Perp y)
    (h : dot (k + 1) x y = 0) (h' : dot (k + 1) (newest R k * x) y = 0) :
    newest R k * x * y = -(newest R k * (x * y)) := by
  obtain ⟨a, b, rfl⟩ : ∃ a b : Tower R k, x = mk a b := by
    rcases x with ⟨a, b⟩
    exact ⟨a, b, rfl⟩
  obtain ⟨c, e, rfl⟩ : ∃ c e : Tower R k, y = mk c e := by
    rcases y with ⟨c, e⟩
    exact ⟨c, e, rfl⟩
  obtain ⟨ha, hb⟩ := perp_iff_halves.1 hx
  have key := newest_lift_operator ha hb c e
  rw [newest] at h' ⊢
  have h1 := hy.2
  rw [newest] at h1
  rw [hy.1, h, h', h1] at key
  simp only [zero_smul, add_zero, sub_zero, smul_zero] at key
  exact eq_neg_of_add_eq_zero_left key

theorem dot_newest_mul_left (x y : Tower R (k + 1)) :
    dot (k + 1) (newest R k * x) y = -dot (k + 1) x (newest R k * y) := by
  rw [(dot_mul_adjoint (k + 1) (newest R k) x y).1, star_newest, neg_mul, dot_neg_right]

theorem dot_newest_mul_newest_mul (x y : Tower R (k + 1)) :
    dot (k + 1) (newest R k * x) (newest R k * y) = dot (k + 1) x y := by
  rw [dot_newest_mul_left, newest_mul_newest_mul, dot_neg_right, neg_neg]

theorem re_newest_mul (x : Tower R (k + 1)) :
    re (k + 1) (newest R k * x) = -dot (k + 1) (newest R k) x := by
  rw [← dot_one_right, dot_newest_mul_left, mul_one, dot_comm]

theorem dot_newest_newest_mul (x : Tower R (k + 1)) :
    dot (k + 1) (newest R k) (newest R k * x) = re (k + 1) x := by
  have h := dot_newest_mul_newest_mul (1 : Tower R (k + 1)) x
  rw [mul_one] at h
  rw [h, dot_comm, dot_one_right]

theorem Perp.newest_mul {x : Tower R (k + 1)} (hx : Perp x) : Perp (newest R k * x) :=
  ⟨by rw [re_newest_mul, hx.2, neg_zero], by rw [dot_newest_newest_mul, hx.1]⟩

theorem mul_eq_neg_mul_of_pure {x y : Tower R k} (hx : re k x = 0) (hy : re k y = 0)
    (h : dot k x y = 0) : x * y = -(y * x) := by
  have key := mul_add_mul_of_pure hx hy
  rw [h, mul_zero, zero_smul, neg_zero] at key
  exact eq_neg_of_add_eq_zero_left key

/-- For `a`, `b` orthogonal over the span of `1` and the newest unit `i`, and both orthogonal to
that span, `(i a) (i b) = b a`. -/
theorem Perp.newest_mul_mul_newest_mul {a b : Tower R (k + 1)} (ha : Perp a) (hb : Perp b)
    (h : dot (k + 1) a b = 0) (h' : dot (k + 1) (newest R k * a) b = 0) :
    newest R k * a * (newest R k * b) = b * a := by
  rw [ha.newest_mul_mul hb.newest_mul (by rw [← neg_eq_zero, ← dot_newest_mul_left, h'])
    (by rw [dot_newest_mul_newest_mul, h]), ha.mul_newest_mul, mul_neg, neg_neg,
    newest_mul_newest_mul, mul_eq_neg_mul_of_pure ha.1 hb.1 h, neg_neg]

/-- `(a, i a) (b, -i b) = 0` for `a`, `b` as in `Perp.newest_mul_mul_newest_mul` (Remark 4.2 of
Biss, Christensen, Dugger and Isaksen, math/0702075). -/
theorem Perp.mk_mul_mk_eq_zero {a b : Tower R (k + 1)} (ha : Perp a) (hb : Perp b)
    (h : dot (k + 1) a b = 0) (h' : dot (k + 1) (newest R k * a) b = 0) :
    mk a (newest R k * a) * mk b (-(newest R k * b)) = 0 := by
  have h1 : dot (k + 1) b a = 0 := by rw [dot_comm, h]
  have h2 : dot (k + 1) (newest R k * b) a = 0 := by
    rw [dot_newest_mul_left, dot_comm, h', neg_zero]
  rw [mk_mul_mk, star_neg, star_eq_neg_of_re_eq_zero hb.newest_mul.1,
    star_eq_neg_of_re_eq_zero hb.1, neg_neg, hb.newest_mul_mul_newest_mul ha h1 h2, sub_self,
    neg_mul, mul_neg, hb.newest_mul_mul ha h1 h2, ha.newest_mul_mul hb h h', neg_neg, neg_neg,
    ← mul_add, mul_eq_neg_mul_of_pure ha.1 hb.1 h, add_neg_cancel, mul_zero]
  rfl

/-- The product of `Perp.mk_mul_mk_eq_zero` in the other order. -/
theorem Perp.mk_mul_mk_eq_zero' {a b : Tower R (k + 1)} (ha : Perp a) (hb : Perp b)
    (h : dot (k + 1) a b = 0) (h' : dot (k + 1) (newest R k * a) b = 0) :
    mk b (-(newest R k * b)) * mk a (newest R k * a) = 0 := by
  have h1 : dot (k + 1) b a = 0 := by rw [dot_comm, h]
  have h2 : dot (k + 1) (newest R k * b) a = 0 := by
    rw [dot_newest_mul_left, dot_comm, h', neg_zero]
  rw [mk_mul_mk, star_eq_neg_of_re_eq_zero ha.newest_mul.1, star_eq_neg_of_re_eq_zero ha.1, neg_mul,
    mul_neg, neg_neg, ha.newest_mul_mul_newest_mul hb h h', sub_self, neg_mul, mul_neg, neg_neg,
    hb.newest_mul_mul ha h1 h2, ha.newest_mul_mul hb h h', ← neg_add, ← mul_add,
    mul_eq_neg_mul_of_pure ha.1 hb.1 h, neg_add_cancel, mul_zero, neg_zero]
  rfl

end Newest

section Units

variable {R : Type u} [CommRing R] [StarRing R] [TrivialStar R] {k : ℕ}

omit [TrivialStar R] in
theorem newest_eq_e : newest R k = e R (k + 1) (BitVec.cons true 0#k) := by
  rw [e_succ_of_msb (by simp), BitVec.setWidth_cons, e_zero, newest]

omit [TrivialStar R] in
theorem dot_newest_eq_repr (x : Tower R (k + 1)) :
    dot (k + 1) (newest R k) x = (basis R (k + 1)).repr x (BitVec.cons true 0#k) := by
  rw [newest_eq_e, dot_eq_sum_repr]
  simp [repr_e]

omit [TrivialStar R] in
theorem perp_e {i : BitVec (k + 1)} (h0 : i ≠ 0#(k + 1)) (hs : i ≠ BitVec.cons true 0#k) :
    Perp (e R (k + 1) i) := by
  refine ⟨by rw [re_e, ite_eq_right h0], ?_⟩
  rw [dot_newest_eq_repr, repr_e, ite_eq_right hs]

omit [TrivialStar R] in
/-- A basis element other than `1` applied twice to a basis element negates it. -/
theorem e_mul_e_mul_cancel {k : ℕ} {p : BitVec k} (hp : p ≠ 0#k) (q : BitVec k) :
    e R k p * (e R k p * e R k q) = -e R k q := by
  have h := negSign_xor_right k p q
  rw [e_mul_e k p q]
  cases h1 : negSign k p q <;> rw [h1] at h <;>
    simp [e_mul_e, h, hp]

omit [TrivialStar R] in
theorem exists_smul_e_mul {k : ℕ} (p q r : BitVec k) :
    ∃ t : R, e R k p * (e R k q * e R k r) = t • e R k (p ^^^ (q ^^^ r)) := by
  rw [e_mul_e k q r]
  split_ifs <;> simp only [mul_neg, e_mul_e] <;> split_ifs
  exacts [⟨1, by simp⟩, ⟨-1, by simp⟩, ⟨-1, by simp⟩, ⟨1, by simp⟩]

end Units

section Existence

variable {K : Type u} [Field K]

/-- Two linear equations in three unknowns have a nonzero solution. -/
theorem exists_ne_zero_of_two_equations (a₁ a₂ a₃ b₁ b₂ b₃ : K) :
    ∃ x y z : K, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ x * a₁ + y * a₂ + z * a₃ = 0 ∧
      x * b₁ + y * b₂ + z * b₃ = 0 := by
  obtain ⟨v, hv, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2
    (Matrix.det_eq_zero_of_row_eq_zero (A := !![a₁, a₂, a₃; b₁, b₂, b₃; 0, 0, 0]) 2
      (by intro j; fin_cases j <;> rfl))
  refine ⟨v 0, v 1, v 2, ?_, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    exact hv (by ext j; fin_cases j; exacts [hc.1, hc.2.1, hc.2.2])
  · have h0 := congrFun h 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply, Matrix.of_apply,
      Matrix.cons_val] at h0
    linear_combination h0
  · have h1 := congrFun h 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply, Matrix.of_apply,
      Matrix.cons_val] at h1
    linear_combination h1

variable [StarRing K] [TrivialStar K] {k : ℕ}

omit [TrivialStar K] in
theorem Perp.add {x y : Tower K (k + 1)} (hx : Perp x) (hy : Perp y) : Perp (x + y) :=
  ⟨by rw [re_add, hx.1, hy.1, add_zero], by rw [dot_add_right, hx.2, hy.2, add_zero]⟩

omit [TrivialStar K] in
theorem Perp.smul {x : Tower K (k + 1)} (hx : Perp x) (c : K) : Perp (c • x) :=
  ⟨by rw [re_smul, hx.1, mul_zero], by rw [dot_smul_right, hx.2, mul_zero]⟩

omit [StarRing K] [TrivialStar K] in
theorem smul_e_ne_zero [StarRing K] {i j l : BitVec k} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    {x y z : K} (h : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    x • e K k i + y • e K k j + z • e K k l ≠ 0 := by
  intro h0
  have hc : ∀ b, (basis K k).repr (x • e K k i + y • e K k j + z • e K k l) b = 0 := fun b => by
    rw [h0]; simp
  simp only [_root_.map_add, _root_.map_smul, add_apply, smul_apply, repr_e, smul_eq_mul] at hc
  have h1 := hc i
  have h2 := hc j
  have h3 := hc l
  simp only [hij, hil, hjl, hij.symm, hil.symm, hjl.symm, ↓reduceIte, mul_one, mul_zero, add_zero,
    zero_add] at h1 h2 h3
  tauto

omit [TrivialStar K] in
/-- From level 3 on, two vectors have a common orthogonal element outside the span of `1` and the
newest unit. -/
theorem exists_perp_orthogonal (hk : 2 ≤ k) (v w : Tower K (k + 1)) :
    ∃ x : Tower K (k + 1), x ≠ 0 ∧ Perp x ∧ dot (k + 1) v x = 0 ∧ dot (k + 1) w x = 0 := by
  have h4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hsucc : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
  have hnat : ∀ n, n < 4 → (BitVec.ofNat (k + 1) n).toNat = n := fun n hn => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hne : ∀ m n, m < 4 → n < 4 → m ≠ n → BitVec.ofNat (k + 1) m ≠ BitVec.ofNat (k + 1) n :=
    fun m n hm hn hmn h => hmn (by rw [← hnat m hm, h, hnat n hn])
  have hs : ∀ n, n < 4 → BitVec.ofNat (k + 1) n ≠ BitVec.cons true 0#k := fun n hn h => by
    have h1 := congrArg BitVec.toNat h
    rw [hnat n hn, BitVec.toNat_cons] at h1
    simp only [Bool.toNat_true, BitVec.toNat_ofNat, Nat.zero_mod, Nat.or_zero, Nat.shiftLeft_eq,
      one_mul] at h1
    omega
  have hp : ∀ n, 0 < n → n < 4 → Perp (e K (k + 1) (BitVec.ofNat (k + 1) n)) := fun n h0 hn =>
    perp_e (hne n 0 hn (by norm_num) h0.ne') (hs n hn)
  obtain ⟨x, y, z, h, h1, h2⟩ := exists_ne_zero_of_two_equations
    (dot (k + 1) v (e K (k + 1) (BitVec.ofNat (k + 1) 1)))
    (dot (k + 1) v (e K (k + 1) (BitVec.ofNat (k + 1) 2)))
    (dot (k + 1) v (e K (k + 1) (BitVec.ofNat (k + 1) 3)))
    (dot (k + 1) w (e K (k + 1) (BitVec.ofNat (k + 1) 1)))
    (dot (k + 1) w (e K (k + 1) (BitVec.ofNat (k + 1) 2)))
    (dot (k + 1) w (e K (k + 1) (BitVec.ofNat (k + 1) 3)))
  refine ⟨_, smul_e_ne_zero (hne 1 2 (by norm_num) (by norm_num) (by norm_num))
    (hne 1 3 (by norm_num) (by norm_num) (by norm_num))
    (hne 2 3 (by norm_num) (by norm_num) (by norm_num)) h,
    (((hp 1 (by norm_num) (by norm_num)).smul x).add
      ((hp 2 (by norm_num) (by norm_num)).smul y)).add
      ((hp 3 (by norm_num) (by norm_num)).smul z), ?_, ?_⟩
  · simp only [dot_add_right, dot_smul_right, h1]
  · simp only [dot_add_right, dot_smul_right, h2]

end Existence

/-- Every real Stiefel element whose halves are orthogonal to the newest unit of their level is a
zero divisor, at every level from 4 on (a consequence of Theorem 1.5 of Biss, Christensen, Dugger
and Isaksen, math/0702075). -/
theorem stiefel_zero_divisor_of_perp {k : ℕ} (hk : 2 ≤ k) {p q : Tower ℝ (k + 1)} (hp : Perp p)
    (hq : Perp q) (hpp : dot (k + 1) p p = dot (k + 1) q q) (hpq : dot (k + 1) p q = 0) :
    ∃ x : Tower ℝ (k + 1 + 1), x ≠ 0 ∧ mk p q * x = 0 := by
  let i := newest ℝ k
  let a : Tower ℝ (k + 1) := (1 / 2 : ℝ) • (p + (-1 : ℝ) • (i * q))
  let b : Tower ℝ (k + 1) := (1 / 2 : ℝ) • (p + i * q)
  have ha : Perp a := (hp.add (hq.newest_mul.smul _)).smul _
  have hb : Perp b := (hp.add hq.newest_mul).smul _
  have hiq : dot (k + 1) (i * q) (i * q) = dot (k + 1) q q := dot_newest_mul_newest_mul q q
  have hip : dot (k + 1) (i * p) (i * q) = 0 := (dot_newest_mul_newest_mul p q).trans hpq
  have hab : dot (k + 1) a b = 0 := by
    simp only [a, b, dot_smul_left, dot_smul_right, dot_add_left, dot_add_right, hiq]
    rw [dot_comm _ (i * q) p, hpp]
    ring
  have hia : i * a = (1 / 2 : ℝ) • (i * p + q) := by
    simp only [a, mul_smul_comm', mul_add, i, newest_mul_newest_mul]
    module
  have hab' : dot (k + 1) (i * a) b = 0 := by
    have h1 : dot (k + 1) (i * p) p = 0 := by
      have h := dot_mul_self_right (k + 1) i p
      rw [h, show re (k + 1) i = 0 from re_newest, mul_zero]
    have h2 : dot (k + 1) q (i * q) = 0 := by
      have h := dot_mul_self_right (k + 1) i q
      rw [dot_comm, h, show re (k + 1) i = 0 from re_newest, mul_zero]
    rw [hia]
    simp only [b, dot_smul_left, dot_smul_right, dot_add_left, dot_add_right, h1, h2, hip]
    rw [dot_comm _ q p, hpq]
    ring
  have hy : mk p q = mk a (i * a) + mk b (-(i * b)) := by
    rw [add_mk, mk_inj]
    refine ⟨?_, ?_⟩
    · simp only [a, b]
      module
    · simp only [a, b, mul_smul_comm', mul_add, i, newest_mul_newest_mul]
      module
  have hab0 := ha.mk_mul_mk_eq_zero hb hab hab'
  have hba0 := ha.mk_mul_mk_eq_zero' hb hab hab'
  have hsq : ∀ {v w : Tower ℝ (k + 1)}, Perp v →
      mk v w * mk v w = -(dot (k + 1 + 1) (mk v w) (mk v w) • (1 : Tower ℝ (k + 1 + 1))) := by
    intro v w hv
    have h := (mul_star_eq_dot (k + 1 + 1) (mk v w)).1
    rw [star_eq_neg_of_re_eq_zero (show re (k + 1 + 1) (mk v w) = 0 from hv.1), mul_neg] at h
    rw [← h, neg_neg]
  by_cases ha0 : a = 0
  · obtain ⟨x, hx0, hx, h1, h2⟩ := exists_perp_orthogonal hk b (i * b)
    refine ⟨mk x (i * x), fun h => hx0 (mk_inj.1 h).1, ?_⟩
    rw [hy, ha0, mul_zero, ← zero_eq_mk, zero_add]
    exact hx.mk_mul_mk_eq_zero' hb (by rw [dot_comm, h1])
      (by rw [dot_newest_mul_left, dot_comm, h2, neg_zero])
  by_cases hb0 : b = 0
  · obtain ⟨x, hx0, hx, h1, h2⟩ := exists_perp_orthogonal hk a (i * a)
    refine ⟨mk x (-(i * x)), fun h => hx0 (mk_inj.1 h).1, ?_⟩
    rw [hy, hb0, mul_zero, neg_zero, ← zero_eq_mk, add_zero]
    exact ha.mk_mul_mk_eq_zero hx h1 h2
  · set A := mk a (i * a) with hA
    set B := mk b (-(i * b)) with hB
    have hAA : A * A = -(dot (k + 1 + 1) A A • (1 : Tower ℝ (k + 1 + 1))) := hsq ha
    have hBB : B * B = -(dot (k + 1 + 1) B B • (1 : Tower ℝ (k + 1 + 1))) := hsq hb
    have hA0 : dot (k + 1 + 1) A A ≠ 0 :=
      dot_self_ne_zero mul_self_nonneg fun h => ha0 (mk_inj.1 h).1
    have hB0 : dot (k + 1 + 1) B B ≠ 0 :=
      dot_self_ne_zero mul_self_nonneg fun h => hb0 (mk_inj.1 h).1
    refine ⟨dot (k + 1 + 1) B B • A - dot (k + 1 + 1) A A • B, fun h => ?_, ?_⟩
    · have h1 := congrArg (A * ·) h
      simp only [mul_sub, mul_smul_comm', hAA, hab0, mul_zero, smul_zero, sub_zero, smul_neg,
        smul_smul, neg_eq_zero] at h1
      have h2 := congrArg (re (k + 1 + 1)) h1
      rw [re_smul, re_one, re_zero, mul_one] at h2
      exact mul_ne_zero hB0 hA0 h2
    · rw [hy]
      simp only [add_mul, mul_sub, mul_smul_comm', hAA, hBB, hab0, hba0]
      module

section Kernel

variable {K : Type u} [Field K] [StarRing K] [TrivialStar K]

/-- A pure `w` with `(p + ι q) w = 0` and `⟨q, w⟩ = 0` gives an annihilator of `mk p q`. -/
theorem exists_annihilator_of_kernel (h2 : (2 : K) ≠ 0) {ι : K} (hι : ι * ι = -1) {k : ℕ}
    {p q w : Tower K k} (hp : re k p = 0) (hq : re k q = 0) (hw : re k w = 0)
    (hqw : dot k q w = 0) (hw0 : w ≠ 0) (hz : (p + ι • q) * w = 0) :
    ∃ x : Tower K (k + 1), x ≠ 0 ∧ mk p q * x = 0 := by
  have hι0 : ι ≠ 0 := fun h => by rw [h] at hι; simp at hι
  let s : Tower K k := ι • star w
  have hs : star s = ι • w := by simp only [s, star_smul', star_star]
  have hanti : q * w + w * q = 0 := by
    rw [mul_add_mul_of_pure hq hw, hqw, mul_zero, zero_smul, neg_zero]
  have e1 := phi_mul_mk ι hι hp hq w s
  have e2 := phi_mul_mk (-ι) (by rw [neg_mul_neg, hι]) hp hq w s
  have r1 : w - ι • star s = (2 : K) • w := by
    rw [hs, smul_smul, hι]
    module
  have r2 : w - (-ι) • star s = 0 := by
    rw [hs, smul_smul, neg_mul, hι]
    module
  have r3 : (p + ι • q) * ((2 : K) • w) = 0 := by rw [mul_smul_comm', hz, smul_zero]
  have r4 : q * ((2 : K) • w) + (2 : K) • w * q = 0 := by
    rw [mul_smul_comm', smul_mul_assoc', ← smul_add, hanti, smul_zero]
  rw [r1, r3, r4, smul_zero, sub_zero] at e1
  rw [r2, mul_zero, mul_zero, zero_mul, add_zero, smul_zero, sub_zero] at e2
  set A : Tower K k := p * w - star s * q
  set B : Tower K k := s * p + q * star w
  have hB : (2 * ι) • star B = 0 := by
    rw [show (2 * ι) • star B = (A + ι • star B) - (A + (-ι) • star B) by module, e1, e2, sub_zero]
  have hA : (2 : K) • A = 0 := by
    rw [show (2 : K) • A = (A + ι • star B) + (A + (-ι) • star B) by module, e1, e2, add_zero]
  have hB' : star B = 0 := eq_zero_of_smul_eq_zero (mul_ne_zero h2 hι0) hB
  have hB0 : B = 0 := by
    have h := congrArg star hB'
    rwa [star_star, star_zero] at h
  refine ⟨mk w s, fun h => hw0 (mk_inj.1 h).1, ?_⟩
  rw [mk_mul_mk]
  change mk A B = 0
  rw [eq_zero_of_smul_eq_zero h2 hA, hB0]
  rfl

variable {k : ℕ}

/-- For `z = ζ i + u` with the newest unit `i`, a solution `x` of `u (u x) = ζ² x` orthogonal to
`u` over the span of `1` and `i` gives a nonzero `w` orthogonal to that span with `z w = 0`. -/
theorem exists_kernel_of_square (h2 : (2 : K) ≠ 0) {ζ : K} (hζ : ζ ≠ 0) {u x : Tower K (k + 1)}
    (hu : Perp u) (hx : Perp x) (hx0 : x ≠ 0) (h : dot (k + 1) u x = 0)
    (h' : dot (k + 1) (newest K k * u) x = 0) (hsq : u * (u * x) = (ζ * ζ) • x) :
    ∃ w : Tower K (k + 1), w ≠ 0 ∧ Perp w ∧ (ζ • newest K k + u) * w = 0 := by
  have main : ∀ x : Tower K (k + 1), Perp x → dot (k + 1) u x = 0 →
      dot (k + 1) (newest K k * u) x = 0 → u * (u * x) = (ζ * ζ) • x →
      Perp (ζ • x + newest K k * (u * x)) ∧
        (ζ • newest K k + u) * (ζ • x + newest K k * (u * x)) = 0 := by
    intro x hx h h' hsq
    refine ⟨(hx.smul ζ).add ⟨?_, ?_⟩, ?_⟩
    · rw [re_newest_mul, neg_eq_zero, dot_comm, (dot_mul_adjoint (k + 1) u x _).1,
        star_eq_neg_of_re_eq_zero hu.1, neg_mul, dot_neg_right, neg_eq_zero,
        mul_eq_neg_mul_of_pure hu.1 re_newest (by rw [dot_comm, hu.2]), dot_neg_right, neg_eq_zero,
        dot_comm, h']
    · rw [dot_newest_newest_mul, ← dot_one_right, (dot_mul_adjoint (k + 1) u x 1).1,
        star_eq_neg_of_re_eq_zero hu.1, mul_one, dot_neg_right, dot_comm, h, neg_zero]
    · simp only [add_mul, mul_add, smul_mul_assoc', mul_smul_comm', newest_mul_newest_mul,
        hu.mul_newest_mul, hsq]
      module
  obtain ⟨p1, z1⟩ := main x hx h h' hsq
  obtain ⟨p2, z2⟩ := main (newest K k * x) hx.newest_mul
    (by rw [← neg_eq_zero, ← dot_newest_mul_left, h']) (by rw [dot_newest_mul_newest_mul, h])
    (by rw [hu.mul_newest_mul, mul_neg, hu.mul_newest_mul, neg_neg, hsq, mul_smul_comm'])
  by_cases h1 : ζ • x + newest K k * (u * x) = 0
  · refine ⟨_, fun h3 => ?_, p2, z2⟩
    have h4 := congrArg (newest K k * ·) h1
    simp only [mul_add, mul_smul_comm', newest_mul_newest_mul, mul_zero] at h4
    rw [hu.mul_newest_mul, mul_neg, newest_mul_newest_mul, neg_neg] at h3
    have h5 : (2 * ζ) • (newest K k * x) = 0 := by
      rw [show (2 * ζ) • (newest K k * x) = (ζ • (newest K k * x) + u * x) +
        (ζ • (newest K k * x) + -(u * x)) by module, h3, h4, add_zero]
    have h6 := eq_zero_of_smul_eq_zero (mul_ne_zero h2 hζ) h5
    have h7 := newest_mul_newest_mul x
    rw [h6, mul_zero] at h7
    exact hx0 (neg_eq_zero.1 h7.symm)
  · exact ⟨_, h1, p1, z1⟩

/-- The kernel vector of `exists_kernel_of_square` and `z` itself span one that is orthogonal to
`q`, so an isotropic `p + ι q` with nonzero coordinate `ζ` at the newest unit gives a zero
divisor `mk p q`. -/
theorem exists_annihilator_of_square (h2 : (2 : K) ≠ 0) {ι ζ : K} (hι : ι * ι = -1) (hζ : ζ ≠ 0)
    {p q u x : Tower K (k + 1)} (hp : re (k + 1) p = 0) (hq : re (k + 1) q = 0)
    (hz : p + ι • q = ζ • newest K k + u) (hu : Perp u)
    (hzz : dot (k + 1) (p + ι • q) (p + ι • q) = 0) (hx : Perp x) (hx0 : x ≠ 0)
    (h : dot (k + 1) u x = 0) (h' : dot (k + 1) (newest K k * u) x = 0)
    (hsq : u * (u * x) = (ζ * ζ) • x) :
    ∃ x : Tower K (k + 1 + 1), x ≠ 0 ∧ mk p q * x = 0 := by
  obtain ⟨w, hw0, hw, hzw⟩ := exists_kernel_of_square h2 hζ hu hx hx0 h h' hsq
  rw [← hz] at hzw
  by_cases hqw : dot (k + 1) q w = 0
  · exact exists_annihilator_of_kernel h2 hι hp hq hw.1 hqw hw0 hzw
  set z := p + ι • q
  have hzr : re (k + 1) z = 0 := by rw [re_add, re_smul, hp, hq, mul_zero, add_zero]
  have hz2 : z * z = 0 := by
    have h := (mul_star_eq_dot (k + 1) z).1
    rw [star_eq_neg_of_re_eq_zero hzr, mul_neg, hzz, zero_smul, neg_eq_zero] at h
    exact h
  refine exists_annihilator_of_kernel h2 hι hp hq
    (w := dot (k + 1) q w • z + (-dot (k + 1) q z) • w) ?_ ?_ ?_ ?_
  · rw [re_add, re_smul, re_smul, hzr, hw.1, mul_zero, mul_zero, add_zero]
  · rw [dot_add_right, dot_smul_right, dot_smul_right]
    ring
  · intro h0
    have h3 := congrArg (dot (k + 1) (newest K k)) h0
    have h4 : dot (k + 1) (newest K k) (newest K k) = 1 := by
      have h := dot_newest_mul_newest_mul (1 : Tower K (k + 1)) 1
      rwa [mul_one, dot_one_right, re_one] at h
    rw [dot_add_right, dot_smul_right, dot_smul_right, hw.2, mul_zero, add_zero, dot_zero_right,
      hz, dot_add_right, dot_smul_right, hu.2, add_zero, h4, mul_one] at h3
    exact (mul_ne_zero hqw hζ) h3
  · rw [mul_add, mul_smul_comm', mul_smul_comm', hz2, hzw, smul_zero, smul_zero, add_zero]

/-- The square of left multiplication by a combination of three basis elements on another one: the
multiple `-(A² + B² + C²)` and one further basis element. -/
theorem three_units_square {n : ℕ} {i j l : BitVec n} (hi : i ≠ 0#n) (hj : j ≠ 0#n) (hl : l ≠ 0#n)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ∃ (E : Tower K n) (o₁ o₂ o₃ : K → K → K → K), ∀ A B C α β γ : K,
      (A • e K n i + B • e K n j + C • e K n l) * ((A • e K n i + B • e K n j + C • e K n l) *
        (α • e K n i + β • e K n j + γ • e K n l)) =
      (-(A * A + B * B + C * C)) • (α • e K n i + β • e K n j + γ • e K n l) +
        (α * o₁ A B C + β * o₂ A B C + γ * o₃ A B C) • E := by
  obtain ⟨t₁, h1⟩ := exists_smul_e_mul (R := K) i j l
  obtain ⟨t₂, h2⟩ := exists_smul_e_mul (R := K) j l i
  obtain ⟨t₃, h3⟩ := exists_smul_e_mul (R := K) l i j
  have x2 : j ^^^ (l ^^^ i) = i ^^^ (j ^^^ l) := by ac_rfl
  have x3 : l ^^^ (i ^^^ j) = i ^^^ (j ^^^ l) := by ac_rfl
  rw [x2] at h2
  rw [x3] at h3
  have anti : ∀ {p q : BitVec n}, p ≠ 0#n → q ≠ 0#n → p ≠ q →
      e K n p * e K n q = -(e K n q * e K n p) := fun hp hq hpq =>
    mul_eq_neg_mul_of_pure (by rw [re_e, ite_eq_right hp]) (by rw [re_e, ite_eq_right hq])
      (by rw [dot_e_e, ite_eq_right hpq])
  have ji := anti hj hi hij.symm
  have li := anti hl hi hil.symm
  have lj := anti hl hj hjl.symm
  have a1 := e_mul_e_mul_cancel (R := K) hi
  have a2 := e_mul_e_mul_cancel (R := K) hj
  have a3 := e_mul_e_mul_cancel (R := K) hl
  have c1 : e K n i * (e K n l * e K n j) = -(t₁ • e K n (i ^^^ (j ^^^ l))) := by
    rw [lj, mul_neg, h1]
  have c2 : e K n j * (e K n i * e K n l) = -(t₂ • e K n (i ^^^ (j ^^^ l))) := by
    rw [← neg_neg (e K n i * e K n l), ← li, mul_neg, h2]
  have c3 : e K n l * (e K n j * e K n i) = -(t₃ • e K n (i ^^^ (j ^^^ l))) := by
    rw [ji, mul_neg, h3]
  have b1 : ∀ {p q : BitVec n}, p ≠ 0#n → q ≠ 0#n → p ≠ q →
      e K n p * (e K n q * e K n p) = e K n q := fun hp hq hpq => by
    rw [anti hq hp hpq.symm, mul_neg, e_mul_e_mul_cancel hp, neg_neg]
  refine ⟨e K n (i ^^^ (j ^^^ l)), fun _ B C => B * C * (t₂ - t₃), fun A _ C => A * C * (t₃ - t₁),
    fun A B _ => A * B * (t₁ - t₂), fun A B C α β γ => ?_⟩
  simp only [mul_add, add_mul, smul_mul_assoc', mul_smul_comm', a1, a2, a3, h1, h2, h3, c1, c2, c3,
    b1 hi hj hij, b1 hi hl hil, b1 hj hi hij.symm, b1 hj hl hjl, b1 hl hi hil.symm,
    b1 hl hj hjl.symm, e_mul_self n hi, e_mul_self n hj, e_mul_self n hl, mul_neg, mul_one]
  module

end Kernel

section FourUnits

variable {K : Type u} [Field K] [StarRing K] [TrivialStar K] {k : ℕ}

/-- The case of two basis elements that differ by the newest unit `i`: for `u` in the span of `a`,
`i a` and `c`, the product `a c` solves `u (u x) = -(A² + B² + C²) x`. -/
theorem Perp.pair_square {a c : Tower K (k + 1)} (ha : Perp a) (hc : Perp c)
    (h : dot (k + 1) a c = 0) (h' : dot (k + 1) (newest K k * a) c = 0) (haa : a * a = -1)
    (hcc : c * c = -1) (haac : a * (a * c) = -c) (hcca : c * (c * a) = -a) (A B C : K) :
    Perp (a * c) ∧ dot (k + 1) (A • a + B • (newest K k * a) + C • c) (a * c) = 0 ∧
      dot (k + 1) (newest K k * (A • a + B • (newest K k * a) + C • c)) (a * c) = 0 ∧
      (A • a + B • (newest K k * a) + C • c) *
          ((A • a + B • (newest K k * a) + C • c) * (a * c)) =
        (-(A * A + B * B + C * C)) • (a * c) := by
  have hca : c * a = -(a * c) :=
    mul_eq_neg_mul_of_pure hc.1 ha.1 (by rw [dot_comm, h])
  have hcg : c * (a * c) = a := by
    rw [← neg_neg (a * c), ← hca, mul_neg, hcca, neg_neg]
  have hig : newest K k * (a * c) = -(a * (newest K k * c)) := by
    rw [ha.mul_newest_mul, neg_neg]
  have dag : dot (k + 1) a (a * c) = 0 := by rw [dot_comm, dot_mul_self_left, hc.1, mul_zero]
  have dcg : dot (k + 1) c (a * c) = 0 := by rw [dot_comm, dot_mul_self_right, ha.1, mul_zero]
  have diag : dot (k + 1) (newest K k * a) (a * c) = 0 := by
    rw [dot_newest_mul_left, hig, dot_neg_right, neg_neg, dot_comm, dot_mul_self_left,
      hc.newest_mul.1, mul_zero]
  have dicg : dot (k + 1) (newest K k * c) (a * c) = 0 := by
    rw [← neg_neg (a * c), ← hca, dot_neg_right, dot_newest_mul_left, neg_neg,
      show newest K k * (c * a) = -(c * (newest K k * a)) by rw [hc.mul_newest_mul, neg_neg],
      dot_neg_right, dot_comm, dot_mul_self_left, ha.newest_mul.1, mul_zero, neg_zero]
  have hg : Perp (a * c) := by
    constructor
    · rw [← dot_one_right, (dot_mul_adjoint (k + 1) a c 1).2, one_mul,
        star_eq_neg_of_re_eq_zero hc.1, dot_neg_right, h, neg_zero]
    · rw [← neg_eq_zero, ← re_newest_mul, hig, ← dot_one_right,
        dot_neg_left, (dot_mul_adjoint (k + 1) a (newest K k * c) 1).2, one_mul,
        star_eq_neg_of_re_eq_zero hc.newest_mul.1, dot_neg_right, neg_neg, ← neg_eq_zero,
        ← dot_newest_mul_left, h']
  have p1 : newest K k * a * (a * c) = newest K k * c := by
    rw [ha.newest_mul_mul hg dag diag, haac, mul_neg, neg_neg]
  have p2 : a * (newest K k * c) = -(newest K k * (a * c)) := ha.mul_newest_mul c
  have p3 : newest K k * a * c = -(newest K k * (a * c)) := ha.newest_mul_mul hc h h'
  have p4 : newest K k * a * (newest K k * c) = -(a * c) := by
    rw [ha.newest_mul_mul_newest_mul hc h h', hca]
  have p5 : newest K k * a * a = -newest K k := by
    rw [mul_eq_neg_mul_of_pure ha.newest_mul.1 ha.1
      (by rw [dot_mul_self_right, re_newest, mul_zero]), ha.mul_newest_mul, haa, mul_neg, mul_one,
      neg_neg]
  have p6 : c * (newest K k * c) = newest K k := by
    rw [hc.mul_newest_mul, hcc, mul_neg, mul_one, neg_neg]
  refine ⟨hg, ?_, ?_, ?_⟩
  · simp only [dot_add_left, dot_smul_left, dag, diag, dcg, mul_zero, add_zero]
  · simp only [mul_add, mul_smul_comm', newest_mul_newest_mul, dot_add_left, dot_smul_left,
      dot_neg_left, dag, diag, dicg, mul_zero, neg_zero, add_zero]
  · simp only [mul_add, add_mul, mul_smul_comm', smul_mul_assoc', haac, hcg, hcc, haa, hca, p1, p2,
      p3, p4, p5, p6, mul_neg]
    module

omit [TrivialStar K] in
theorem dot_newest_mul_e {p q : BitVec (k + 1)} (h : BitVec.cons true 0#k ^^^ p ≠ q) :
    dot (k + 1) (newest K k * e K (k + 1) p) (e K (k + 1) q) = 0 := by
  rw [newest_eq_e, e_mul_e]
  split_ifs
  · rw [dot_neg_left, dot_e_e, ite_eq_right h, neg_zero]
  · rw [dot_e_e, ite_eq_right h]

/-- An isotropic `p + ι q` on the newest unit and three more basis elements, with nonzero coordinate
at the newest unit, gives a zero divisor. First case: two of the three differ by that unit. -/
theorem exists_annihilator_of_pair (h2 : (2 : K) ≠ 0) {ι ζ A B C : K} (hι : ι * ι = -1)
    (hζ : ζ ≠ 0) {p q : Tower K (k + 1)} (hp : re (k + 1) p = 0) (hq : re (k + 1) q = 0)
    {i j l : BitVec (k + 1)} (hi : i ≠ 0#(k + 1)) (hl : l ≠ 0#(k + 1))
    (hi' : i ≠ BitVec.cons true 0#k) (hl' : l ≠ BitVec.cons true 0#k) (hil : i ≠ l) (hjl : j ≠ l)
    (hij : BitVec.cons true 0#k ^^^ i = j)
    (hz : p + ι • q = ζ • newest K k + (A • e K (k + 1) i + B • e K (k + 1) j + C • e K (k + 1) l))
    (hzz : dot (k + 1) (p + ι • q) (p + ι • q) = 0) (hsum : ζ * ζ = -(A * A + B * B + C * C)) :
    ∃ x : Tower K (k + 1 + 1), x ≠ 0 ∧ mk p q * x = 0 := by
  have hpi := perp_e (R := K) hi hi'
  have hpl := perp_e (R := K) hl hl'
  obtain ⟨t, ht, hj⟩ : ∃ t : K, t * t = 1 ∧
      e K (k + 1) j = t • (newest K k * e K (k + 1) i) := by
    rw [newest_eq_e, e_mul_e, hij]
    split_ifs
    · exact ⟨-1, by ring, by module⟩
    · exact ⟨1, by ring, by module⟩
  have hz' : p + ι • q = ζ • newest K k + (A • e K (k + 1) i +
      (B * t) • (newest K k * e K (k + 1) i) + C • e K (k + 1) l) := by
    rw [hz, hj, smul_smul]
  obtain ⟨g1, g2, g3, g4⟩ := hpi.pair_square hpl (by rw [dot_e_e, ite_eq_right hil])
    (dot_newest_mul_e (by rwa [hij])) (e_mul_self _ hi) (e_mul_self _ hl)
    (e_mul_e_mul_cancel hi l) (e_mul_e_mul_cancel hl i) A (B * t) C
  refine exists_annihilator_of_square h2 hι hζ hp hq hz'
    (((hpi.smul _).add (hpi.newest_mul.smul _)).add (hpl.smul _)) hzz g1 (fun h0 => ?_) g2 g3 ?_
  · have h3 := e_mul_e_mul_cancel (R := K) hi l
    rw [h0, mul_zero] at h3
    exact e_ne_zero (R := K) (k + 1) l (neg_eq_zero.1 h3.symm)
  · rw [g4, hsum]
    congr 1
    linear_combination -(B * B) * ht

/-- An isotropic `p + ι q` on the newest unit and three more basis elements, with nonzero coordinate
at the newest unit, gives a zero divisor. -/
theorem exists_annihilator_of_four_units (h2 : (2 : K) ≠ 0) {ι ζ A B C : K} (hι : ι * ι = -1)
    (hζ : ζ ≠ 0) {p q : Tower K (k + 1)} (hp : re (k + 1) p = 0) (hq : re (k + 1) q = 0)
    {i j l : BitVec (k + 1)} (hi : i ≠ 0#(k + 1)) (hj : j ≠ 0#(k + 1)) (hl : l ≠ 0#(k + 1))
    (hi' : i ≠ BitVec.cons true 0#k) (hj' : j ≠ BitVec.cons true 0#k)
    (hl' : l ≠ BitVec.cons true 0#k) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hz : p + ι • q = ζ • newest K k + (A • e K (k + 1) i + B • e K (k + 1) j + C • e K (k + 1) l))
    (hzz : dot (k + 1) (p + ι • q) (p + ι • q) = 0) :
    ∃ x : Tower K (k + 1 + 1), x ≠ 0 ∧ mk p q * x = 0 := by
  have hpi := perp_e (R := K) hi hi'
  have hpj := perp_e (R := K) hj hj'
  have hpl := perp_e (R := K) hl hl'
  have hsum : ζ * ζ = -(A * A + B * B + C * C) := by
    have h := hzz
    rw [hz, newest_eq_e] at h
    simp only [dot_add_left, dot_add_right, dot_smul_left, dot_smul_right, dot_e_e, hij, hil, hjl,
      hij.symm, hil.symm, hjl.symm, hi', hj', hl', hi'.symm, hj'.symm, hl'.symm, ↓reduceIte,
      mul_zero, mul_one, add_zero, zero_add] at h
    linear_combination h
  by_cases h1 : BitVec.cons true 0#k ^^^ i = j
  · exact exists_annihilator_of_pair h2 hι hζ hp hq hi hl hi' hl' hil hjl h1 hz hzz hsum
  by_cases h3 : BitVec.cons true 0#k ^^^ i = l
  · exact exists_annihilator_of_pair h2 hι hζ hp hq hi hj hi' hj' hij hjl.symm h3
      (A := A) (B := C) (C := B) (by rw [hz]; abel) hzz (by rw [hsum]; ring)
  by_cases h4 : BitVec.cons true 0#k ^^^ j = l
  · exact exists_annihilator_of_pair h2 hι hζ hp hq hj hi hj' hi' hij.symm hil.symm h4
      (A := B) (B := C) (C := A) (by rw [hz]; abel) hzz (by rw [hsum]; ring)
  have swap : ∀ {a b : BitVec (k + 1)}, BitVec.cons true 0#k ^^^ a ≠ b →
      BitVec.cons true 0#k ^^^ b ≠ a := fun hab hba =>
    hab (by rw [← hba, xor_xor_cancel_left])
  have self : ∀ a : BitVec (k + 1), BitVec.cons true 0#k ^^^ a ≠ a := fun a ha => by
    have h5 : BitVec.cons true 0#k = 0#(k + 1) := by
      rw [← BitVec.xor_zero (x := BitVec.cons true 0#k), ← BitVec.xor_self (x := a),
        ← BitVec.xor_assoc, ha]
    exact absurd ((cons_eq_zero_iff true 0#k).1 h5).1 (by decide)
  obtain ⟨E, o₁, o₂, o₃, hE⟩ := three_units_square (K := K) hi hj hl hij hil hjl
  obtain ⟨α, β, γ, hne, e1, e2⟩ := exists_ne_zero_of_two_equations A B C (o₁ A B C) (o₂ A B C)
    (o₃ A B C)
  refine exists_annihilator_of_square h2 hι hζ hp hq hz
    (((hpi.smul _).add (hpj.smul _)).add (hpl.smul _)) hzz
    (((hpi.smul α).add (hpj.smul β)).add (hpl.smul γ)) (smul_e_ne_zero hij hil hjl hne) ?_ ?_ ?_
  · simp only [dot_add_left, dot_add_right, dot_smul_left, dot_smul_right, dot_e_e, hij, hil, hjl,
      hij.symm, hil.symm, hjl.symm, ↓reduceIte, mul_zero, mul_one, add_zero, zero_add]
    linear_combination e1
  · simp only [mul_add, mul_smul_comm', dot_add_left, dot_add_right, dot_smul_left, dot_smul_right,
      dot_newest_mul_e h1, dot_newest_mul_e h3, dot_newest_mul_e h4, dot_newest_mul_e (swap h1),
      dot_newest_mul_e (swap h3), dot_newest_mul_e (swap h4), dot_newest_mul_e (self i),
      dot_newest_mul_e (self j), dot_newest_mul_e (self l), mul_zero, add_zero]
  · rw [hE, e2, zero_smul, add_zero, hsum]

end FourUnits

section Real

open TrivStarComplex

/-- A complex annihilator of a real element gives a real one, at every level. -/
theorem exists_real_annihilator {k : ℕ} {y : Tower ℝ k} {x : Tower TrivStarComplex k} (hx0 : x ≠ 0)
    (hx : map ofReal k y * x = 0) : ∃ v : Tower ℝ k, v ≠ 0 ∧ y * v = 0 := by
  let xr : Tower ℝ k := (basis ℝ k).repr.symm
    (Finsupp.equivFunOnFinite.symm fun b => reC ((basis TrivStarComplex k).repr x b))
  let xi : Tower ℝ k := (basis ℝ k).repr.symm
    (Finsupp.equivFunOnFinite.symm fun b => imC ((basis TrivStarComplex k).repr x b))
  have hdec : x = map ofReal k xr + I • map ofReal k xi := by
    refine (basis TrivStarComplex k).ext_elem fun b => ?_
    rw [_root_.map_add, _root_.map_smul, add_apply, smul_apply, repr_map, repr_map, smul_eq_mul]
    simpa [xr, xi] using eq_ofReal_add_I_mul _
  have hsum : map ofReal k (y * xr) + I • map ofReal k (y * xi) = 0 := by
    have h1 := hx
    rw [hdec, ← mulLeft_apply, _root_.map_add, _root_.map_smul, mulLeft_apply, mulLeft_apply,
      ← map_mul, ← map_mul] at h1
    exact h1
  have hcoord : ∀ b, ofReal ((basis ℝ k).repr (y * xr) b) +
      I * ofReal ((basis ℝ k).repr (y * xi) b) = 0 := fun b => by
    have := congrArg (fun z => (basis TrivStarComplex k).repr z b) hsum
    simpa only [_root_.map_add, _root_.map_smul, add_apply, smul_apply, repr_map, smul_eq_mul,
      _root_.map_zero, zero_apply] using this
  have hzr : y * xr = 0 := (basis ℝ k).ext_elem fun b => by
    have := congrArg reC (hcoord b)
    rw [reC_add_I_mul, reC_zero] at this
    simpa using this
  have hzi : y * xi = 0 := (basis ℝ k).ext_elem fun b => by
    have := congrArg imC (hcoord b)
    rw [imC_add_I_mul, imC_zero] at this
    simpa using this
  by_cases hr : xr = 0
  · refine ⟨xi, fun hi => hx0 ?_, hzi⟩
    rw [hdec, hr, hi, map_zero, smul_zero, add_zero]
  · exact ⟨xr, hr, hzr⟩

/-- At every level from 4 on, a real Stiefel element on at most four coordinates is a zero divisor:
`S` holds every index at which one of the two halves has a nonzero coordinate. -/
theorem stiefel_zero_divisor_of_card_le_four {k : ℕ} (hk : 2 ≤ k) {p q : Tower ℝ (k + 1)}
    (hp : re (k + 1) p = 0) (hq : re (k + 1) q = 0) (hpp : dot (k + 1) p p = dot (k + 1) q q)
    (hpq : dot (k + 1) p q = 0) (S : Finset (BitVec (k + 1))) (hS : S.card ≤ 4)
    (hpS : ∀ b ∉ S, (basis ℝ (k + 1)).repr p b = 0)
    (hqS : ∀ b ∉ S, (basis ℝ (k + 1)).repr q b = 0) :
    ∃ x : Tower ℝ (k + 1 + 1), x ≠ 0 ∧ mk p q * x = 0 := by
  set s : BitVec (k + 1) := BitVec.cons true 0#k with hs
  have hs0 : s ≠ 0#(k + 1) := fun h => absurd ((cons_eq_zero_iff true 0#k).1 h).1 (by decide)
  by_cases h0 : (basis ℝ (k + 1)).repr p s = 0 ∧ (basis ℝ (k + 1)).repr q s = 0
  · exact stiefel_zero_divisor_of_perp hk ⟨hp, by rw [dot_newest_eq_repr, h0.1]⟩
      ⟨hq, by rw [dot_newest_eq_repr, h0.2]⟩ hpp hpq
  have hsS : s ∈ S := by
    by_contra h
    exact h0 ⟨hpS s h, hqS s h⟩
  let P := map ofReal (k + 1) p
  let Q := map ofReal (k + 1) q
  let z := P + I • Q
  have hrz : ∀ b, (basis TrivStarComplex (k + 1)).repr z b =
      ofReal ((basis ℝ (k + 1)).repr p b) + I * ofReal ((basis ℝ (k + 1)).repr q b) := fun b => by
    simp only [z, P, Q, _root_.map_add, _root_.map_smul, add_apply, smul_apply, repr_map,
      smul_eq_mul]
  have hζ : (basis TrivStarComplex (k + 1)).repr z s ≠ 0 := fun h => by
    rw [hrz] at h
    have h1 := congrArg reC h
    have h2 := congrArg imC h
    rw [reC_add_I_mul, reC_zero] at h1
    rw [imC_add_I_mul, imC_zero] at h2
    exact h0 ⟨h1, h2⟩
  have hzz : dot (k + 1) z z = 0 := by
    simp only [z, P, Q, dot_add_left, dot_add_right, dot_smul_left, dot_smul_right, dot_map]
    rw [dot_comm (k + 1) q p, hpq, hpp, _root_.map_zero]
    linear_combination ofReal (dot (k + 1) q q) * I_mul_I
  obtain ⟨T, hST, hTU, hT⟩ := Finset.exists_subsuperset_card_eq
    (s := (S.erase s).erase 0#(k + 1)) (t := (Finset.univ.erase s).erase 0#(k + 1)) (n := 3)
    (Finset.erase_subset_erase _ (Finset.erase_subset_erase _ (Finset.subset_univ S)))
    (by
      have h1 := Finset.card_erase_of_mem hsS
      have h2 := Finset.card_erase_le (s := S.erase s) (a := 0#(k + 1))
      omega)
    (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hs0.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_congr BitVec.equivFin.toEquiv, Fintype.card_fin]
      have h4 : 2 ^ 3 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega)
  obtain ⟨i, j, l, hij, hil, hjl, rfl⟩ := Finset.card_eq_three.1 hT
  have mem : ∀ b ∈ ({i, j, l} : Finset (BitVec (k + 1))), b ≠ 0#(k + 1) ∧ b ≠ s := fun b hb => by
    have h := hTU hb
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at h
    exact h
  have hi := mem i (by simp)
  have hj := mem j (by simp)
  have hl := mem l (by simp)
  have hdec : z = (basis TrivStarComplex (k + 1)).repr z s • newest TrivStarComplex k +
      ((basis TrivStarComplex (k + 1)).repr z i • e TrivStarComplex (k + 1) i +
        (basis TrivStarComplex (k + 1)).repr z j • e TrivStarComplex (k + 1) j +
        (basis TrivStarComplex (k + 1)).repr z l • e TrivStarComplex (k + 1) l) := by
    refine (basis TrivStarComplex (k + 1)).ext_elem fun b => ?_
    rw [newest_eq_e, ← hs]
    simp only [_root_.map_add, _root_.map_smul, add_apply, smul_apply, repr_e, smul_eq_mul]
    by_cases b1 : b = s
    · subst b1
      simp [hi.2, hj.2, hl.2]
    by_cases b2 : b = i
    · subst b2
      simp [hi.2.symm, hij.symm, hil.symm]
    by_cases b3 : b = j
    · subst b3
      simp [hj.2.symm, hij, hjl.symm]
    by_cases b4 : b = l
    · subst b4
      simp [hl.2.symm, hil, hjl]
    have h5 : (basis TrivStarComplex (k + 1)).repr z b = 0 := by
      rw [hrz]
      by_cases b5 : b = 0#(k + 1)
      · subst b5
        rw [← re_eq_repr_zero, ← re_eq_repr_zero, hp, hq, _root_.map_zero, mul_zero, add_zero]
      · have h6 : b ∉ S := fun hb => by
          have h7 := hST (Finset.mem_erase.2 ⟨b5, Finset.mem_erase.2 ⟨b1, hb⟩⟩)
          simp [b2, b3, b4] at h7
        rw [hpS b h6, hqS b h6, _root_.map_zero, mul_zero, add_zero]
    rw [h5]
    simp [Ne.symm b1, Ne.symm b2, Ne.symm b3, Ne.symm b4]
  obtain ⟨x, hx0, hx⟩ := exists_annihilator_of_four_units (K := TrivStarComplex) two_ne_zero'
    (p := P) (q := Q) I_mul_I hζ (by rw [re_map, hp, _root_.map_zero])
    (by rw [re_map, hq, _root_.map_zero]) hi.1 hj.1 hl.1 hi.2 hj.2 hl.2 hij hil hjl hdec hzz
  exact exists_real_annihilator (y := mk p q) hx0 hx

/-- At every level from 6 on, five is the least number of basis indices that hold all coordinates of
the two halves of a real Stiefel element that is no left zero divisor. -/
theorem isLeast_card_stiefel_regular {k : ℕ} (hk : 5 ≤ k) :
    IsLeast {n | ∃ (p q : Tower ℝ k) (S : Finset (BitVec k)), S.card = n ∧
      (∀ b ∉ S, (basis ℝ k).repr p b = 0) ∧ (∀ b ∉ S, (basis ℝ k).repr q b = 0) ∧
      re k p = 0 ∧ re k q = 0 ∧ dot k p p = dot k q q ∧ dot k p p ≠ 0 ∧ dot k p q = 0 ∧
      ∀ x : Tower ℝ (k + 1), mk p q * x = 0 → x = 0} 5 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have lower : ∀ (p q : Tower ℝ (j + 1)) (S : Finset (BitVec (j + 1))),
      (∀ b ∉ S, (basis ℝ (j + 1)).repr p b = 0) → (∀ b ∉ S, (basis ℝ (j + 1)).repr q b = 0) →
      re (j + 1) p = 0 → re (j + 1) q = 0 → dot (j + 1) p p = dot (j + 1) q q →
      dot (j + 1) p q = 0 → (∀ x : Tower ℝ (j + 1 + 1), mk p q * x = 0 → x = 0) →
      5 ≤ S.card := by
    intro p q S hpS hqS hp hq hpp hpq h
    by_contra hc
    obtain ⟨x, hx0, hx⟩ := stiefel_zero_divisor_of_card_le_four (by omega) hp hq hpp hpq S
      (by omega) hpS hqS
    exact hx0 (h x hx)
  constructor
  · obtain ⟨p, q, S, hS, hpS, hqS, hp, hq, hpp, hp0, hpq, h⟩ :=
      exists_stiefel_regular_card_le_five hk
    exact ⟨p, q, S, le_antisymm hS (lower p q S hpS hqS hp hq hpp hpq h), hpS, hqS, hp, hq, hpp,
      hp0, hpq, h⟩
  · rintro n ⟨p, q, S, rfl, hpS, hqS, hp, hq, hpp, -, hpq, h⟩
    exact lower p q S hpS hqS hp hq hpp hpq h

end Real

end Tower

end CayleyDickson
