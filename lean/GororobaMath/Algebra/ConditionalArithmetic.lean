/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Data.Rat.Defs

/-!
# Explicit conditions for a displayed `1 + 1 = 3`

Ordinary natural-number addition does not satisfy this equation. Neither
does addition in a nontrivial nonassociative ring. The three-state count
below records zero, one, or at least two; its natural-number map identifies
all counts from two onward. Its `CommSemiring` instance makes the displayed
equation true with the usual semiring interpretation of numerals.

The separate operation `combine x y = x + y + x * y` keeps the carrier's
ordinary numerals. Its extra term is explicit. Its commutator and
associator are exactly those of the multiplication from which it is built.
These are algebraic statements, not an identification of addition with
composition or of squared norm with amplitude.
-/

@[expose] public section

namespace ConditionalArithmetic

theorem nat_one_add_one_ne_three : (1 + 1 : ℕ) ≠ 3 := by decide

/-- Additive cancellation already forbids the equation in a nontrivial semiring. -/
theorem cancellative_one_add_one_ne_three {R : Type*} [NonAssocSemiring R]
    [IsLeftCancelAdd R] [Nontrivial R] :
    (1 + 1 : R) ≠ 3 := by
  intro h
  have h' : (1 + 1 : R) + 0 = (1 + 1) + 1 := by
    simpa only [add_zero, one_add_one_eq_two, two_add_one_eq_three] using h
  exact zero_ne_one (add_left_cancel h')

/-- Multiplication need not be associative for the ordinary-arithmetic obstruction. -/
theorem ring_one_add_one_ne_three {R : Type*} [NonAssocRing R] [Nontrivial R] :
    (1 + 1 : R) ≠ 3 := cancellative_one_add_one_ne_three

/-- Zero, one, or at least two. The final constructor is not an exact count. -/
inductive SaturatedCount where
  | zero
  | one
  | many
  deriving DecidableEq, Repr

namespace SaturatedCount

/-- The quotient of natural counts that forgets distinctions from two onward.
This is `saturate(n)` of gororoba-quantum's
`gororoba_quantum/conditional_arithmetic.py`; `ci/compare_conditional_arithmetic.py`
compares the two implementations. -/
def fromNat : ℕ → SaturatedCount
  | 0 => zero
  | 1 => one
  | _ + 2 => many

/-- The addition table returned by `saturated_tables` in gororoba-quantum's
`gororoba_quantum/conditional_arithmetic.py`, compared under `ci/`. -/
def add : SaturatedCount → SaturatedCount → SaturatedCount
  | zero, b => b
  | a, zero => a
  | _, _ => many

/-- The multiplication table returned by `saturated_tables` in gororoba-quantum's
`gororoba_quantum/conditional_arithmetic.py`, compared under `ci/`. -/
def mul : SaturatedCount → SaturatedCount → SaturatedCount
  | zero, _ => zero
  | _, zero => zero
  | one, b => b
  | a, one => a
  | many, many => many

instance : Zero SaturatedCount := ⟨zero⟩
instance : One SaturatedCount := ⟨one⟩
instance : Add SaturatedCount := ⟨add⟩
instance : Mul SaturatedCount := ⟨mul⟩
instance : NatCast SaturatedCount := ⟨fromNat⟩

/-- All semiring laws hold. Each three-variable law has 27 constructor cases. -/
instance : CommSemiring SaturatedCount where
  zero := zero
  one := one
  add := add
  mul := mul
  nsmul := nsmulRec
  npow := npowRec
  natCast := fromNat
  natCast_zero := rfl
  natCast_succ := by
    intro n
    rcases n with _ | (_ | n) <;> rfl
  add_assoc := by intros a b c; cases a <;> cases b <;> cases c <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_zero := by intro a; cases a <;> rfl
  add_comm := by intros a b; cases a <;> cases b <;> rfl
  mul_assoc := by intros a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_one := by intro a; cases a <;> rfl
  zero_mul := by intro a; cases a <;> rfl
  mul_zero := by intro a; cases a <;> rfl
  left_distrib := by intros a b c; cases a <;> cases b <;> cases c <;> rfl
  right_distrib := by intros a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_comm := by intros a b; cases a <;> cases b <;> rfl

instance : Nontrivial SaturatedCount := ⟨⟨zero, one, by decide⟩⟩

theorem fromNat_eq_cast (n : ℕ) : fromNat n = (n : SaturatedCount) := rfl

/-- Addition of natural counts descends to the quotient. -/
theorem fromNat_add (m n : ℕ) : fromNat (m + n) = fromNat m + fromNat n :=
  Nat.cast_add m n

/-- Multiplication of natural counts descends to the same quotient. -/
theorem fromNat_mul (m n : ℕ) : fromNat (m * n) = fromNat m * fromNat n :=
  Nat.cast_mul m n

/-- The map loses exactly the distinctions between counts of at least two. -/
theorem fromNat_eq_iff (m n : ℕ) :
    fromNat m = fromNat n ↔ m = n ∨ (2 ≤ m ∧ 2 ≤ n) := by
  rcases m with _ | (_ | m) <;> rcases n with _ | (_ | n) <;> simp [fromNat]

theorem zero_ne_one : (0 : SaturatedCount) ≠ 1 := by decide

theorem one_ne_two : (1 : SaturatedCount) ≠ 2 := by decide

theorem two_eq_three : (2 : SaturatedCount) = 3 := rfl

theorem one_add_one_eq_three : (1 + 1 : SaturatedCount) = 3 := rfl

/-- The literal equation costs additive cancellation, not consistency. -/
theorem cancellation_fails :
    (1 + 1 : SaturatedCount) = 1 + 2 ∧ (1 : SaturatedCount) ≠ 2 := by
  constructor <;> decide

end SaturatedCount

/-- Composition with one additional product term; this is not ordinary addition.
On natural counts this is `combine_counts` in gororoba-quantum's
`gororoba_quantum/conditional_arithmetic.py`, compared under `ci/`. -/
def combine {R : Type*} [Add R] [Mul R] (x y : R) : R := x + y + x * y

theorem combine_zero {R : Type*} [NonAssocSemiring R] (x : R) : combine x 0 = x := by
  simp [combine]

theorem zero_combine {R : Type*} [NonAssocSemiring R] (x : R) : combine 0 x = x := by
  simp [combine]

theorem one_combine_one {R : Type*} [NonAssocSemiring R] : combine (1 : R) 1 = 3 := by
  simp only [combine, mul_one, one_add_one_eq_two, two_add_one_eq_three]

/-- A unit interaction coefficient is necessary and sufficient in a cancellative carrier. -/
theorem unit_interaction_eq_three_iff {R : Type*} [NonAssocSemiring R]
    [IsLeftCancelAdd R] (k : R) : (1 + 1 + k * (1 * 1) : R) = 3 ↔ k = 1 := by
  rw [one_mul, mul_one, one_add_one_eq_two, ← two_add_one_eq_three, add_left_cancel_iff]

/-- Adjoining the empty choice turns the composition into multiplication. -/
theorem one_add_combine {R : Type*} [NonAssocSemiring R] (x y : R) :
    1 + combine x y = (1 + x) * (1 + y) := by
  simp only [combine, add_mul, mul_add, one_mul, mul_one]
  abel

/-- The composition is associative whenever its multiplication is associative. -/
theorem combine_assoc {R : Type*} [Semiring R] (x y z : R) :
    combine (combine x y) z = combine x (combine y z) := by
  simp only [combine, add_mul, mul_add, mul_assoc]
  abel

theorem combine_comm {R : Type*} [NonAssocCommSemiring R] (x y : R) :
    combine x y = combine y x := by
  simp only [combine, add_comm x y, mul_comm x y]

/-- No commutativity or associativity of the underlying multiplication is assumed. -/
theorem combine_commutator {R : Type*} [NonAssocRing R] (x y : R) :
    combine x y - combine y x = x * y - y * x := by
  simp only [combine]
  abel

/-- The composition preserves the full associator defect of the algebra. -/
theorem combine_associator {R : Type*} [NonAssocRing R] (x y z : R) :
    combine (combine x y) z - combine x (combine y z) =
      (x * y) * z - x * (y * z) := by
  simp only [combine, add_mul, mul_add]
  abel

theorem combine_assoc_iff {R : Type*} [NonAssocRing R] (x y z : R) :
    combine (combine x y) z = combine x (combine y z) ↔ (x * y) * z = x * (y * z) := by
  rw [← sub_eq_zero, combine_associator, sub_eq_zero]

/-- Ordinary multiplication does not distribute over this composition on naturals. -/
theorem nat_distribution_fails :
    2 * combine (1 : ℕ) 1 ≠ combine (2 * 1 : ℕ) (2 * 1) := by decide

/-- Squared Euclidean norm of four rational coordinates. This is the norm used
by `exact_witnesses` in gororoba-quantum's `gororoba_quantum/conditional_arithmetic.py`,
compared under `ci/`. -/
def normSq4 (a b c d : ℚ) : ℚ := a * a + b * b + c * c + d * d

/-- Exact constructive interference: two unit vectors, overlap one half.
The kernel evaluates three fixed rational equalities; profiled type checking
took 15.4 ms in one Lean 4.35.0 x86-64 Linux run. -/
theorem rational_interference :
    normSq4 1 0 0 0 = 1 ∧
    normSq4 (1 / 2) (1 / 2) (1 / 2) (1 / 2) = 1 ∧
    normSq4 (1 + 1 / 2) (0 + 1 / 2) (0 + 1 / 2) (0 + 1 / 2) = 3 := by
  decide +kernel

end ConditionalArithmetic
