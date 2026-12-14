/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Algebra.ConditionalArithmetic

/-!
# Universal property of saturated counting

The original finite semiring is the initial unital semiring satisfying
(2 = 3). Here this means that its natural-number map is surjective and
every target satisfying that equation admits exactly one unital semiring
map out of it. The target need not be commutative. The classification
concerns its numeral image, not its entire carrier.
-/

@[expose] public section

namespace ConditionalArithmetic.SaturatedCount

variable {R : Type*} [Semiring R]

/-- Adding one propagates the collapse to every larger numeral. -/
theorem cast_add_two (h : (2 : R) = 3) (n : ℕ) :
    ((n + 2 : ℕ) : R) = 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.succ_add, Nat.cast_succ, ih, two_add_one_eq_three, ← h]

theorem cast_eq_two_of_le (h : (2 : R) = 3) {n : ℕ} (hn : 2 ≤ n) :
    (n : R) = 2 := by
  simpa only [Nat.sub_add_cancel hn] using cast_add_two h (n - 2)

theorem fromNat_surjective : Function.Surjective fromNat := by
  intro x
  cases x
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

/-- The quotient homomorphism. Its fibers are exactly `fromNat_eq_iff`. -/
def quotient : ℕ →+* SaturatedCount where
  toFun := fromNat
  map_zero' := rfl
  map_one' := rfl
  map_add' := fromNat_add
  map_mul' := fromNat_mul

def interpret : SaturatedCount → R
  | .zero => 0
  | .one => 1
  | .many => 2

theorem interpret_fromNat (h : (2 : R) = 3) (n : ℕ) :
    interpret (fromNat n) = (n : R) := by
  rcases n with _ | (_ | n)
  · exact Nat.cast_zero.symm
  · exact Nat.cast_one.symm
  · exact (cast_add_two h n).symm

/-- Descend the canonical numeral map along the quotient. -/
def lift (h : (2 : R) = 3) : SaturatedCount →+* R where
  toFun := interpret
  map_zero' := rfl
  map_one' := rfl
  map_add' x y := by
    obtain ⟨m, rfl⟩ := fromNat_surjective x
    obtain ⟨n, rfl⟩ := fromNat_surjective y
    simp only [← fromNat_add, interpret_fromNat h, Nat.cast_add]
  map_mul' x y := by
    obtain ⟨m, rfl⟩ := fromNat_surjective x
    obtain ⟨n, rfl⟩ := fromNat_surjective y
    simp only [← fromNat_mul, interpret_fromNat h, Nat.cast_mul]

theorem lift_fromNat (h : (2 : R) = 3) (n : ℕ) :
    lift h (fromNat n) = (n : R) :=
  interpret_fromNat h n

theorem hom_preserves_numerals (f : SaturatedCount →+* R) (n : ℕ) :
    f (fromNat n) = (n : R) := by
  rw [fromNat_eq_cast, map_natCast]

theorem hom_eq_lift (h : (2 : R) = 3) (f : SaturatedCount →+* R) :
    f = lift h := by
  apply RingHom.ext
  intro x
  obtain ⟨n, rfl⟩ := fromNat_surjective x
  exact (hom_preserves_numerals f n).trans (lift_fromNat h n).symm

/-- The universal property, stated as unique factorization of the
natural-number map, without assuming a commutative target. -/
theorem two_eq_three_iff_unique_factor :
    (2 : R) = 3 ↔
      ∃! f : SaturatedCount →+* R, ∀ n : ℕ, f (fromNat n) = (n : R) := by
  constructor
  · intro h
    refine ⟨lift h, lift_fromNat h, ?_⟩
    intro f _
    exact hom_eq_lift h f
  · rintro ⟨f, hf, _⟩
    exact (hf 2).symm.trans
      ((congrArg f (show fromNat 2 = fromNat 3 from rfl)).trans (hf 3))

/-- The fiber relation of the quotient is contained in every congruence
kernel on naturals that identifies two and three. -/
theorem cast_eq_of_same_fiber (h : (2 : R) = 3) {m n : ℕ}
    (e : fromNat m = fromNat n) : (m : R) = (n : R) :=
  (lift_fromNat h m).symm.trans ((congrArg (lift h) e).trans (lift_fromNat h n))

/-- Under the defining equation, zero equaling two forces zero equaling one. -/
theorem zero_ne_two_of_distinct (h : (2 : R) = 3) (h01 : (0 : R) ≠ 1) :
    (0 : R) ≠ 2 := by
  intro e
  apply h01
  calc
    (0 : R) = 2 := e
    _ = 3 := h
    _ = 2 + 1 := two_add_one_eq_three.symm
    _ = 0 + 1 := congrArg (fun x : R => x + 1) e.symm
    _ = 1 := zero_add 1

/-- The three-state quotient embeds precisely when no additional collapse
identifies zero with one or one with two. -/
theorem lift_injective_iff (h : (2 : R) = 3) :
    Function.Injective (lift h) ↔ (0 : R) ≠ 1 ∧ (1 : R) ≠ 2 := by
  constructor
  · intro hi
    constructor
    · intro e
      exact zero_ne_one (hi (show lift h 0 = lift h 1 from e))
    · intro e
      exact one_ne_two (hi (show lift h 1 = lift h 2 from e))
  · rintro ⟨h01, h12⟩ x y e
    have h02 := zero_ne_two_of_distinct h h01
    cases x <;> cases y
    · rfl
    · exact (h01 e).elim
    · exact (h02 e).elim
    · exact (h01 e.symm).elim
    · rfl
    · exact (h12 e).elim
    · exact (h02 e.symm).elim
    · exact (h12 e.symm).elim
    · rfl

theorem cast_eq_iff_of_distinct (h : (2 : R) = 3) (h01 : (0 : R) ≠ 1)
    (h12 : (1 : R) ≠ 2) (m n : ℕ) :
    (m : R) = (n : R) ↔ m = n ∨ (2 ≤ m ∧ 2 ≤ n) := by
  constructor
  · intro e
    apply (fromNat_eq_iff m n).mp
    apply (lift_injective_iff h).mpr ⟨h01, h12⟩
    exact (lift_fromNat h m).trans (e.trans (lift_fromNat h n).symm)
  · intro e
    exact cast_eq_of_same_fiber h ((fromNat_eq_iff m n).mpr e)

/-- The Boolean alternative: if one equals two, every positive numeral
equals one. No assertion about elements outside the numeral image follows. -/
theorem cast_add_one_of_one_eq_two (h : (1 : R) = 2) (n : ℕ) :
    ((n + 1 : ℕ) : R) = 1 := by
  induction n with
  | zero => exact Nat.cast_one
  | succ n ih =>
    rw [Nat.succ_add, Nat.cast_succ, ih, one_add_one_eq_two, ← h]

theorem all_eq_zero_of_zero_eq_one (h : (0 : R) = 1) (x : R) :
    x = 0 := by
  calc
    x = x * 1 := (mul_one x).symm
    _ = x * 0 := congrArg (fun y : R => x * y) h.symm
    _ = 0 := mul_zero x

end ConditionalArithmetic.SaturatedCount

namespace ConditionalArithmetic

/-- On a nonassociative ring, translation by one is a bijection. Together
with `one_add_combine` this identifies circle composition with the
multiplication transported by that translation, not with addition. -/
theorem translate_one_bijective {R : Type*} [NonAssocRing R] :
    Function.Bijective (fun x : R => 1 + x) := by
  constructor
  · intro x y h
    exact add_left_cancel h
  · intro y
    refine ⟨y - 1, ?_⟩
    abel

end ConditionalArithmetic
