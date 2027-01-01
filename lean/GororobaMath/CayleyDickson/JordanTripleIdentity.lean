/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.Alternative
public import GororobaMath.CayleyDickson.AnnihilatorSymmetry
public import GororobaMath.CayleyDickson.FlexibleLaw
public import GororobaMath.CayleyDickson.OctonionMoufangLoop
public import GororobaMath.CompositionAlgebra.Nonassociative.Alternative.TripleIdentity
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra

/-!
# The Jordan triple identity of a star product and the alternative laws

Convention: `tripleProduct x y z = x * star y * z + z * star y * x`, twice the triple product
`{x, y, z} = ((x y*) z + (z y*) x) / 2`. Each term of the Jordan triple identity

`{a, b, {x, y, z}} = {{a, b, x}, y, z} - {x, {b, a, y}, z} + {x, y, {a, b, z}}`

holds two nested triple products, so the factor `2` multiplies both sides by `4`, and the identity
is stated without division. `JordanTripleOn S` is the identity for arguments in the set `S`.
`Tower R k` is the `k`-fold Cayley-Dickson double of `GororobaMath.CayleyDickson.Tower`.

## Main results

* `jordanTripleOn_univ_of_isAlternative`: every alternative star ring satisfies the identity, by
  `IsAlternative.triple_identity`.
* `tripleProduct_sub_eq_associator`: in a flexible star ring with unit the two sides of the identity
  at `(y, 1, x, 1, z)` differ by `2 (A(x, z, y) + A(z, x, y))`, with `A` the associator.
* `Tower.jordanTripleOn_univ_iff_or`: over a commutative ring with the identity as star,
  `Tower R k` satisfies the identity exactly when `k ≤ 3` or `4 = 0`.
* `Tower.jordanTripleOn_of_isAlternative`: every alternative subalgebra of `Tower R k`, with or
  without unit, satisfies the identity, over every commutative ring with the identity as star.
* `Tower.jordanTripleOn_iff_isAlternative`: the converse holds when the ring has no zero divisors
  and a partial order in which addition is monotone and squares are nonnegative.
-/

@[expose] public section

universe u

namespace CayleyDickson

section StarRing

/-- Twice the triple product `((x y*) z + (z y*) x) / 2` of a star product. -/
def tripleProduct {A : Type*} [Mul A] [Add A] [Star A] (x y z : A) : A :=
  x * star y * z + z * star y * x

/-- The Jordan triple identity of `tripleProduct` for arguments in `S`. -/
def JordanTripleOn {A : Type*} [Mul A] [AddGroup A] [Star A] (S : Set A) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
    tripleProduct a b (tripleProduct x y z) =
      tripleProduct (tripleProduct a b x) y z - tripleProduct x (tripleProduct b a y) z +
        tripleProduct x y (tripleProduct a b z)

/-- Every alternative star ring satisfies the Jordan triple identity. -/
theorem jordanTripleOn_univ_of_isAlternative {A : Type u} [NonUnitalNonAssocRing A] [StarRing A]
    [IsAlternative A] : JordanTripleOn (Set.univ : Set A) := by
  intro a _ b _ x _ y _ z _
  simpa only [tripleProduct, star_add, star_mul, star_star] using
    IsAlternative.triple_identity a (star b) x (star y) z

/-- The flexible law, polarized: the associator changes sign when its outer arguments swap. -/
theorem associator_add_associator_swap {A : Type u} [NonUnitalNonAssocRing A]
    (hflex : ∀ u v : A, u * v * u = u * (v * u)) (x y z : A) :
    associator x y z + associator z y x = 0 := by
  have h := hflex (x + z) y
  simp only [add_mul, mul_add, hflex x y, hflex z y] at h
  rw [← sub_eq_zero] at h
  rw [← h]
  simp only [associator]
  abel

/-- In a flexible star ring with unit the two sides of the Jordan triple identity at
`(y, 1, x, 1, z)` differ by `2 (A(x, z, y) + A(z, x, y))`, with `A` the associator. At `z = x` this
is `4 ((x x) y - x (x y))`. -/
theorem tripleProduct_sub_eq_associator {A : Type u} [NonAssocRing A] [StarRing A]
    (hflex : ∀ u v : A, u * v * u = u * (v * u)) (x y z : A) :
    tripleProduct y 1 (tripleProduct x 1 z) -
        (tripleProduct (tripleProduct y 1 x) 1 z - tripleProduct x (tripleProduct 1 y 1) z +
          tripleProduct x 1 (tripleProduct y 1 z)) =
      2 • (associator x z y + associator z x y) := by
  have h₁ := associator_add_associator_swap hflex x y z
  have h₂ := associator_add_associator_swap hflex y x z
  have h₃ := associator_add_associator_swap hflex y z x
  have hs : _ = (0 : A) - 0 - 0 := congrArg₂ (· - ·) (congrArg₂ (· - ·) h₁ h₂) h₃
  simp only [sub_zero] at hs
  rw [← sub_eq_zero, ← hs]
  simp only [tripleProduct, associator, star_one, mul_one, one_mul, star_add, star_star, mul_add,
    add_mul]
  abel

end StarRing

namespace Tower

section Levels

variable {R : Type u} [CommRing R] [StarRing R] [TrivialStar R] {k : ℕ}

omit [TrivialStar R] in
/-- The associators at `e 1`, `e 10`, `e 4` that the failure from level 4 reads: `A(e 1, e 10, e 4)`
is `2 e 15` and `A(e 10, e 1, e 4)` vanishes. -/
theorem associator_witness_polarized :
    associator (e R 4 1#4) (e R 4 10#4) (e R 4 4#4) +
      associator (e R 4 10#4) (e R 4 1#4) (e R 4 4#4) = (2 : ℤ) • e R 4 15#4 := by
  rw [associator_e_e_e, associator_e_e_e, show basisAssocCoeff 4 1#4 10#4 4#4 = 2 by decide,
    show basisAssocCoeff 4 10#4 1#4 4#4 = 0 by decide,
    show (1#4 ^^^ 10#4 ^^^ 4#4) = 15#4 by decide, zero_smul, add_zero]

theorem tripleProduct_smul_left (r : R) (x y z : Tower R k) :
    tripleProduct (r • x) y z = r • tripleProduct x y z := by
  simp only [tripleProduct, smul_mul_assoc', mul_smul_comm', smul_add]

theorem tripleProduct_smul_mid (r : R) (x y z : Tower R k) :
    tripleProduct x (r • y) z = r • tripleProduct x y z := by
  simp only [tripleProduct, star_smul', smul_mul_assoc', mul_smul_comm', smul_add]

theorem tripleProduct_smul_right (r : R) (x y z : Tower R k) :
    tripleProduct x y (r • z) = r • tripleProduct x y z := by
  simp only [tripleProduct, smul_mul_assoc', mul_smul_comm', smul_add]

omit [TrivialStar R] in
/-- On basis elements the two terms of the triple product are equal or opposite, so it is a multiple
of `2`. -/
theorem tripleProduct_e_mem (a b c : BitVec k) :
    tripleProduct (e R k a) (e R k b) (e R k c) ∈
      LinearMap.range (LinearMap.lsmul R (Tower R k) 2) := by
  have hx : c ^^^ b ^^^ a = a ^^^ b ^^^ c := by
    rw [BitVec.xor_comm c b, BitVec.xor_comm (b ^^^ c) a, BitVec.xor_assoc]
  have h : ∀ s t : Bool, ((if s then -e R k (a ^^^ b ^^^ c) else e R k (a ^^^ b ^^^ c)) +
      if t then -e R k (a ^^^ b ^^^ c) else e R k (a ^^^ b ^^^ c)) ∈
        LinearMap.range (LinearMap.lsmul R (Tower R k) 2) := by
    intro s t
    cases s <;> cases t <;>
      simp only [Bool.false_eq_true, ↓reduceIte, neg_add_cancel, add_neg_cancel, Submodule.zero_mem]
    · exact ⟨e R k (a ^^^ b ^^^ c), two_smul R _⟩
    · exact ⟨-e R k (a ^^^ b ^^^ c), two_smul R _⟩
  have hp : ∀ p q r : BitVec k, ∃ s : Bool, e R k p * star (e R k q) * e R k r =
      if s then -e R k (p ^^^ q ^^^ r) else e R k (p ^^^ q ^^^ r) := by
    intro p q r
    rw [star_e]
    split_ifs <;> cases h₁ : negSign k p q <;> cases h₂ : negSign k (p ^^^ q) r <;>
      simp only [e_mul_e, h₁, h₂, mul_neg, neg_mul, neg_neg, Bool.false_eq_true, ↓reduceIte] <;>
      first
        | exact ⟨true, rfl⟩
        | exact ⟨false, rfl⟩
  obtain ⟨s, hs⟩ := hp a b c
  obtain ⟨t, ht⟩ := hp c b a
  rw [tripleProduct, hs, ht, hx]
  exact h s t

/-- Every triple product of the tower is a multiple of `2`. -/
theorem exists_tripleProduct_eq_two_smul (x y z : Tower R k) :
    ∃ w, tripleProduct x y z = (2 : R) • w := by
  suffices h : tripleProduct x y z ∈ LinearMap.range (LinearMap.lsmul R (Tower R k) 2) by
    obtain ⟨w, hw⟩ := h
    exact ⟨w, hw.symm⟩
  have hs : ∀ u : Tower R k, u ∈ Submodule.span R (Set.range (e R k)) := by
    intro u
    rw [← coe_basis R k, (basis R k).span_eq]
    trivial
  induction hs x using Submodule.span_induction generalizing y z with
  | zero => simp only [tripleProduct, zero_mul, mul_zero, add_zero, Submodule.zero_mem]
  | add u v _ _ hu hv =>
    have h : tripleProduct (u + v) y z = tripleProduct u y z + tripleProduct v y z := by
      simp only [tripleProduct, add_mul, mul_add]
      abel
    rw [h]
    exact add_mem (hu y z) (hv y z)
  | smul r u _ hu =>
    rw [tripleProduct_smul_left]
    exact Submodule.smul_mem _ r (hu y z)
  | mem u hu =>
    obtain ⟨a, rfl⟩ := hu
    induction hs y using Submodule.span_induction generalizing z with
    | zero => simp only [tripleProduct, star_zero, zero_mul, mul_zero, add_zero, Submodule.zero_mem]
    | add u v _ _ hu hv =>
      have h : tripleProduct (e R k a) (u + v) z =
          tripleProduct (e R k a) u z + tripleProduct (e R k a) v z := by
        simp only [tripleProduct, star_add, add_mul, mul_add]
        abel
      rw [h]
      exact add_mem (hu z) (hv z)
    | smul r u _ hu =>
      rw [tripleProduct_smul_mid]
      exact Submodule.smul_mem _ r (hu z)
    | mem u hu =>
      obtain ⟨b, rfl⟩ := hu
      induction hs z using Submodule.span_induction with
      | zero => simp only [tripleProduct, zero_mul, mul_zero, add_zero, Submodule.zero_mem]
      | add u v _ _ hu hv =>
        have h : tripleProduct (e R k a) (e R k b) (u + v) =
            tripleProduct (e R k a) (e R k b) u + tripleProduct (e R k a) (e R k b) v := by
          simp only [tripleProduct, add_mul, mul_add]
          abel
        rw [h]
        exact add_mem hu hv
      | smul r u _ hu =>
        rw [tripleProduct_smul_right]
        exact Submodule.smul_mem _ r hu
      | mem u hu =>
        obtain ⟨c, rfl⟩ := hu
        exact tripleProduct_e_mem a b c

/-- Over a commutative ring with the identity as star, `Tower R k` satisfies the Jordan triple
identity exactly when `k ≤ 3` or `4 = 0`: every triple product is a multiple of `2`, so each term of
the identity is a multiple of `4`. -/
theorem jordanTripleOn_univ_iff_or :
    JordanTripleOn (Set.univ : Set (Tower R k)) ↔ k ≤ 3 ∨ (4 : R) = 0 := by
  constructor
  · intro h
    by_contra hk'
    obtain ⟨hk, h4⟩ := not_or.1 hk'
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ k by omega)
    have h₁ := tripleProduct_sub_eq_associator mul_mul_self_eq' (lift 4 m (e R 4 1#4))
      (lift 4 m (e R 4 4#4)) (lift 4 m (e R 4 10#4))
    rw [sub_eq_zero.2 (h _ trivial _ trivial _ trivial _ trivial _ trivial), ← lift_associator,
      ← lift_associator, ← lift_add, associator_witness_polarized, two_nsmul, ← lift_add,
      ← lift_zero 4 m] at h₁
    have h₂ := lift_injective 4 m h₁
    have h₃ : (4 : R) • e R 4 15#4 = 0 := by
      rw [show (4 : R) = 2 + 2 by norm_num, add_smul, two_smul, ← two_zsmul (e R 4 15#4)]
      exact h₂.symm
    have h₄ := congrArg (dot 4 · (e R 4 15#4)) h₃
    simp only [dot_smul_left, dot_e_self, dot_zero_left, mul_one] at h₄
    exact h4 h₄
  · rintro (hk | h4)
    · have : IsAlternative (Tower R k) :=
        ⟨left_alternative_of_le_three hk, right_alternative_of_le_three hk⟩
      exact jordanTripleOn_univ_of_isAlternative
    · have h0 : ∀ w : Tower R k, (2 : R) • (2 : R) • w = 0 := by
        intro w
        rw [smul_smul, show (2 : R) * 2 = 4 by norm_num, h4, zero_smul]
      intro a _ b _ x _ y _ z _
      obtain ⟨w₁, h₁⟩ := exists_tripleProduct_eq_two_smul x y z
      obtain ⟨w₂, h₂⟩ := exists_tripleProduct_eq_two_smul a b x
      obtain ⟨w₃, h₃⟩ := exists_tripleProduct_eq_two_smul b a y
      obtain ⟨w₄, h₄⟩ := exists_tripleProduct_eq_two_smul a b z
      obtain ⟨u₁, k₁⟩ := exists_tripleProduct_eq_two_smul a b w₁
      obtain ⟨u₂, k₂⟩ := exists_tripleProduct_eq_two_smul w₂ y z
      obtain ⟨u₃, k₃⟩ := exists_tripleProduct_eq_two_smul x w₃ z
      obtain ⟨u₄, k₄⟩ := exists_tripleProduct_eq_two_smul x y w₄
      rw [h₁, h₂, h₃, h₄, tripleProduct_smul_right, tripleProduct_smul_left,
        tripleProduct_smul_mid, tripleProduct_smul_right, k₁, k₂, k₃, k₄, h0, h0, h0, h0,
        sub_zero, add_zero]

/-- Over a commutative ring with the identity as star in which `4 ≠ 0`, `Tower R k` satisfies the
Jordan triple identity exactly at the levels `k ≤ 3`. -/
theorem jordanTripleOn_univ_iff (h4 : (4 : R) ≠ 0) :
    JordanTripleOn (Set.univ : Set (Tower R k)) ↔ k ≤ 3 := by
  rw [jordanTripleOn_univ_iff_or, or_iff_left h4]

end Levels

section Subalgebra

variable {R : Type u} [CommRing R] [StarRing R] [TrivialStar R] {k : ℕ}

/-- A subalgebra that holds `x` holds the norm of `x` times the unit, over every commutative
ring. -/
theorem dot_smul_one_mem (S : NonUnitalSubalgebra R (Tower R k)) {x : Tower R k} (hx : x ∈ S) :
    dot k x x • (1 : Tower R k) ∈ S := by
  have h : dot k x x • (1 : Tower R k) = (2 * re k x) • x - x * x := by
    rw [mul_self_eq_smul_sub x, sub_sub_cancel]
  rw [h]
  exact sub_mem (S.smul_mem _ hx) (S.mul_mem hx hx)

/-- A subalgebra that holds `x` holds the norm of `x` times the conjugate of `x`. -/
theorem dot_smul_star_mem (S : NonUnitalSubalgebra R (Tower R k)) {x : Tower R k} (hx : x ∈ S) :
    dot k x x • star x ∈ S := by
  rw [star_eq_smul_one_sub, smul_sub, smul_comm]
  exact sub_mem (S.smul_mem _ (dot_smul_one_mem S hx)) (S.smul_mem _ hx)

/-- The elements `x + r • 1` with `x` in the subalgebra. -/
def adjoinOne (S : NonUnitalSubalgebra R (Tower R k)) : NonUnitalSubalgebra R (Tower R k) where
  carrier := {u | ∃ x ∈ S, ∃ r : R, u = x + r • 1}
  add_mem' := by
    rintro _ _ ⟨x, hx, r, rfl⟩ ⟨y, hy, s, rfl⟩
    exact ⟨x + y, add_mem hx hy, r + s, by module⟩
  zero_mem' := ⟨0, S.zero_mem, 0, by module⟩
  mul_mem' := by
    rintro _ _ ⟨x, hx, r, rfl⟩ ⟨y, hy, s, rfl⟩
    refine ⟨x * y + s • x + r • y,
      add_mem (add_mem (S.mul_mem hx hy) (S.smul_mem s hx)) (S.smul_mem r hy), r * s, ?_⟩
    simp only [mul_add, add_mul, mul_smul_comm', smul_mul_assoc', mul_one, one_mul]
    module
  smul_mem' := by
    rintro c _ ⟨x, hx, r, rfl⟩
    exact ⟨c • x, S.smul_mem c hx, c * r, by module⟩

/-- An alternative subalgebra of the tower, with or without unit, satisfies the Jordan triple
identity, over every commutative ring with the identity as star: the elements `x + r • 1` form an
alternative subalgebra that holds the conjugates. -/
theorem jordanTripleOn_of_isAlternative (S : NonUnitalSubalgebra R (Tower R k))
    [hS : IsAlternative S] : JordanTripleOn (S : Set (Tower R k)) := by
  have hU : IsAlternative (adjoinOne S) := by
    constructor
    · rintro ⟨_, x, hx, r, rfl⟩ ⟨_, y, hy, s, rfl⟩
      have h : x * (x * y) = x * x * y := congrArg Subtype.val (hS.left_alt ⟨x, hx⟩ ⟨y, hy⟩)
      apply Subtype.ext
      change (x + r • 1) * ((x + r • 1) * (y + s • 1)) = (x + r • 1) * (x + r • 1) * (y + s • 1)
      simp only [mul_add, add_mul, mul_smul_comm', smul_mul_assoc', mul_one, one_mul, h]
    · rintro ⟨_, x, hx, r, rfl⟩ ⟨_, y, hy, s, rfl⟩
      have h : y * x * x = y * (x * x) := congrArg Subtype.val (hS.right_alt ⟨x, hx⟩ ⟨y, hy⟩)
      apply Subtype.ext
      change (y + s • 1) * (x + r • 1) * (x + r • 1) = (y + s • 1) * ((x + r • 1) * (x + r • 1))
      simp only [mul_add, add_mul, mul_smul_comm', smul_mul_assoc', mul_one, one_mul, h]
  have mem : ∀ u ∈ S, u ∈ adjoinOne S := fun u hu => ⟨u, hu, 0, by module⟩
  have hs : ∀ u ∈ S, star u ∈ adjoinOne S := fun u hu =>
    ⟨-u, neg_mem hu, 2 * re k u, by rw [star_eq_smul_one_sub, sub_eq_neg_add]⟩
  intro a ha b hb x hx y hy z hz
  simp only [tripleProduct, star_add, star_mul, star_star]
  exact congrArg Subtype.val (IsAlternative.triple_identity (⟨a, mem a ha⟩ : adjoinOne S)
    ⟨star b, hs b hb⟩ ⟨x, mem x hx⟩ ⟨star y, hs y hy⟩ ⟨z, mem z hz⟩)

end Subalgebra

section OrderedField

variable {R : Type u} [Field R] [PartialOrder R] [IsOrderedAddMonoid R] [StarRing R]
  [TrivialStar R] {k : ℕ}

/-- A subalgebra of the tower that holds a nonzero element holds the unit. -/
theorem one_mem_of_ne_zero (hsq : ∀ r : R, 0 ≤ r * r) (S : NonUnitalSubalgebra R (Tower R k))
    {x : Tower R k} (hx : x ∈ S) (h0 : x ≠ 0) : (1 : Tower R k) ∈ S := by
  have hd : dot k x x ≠ 0 := dot_self_ne_zero hsq h0
  have h1 : (dot k x x)⁻¹ • (dot k x x • (1 : Tower R k)) ∈ S :=
    S.smul_mem _ (dot_smul_one_mem S hx)
  rwa [smul_smul, inv_mul_cancel₀ hd, one_smul] at h1

/-- Every subalgebra of the tower is closed under conjugation. -/
theorem star_mem_of_mem (hsq : ∀ r : R, 0 ≤ r * r) (S : NonUnitalSubalgebra R (Tower R k))
    {x : Tower R k} (hx : x ∈ S) : star x ∈ S := by
  by_cases h0 : x = 0
  · rwa [h0, star_zero, ← h0]
  · rw [star_eq_smul_one_sub]
    exact sub_mem (S.smul_mem _ (one_mem_of_ne_zero hsq S hx h0)) hx

end OrderedField

section Ordered

variable {R : Type u} [CommRing R] [NoZeroDivisors R] [PartialOrder R] [IsOrderedAddMonoid R]
  [StarRing R] [TrivialStar R] {k : ℕ}

/-- Over a commutative ring without zero divisors, with a partial order in which addition is
monotone and squares are nonnegative, and with the identity as star, a subalgebra of `Tower R k`,
with or without unit, satisfies the Jordan triple identity exactly when its product is alternative.
A subalgebra need not hold the unit, but it holds a nonzero multiple of it as soon as it is nonzero.
`jordanTripleOn_of_isAlternative` needs neither the order nor the cancellation.

Without the order the statement fails: `Tower.exists_jordanTripleOn_not_isAlternative` of
`GororobaMath.CayleyDickson.JordanTripleOrder` gives a counterexample at level 4 over every
commutative ring with a square root of `-1` in which `4 ≠ 0`. -/
theorem jordanTripleOn_iff_isAlternative (hsq : ∀ r : R, 0 ≤ r * r)
    (S : NonUnitalSubalgebra R (Tower R k)) :
    JordanTripleOn (S : Set (Tower R k)) ↔ IsAlternative S := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have : Subsingleton (Tower R k) := Module.subsingleton R (Tower R k)
    exact ⟨fun _ => ⟨fun _ _ => Subtype.ext (Subsingleton.elim _ _),
      fun _ _ => Subtype.ext (Subsingleton.elim _ _)⟩,
      fun _ _ _ _ _ _ _ _ _ _ _ => Subsingleton.elim _ _⟩
  constructor
  · intro h
    have h1 : (0 : R) ≤ 1 := by simpa only [mul_one] using hsq 1
    have h2 : (2 : R) ≠ 0 := by
      rw [← one_add_one_eq_two]
      exact fun h' => one_ne_zero ((add_eq_zero_iff_of_nonneg_left h1 h1).1 h').1
    have h4 : ∀ u : Tower R k, 2 • (u + u) = 0 → u = 0 := by
      intro u hu
      have hu' : ((2 : R) * 2) • u = 0 := by
        rw [← hu, mul_smul, two_smul R u, two_smul R (u + u), two_nsmul]
      exact eq_zero_of_smul_eq_zero (mul_ne_zero h2 h2) hu'
    have left : ∀ x ∈ S, ∀ y ∈ S, x * (x * y) = x * x * y := by
      intro x hx y hy
      by_cases h0 : x = 0
      · simp only [h0, zero_mul]
      · have hn := dot_self_ne_zero hsq h0
        have hu := dot_smul_one_mem S hx
        have hj := h y hy _ hu x hx _ hu x hx
        simp only [tripleProduct_smul_left, tripleProduct_smul_mid, tripleProduct_smul_right,
          ← smul_sub, ← smul_add] at hj
        have hj' := sub_eq_zero.2 hj
        rw [← smul_sub, ← smul_sub] at hj'
        have hd := tripleProduct_sub_eq_associator mul_mul_self_eq' x y x
        rw [eq_zero_of_smul_eq_zero hn (eq_zero_of_smul_eq_zero hn hj')] at hd
        exact (sub_eq_zero.1 (h4 _ hd.symm)).symm
    refine ⟨fun x y => Subtype.ext (left x x.2 y y.2), fun x y => Subtype.ext ?_⟩
    change y.1 * x.1 * x.1 = y.1 * (x.1 * x.1)
    by_cases hx : x.1 = 0
    · simp only [hx, mul_zero]
    by_cases hy : y.1 = 0
    · simp only [hy, zero_mul]
    have hs := congrArg star (left _ (dot_smul_star_mem S x.2) _ (dot_smul_star_mem S y.2))
    simp only [star_mul, star_smul', star_star, smul_mul_assoc', mul_smul_comm'] at hs
    have hs' := sub_eq_zero.2 hs
    simp only [← smul_sub] at hs'
    exact (sub_eq_zero.1 (eq_zero_of_smul_eq_zero (dot_self_ne_zero hsq hx)
      (eq_zero_of_smul_eq_zero (dot_self_ne_zero hsq hx)
        (eq_zero_of_smul_eq_zero (dot_self_ne_zero hsq hy) hs'))))
  · intro hS
    exact jordanTripleOn_of_isAlternative S

end Ordered

end Tower

end CayleyDickson
