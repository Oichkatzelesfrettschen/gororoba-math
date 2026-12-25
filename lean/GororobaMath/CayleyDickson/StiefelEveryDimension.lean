/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.AlternativeIdentities
public import GororobaMath.CayleyDickson.CzMatrix
public import GororobaMath.CayleyDickson.Map
public import GororobaMath.CayleyDickson.PureDoublingTransport
public import GororobaMath.CayleyDickson.ScalarMutation

/-!
# Invertible Stiefel elements in every dimension from 64 on

Convention: `Tower R k` is the Cayley-Dickson tower of `GororobaMath.CayleyDickson.Tower` over a
commutative ring whose star is the identity, with
`mk a b * mk c d = mk (a * c - star d * b) (d * a + b * star c)`, basis `e R k p` for
`p : BitVec k`, trace form `dot k` and coordinate of `1` `re k`. Moreno (math/0512517, Section 5)
calls `mk p q` a Stiefel element when `p` and `q` are pure, orthogonal and of equal nonzero norm,
and asks whether each one is a zero divisor. At level 5 each one is
(`Tower.stiefel_zero_divisor_real`). At every level from 6 on some are not: this module proves it
for one element on five basis elements.

Mechanism. For `y = mk (mk a b) (mk c 0)` the equation `y * x = 0` is a system in the four quarters
of `x` (`LeftSystem`). When `a`, `b`, `c` come from the level below, the first halves of the
quarters satisfy the same system and the second halves a system of right products alone
(`RightSystem`), because `mk a 0 * mk u v = mk (a * u) (v * a)` and
`mk u v * mk a 0 = mk (u * a) (v * star a)`. One more doubling carries `RightSystem` for
`a, b, c` into itself and into the one for `star a, star b, star c`. So the zero solution is the
only one at every level once it is at level 4, where three square integer systems of order 64
remain. The exact inverses of the first two are the certificates below; the third is the second
under the automorphism `e_p ↦ χ(p) e_p` with the sign character `χ` that is `-1` on `1`, `2`, `4`
and `1` on `8`.

## Main results

* `Tower.LeftRegular.double`, `Tower.RightRegular.double`, `Tower.regular_lift`: the induction on
  the level, over every commutative ring with a star.
* `Tower.mk_stiefelP_stiefelQ`: the element is `e_12 + e_15 + e_s + e_(s+7) + 2 e_(h+2)` with
  `h = 2 ^ (n - 1)` and `s = h / 2`, at level `n = 4 + m + 2`.
* `Tower.exists_stiefel_regular`: for `k ≥ 5`, level `k + 1` has a Stiefel element with injective
  left multiplication, over every domain of characteristic zero.
* `Tower.exists_stiefel_regular_card_le_five`: over the reals, five basis indices hold all
  coordinates of the two halves of such an element.
* `Tower.exists_stiefel_invertible_real`: over `ℝ` it is a zero divisor on neither side and left
  multiplication by it is bijective.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

universe u

variable {R : Type u} [CommRing R] [StarRing R]

/-- The four halves of `mk (mk a b) (mk c 0) * mk (mk x₁ x₂) (mk x₃ x₄)` vanish. -/
def LeftSystem {k : ℕ} (a b c x₁ x₂ x₃ x₄ : Tower R k) : Prop :=
  a * x₁ - star x₂ * b - star x₃ * c = 0 ∧ x₂ * a + b * star x₁ + x₄ * star c = 0 ∧
    x₃ * a - star b * x₄ + c * star x₁ = 0 ∧ b * x₃ + x₄ * star a - x₂ * c = 0

/-- The form that `LeftSystem` takes on the second half of a double: right products alone. -/
def RightSystem {k : ℕ} (a b c x₁ x₂ x₃ x₄ : Tower R k) : Prop :=
  x₁ * a + x₂ * star b + x₃ * star c = 0 ∧ x₂ * star a - x₁ * b + x₄ * c = 0 ∧
    x₃ * star a - x₄ * star b - x₁ * c = 0 ∧ x₃ * b + x₄ * a - x₂ * star c = 0

/-- `LeftSystem` has the zero solution alone. -/
def LeftRegular {k : ℕ} (a b c : Tower R k) : Prop :=
  ∀ x₁ x₂ x₃ x₄, LeftSystem a b c x₁ x₂ x₃ x₄ → x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 ∧ x₄ = 0

/-- `RightSystem` has the zero solution alone. -/
def RightRegular {k : ℕ} (a b c : Tower R k) : Prop :=
  ∀ x₁ x₂ x₃ x₄, RightSystem a b c x₁ x₂ x₃ x₄ → x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 ∧ x₄ = 0

theorem mk_zero_mul_mk {k : ℕ} (a u v : Tower R k) : mk a 0 * mk u v = mk (a * u) (v * a) := by
  rw [mk_mul_mk, mul_zero, sub_zero, zero_mul, add_zero]

theorem mk_mul_mk_zero {k : ℕ} (a u v : Tower R k) :
    mk u v * mk a 0 = mk (u * a) (v * star a) := by
  rw [mk_mul_mk, star_zero, zero_mul, zero_mul, sub_zero, zero_add]

theorem star_mk_zero {k : ℕ} (a : Tower R k) : star (mk a 0) = mk (star a) 0 := by
  rw [star_mk, neg_zero]

omit [CommRing R] [StarRing R] in
private theorem exists_mk {k : ℕ} (x : Tower R (k + 1)) : ∃ u v : Tower R k, x = mk u v := by
  rcases x with ⟨u, v⟩
  exact ⟨u, v, rfl⟩

/-- One doubling carries `RightSystem` for `a, b, c` into itself on the first halves and into the
system for `star a, star b, star c` on the second halves. -/
theorem RightRegular.double {k : ℕ} {a b c : Tower R k} (h : RightRegular a b c)
    (h' : RightRegular (star a) (star b) (star c)) :
    RightRegular (mk a 0) (mk b 0) (mk c 0) := by
  intro x₁ x₂ x₃ x₄ hx
  obtain ⟨u₁, v₁, rfl⟩ := exists_mk x₁
  obtain ⟨u₂, v₂, rfl⟩ := exists_mk x₂
  obtain ⟨u₃, v₃, rfl⟩ := exists_mk x₃
  obtain ⟨u₄, v₄, rfl⟩ := exists_mk x₄
  simp only [RightSystem, star_mk_zero, mk_mul_mk_zero, add_mk, sub_mk, star_star, zero_eq_mk,
    mk_inj] at hx
  obtain ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩, ⟨h3, h3'⟩, h4, h4'⟩ := hx
  obtain ⟨r1, r2, r3, r4⟩ := h u₁ u₂ u₃ u₄ ⟨h1, h2, h3, h4⟩
  obtain ⟨s1, s2, s3, s4⟩ := h' v₁ v₂ v₃ v₄
    ⟨by rwa [star_star, star_star], by rwa [star_star], by rwa [star_star, star_star],
      by rwa [star_star]⟩
  rw [r1, r2, r3, r4, s1, s2, s3, s4]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- One doubling carries `LeftSystem` into itself on the first halves and into `RightSystem` on the
second halves. -/
theorem LeftRegular.double {k : ℕ} {a b c : Tower R k} (h : LeftRegular a b c)
    (h' : RightRegular a b c) : LeftRegular (mk a 0) (mk b 0) (mk c 0) := by
  intro x₁ x₂ x₃ x₄ hx
  obtain ⟨u₁, v₁, rfl⟩ := exists_mk x₁
  obtain ⟨u₂, v₂, rfl⟩ := exists_mk x₂
  obtain ⟨u₃, v₃, rfl⟩ := exists_mk x₃
  obtain ⟨u₄, v₄, rfl⟩ := exists_mk x₄
  simp only [LeftSystem, star_mk_zero] at hx
  simp only [star_mk, mk_mul_mk_zero, mk_zero_mul_mk, add_mk, sub_mk, zero_eq_mk, mk_inj, neg_mul,
    star_star, sub_neg_eq_add, ← sub_eq_add_neg] at hx
  obtain ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩, ⟨h3, h3'⟩, h4, h4'⟩ := hx
  obtain ⟨r1, r2, r3, r4⟩ := h u₁ u₂ u₃ u₄ ⟨h1, h2, h3, h4⟩
  obtain ⟨s1, s2, s3, s4⟩ := h' v₁ v₂ v₃ v₄ ⟨h1', h2', h3', h4'⟩
  rw [r1, r2, r3, r4, s1, s2, s3, s4]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem lift_star (j : ℕ) : ∀ (m : ℕ) (x : Tower R j), lift j m (star x) = star (lift j m x)
  | 0, _ => rfl
  | m + 1, x => by
    change mk (lift j m (star x)) 0 = star (mk (lift j m x) 0)
    rw [lift_star j m x, star_mk_zero]

/-- Regularity of the three systems at one level gives regularity at every later level. -/
theorem regular_lift {j : ℕ} {a b c : Tower R j} (h : LeftRegular a b c) (hr : RightRegular a b c)
    (hs : RightRegular (star a) (star b) (star c)) (m : ℕ) :
    LeftRegular (lift j m a) (lift j m b) (lift j m c) ∧
      RightRegular (lift j m a) (lift j m b) (lift j m c) ∧
      RightRegular (star (lift j m a)) (star (lift j m b)) (star (lift j m c)) := by
  induction m with
  | zero => exact ⟨h, hr, hs⟩
  | succ m ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    refine ⟨i1.double i2, i2.double i3, ?_⟩
    change RightRegular (star (mk (lift j m a) 0)) (star (mk (lift j m b) 0))
      (star (mk (lift j m c) 0))
    rw [star_mk_zero, star_mk_zero, star_mk_zero]
    exact i3.double (by rwa [star_star, star_star, star_star])

/-- Left multiplication by `mk (mk a b) (mk c 0)` is injective when `LeftSystem` is regular. -/
theorem LeftRegular.mul_eq_zero {k : ℕ} {a b c : Tower R k} (h : LeftRegular a b c)
    {x : Tower R (k + 1 + 1)} (hx : mk (mk a b) (mk c 0) * x = 0) : x = 0 := by
  obtain ⟨r, s, rfl⟩ := exists_mk x
  obtain ⟨x₁, x₂, rfl⟩ := exists_mk r
  obtain ⟨x₃, x₄, rfl⟩ := exists_mk s
  simp only [mk_mul_mk, star_mk, star_star, star_zero, star_neg, mul_zero, zero_mul, add_mk, sub_mk,
    zero_eq_mk, mk_inj, neg_mul, sub_zero, add_zero, zero_sub, sub_neg_eq_add,
    ← sub_eq_add_neg] at hx
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
  obtain ⟨r1, r2, r3, r4⟩ := h x₁ x₂ x₃ x₄ ⟨h1, h2, h3, h4⟩
  rw [r1, r2, r3, r4]
  rfl

section Coordinates

variable [TrivialStar R]

theorem repr_star {k : ℕ} (x : Tower R k) (w : BitVec k) :
    (basis R k).repr (star x) w =
      if w = 0#k then (basis R k).repr x w else -(basis R k).repr x w := by
  have h : star x = (2 * re k x) • (1 : Tower R k) - x := eq_sub_of_add_eq (star_add_self k x)
  rw [h, _root_.map_sub, _root_.map_smul, sub_apply, smul_apply, repr_one_apply, re_eq_repr_zero]
  by_cases hw : w = 0#k
  · subst hw
    simp only [↓reduceIte, smul_eq_mul, mul_one]
    ring
  · simp only [Ne.symm hw, hw, ↓reduceIte, smul_eq_mul, mul_zero, zero_sub]

end Coordinates

section Certificates

omit [StarRing R] in
/-- The exact inverse of the left system at level 4: 64 times each coordinate is an integer
combination of its 64 equations. -/
private theorem left_certificate [IsDomain R] [CharZero R] (f₁ f₂ f₃ f₄ : BitVec 4 → R)
    (h0 : -f₁ 12#4 - f₁ 15#4 - f₂ 0#4 - f₂ 7#4 - 2 * f₃ 2#4 = 0)
    (h1 : -f₁ 13#4 - f₁ 14#4 + f₂ 1#4 - f₂ 6#4 - 2 * f₃ 3#4 = 0)
    (h2 : f₁ 13#4 - f₁ 14#4 + f₂ 2#4 + f₂ 5#4 - 2 * f₃ 0#4 = 0)
    (h3 : f₁ 12#4 - f₁ 15#4 + f₂ 3#4 + f₂ 4#4 + 2 * f₃ 1#4 = 0)
    (h4 : -f₁ 8#4 - f₁ 11#4 - f₂ 3#4 + f₂ 4#4 + 2 * f₃ 6#4 = 0)
    (h5 : f₁ 9#4 - f₁ 10#4 - f₂ 2#4 + f₂ 5#4 + 2 * f₃ 7#4 = 0)
    (h6 : f₁ 9#4 + f₁ 10#4 + f₂ 1#4 + f₂ 6#4 - 2 * f₃ 4#4 = 0)
    (h7 : -f₁ 8#4 + f₁ 11#4 - f₂ 0#4 + f₂ 7#4 - 2 * f₃ 5#4 = 0)
    (h8 : f₁ 4#4 + f₁ 7#4 + f₂ 8#4 + f₂ 15#4 + 2 * f₃ 10#4 = 0)
    (h9 : -f₁ 5#4 - f₁ 6#4 + f₂ 9#4 + f₂ 14#4 + 2 * f₃ 11#4 = 0)
    (h10 : f₁ 5#4 - f₁ 6#4 + f₂ 10#4 - f₂ 13#4 - 2 * f₃ 8#4 = 0)
    (h11 : f₁ 4#4 - f₁ 7#4 + f₂ 11#4 - f₂ 12#4 - 2 * f₃ 9#4 = 0)
    (h12 : f₁ 0#4 - f₁ 3#4 + f₂ 11#4 + f₂ 12#4 - 2 * f₃ 14#4 = 0)
    (h13 : f₁ 1#4 - f₁ 2#4 + f₂ 10#4 + f₂ 13#4 - 2 * f₃ 15#4 = 0)
    (h14 : f₁ 1#4 + f₁ 2#4 - f₂ 9#4 + f₂ 14#4 + 2 * f₃ 12#4 = 0)
    (h15 : f₁ 0#4 + f₁ 3#4 - f₂ 8#4 + f₂ 15#4 + 2 * f₃ 13#4 = 0)
    (h16 : f₁ 0#4 + f₁ 7#4 - f₂ 12#4 - f₂ 15#4 + 2 * f₄ 2#4 = 0)
    (h17 : -f₁ 1#4 - f₁ 6#4 + f₂ 13#4 + f₂ 14#4 + 2 * f₄ 3#4 = 0)
    (h18 : -f₁ 2#4 + f₁ 5#4 - f₂ 13#4 + f₂ 14#4 - 2 * f₄ 0#4 = 0)
    (h19 : -f₁ 3#4 + f₁ 4#4 - f₂ 12#4 + f₂ 15#4 - 2 * f₄ 1#4 = 0)
    (h20 : -f₁ 3#4 - f₁ 4#4 + f₂ 8#4 + f₂ 11#4 - 2 * f₄ 6#4 = 0)
    (h21 : -f₁ 2#4 - f₁ 5#4 - f₂ 9#4 + f₂ 10#4 - 2 * f₄ 7#4 = 0)
    (h22 : f₁ 1#4 - f₁ 6#4 - f₂ 9#4 - f₂ 10#4 + 2 * f₄ 4#4 = 0)
    (h23 : f₁ 0#4 - f₁ 7#4 + f₂ 8#4 - f₂ 11#4 + 2 * f₄ 5#4 = 0)
    (h24 : -f₁ 8#4 + f₁ 15#4 - f₂ 4#4 - f₂ 7#4 - 2 * f₄ 10#4 = 0)
    (h25 : -f₁ 9#4 + f₁ 14#4 + f₂ 5#4 + f₂ 6#4 - 2 * f₄ 11#4 = 0)
    (h26 : -f₁ 10#4 - f₁ 13#4 - f₂ 5#4 + f₂ 6#4 + 2 * f₄ 8#4 = 0)
    (h27 : -f₁ 11#4 - f₁ 12#4 - f₂ 4#4 + f₂ 7#4 + 2 * f₄ 9#4 = 0)
    (h28 : f₁ 11#4 - f₁ 12#4 + f₂ 0#4 + f₂ 3#4 + 2 * f₄ 14#4 = 0)
    (h29 : f₁ 10#4 - f₁ 13#4 - f₂ 1#4 + f₂ 2#4 + 2 * f₄ 15#4 = 0)
    (h30 : -f₁ 9#4 - f₁ 14#4 - f₂ 1#4 - f₂ 2#4 - 2 * f₄ 12#4 = 0)
    (h31 : -f₁ 8#4 - f₁ 15#4 + f₂ 0#4 - f₂ 3#4 - 2 * f₄ 13#4 = 0)
    (h32 : 2 * f₁ 2#4 - f₃ 12#4 - f₃ 15#4 - f₄ 0#4 - f₄ 7#4 = 0)
    (h33 : -2 * f₁ 3#4 + f₃ 13#4 + f₃ 14#4 - f₄ 1#4 + f₄ 6#4 = 0)
    (h34 : 2 * f₁ 0#4 - f₃ 13#4 + f₃ 14#4 - f₄ 2#4 - f₄ 5#4 = 0)
    (h35 : 2 * f₁ 1#4 - f₃ 12#4 + f₃ 15#4 - f₄ 3#4 - f₄ 4#4 = 0)
    (h36 : 2 * f₁ 6#4 + f₃ 8#4 + f₃ 11#4 + f₄ 3#4 - f₄ 4#4 = 0)
    (h37 : 2 * f₁ 7#4 - f₃ 9#4 + f₃ 10#4 + f₄ 2#4 - f₄ 5#4 = 0)
    (h38 : -2 * f₁ 4#4 - f₃ 9#4 - f₃ 10#4 - f₄ 1#4 - f₄ 6#4 = 0)
    (h39 : -2 * f₁ 5#4 + f₃ 8#4 - f₃ 11#4 + f₄ 0#4 - f₄ 7#4 = 0)
    (h40 : 2 * f₁ 10#4 - f₃ 4#4 - f₃ 7#4 - f₄ 8#4 - f₄ 15#4 = 0)
    (h41 : 2 * f₁ 11#4 + f₃ 5#4 + f₃ 6#4 - f₄ 9#4 - f₄ 14#4 = 0)
    (h42 : -2 * f₁ 8#4 - f₃ 5#4 + f₃ 6#4 - f₄ 10#4 + f₄ 13#4 = 0)
    (h43 : -2 * f₁ 9#4 - f₃ 4#4 + f₃ 7#4 - f₄ 11#4 + f₄ 12#4 = 0)
    (h44 : -2 * f₁ 14#4 + f₃ 0#4 + f₃ 3#4 - f₄ 11#4 - f₄ 12#4 = 0)
    (h45 : -2 * f₁ 15#4 - f₃ 1#4 + f₃ 2#4 - f₄ 10#4 - f₄ 13#4 = 0)
    (h46 : 2 * f₁ 12#4 - f₃ 1#4 - f₃ 2#4 + f₄ 9#4 - f₄ 14#4 = 0)
    (h47 : 2 * f₁ 13#4 + f₃ 0#4 - f₃ 3#4 + f₄ 8#4 - f₄ 15#4 = 0)
    (h48 : 2 * f₂ 2#4 + f₃ 0#4 - f₃ 7#4 + f₄ 12#4 + f₄ 15#4 = 0)
    (h49 : 2 * f₂ 3#4 + f₃ 1#4 + f₃ 6#4 - f₄ 13#4 - f₄ 14#4 = 0)
    (h50 : -2 * f₂ 0#4 + f₃ 2#4 - f₃ 5#4 + f₄ 13#4 - f₄ 14#4 = 0)
    (h51 : -2 * f₂ 1#4 + f₃ 3#4 - f₃ 4#4 + f₄ 12#4 - f₄ 15#4 = 0)
    (h52 : -2 * f₂ 6#4 + f₃ 3#4 + f₃ 4#4 - f₄ 8#4 - f₄ 11#4 = 0)
    (h53 : -2 * f₂ 7#4 + f₃ 2#4 + f₃ 5#4 + f₄ 9#4 - f₄ 10#4 = 0)
    (h54 : 2 * f₂ 4#4 - f₃ 1#4 + f₃ 6#4 + f₄ 9#4 + f₄ 10#4 = 0)
    (h55 : 2 * f₂ 5#4 + f₃ 0#4 + f₃ 7#4 - f₄ 8#4 + f₄ 11#4 = 0)
    (h56 : -2 * f₂ 10#4 + f₃ 8#4 - f₃ 15#4 + f₄ 4#4 + f₄ 7#4 = 0)
    (h57 : -2 * f₂ 11#4 + f₃ 9#4 - f₃ 14#4 - f₄ 5#4 - f₄ 6#4 = 0)
    (h58 : 2 * f₂ 8#4 + f₃ 10#4 + f₃ 13#4 + f₄ 5#4 - f₄ 6#4 = 0)
    (h59 : 2 * f₂ 9#4 + f₃ 11#4 + f₃ 12#4 + f₄ 4#4 - f₄ 7#4 = 0)
    (h60 : 2 * f₂ 14#4 - f₃ 11#4 + f₃ 12#4 - f₄ 0#4 - f₄ 3#4 = 0)
    (h61 : 2 * f₂ 15#4 - f₃ 10#4 + f₃ 13#4 + f₄ 1#4 - f₄ 2#4 = 0)
    (h62 : -2 * f₂ 12#4 + f₃ 9#4 + f₃ 14#4 + f₄ 1#4 + f₄ 2#4 = 0)
    (h63 : -2 * f₂ 13#4 + f₃ 8#4 + f₃ 15#4 - f₄ 0#4 + f₄ 3#4 = 0)
    : (∀ w, f₁ w = 0) ∧ (∀ w, f₂ w = 0) ∧ (∀ w, f₃ w = 0) ∧ (∀ w, f₄ w = 0) := by
  refine ⟨fun w => ?_, fun w => ?_, fun w => ?_, fun w => ?_⟩ <;> fin_cases w
  · exact (mul_eq_zero.1 (show (8 : R) * f₁ 0#4 = 0 by linear_combination h12 + h15 + h16 + h23 +
    2 * h34)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (32 : R) * f₁ 1#4 = 0 by linear_combination 2 * h13 + 10 * h14 - 2
    * h17 + 26 * h18 - 18 * h21 + 10 * h22 + 4 * h35 + 4 * h36 + 22 * h39 - 13 * h56 + h59 - 17 *
    h60 - 13 * h63)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (4 : R) * f₁ 2#4 = 0 by linear_combination -2 * h18 + h32 - h39 +
    h60 + h63)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (16 : R) * f₁ 3#4 = 0 by linear_combination 11 * h8 + h11 - 4 *
    h12 + 11 * h16 - 4 * h19 - 4 * h20 - 7 * h23 - 2 * h33 - 14 * h37 + 6 * h38 + 2 * h61 - 6 *
    h62)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (16 : R) * f₁ 4#4 = 0 by linear_combination -5 * h8 + h11 - 4 *
    h12 + 3 * h16 + 4 * h19 + 4 * h20 + h23 - 2 * h33 + 2 * h37 - 10 * h38 + 2 * h61 - 6 *
    h62)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (32 : R) * f₁ 5#4 = 0 by linear_combination -16 * h9 + 16 * h10 +
    14 * h13 - 26 * h14 + 18 * h17 - 106 * h18 + 66 * h21 - 26 * h22 + 28 * h35 - 4 * h36 - 86 *
    h39 + 61 * h56 + 15 * h59 + 65 * h60 + 61 * h63)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (32 : R) * f₁ 6#4 = 0 by linear_combination -6 * h13 + 2 * h14 -
    10 * h17 + 34 * h18 - 26 * h21 + 18 * h22 - 12 * h35 + 20 * h36 + 30 * h39 - 25 * h56 - 3 *
    h59 - 13 * h60 - 25 * h63)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (32 : R) * f₁ 7#4 = 0 by linear_combination -79 * h8 - 21 * h11 +
    16 * h12 + 4 * h15 - 59 * h16 + 36 * h19 - 4 * h20 + 23 * h23 - 22 * h33 + 8 * h34 + 86 * h37
    - 30 * h38 - 16 * h57 + 32 * h58 - 10 * h61 + 30 * h62)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (64 : R) * f₁ 8#4 = 0 by linear_combination -44 * h3 + 20 * h4 +
    158 * h7 - 105 * h24 - 19 * h27 - 125 * h28 - 137 * h31 - 16 * h41 + 38 * h45 - 50 * h46 + 26
    * h49 - 210 * h50 + 122 * h53 - 50 * h54)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (4 : R) * f₁ 9#4 = 0 by linear_combination 2 * h5 + h40 - h43 +
    h48 - h55)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (4 : R) * f₁ 10#4 = 0 by linear_combination -2 * h5 + 2 * h29 - 2
    * h30 + h44 + h47 - 3 * h48 + h55)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (64 : R) * f₁ 11#4 = 0 by linear_combination -4 * h3 - 4 * h4 + 42
    * h7 - 19 * h24 - h27 - 15 * h28 - 19 * h31 + 16 * h41 + 2 * h45 - 6 * h46 - 2 * h49 - 38 *
    h50 + 30 * h53 - 6 * h54)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (16 : R) * f₁ 12#4 = 0 by linear_combination -2 * h0 + 4 * h3 + 4
    * h4 - 8 * h7 + 5 * h24 - h27 + 11 * h28 + 7 * h31 - 4 * h42 - 2 * h45 + 10 * h46 - 2 * h49 +
    14 * h50 - 6 * h53 - 2 * h54)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (32 : R) * f₁ 13#4 = 0 by linear_combination -2 * h1 - 14 * h5 + 6
    * h6 - 16 * h26 + 2 * h29 - 6 * h30 - 19 * h40 - h43 + 4 * h44 + 8 * h47 - 11 * h48 + 4 * h51
    - 4 * h52 - h55)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (32 : R) * f₁ 14#4 = 0 by linear_combination -10 * h1 + 26 * h5 -
    2 * h6 + 16 * h26 - 6 * h29 + 18 * h30 + 25 * h40 + 3 * h43 - 20 * h44 + 25 * h48 - 12 * h51
    + 12 * h52 - 5 * h55)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (8 : R) * f₁ 15#4 = 0 by linear_combination -h0 - h7 + 4 * h24 +
    h28 + h31 - 2 * h42 - 2 * h45 + 2 * h50 - 2 * h53 + 2 * h54)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (64 : R) * f₂ 0#4 = 0 by linear_combination -8 * h0 - 44 * h3 - 12
    * h4 + 118 * h7 - 105 * h24 - 19 * h27 - 117 * h28 - 97 * h31 - 16 * h41 + 48 * h42 + 22 *
    h45 - 50 * h46 + 26 * h49 - 194 * h50 + 106 * h53 - 34 * h54)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (32 : R) * f₂ 1#4 = 0 by linear_combination 2 * h1 - 18 * h5 + 10
    * h6 - 2 * h29 - 10 * h30 - 13 * h40 + h43 + 4 * h44 - 13 * h48 - 4 * h51 + 4 * h52 + 9 *
    h55)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (32 : R) * f₂ 2#4 = 0 by linear_combination -26 * h1 + 16 * h2 +
    106 * h5 - 34 * h6 - 16 * h25 + 48 * h26 - 22 * h29 + 50 * h30 + 105 * h40 + 19 * h43 - 28 *
    h44 - 8 * h47 + 97 * h48 - 44 * h51 + 12 * h52 - 29 * h55)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (16 : R) * f₂ 3#4 = 0 by linear_combination 4 * h3 - 4 * h4 - 18 *
    h7 + 11 * h24 + h27 + 15 * h28 + 11 * h31 - 2 * h45 + 6 * h46 + 2 * h49 + 22 * h50 - 14 * h53
    + 6 * h54)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (16 : R) * f₂ 4#4 = 0 by linear_combination 4 * h3 - 4 * h4 + 2 *
    h7 + 5 * h24 - h27 - 7 * h28 - 3 * h31 + 2 * h45 - 6 * h46 - 2 * h49 - 6 * h50 - 2 * h53 + 10
    * h54)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (32 : R) * f₂ 5#4 = 0 by linear_combination 18 * h1 - 66 * h5 + 26
    * h6 + 16 * h25 - 16 * h26 + 14 * h29 - 26 * h30 - 61 * h40 - 15 * h43 + 12 * h44 + 8 * h47 -
    53 * h48 + 28 * h51 + 4 * h52 + 33 * h55)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (32 : R) * f₂ 6#4 = 0 by linear_combination -10 * h1 + 26 * h5 -
    18 * h6 - 6 * h29 + 2 * h30 + 25 * h40 + 3 * h43 + 4 * h44 - 8 * h47 + 17 * h48 - 12 * h51 -
    20 * h52 - 13 * h55)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (64 : R) * f₂ 7#4 = 0 by linear_combination -8 * h0 + 28 * h3 - 4
    * h4 - 46 * h7 + 53 * h24 + 23 * h27 + 33 * h28 + 29 * h31 + 16 * h41 - 16 * h42 + 2 * h45 +
    10 * h46 - 18 * h49 + 58 * h50 - 66 * h53 + 26 * h54)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (64 : R) * f₂ 8#4 = 0 by linear_combination 105 * h8 + 19 * h11 -
    20 * h12 - 32 * h15 + 105 * h16 - 44 * h19 - 20 * h20 - 53 * h23 + 26 * h33 - 122 * h37 + 50
    * h38 + 16 * h57 + 38 * h61 - 50 * h62)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (4 : R) * f₂ 9#4 = 0 by linear_combination 2 * h18 - 2 * h21 + 2 *
    h39 - h56 + h59 - h60 - h63)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (2 : R) * f₂ 10#4 = 0 by linear_combination h13 - h14 - 3 * h18 +
    h21 - 2 * h39 + 2 * h60 + 2 * h63)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (64 : R) * f₂ 11#4 = 0 by linear_combination 19 * h8 + h11 + 4 *
    h12 + 19 * h16 - 4 * h19 + 4 * h20 - 23 * h23 - 2 * h33 - 30 * h37 + 6 * h38 - 16 * h57 + 2 *
    h61 - 6 * h62)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (64 : R) * f₂ 12#4 = 0 by linear_combination 125 * h8 + 15 * h11 -
    44 * h12 - 8 * h15 + 117 * h16 - 60 * h19 + 28 * h20 - 33 * h23 + 34 * h33 - 16 * h34 - 130 *
    h37 + 26 * h38 + 16 * h57 - 64 * h58 + 30 * h61 - 90 * h62)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (32 : R) * f₂ 13#4 = 0 by linear_combination -16 * h10 - 2 * h13 +
    6 * h14 + 2 * h17 + 22 * h18 - 14 * h21 + 6 * h22 - 4 * h35 - 4 * h36 + 10 * h39 - 19 * h56 -
    h59 - 15 * h60 - 19 * h63)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (32 : R) * f₂ 14#4 = 0 by linear_combination 16 * h10 + 6 * h13 -
    18 * h14 + 10 * h17 - 50 * h18 + 26 * h21 - 2 * h22 + 12 * h35 + 12 * h36 - 30 * h39 + 25 *
    h56 + 3 * h59 + 45 * h60 + 25 * h63)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (64 : R) * f₂ 15#4 = 0 by linear_combination 137 * h8 + 19 * h11 -
    28 * h12 - 8 * h15 + 97 * h16 - 44 * h19 + 12 * h20 - 29 * h23 + 26 * h33 - 16 * h34 - 122 *
    h37 + 50 * h38 + 16 * h57 - 64 * h58 + 38 * h61 - 50 * h62)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (8 : R) * f₃ 0#4 = 0 by linear_combination -2 * h2 + h44 + h47 +
    h48 + h55)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (32 : R) * f₃ 1#4 = 0 by linear_combination 4 * h3 + 4 * h4 + 22 *
    h7 - 13 * h24 + h27 - 17 * h28 - 13 * h31 - 2 * h45 - 10 * h46 + 2 * h49 - 26 * h50 + 18 *
    h53 - 10 * h54)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (4 : R) * f₃ 2#4 = 0 by linear_combination -h0 - h7 + h28 + h31 +
    2 * h50)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (16 : R) * f₃ 3#4 = 0 by linear_combination -2 * h1 - 14 * h5 + 6
    * h6 + 2 * h29 - 6 * h30 - 11 * h40 - h43 + 4 * h44 - 11 * h48 + 4 * h51 + 4 * h52 + 7 *
    h55)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (16 : R) * f₃ 4#4 = 0 by linear_combination -2 * h1 + 2 * h5 - 10
    * h6 + 2 * h29 - 6 * h30 + 5 * h40 - h43 + 4 * h44 - 3 * h48 - 4 * h51 - 4 * h52 -
    h55)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (32 : R) * f₃ 5#4 = 0 by linear_combination 28 * h3 - 4 * h4 - 86
    * h7 + 61 * h24 + 15 * h27 + 65 * h28 + 61 * h31 + 16 * h41 - 16 * h42 - 14 * h45 + 26 * h46
    - 18 * h49 + 106 * h50 - 66 * h53 + 26 * h54)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (32 : R) * f₃ 6#4 = 0 by linear_combination -12 * h3 + 20 * h4 +
    30 * h7 - 25 * h24 - 3 * h27 - 13 * h28 - 25 * h31 + 6 * h45 - 2 * h46 + 10 * h49 - 34 * h50
    + 26 * h53 - 18 * h54)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (32 : R) * f₃ 7#4 = 0 by linear_combination -22 * h1 + 8 * h2 + 86
    * h5 - 30 * h6 - 16 * h25 + 32 * h26 - 10 * h29 + 30 * h30 + 79 * h40 + 21 * h43 - 16 * h44 -
    4 * h47 + 59 * h48 - 36 * h51 + 4 * h52 - 23 * h55)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (64 : R) * f₃ 8#4 = 0 by linear_combination -16 * h9 + 38 * h13 -
    50 * h14 + 26 * h17 - 210 * h18 + 122 * h21 - 50 * h22 + 44 * h35 - 20 * h36 - 158 * h39 +
    105 * h56 + 19 * h59 + 125 * h60 + 137 * h63)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (4 : R) * f₃ 9#4 = 0 by linear_combination h8 - h11 + h16 - h23 -
    2 * h37)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (4 : R) * f₃ 10#4 = 0 by linear_combination h12 + h15 - 3 * h16 +
    h23 + 2 * h37 - 2 * h61 + 2 * h62)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (64 : R) * f₃ 11#4 = 0 by linear_combination 16 * h9 + 2 * h13 - 6
    * h14 - 2 * h17 - 38 * h18 + 30 * h21 - 6 * h22 + 4 * h35 + 4 * h36 - 42 * h39 + 19 * h56 +
    h59 + 15 * h60 + 19 * h63)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (16 : R) * f₃ 12#4 = 0 by linear_combination -4 * h10 - 2 * h13 +
    10 * h14 - 2 * h17 + 14 * h18 - 6 * h21 - 2 * h22 - 2 * h32 - 4 * h35 - 4 * h36 + 8 * h39 - 5
    * h56 + h59 - 11 * h60 - 7 * h63)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (32 : R) * f₃ 13#4 = 0 by linear_combination -19 * h8 - h11 + 4 *
    h12 + 8 * h15 - 11 * h16 + 4 * h19 - 4 * h20 - h23 + 2 * h33 + 14 * h37 - 6 * h38 + 16 * h58
    - 2 * h61 + 6 * h62)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (32 : R) * f₃ 14#4 = 0 by linear_combination 25 * h8 + 3 * h11 -
    20 * h12 + 25 * h16 - 12 * h19 + 12 * h20 - 5 * h23 + 10 * h33 - 26 * h37 + 2 * h38 - 16 *
    h58 + 6 * h61 - 18 * h62)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (8 : R) * f₃ 15#4 = 0 by linear_combination -2 * h10 - 2 * h13 + 2
    * h18 - 2 * h21 + 2 * h22 - h32 + h39 - 4 * h56 - h60 - h63)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (64 : R) * f₄ 0#4 = 0 by linear_combination -16 * h9 + 48 * h10 +
    22 * h13 - 50 * h14 + 26 * h17 - 194 * h18 + 106 * h21 - 34 * h22 - 8 * h32 + 44 * h35 + 12 *
    h36 - 118 * h39 + 105 * h56 + 19 * h59 + 117 * h60 + 97 * h63)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (32 : R) * f₄ 1#4 = 0 by linear_combination -13 * h8 + h11 + 4 *
    h12 - 13 * h16 - 4 * h19 + 4 * h20 + 9 * h23 - 2 * h33 + 18 * h37 - 10 * h38 + 2 * h61 + 10 *
    h62)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (32 : R) * f₄ 2#4 = 0 by linear_combination 105 * h8 + 19 * h11 -
    28 * h12 - 8 * h15 + 97 * h16 - 44 * h19 + 12 * h20 - 29 * h23 + 26 * h33 - 16 * h34 - 106 *
    h37 + 34 * h38 + 16 * h57 - 48 * h58 + 22 * h61 - 50 * h62)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (16 : R) * f₄ 3#4 = 0 by linear_combination -2 * h13 + 6 * h14 + 2
    * h17 + 22 * h18 - 14 * h21 + 6 * h22 - 4 * h35 + 4 * h36 + 18 * h39 - 11 * h56 - h59 - 15 *
    h60 - 11 * h63)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (16 : R) * f₄ 4#4 = 0 by linear_combination 2 * h13 - 6 * h14 - 2
    * h17 - 6 * h18 - 2 * h21 + 10 * h22 - 4 * h35 + 4 * h36 - 2 * h39 - 5 * h56 + h59 + 7 * h60
    + 3 * h63)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (32 : R) * f₄ 5#4 = 0 by linear_combination -61 * h8 - 15 * h11 +
    12 * h12 + 8 * h15 - 53 * h16 + 28 * h19 + 4 * h20 + 33 * h23 - 18 * h33 + 66 * h37 - 26 *
    h38 - 16 * h57 + 16 * h58 - 14 * h61 + 26 * h62)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (32 : R) * f₄ 6#4 = 0 by linear_combination 25 * h8 + 3 * h11 + 4
    * h12 - 8 * h15 + 17 * h16 - 12 * h19 - 20 * h20 - 13 * h23 + 10 * h33 - 26 * h37 + 18 * h38
    + 6 * h61 - 2 * h62)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (64 : R) * f₄ 7#4 = 0 by linear_combination 16 * h9 - 16 * h10 + 2
    * h13 + 10 * h14 - 18 * h17 + 58 * h18 - 66 * h21 + 26 * h22 - 8 * h32 - 28 * h35 + 4 * h36 +
    46 * h39 - 53 * h56 - 23 * h59 - 33 * h60 - 29 * h63)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (64 : R) * f₄ 8#4 = 0 by linear_combination 26 * h1 - 122 * h5 +
    50 * h6 + 16 * h25 + 38 * h29 - 50 * h30 - 105 * h40 - 19 * h43 + 20 * h44 + 32 * h47 - 105 *
    h48 + 44 * h51 + 20 * h52 + 53 * h55)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (4 : R) * f₄ 9#4 = 0 by linear_combination 2 * h7 - h24 + h27 -
    h28 - h31 - 2 * h50 + 2 * h53)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (2 : R) * f₄ 10#4 = 0 by linear_combination -2 * h7 + 2 * h28 + 2
    * h31 - h45 + h46 + 3 * h50 - h53)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (64 : R) * f₄ 11#4 = 0 by linear_combination -2 * h1 - 30 * h5 + 6
    * h6 - 16 * h25 + 2 * h29 - 6 * h30 - 19 * h40 - h43 - 4 * h44 - 19 * h48 + 4 * h51 - 4 * h52
    + 23 * h55)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (64 : R) * f₄ 12#4 = 0 by linear_combination 34 * h1 - 16 * h2 -
    130 * h5 + 26 * h6 + 16 * h25 - 64 * h26 + 30 * h29 - 90 * h30 - 125 * h40 - 15 * h43 + 44 *
    h44 + 8 * h47 - 117 * h48 + 60 * h51 - 28 * h52 + 33 * h55)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (32 : R) * f₄ 13#4 = 0 by linear_combination -4 * h3 - 4 * h4 + 10
    * h7 - 19 * h24 - h27 - 15 * h28 - 19 * h31 + 16 * h42 + 2 * h45 - 6 * h46 - 2 * h49 - 22 *
    h50 + 14 * h53 - 6 * h54)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (32 : R) * f₄ 14#4 = 0 by linear_combination 12 * h3 + 12 * h4 -
    30 * h7 + 25 * h24 + 3 * h27 + 45 * h28 + 25 * h31 - 16 * h42 - 6 * h45 + 18 * h46 - 10 * h49
    + 50 * h50 - 26 * h53 + 2 * h54)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (64 : R) * f₄ 15#4 = 0 by linear_combination 26 * h1 - 16 * h2 -
    122 * h5 + 50 * h6 + 16 * h25 - 64 * h26 + 38 * h29 - 50 * h30 - 137 * h40 - 19 * h43 + 28 *
    h44 + 8 * h47 - 97 * h48 + 44 * h51 - 12 * h52 + 29 * h55)).resolve_left (by norm_num)

omit [StarRing R] in
/-- The exact inverse of the right system at level 4: 228 times each coordinate is an integer
combination of its 64 equations. -/
private theorem right_certificate [IsDomain R] [CharZero R] (f₁ f₂ f₃ f₄ : BitVec 4 → R)
    (h0 : -f₁ 12#4 - f₁ 15#4 + f₂ 0#4 + f₂ 7#4 + 2 * f₃ 2#4 = 0)
    (h1 : f₁ 13#4 + f₁ 14#4 + f₂ 1#4 + f₂ 6#4 + 2 * f₃ 3#4 = 0)
    (h2 : -f₁ 13#4 + f₁ 14#4 + f₂ 2#4 - f₂ 5#4 - 2 * f₃ 0#4 = 0)
    (h3 : -f₁ 12#4 + f₁ 15#4 + f₂ 3#4 - f₂ 4#4 - 2 * f₃ 1#4 = 0)
    (h4 : f₁ 8#4 + f₁ 11#4 + f₂ 3#4 + f₂ 4#4 - 2 * f₃ 6#4 = 0)
    (h5 : -f₁ 9#4 + f₁ 10#4 + f₂ 2#4 + f₂ 5#4 - 2 * f₃ 7#4 = 0)
    (h6 : -f₁ 9#4 - f₁ 10#4 - f₂ 1#4 + f₂ 6#4 + 2 * f₃ 4#4 = 0)
    (h7 : f₁ 8#4 - f₁ 11#4 - f₂ 0#4 + f₂ 7#4 + 2 * f₃ 5#4 = 0)
    (h8 : -f₁ 4#4 - f₁ 7#4 + f₂ 8#4 - f₂ 15#4 - 2 * f₃ 10#4 = 0)
    (h9 : f₁ 5#4 + f₁ 6#4 + f₂ 9#4 - f₂ 14#4 - 2 * f₃ 11#4 = 0)
    (h10 : -f₁ 5#4 + f₁ 6#4 + f₂ 10#4 + f₂ 13#4 + 2 * f₃ 8#4 = 0)
    (h11 : -f₁ 4#4 + f₁ 7#4 + f₂ 11#4 + f₂ 12#4 + 2 * f₃ 9#4 = 0)
    (h12 : f₁ 0#4 + f₁ 3#4 - f₂ 11#4 + f₂ 12#4 + 2 * f₃ 14#4 = 0)
    (h13 : -f₁ 1#4 + f₁ 2#4 - f₂ 10#4 + f₂ 13#4 + 2 * f₃ 15#4 = 0)
    (h14 : -f₁ 1#4 - f₁ 2#4 + f₂ 9#4 + f₂ 14#4 - 2 * f₃ 12#4 = 0)
    (h15 : f₁ 0#4 - f₁ 3#4 + f₂ 8#4 + f₂ 15#4 - 2 * f₃ 13#4 = 0)
    (h16 : -f₁ 0#4 + f₁ 7#4 + f₂ 12#4 + f₂ 15#4 - 2 * f₄ 2#4 = 0)
    (h17 : -f₁ 1#4 + f₁ 6#4 - f₂ 13#4 - f₂ 14#4 - 2 * f₄ 3#4 = 0)
    (h18 : -f₁ 2#4 - f₁ 5#4 + f₂ 13#4 - f₂ 14#4 + 2 * f₄ 0#4 = 0)
    (h19 : -f₁ 3#4 - f₁ 4#4 + f₂ 12#4 - f₂ 15#4 + 2 * f₄ 1#4 = 0)
    (h20 : f₁ 3#4 - f₁ 4#4 - f₂ 8#4 - f₂ 11#4 + 2 * f₄ 6#4 = 0)
    (h21 : f₁ 2#4 - f₁ 5#4 + f₂ 9#4 - f₂ 10#4 + 2 * f₄ 7#4 = 0)
    (h22 : -f₁ 1#4 - f₁ 6#4 + f₂ 9#4 + f₂ 10#4 - 2 * f₄ 4#4 = 0)
    (h23 : -f₁ 0#4 - f₁ 7#4 - f₂ 8#4 + f₂ 11#4 - 2 * f₄ 5#4 = 0)
    (h24 : -f₁ 8#4 - f₁ 15#4 + f₂ 4#4 + f₂ 7#4 + 2 * f₄ 10#4 = 0)
    (h25 : -f₁ 9#4 - f₁ 14#4 - f₂ 5#4 - f₂ 6#4 + 2 * f₄ 11#4 = 0)
    (h26 : -f₁ 10#4 + f₁ 13#4 + f₂ 5#4 - f₂ 6#4 - 2 * f₄ 8#4 = 0)
    (h27 : -f₁ 11#4 + f₁ 12#4 + f₂ 4#4 - f₂ 7#4 - 2 * f₄ 9#4 = 0)
    (h28 : -f₁ 11#4 - f₁ 12#4 - f₂ 0#4 - f₂ 3#4 - 2 * f₄ 14#4 = 0)
    (h29 : -f₁ 10#4 - f₁ 13#4 + f₂ 1#4 - f₂ 2#4 - 2 * f₄ 15#4 = 0)
    (h30 : f₁ 9#4 - f₁ 14#4 + f₂ 1#4 + f₂ 2#4 + 2 * f₄ 12#4 = 0)
    (h31 : f₁ 8#4 - f₁ 15#4 - f₂ 0#4 + f₂ 3#4 + 2 * f₄ 13#4 = 0)
    (h32 : 2 * f₁ 2#4 + f₃ 12#4 + f₃ 15#4 - f₄ 0#4 - f₄ 7#4 = 0)
    (h33 : 2 * f₁ 3#4 - f₃ 13#4 - f₃ 14#4 - f₄ 1#4 - f₄ 6#4 = 0)
    (h34 : -2 * f₁ 0#4 + f₃ 13#4 - f₃ 14#4 - f₄ 2#4 + f₄ 5#4 = 0)
    (h35 : -2 * f₁ 1#4 + f₃ 12#4 - f₃ 15#4 - f₄ 3#4 + f₄ 4#4 = 0)
    (h36 : -2 * f₁ 6#4 - f₃ 8#4 - f₃ 11#4 - f₄ 3#4 - f₄ 4#4 = 0)
    (h37 : -2 * f₁ 7#4 + f₃ 9#4 - f₃ 10#4 - f₄ 2#4 - f₄ 5#4 = 0)
    (h38 : 2 * f₁ 4#4 + f₃ 9#4 + f₃ 10#4 + f₄ 1#4 - f₄ 6#4 = 0)
    (h39 : 2 * f₁ 5#4 - f₃ 8#4 + f₃ 11#4 + f₄ 0#4 - f₄ 7#4 = 0)
    (h40 : -2 * f₁ 10#4 + f₃ 4#4 + f₃ 7#4 - f₄ 8#4 + f₄ 15#4 = 0)
    (h41 : -2 * f₁ 11#4 - f₃ 5#4 - f₃ 6#4 - f₄ 9#4 + f₄ 14#4 = 0)
    (h42 : 2 * f₁ 8#4 + f₃ 5#4 - f₃ 6#4 - f₄ 10#4 - f₄ 13#4 = 0)
    (h43 : 2 * f₁ 9#4 + f₃ 4#4 - f₃ 7#4 - f₄ 11#4 - f₄ 12#4 = 0)
    (h44 : 2 * f₁ 14#4 - f₃ 0#4 - f₃ 3#4 + f₄ 11#4 - f₄ 12#4 = 0)
    (h45 : 2 * f₁ 15#4 + f₃ 1#4 - f₃ 2#4 + f₄ 10#4 - f₄ 13#4 = 0)
    (h46 : -2 * f₁ 12#4 + f₃ 1#4 + f₃ 2#4 - f₄ 9#4 - f₄ 14#4 = 0)
    (h47 : -2 * f₁ 13#4 - f₃ 0#4 + f₃ 3#4 - f₄ 8#4 - f₄ 15#4 = 0)
    (h48 : -2 * f₂ 2#4 + f₃ 0#4 - f₃ 7#4 - f₄ 12#4 - f₄ 15#4 = 0)
    (h49 : -2 * f₂ 3#4 + f₃ 1#4 - f₃ 6#4 + f₄ 13#4 + f₄ 14#4 = 0)
    (h50 : 2 * f₂ 0#4 + f₃ 2#4 + f₃ 5#4 - f₄ 13#4 + f₄ 14#4 = 0)
    (h51 : 2 * f₂ 1#4 + f₃ 3#4 + f₃ 4#4 - f₄ 12#4 + f₄ 15#4 = 0)
    (h52 : 2 * f₂ 6#4 - f₃ 3#4 + f₃ 4#4 + f₄ 8#4 + f₄ 11#4 = 0)
    (h53 : 2 * f₂ 7#4 - f₃ 2#4 + f₃ 5#4 - f₄ 9#4 + f₄ 10#4 = 0)
    (h54 : -2 * f₂ 4#4 + f₃ 1#4 + f₃ 6#4 - f₄ 9#4 - f₄ 10#4 = 0)
    (h55 : -2 * f₂ 5#4 + f₃ 0#4 + f₃ 7#4 + f₄ 8#4 - f₄ 11#4 = 0)
    (h56 : 2 * f₂ 10#4 + f₃ 8#4 + f₃ 15#4 - f₄ 4#4 - f₄ 7#4 = 0)
    (h57 : 2 * f₂ 11#4 + f₃ 9#4 + f₃ 14#4 + f₄ 5#4 + f₄ 6#4 = 0)
    (h58 : -2 * f₂ 8#4 + f₃ 10#4 - f₃ 13#4 - f₄ 5#4 + f₄ 6#4 = 0)
    (h59 : -2 * f₂ 9#4 + f₃ 11#4 - f₃ 12#4 - f₄ 4#4 + f₄ 7#4 = 0)
    (h60 : -2 * f₂ 14#4 + f₃ 11#4 + f₃ 12#4 + f₄ 0#4 + f₄ 3#4 = 0)
    (h61 : -2 * f₂ 15#4 + f₃ 10#4 + f₃ 13#4 - f₄ 1#4 + f₄ 2#4 = 0)
    (h62 : 2 * f₂ 12#4 - f₃ 9#4 + f₃ 14#4 - f₄ 1#4 - f₄ 2#4 = 0)
    (h63 : 2 * f₂ 13#4 - f₃ 8#4 + f₃ 15#4 + f₄ 0#4 - f₄ 3#4 = 0)
    : (∀ w, f₁ w = 0) ∧ (∀ w, f₂ w = 0) ∧ (∀ w, f₃ w = 0) ∧ (∀ w, f₄ w = 0) := by
  refine ⟨fun w => ?_, fun w => ?_, fun w => ?_, fun w => ?_⟩ <;> fin_cases w
  · exact (mul_eq_zero.1 (show (228 : R) * f₁ 0#4 = 0 by linear_combination -79 * h8 - 21 * h11 -
    91 * h12 - 79 * h15 + 16 * h16 + 36 * h19 + 4 * h20 - 98 * h23 + 22 * h33 - 158 * h34 + 86 *
    h37 - 30 * h38 + 16 * h57 - 32 * h58 - 10 * h61 + 30 * h62)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (114 : R) * f₁ 1#4 = 0 by linear_combination -11 * h9 + 22 * h10 -
    14 * h13 - 15 * h14 + 8 * h17 - 16 * h18 + 5 * h21 - 15 * h22 - 11 * h32 - 39 * h35 + 17 *
    h36 + 11 * h39 - 8 * h56 - 18 * h59 + 2 * h60 + 8 * h63)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (114 : R) * f₁ 2#4 = 0 by linear_combination 22 * h9 + 13 * h10 -
    29 * h13 + 30 * h14 - 16 * h17 + 32 * h18 + 47 * h21 - 27 * h22 + 79 * h32 + 21 * h35 + 23 *
    h36 + 35 * h39 + 16 * h56 + 36 * h59 - 4 * h60 - 16 * h63)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (76 : R) * f₁ 3#4 = 0 by linear_combination -7 * h8 - 11 * h11 + 3
    * h12 - 7 * h15 + 12 * h16 + 8 * h19 + 22 * h20 + 12 * h23 + 26 * h33 - 14 * h34 - 2 * h37 +
    6 * h38 + 12 * h57 - 24 * h58 + 2 * h61 - 6 * h62)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (228 : R) * f₁ 4#4 = 0 by linear_combination 91 * h8 - 9 * h11 -
    77 * h12 - 23 * h15 - 4 * h16 - 66 * h19 + 56 * h20 - 4 * h23 - 34 * h33 - 46 * h34 - 50 *
    h37 + 150 * h38 - 4 * h57 + 8 * h58 - 26 * h61 + 78 * h62)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (114 : R) * f₁ 5#4 = 0 by linear_combination 14 * h9 + 29 * h10 +
    23 * h13 - 12 * h14 - 5 * h17 - 47 * h18 + 4 * h21 - 12 * h22 - 43 * h32 + 3 * h35 + 25 * h36
    + 43 * h39 + 5 * h56 - 3 * h59 + 13 * h60 - 5 * h63)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (38 : R) * f₁ 6#4 = 0 by linear_combination 5 * h9 - 10 * h10 - 4
    * h13 - 7 * h14 + 5 * h17 + 9 * h18 - 4 * h21 + 12 * h22 + 5 * h32 - 3 * h35 - 25 * h36 - 5 *
    h39 - 5 * h56 + 3 * h59 - 13 * h60 + 5 * h63)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (228 : R) * f₁ 7#4 = 0 by linear_combination 79 * h8 + 21 * h11 -
    23 * h12 - 35 * h15 + 98 * h16 - 36 * h19 - 4 * h20 - 16 * h23 - 22 * h33 - 70 * h34 - 86 *
    h37 + 30 * h38 - 16 * h57 + 32 * h58 + 10 * h61 - 30 * h62)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (228 : R) * f₁ 8#4 = 0 by linear_combination 79 * h0 + 21 * h3 -
    91 * h4 - 79 * h7 + 16 * h24 + 36 * h27 - 4 * h28 + 98 * h31 - 22 * h41 + 158 * h42 + 86 *
    h45 - 30 * h46 + 16 * h49 - 32 * h50 + 10 * h53 - 30 * h54)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (114 : R) * f₁ 9#4 = 0 by linear_combination 11 * h1 - 22 * h2 -
    14 * h5 - 15 * h6 + 8 * h25 - 16 * h26 - 5 * h29 + 15 * h30 + 11 * h40 + 39 * h43 + 17 * h44
    + 11 * h47 - 8 * h48 - 18 * h51 - 2 * h52 - 8 * h55)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (114 : R) * f₁ 10#4 = 0 by linear_combination -22 * h1 - 13 * h2 -
    29 * h5 + 30 * h6 - 16 * h25 + 32 * h26 - 47 * h29 + 27 * h30 - 79 * h40 - 21 * h43 + 23 *
    h44 + 35 * h47 + 16 * h48 + 36 * h51 + 4 * h52 + 16 * h55)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (76 : R) * f₁ 11#4 = 0 by linear_combination 7 * h0 + 11 * h3 + 3
    * h4 - 7 * h7 + 12 * h24 + 8 * h27 - 22 * h28 - 12 * h31 - 26 * h41 + 14 * h42 - 2 * h45 + 6
    * h46 + 12 * h49 - 24 * h50 - 2 * h53 + 6 * h54)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (228 : R) * f₁ 12#4 = 0 by linear_combination 91 * h0 - 9 * h3 +
    77 * h4 + 23 * h7 + 4 * h24 + 66 * h27 + 56 * h28 - 4 * h31 - 34 * h41 - 46 * h42 + 50 * h45
    - 150 * h46 + 4 * h49 - 8 * h50 - 26 * h53 + 78 * h54)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (114 : R) * f₁ 13#4 = 0 by linear_combination 14 * h1 + 29 * h2 -
    23 * h5 + 12 * h6 + 5 * h25 + 47 * h26 + 4 * h29 - 12 * h30 - 43 * h40 + 3 * h43 - 25 * h44 -
    43 * h47 - 5 * h48 + 3 * h51 + 13 * h52 - 5 * h55)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (38 : R) * f₁ 14#4 = 0 by linear_combination 5 * h1 - 10 * h2 + 4
    * h5 + 7 * h6 - 5 * h25 - 9 * h26 - 4 * h29 + 12 * h30 + 5 * h40 - 3 * h43 + 25 * h44 + 5 *
    h47 + 5 * h48 - 3 * h51 - 13 * h52 + 5 * h55)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (228 : R) * f₁ 15#4 = 0 by linear_combination 79 * h0 + 21 * h3 +
    23 * h4 + 35 * h7 - 98 * h24 + 36 * h27 - 4 * h28 - 16 * h31 - 22 * h41 - 70 * h42 + 86 * h45
    - 30 * h46 + 16 * h49 - 32 * h50 + 10 * h53 - 30 * h54)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (228 : R) * f₂ 0#4 = 0 by linear_combination -16 * h0 - 36 * h3 +
    4 * h4 - 98 * h7 - 79 * h24 - 21 * h27 + 91 * h28 + 79 * h31 + 16 * h41 - 32 * h42 + 10 * h45
    - 30 * h46 - 22 * h49 + 158 * h50 + 86 * h53 - 30 * h54)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (114 : R) * f₂ 1#4 = 0 by linear_combination -8 * h1 + 16 * h2 + 5
    * h5 - 15 * h6 - 11 * h25 + 22 * h26 + 14 * h29 + 15 * h30 - 8 * h40 - 18 * h43 - 2 * h44 - 8
    * h47 + 11 * h48 + 39 * h51 + 17 * h52 + 11 * h55)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (114 : R) * f₂ 2#4 = 0 by linear_combination 16 * h1 - 32 * h2 +
    47 * h5 - 27 * h6 + 22 * h25 + 13 * h26 + 29 * h29 - 30 * h30 + 16 * h40 + 36 * h43 + 4 * h44
    + 16 * h47 - 79 * h48 - 21 * h51 + 23 * h52 + 35 * h55)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (76 : R) * f₂ 3#4 = 0 by linear_combination -12 * h0 - 8 * h3 + 22
    * h4 + 12 * h7 - 7 * h24 - 11 * h27 - 3 * h28 + 7 * h31 + 12 * h41 - 24 * h42 - 2 * h45 + 6 *
    h46 - 26 * h49 + 14 * h50 - 2 * h53 + 6 * h54)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (228 : R) * f₂ 4#4 = 0 by linear_combination -4 * h0 - 66 * h3 -
    56 * h4 + 4 * h7 - 91 * h24 + 9 * h27 - 77 * h28 - 23 * h31 + 4 * h41 - 8 * h42 - 26 * h45 +
    78 * h46 - 34 * h49 - 46 * h50 + 50 * h53 - 150 * h54)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (114 : R) * f₂ 5#4 = 0 by linear_combination -5 * h1 - 47 * h2 - 4
    * h5 + 12 * h6 - 14 * h25 - 29 * h26 + 23 * h29 - 12 * h30 - 5 * h40 + 3 * h43 + 13 * h44 - 5
    * h47 - 43 * h48 + 3 * h51 - 25 * h52 - 43 * h55)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (38 : R) * f₂ 6#4 = 0 by linear_combination 5 * h1 + 9 * h2 + 4 *
    h5 - 12 * h6 - 5 * h25 + 10 * h26 - 4 * h29 - 7 * h30 + 5 * h40 - 3 * h43 - 13 * h44 + 5 *
    h47 + 5 * h48 - 3 * h51 + 25 * h52 + 5 * h55)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (228 : R) * f₂ 7#4 = 0 by linear_combination 98 * h0 - 36 * h3 + 4
    * h4 + 16 * h7 - 79 * h24 - 21 * h27 - 23 * h28 - 35 * h31 + 16 * h41 - 32 * h42 + 10 * h45 -
    30 * h46 - 22 * h49 - 70 * h50 + 86 * h53 - 30 * h54)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (228 : R) * f₂ 8#4 = 0 by linear_combination -16 * h8 - 36 * h11 -
    4 * h12 + 98 * h15 + 79 * h16 + 21 * h19 + 91 * h20 + 79 * h23 + 16 * h33 - 32 * h34 - 10 *
    h37 + 30 * h38 + 22 * h57 - 158 * h58 + 86 * h61 - 30 * h62)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (114 : R) * f₂ 9#4 = 0 by linear_combination -8 * h9 + 16 * h10 -
    5 * h13 + 15 * h14 + 11 * h17 - 22 * h18 + 14 * h21 + 15 * h22 - 8 * h32 - 18 * h35 + 2 * h36
    + 8 * h39 - 11 * h56 - 39 * h59 + 17 * h60 + 11 * h63)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (114 : R) * f₂ 10#4 = 0 by linear_combination 16 * h9 - 32 * h10 -
    47 * h13 + 27 * h14 - 22 * h17 - 13 * h18 + 29 * h21 - 30 * h22 + 16 * h32 + 36 * h35 - 4 *
    h36 - 16 * h39 + 79 * h56 + 21 * h59 + 23 * h60 + 35 * h63)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (76 : R) * f₂ 11#4 = 0 by linear_combination -12 * h8 - 8 * h11 -
    22 * h12 - 12 * h15 + 7 * h16 + 11 * h19 - 3 * h20 + 7 * h23 + 12 * h33 - 24 * h34 + 2 * h37
    - 6 * h38 + 26 * h57 - 14 * h58 - 2 * h61 + 6 * h62)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (228 : R) * f₂ 12#4 = 0 by linear_combination 4 * h8 + 66 * h11 -
    56 * h12 + 4 * h15 - 91 * h16 + 9 * h19 + 77 * h20 + 23 * h23 - 4 * h33 + 8 * h34 - 26 * h37
    + 78 * h38 - 34 * h57 - 46 * h58 - 50 * h61 + 150 * h62)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (114 : R) * f₂ 13#4 = 0 by linear_combination 5 * h9 + 47 * h10 -
    4 * h13 + 12 * h14 - 14 * h17 - 29 * h18 - 23 * h21 + 12 * h22 + 5 * h32 - 3 * h35 + 13 * h36
    - 5 * h39 - 43 * h56 + 3 * h59 + 25 * h60 + 43 * h63)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (38 : R) * f₂ 14#4 = 0 by linear_combination -5 * h9 - 9 * h10 + 4
    * h13 - 12 * h14 - 5 * h17 + 10 * h18 + 4 * h21 + 7 * h22 - 5 * h32 + 3 * h35 - 13 * h36 + 5
    * h39 + 5 * h56 - 3 * h59 - 25 * h60 - 5 * h63)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (228 : R) * f₂ 15#4 = 0 by linear_combination -98 * h8 + 36 * h11
    + 4 * h12 + 16 * h15 - 79 * h16 - 21 * h19 + 23 * h20 + 35 * h23 - 16 * h33 + 32 * h34 + 10 *
    h37 - 30 * h38 - 22 * h57 - 70 * h58 - 86 * h61 + 30 * h62)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (228 : R) * f₃ 0#4 = 0 by linear_combination 22 * h1 - 158 * h2 +
    86 * h5 - 30 * h6 + 16 * h25 - 32 * h26 - 10 * h29 + 30 * h30 + 79 * h40 + 21 * h43 + 91 *
    h44 + 79 * h47 - 16 * h48 - 36 * h51 - 4 * h52 + 98 * h55)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (114 : R) * f₃ 1#4 = 0 by linear_combination -11 * h0 - 39 * h3 +
    17 * h4 + 11 * h7 - 8 * h24 - 18 * h27 + 2 * h28 + 8 * h31 + 11 * h41 - 22 * h42 + 14 * h45 +
    15 * h46 - 8 * h49 + 16 * h50 - 5 * h53 + 15 * h54)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (114 : R) * f₃ 2#4 = 0 by linear_combination 79 * h0 + 21 * h3 +
    23 * h4 + 35 * h7 + 16 * h24 + 36 * h27 - 4 * h28 - 16 * h31 - 22 * h41 - 13 * h42 + 29 * h45
    - 30 * h46 + 16 * h49 - 32 * h50 - 47 * h53 + 27 * h54)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (76 : R) * f₃ 3#4 = 0 by linear_combination 26 * h1 - 14 * h2 - 2
    * h5 + 6 * h6 + 12 * h25 - 24 * h26 + 2 * h29 - 6 * h30 + 7 * h40 + 11 * h43 - 3 * h44 + 7 *
    h47 - 12 * h48 - 8 * h51 - 22 * h52 - 12 * h55)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (228 : R) * f₃ 4#4 = 0 by linear_combination -34 * h1 - 46 * h2 -
    50 * h5 + 150 * h6 - 4 * h25 + 8 * h26 - 26 * h29 + 78 * h30 - 91 * h40 + 9 * h43 + 77 * h44
    + 23 * h47 + 4 * h48 + 66 * h51 - 56 * h52 + 4 * h55)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (114 : R) * f₃ 5#4 = 0 by linear_combination -43 * h0 + 3 * h3 +
    25 * h4 + 43 * h7 + 5 * h24 - 3 * h27 + 13 * h28 - 5 * h31 - 14 * h41 - 29 * h42 - 23 * h45 +
    12 * h46 + 5 * h49 + 47 * h50 - 4 * h53 + 12 * h54)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (38 : R) * f₃ 6#4 = 0 by linear_combination 5 * h0 - 3 * h3 - 25 *
    h4 - 5 * h7 - 5 * h24 + 3 * h27 - 13 * h28 + 5 * h31 - 5 * h41 + 10 * h42 + 4 * h45 + 7 * h46
    - 5 * h49 - 9 * h50 + 4 * h53 - 12 * h54)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (228 : R) * f₃ 7#4 = 0 by linear_combination -22 * h1 - 70 * h2 -
    86 * h5 + 30 * h6 - 16 * h25 + 32 * h26 + 10 * h29 - 30 * h30 - 79 * h40 - 21 * h43 + 23 *
    h44 + 35 * h47 - 98 * h48 + 36 * h51 + 4 * h52 + 16 * h55)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (228 : R) * f₃ 8#4 = 0 by linear_combination -22 * h9 + 158 * h10
    + 86 * h13 - 30 * h14 + 16 * h17 - 32 * h18 + 10 * h21 - 30 * h22 - 79 * h32 - 21 * h35 + 91
    * h36 + 79 * h39 - 16 * h56 - 36 * h59 + 4 * h60 - 98 * h63)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (114 : R) * f₃ 9#4 = 0 by linear_combination 11 * h8 + 39 * h11 +
    17 * h12 + 11 * h15 - 8 * h16 - 18 * h19 - 2 * h20 - 8 * h23 - 11 * h33 + 22 * h34 + 14 * h37
    + 15 * h38 - 8 * h57 + 16 * h58 + 5 * h61 - 15 * h62)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (114 : R) * f₃ 10#4 = 0 by linear_combination -79 * h8 - 21 * h11
    + 23 * h12 + 35 * h15 + 16 * h16 + 36 * h19 + 4 * h20 + 16 * h23 + 22 * h33 + 13 * h34 + 29 *
    h37 - 30 * h38 + 16 * h57 - 32 * h58 + 47 * h61 - 27 * h62)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (76 : R) * f₃ 11#4 = 0 by linear_combination -26 * h9 + 14 * h10 -
    2 * h13 + 6 * h14 + 12 * h17 - 24 * h18 - 2 * h21 + 6 * h22 - 7 * h32 - 11 * h35 - 3 * h36 +
    7 * h39 - 12 * h56 - 8 * h59 + 22 * h60 + 12 * h63)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (228 : R) * f₃ 12#4 = 0 by linear_combination -34 * h9 - 46 * h10
    + 50 * h13 - 150 * h14 + 4 * h17 - 8 * h18 - 26 * h21 + 78 * h22 - 91 * h32 + 9 * h35 - 77 *
    h36 - 23 * h39 - 4 * h56 - 66 * h59 - 56 * h60 + 4 * h63)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (114 : R) * f₃ 13#4 = 0 by linear_combination -43 * h8 + 3 * h11 -
    25 * h12 - 43 * h15 - 5 * h16 + 3 * h19 + 13 * h20 - 5 * h23 - 14 * h33 - 29 * h34 + 23 * h37
    - 12 * h38 - 5 * h57 - 47 * h58 - 4 * h61 + 12 * h62)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (38 : R) * f₃ 14#4 = 0 by linear_combination 5 * h8 - 3 * h11 + 25
    * h12 + 5 * h15 + 5 * h16 - 3 * h19 - 13 * h20 + 5 * h23 - 5 * h33 + 10 * h34 - 4 * h37 - 7 *
    h38 + 5 * h57 + 9 * h58 + 4 * h61 - 12 * h62)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (228 : R) * f₃ 15#4 = 0 by linear_combination -22 * h9 - 70 * h10
    + 86 * h13 - 30 * h14 + 16 * h17 - 32 * h18 + 10 * h21 - 30 * h22 - 79 * h32 - 21 * h35 - 23
    * h36 - 35 * h39 + 98 * h56 - 36 * h59 + 4 * h60 + 16 * h63)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (228 : R) * f₄ 0#4 = 0 by linear_combination 16 * h9 - 32 * h10 +
    10 * h13 - 30 * h14 - 22 * h17 + 158 * h18 + 86 * h21 - 30 * h22 + 16 * h32 + 36 * h35 - 4 *
    h36 + 98 * h39 + 79 * h56 + 21 * h59 - 91 * h60 - 79 * h63)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (114 : R) * f₄ 1#4 = 0 by linear_combination -8 * h8 - 18 * h11 -
    2 * h12 - 8 * h15 + 11 * h16 + 39 * h19 + 17 * h20 + 11 * h23 + 8 * h33 - 16 * h34 - 5 * h37
    + 15 * h38 + 11 * h57 - 22 * h58 - 14 * h61 - 15 * h62)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (114 : R) * f₄ 2#4 = 0 by linear_combination 16 * h8 + 36 * h11 +
    4 * h12 + 16 * h15 - 79 * h16 - 21 * h19 + 23 * h20 + 35 * h23 - 16 * h33 + 32 * h34 - 47 *
    h37 + 27 * h38 - 22 * h57 - 13 * h58 - 29 * h61 + 30 * h62)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (76 : R) * f₄ 3#4 = 0 by linear_combination 12 * h9 - 24 * h10 - 2
    * h13 + 6 * h14 - 26 * h17 + 14 * h18 - 2 * h21 + 6 * h22 + 12 * h32 + 8 * h35 - 22 * h36 -
    12 * h39 + 7 * h56 + 11 * h59 + 3 * h60 - 7 * h63)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (228 : R) * f₄ 4#4 = 0 by linear_combination 4 * h9 - 8 * h10 - 26
    * h13 + 78 * h14 - 34 * h17 - 46 * h18 + 50 * h21 - 150 * h22 + 4 * h32 + 66 * h35 + 56 * h36
    - 4 * h39 + 91 * h56 - 9 * h59 + 77 * h60 + 23 * h63)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (114 : R) * f₄ 5#4 = 0 by linear_combination -5 * h8 + 3 * h11 +
    13 * h12 - 5 * h15 - 43 * h16 + 3 * h19 - 25 * h20 - 43 * h23 + 5 * h33 + 47 * h34 + 4 * h37
    - 12 * h38 + 14 * h57 + 29 * h58 - 23 * h61 + 12 * h62)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (38 : R) * f₄ 6#4 = 0 by linear_combination 5 * h8 - 3 * h11 - 13
    * h12 + 5 * h15 + 5 * h16 - 3 * h19 + 25 * h20 + 5 * h23 - 5 * h33 - 9 * h34 - 4 * h37 + 12 *
    h38 + 5 * h57 - 10 * h58 + 4 * h61 + 7 * h62)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (228 : R) * f₄ 7#4 = 0 by linear_combination 16 * h9 - 32 * h10 +
    10 * h13 - 30 * h14 - 22 * h17 - 70 * h18 + 86 * h21 - 30 * h22 - 98 * h32 + 36 * h35 - 4 *
    h36 - 16 * h39 + 79 * h56 + 21 * h59 + 23 * h60 + 35 * h63)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (228 : R) * f₄ 8#4 = 0 by linear_combination 16 * h1 - 32 * h2 -
    10 * h5 + 30 * h6 + 22 * h25 - 158 * h26 + 86 * h29 - 30 * h30 + 16 * h40 + 36 * h43 + 4 *
    h44 - 98 * h47 - 79 * h48 - 21 * h51 - 91 * h52 - 79 * h55)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (114 : R) * f₄ 9#4 = 0 by linear_combination -8 * h0 - 18 * h3 + 2
    * h4 + 8 * h7 - 11 * h24 - 39 * h27 + 17 * h28 + 11 * h31 + 8 * h41 - 16 * h42 + 5 * h45 - 15
    * h46 - 11 * h49 + 22 * h50 - 14 * h53 - 15 * h54)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (114 : R) * f₄ 10#4 = 0 by linear_combination 16 * h0 + 36 * h3 -
    4 * h4 - 16 * h7 + 79 * h24 + 21 * h27 + 23 * h28 + 35 * h31 - 16 * h41 + 32 * h42 + 47 * h45
    - 27 * h46 + 22 * h49 + 13 * h50 - 29 * h53 + 30 * h54)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (76 : R) * f₄ 11#4 = 0 by linear_combination 12 * h1 - 24 * h2 + 2
    * h5 - 6 * h6 + 26 * h25 - 14 * h26 - 2 * h29 + 6 * h30 + 12 * h40 + 8 * h43 + 22 * h44 + 12
    * h47 - 7 * h48 - 11 * h51 + 3 * h52 - 7 * h55)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (228 : R) * f₄ 12#4 = 0 by linear_combination -4 * h1 + 8 * h2 -
    26 * h5 + 78 * h6 - 34 * h25 - 46 * h26 - 50 * h29 + 150 * h30 - 4 * h40 - 66 * h43 + 56 *
    h44 - 4 * h47 + 91 * h48 - 9 * h51 - 77 * h52 - 23 * h55)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (114 : R) * f₄ 13#4 = 0 by linear_combination 5 * h0 - 3 * h3 + 13
    * h4 - 5 * h7 - 43 * h24 + 3 * h27 + 25 * h28 + 43 * h31 - 5 * h41 - 47 * h42 + 4 * h45 - 12
    * h46 + 14 * h49 + 29 * h50 + 23 * h53 - 12 * h54)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (38 : R) * f₄ 14#4 = 0 by linear_combination -5 * h0 + 3 * h3 - 13
    * h4 + 5 * h7 + 5 * h24 - 3 * h27 - 25 * h28 - 5 * h31 + 5 * h41 + 9 * h42 - 4 * h45 + 12 *
    h46 + 5 * h49 - 10 * h50 - 4 * h53 - 7 * h54)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (show (228 : R) * f₄ 15#4 = 0 by linear_combination -16 * h1 + 32 * h2 +
    10 * h5 - 30 * h6 - 22 * h25 - 70 * h26 - 86 * h29 + 30 * h30 + 98 * h40 - 36 * h43 - 4 * h44
    - 16 * h47 + 79 * h48 + 21 * h51 - 23 * h52 - 35 * h55)).resolve_left (by norm_num)

end Certificates

section Base

variable [TrivialStar R]

/-- Closes the difference of two equations between coordinates at one literal index. -/
local macro "bits" : tactic => `(tactic|
  (norm_num [Nat.testBit] <;> first | ring1 | (simp only [BitVec.ofNat_eq_ofNat]; ring1)))

private theorem sign_right_12 (w : BitVec 4) : sign 4 (w ^^^ 12#4) 12#4 =
    if (0xe1e1#16).getLsbD w.toNat then -1 else 1 := by
  revert w; decide

private theorem sign_right_15 (w : BitVec 4) : sign 4 (w ^^^ 15#4) 15#4 =
    if (0x4d4d#16).getLsbD w.toNat then -1 else 1 := by
  revert w; decide

private theorem sign_right_7 (w : BitVec 4) : sign 4 (w ^^^ 7#4) 7#4 =
    if (0xcc33#16).getLsbD w.toNat then -1 else 1 := by
  revert w; decide

private theorem sign_right_2 (w : BitVec 4) : sign 4 (w ^^^ 2#4) 2#4 =
    if (0x3cc3#16).getLsbD w.toNat then -1 else 1 := by
  revert w; decide

private theorem right_base [IsDomain R] [CharZero R] :
    RightRegular (e R 4 12#4 + e R 4 15#4) (1 + e R 4 7#4) ((2 : R) • e R 4 2#4) := by
  intro x₁ x₂ x₃ x₄ hx
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have s12 : star (e R 4 12#4) = -e R 4 12#4 := by simp [star_e]
  have s15 : star (e R 4 15#4) = -e R 4 15#4 := by simp [star_e]
  have s7 : star (e R 4 7#4) = -e R 4 7#4 := by simp [star_e]
  have s2 : star (e R 4 2#4) = -e R 4 2#4 := by simp [star_e]
  simp only [star_add, star_one, star_smul', s12, s15, s7, s2, mul_add, mul_neg, mul_one,
    mul_smul_comm', smul_neg] at h1 h2 h3 h4
  have g1 : ∀ w, _ := fun w => congrArg (fun z => (basis R 4).repr z w) h1
  have g2 : ∀ w, _ := fun w => congrArg (fun z => (basis R 4).repr z w) h2
  have g3 : ∀ w, _ := fun w => congrArg (fun z => (basis R 4).repr z w) h3
  have g4 : ∀ w, _ := fun w => congrArg (fun z => (basis R 4).repr z w) h4
  simp only [_root_.map_add, _root_.map_sub, _root_.map_neg, _root_.map_smul, _root_.map_zero,
    add_apply, sub_apply, neg_apply, smul_apply, zero_apply, smul_eq_mul, repr_mul_e, sign_right_12,
    sign_right_15, sign_right_7, sign_right_2] at g1 g2 g3 g4
  have key := right_certificate (fun w => (basis R 4).repr x₁ w) (fun w => (basis R 4).repr x₂ w)
    (fun w => (basis R 4).repr x₃ w) (fun w => (basis R 4).repr x₄ w)
    (by linear_combination (norm := bits) g1 0#4) (by linear_combination (norm := bits) g1 1#4)
    (by linear_combination (norm := bits) g1 2#4) (by linear_combination (norm := bits) g1 3#4)
    (by linear_combination (norm := bits) g1 4#4) (by linear_combination (norm := bits) g1 5#4)
    (by linear_combination (norm := bits) g1 6#4) (by linear_combination (norm := bits) g1 7#4)
    (by linear_combination (norm := bits) g1 8#4) (by linear_combination (norm := bits) g1 9#4)
    (by linear_combination (norm := bits) g1 10#4) (by linear_combination (norm := bits) g1 11#4)
    (by linear_combination (norm := bits) g1 12#4) (by linear_combination (norm := bits) g1 13#4)
    (by linear_combination (norm := bits) g1 14#4) (by linear_combination (norm := bits) g1 15#4)
    (by linear_combination (norm := bits) g2 0#4) (by linear_combination (norm := bits) g2 1#4)
    (by linear_combination (norm := bits) g2 2#4) (by linear_combination (norm := bits) g2 3#4)
    (by linear_combination (norm := bits) g2 4#4) (by linear_combination (norm := bits) g2 5#4)
    (by linear_combination (norm := bits) g2 6#4) (by linear_combination (norm := bits) g2 7#4)
    (by linear_combination (norm := bits) g2 8#4) (by linear_combination (norm := bits) g2 9#4)
    (by linear_combination (norm := bits) g2 10#4) (by linear_combination (norm := bits) g2 11#4)
    (by linear_combination (norm := bits) g2 12#4) (by linear_combination (norm := bits) g2 13#4)
    (by linear_combination (norm := bits) g2 14#4) (by linear_combination (norm := bits) g2 15#4)
    (by linear_combination (norm := bits) g3 0#4) (by linear_combination (norm := bits) g3 1#4)
    (by linear_combination (norm := bits) g3 2#4) (by linear_combination (norm := bits) g3 3#4)
    (by linear_combination (norm := bits) g3 4#4) (by linear_combination (norm := bits) g3 5#4)
    (by linear_combination (norm := bits) g3 6#4) (by linear_combination (norm := bits) g3 7#4)
    (by linear_combination (norm := bits) g3 8#4) (by linear_combination (norm := bits) g3 9#4)
    (by linear_combination (norm := bits) g3 10#4) (by linear_combination (norm := bits) g3 11#4)
    (by linear_combination (norm := bits) g3 12#4) (by linear_combination (norm := bits) g3 13#4)
    (by linear_combination (norm := bits) g3 14#4) (by linear_combination (norm := bits) g3 15#4)
    (by linear_combination (norm := bits) g4 0#4) (by linear_combination (norm := bits) g4 1#4)
    (by linear_combination (norm := bits) g4 2#4) (by linear_combination (norm := bits) g4 3#4)
    (by linear_combination (norm := bits) g4 4#4) (by linear_combination (norm := bits) g4 5#4)
    (by linear_combination (norm := bits) g4 6#4) (by linear_combination (norm := bits) g4 7#4)
    (by linear_combination (norm := bits) g4 8#4) (by linear_combination (norm := bits) g4 9#4)
    (by linear_combination (norm := bits) g4 10#4) (by linear_combination (norm := bits) g4 11#4)
    (by linear_combination (norm := bits) g4 12#4) (by linear_combination (norm := bits) g4 13#4)
    (by linear_combination (norm := bits) g4 14#4) (by linear_combination (norm := bits) g4 15#4)
  obtain ⟨k1, k2, k3, k4⟩ := key
  exact ⟨(basis R 4).ext_elem fun w => by simpa using k1 w,
    (basis R 4).ext_elem fun w => by simpa using k2 w,
    (basis R 4).ext_elem fun w => by simpa using k3 w,
    (basis R 4).ext_elem fun w => by simpa using k4 w⟩

private theorem negSign_left_12 (w : BitVec 4) : negSign 4 12#4 (12#4 ^^^ w) =
    (0xe1f#16).getLsbD w.toNat := by
  revert w; decide

private theorem negSign_left_15 (w : BitVec 4) : negSign 4 15#4 (15#4 ^^^ w) =
    (0x32b3#16).getLsbD w.toNat := by
  revert w; decide

private theorem negSign_left_7 (w : BitVec 4) : negSign 4 7#4 (7#4 ^^^ w) =
    (0x334d#16).getLsbD w.toNat := by
  revert w; decide

private theorem negSign_left_2 (w : BitVec 4) : negSign 4 2#4 (2#4 ^^^ w) =
    (0xc339#16).getLsbD w.toNat := by
  revert w; decide

private theorem left_base [IsDomain R] [CharZero R] :
    LeftRegular (e R 4 12#4 + e R 4 15#4) (1 + e R 4 7#4) ((2 : R) • e R 4 2#4) := by
  intro x₁ x₂ x₃ x₄ hx
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have s12 : star (e R 4 12#4) = -e R 4 12#4 := by simp [star_e]
  have s15 : star (e R 4 15#4) = -e R 4 15#4 := by simp [star_e]
  have s7 : star (e R 4 7#4) = -e R 4 7#4 := by simp [star_e]
  have s2 : star (e R 4 2#4) = -e R 4 2#4 := by simp [star_e]
  simp only [star_add, star_one, star_smul', s12, s15, s7, s2, mul_add, mul_neg, mul_one, add_mul,
    neg_mul, one_mul, mul_smul_comm', smul_mul_assoc', smul_neg] at h1 h2 h3 h4
  have g1 : ∀ w, _ := fun w => congrArg (fun z => (basis R 4).repr z w) h1
  have g2 : ∀ w, _ := fun w => congrArg (fun z => (basis R 4).repr z w) h2
  have g3 : ∀ w, _ := fun w => congrArg (fun z => (basis R 4).repr z w) h3
  have g4 : ∀ w, _ := fun w => congrArg (fun z => (basis R 4).repr z w) h4
  simp only [_root_.map_add, _root_.map_sub, _root_.map_neg, _root_.map_smul, _root_.map_zero,
    add_apply, sub_apply, neg_apply, smul_apply, zero_apply, smul_eq_mul, repr_mul_e, repr_e_mul,
    repr_star, sign_right_12, sign_right_15, sign_right_7, sign_right_2, negSign_left_12,
    negSign_left_15, negSign_left_7, negSign_left_2] at g1 g2 g3 g4
  have key := left_certificate (fun w => (basis R 4).repr x₁ w) (fun w => (basis R 4).repr x₂ w)
    (fun w => (basis R 4).repr x₃ w) (fun w => (basis R 4).repr x₄ w)
    (by linear_combination (norm := bits) g1 0#4) (by linear_combination (norm := bits) g1 1#4)
    (by linear_combination (norm := bits) g1 2#4) (by linear_combination (norm := bits) g1 3#4)
    (by linear_combination (norm := bits) g1 4#4) (by linear_combination (norm := bits) g1 5#4)
    (by linear_combination (norm := bits) g1 6#4) (by linear_combination (norm := bits) g1 7#4)
    (by linear_combination (norm := bits) g1 8#4) (by linear_combination (norm := bits) g1 9#4)
    (by linear_combination (norm := bits) g1 10#4) (by linear_combination (norm := bits) g1 11#4)
    (by linear_combination (norm := bits) g1 12#4) (by linear_combination (norm := bits) g1 13#4)
    (by linear_combination (norm := bits) g1 14#4) (by linear_combination (norm := bits) g1 15#4)
    (by linear_combination (norm := bits) g2 0#4) (by linear_combination (norm := bits) g2 1#4)
    (by linear_combination (norm := bits) g2 2#4) (by linear_combination (norm := bits) g2 3#4)
    (by linear_combination (norm := bits) g2 4#4) (by linear_combination (norm := bits) g2 5#4)
    (by linear_combination (norm := bits) g2 6#4) (by linear_combination (norm := bits) g2 7#4)
    (by linear_combination (norm := bits) g2 8#4) (by linear_combination (norm := bits) g2 9#4)
    (by linear_combination (norm := bits) g2 10#4) (by linear_combination (norm := bits) g2 11#4)
    (by linear_combination (norm := bits) g2 12#4) (by linear_combination (norm := bits) g2 13#4)
    (by linear_combination (norm := bits) g2 14#4) (by linear_combination (norm := bits) g2 15#4)
    (by linear_combination (norm := bits) g3 0#4) (by linear_combination (norm := bits) g3 1#4)
    (by linear_combination (norm := bits) g3 2#4) (by linear_combination (norm := bits) g3 3#4)
    (by linear_combination (norm := bits) g3 4#4) (by linear_combination (norm := bits) g3 5#4)
    (by linear_combination (norm := bits) g3 6#4) (by linear_combination (norm := bits) g3 7#4)
    (by linear_combination (norm := bits) g3 8#4) (by linear_combination (norm := bits) g3 9#4)
    (by linear_combination (norm := bits) g3 10#4) (by linear_combination (norm := bits) g3 11#4)
    (by linear_combination (norm := bits) g3 12#4) (by linear_combination (norm := bits) g3 13#4)
    (by linear_combination (norm := bits) g3 14#4) (by linear_combination (norm := bits) g3 15#4)
    (by linear_combination (norm := bits) g4 0#4) (by linear_combination (norm := bits) g4 1#4)
    (by linear_combination (norm := bits) g4 2#4) (by linear_combination (norm := bits) g4 3#4)
    (by linear_combination (norm := bits) g4 4#4) (by linear_combination (norm := bits) g4 5#4)
    (by linear_combination (norm := bits) g4 6#4) (by linear_combination (norm := bits) g4 7#4)
    (by linear_combination (norm := bits) g4 8#4) (by linear_combination (norm := bits) g4 9#4)
    (by linear_combination (norm := bits) g4 10#4) (by linear_combination (norm := bits) g4 11#4)
    (by linear_combination (norm := bits) g4 12#4) (by linear_combination (norm := bits) g4 13#4)
    (by linear_combination (norm := bits) g4 14#4) (by linear_combination (norm := bits) g4 15#4)
  obtain ⟨k1, k2, k3, k4⟩ := key
  exact ⟨(basis R 4).ext_elem fun w => by simpa using k1 w,
    (basis R 4).ext_elem fun w => by simpa using k2 w,
    (basis R 4).ext_elem fun w => by simpa using k3 w,
    (basis R 4).ext_elem fun w => by simpa using k4 w⟩

private theorem right_base_star [IsDomain R] [CharZero R] :
    RightRegular (star (e R 4 12#4 + e R 4 15#4)) (star (1 + e R 4 7#4))
      (star ((2 : R) • e R 4 2#4)) := by
  intro x₁ x₂ x₃ x₄ hx
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have s12 : star (e R 4 12#4) = -e R 4 12#4 := by simp [star_e]
  have s15 : star (e R 4 15#4) = -e R 4 15#4 := by simp [star_e]
  have s7 : star (e R 4 7#4) = -e R 4 7#4 := by simp [star_e]
  have s2 : star (e R 4 2#4) = -e R 4 2#4 := by simp [star_e]
  simp only [star_add, star_neg, star_one, star_smul', s12, s15, s7, s2, mul_add, mul_neg, mul_one,
    neg_neg, mul_smul_comm', smul_neg] at h1 h2 h3 h4
  have g1 : ∀ w, _ := fun w => congrArg (fun z => (basis R 4).repr z w) h1
  have g2 : ∀ w, _ := fun w => congrArg (fun z => (basis R 4).repr z w) h2
  have g3 : ∀ w, _ := fun w => congrArg (fun z => (basis R 4).repr z w) h3
  have g4 : ∀ w, _ := fun w => congrArg (fun z => (basis R 4).repr z w) h4
  simp only [_root_.map_add, _root_.map_sub, _root_.map_neg, _root_.map_smul, _root_.map_zero,
    add_apply, sub_apply, neg_apply, smul_apply, zero_apply, smul_eq_mul, repr_mul_e, sign_right_12,
    sign_right_15, sign_right_7, sign_right_2] at g1 g2 g3 g4
  have key := right_certificate
    (fun w => (if (0x9696#16).getLsbD w.toNat then -1 else 1) * (basis R 4).repr x₁ w)
    (fun w => (if (0x9696#16).getLsbD w.toNat then -1 else 1) * (basis R 4).repr x₂ w)
    (fun w => (if (0x9696#16).getLsbD w.toNat then -1 else 1) * (basis R 4).repr x₃ w)
    (fun w => (if (0x9696#16).getLsbD w.toNat then -1 else 1) * (basis R 4).repr x₄ w)
    (by linear_combination (norm := bits) g1 0#4) (by linear_combination (norm := bits) -g1 1#4)
    (by linear_combination (norm := bits) -g1 2#4) (by linear_combination (norm := bits) g1 3#4)
    (by linear_combination (norm := bits) -g1 4#4) (by linear_combination (norm := bits) g1 5#4)
    (by linear_combination (norm := bits) g1 6#4) (by linear_combination (norm := bits) -g1 7#4)
    (by linear_combination (norm := bits) g1 8#4) (by linear_combination (norm := bits) -g1 9#4)
    (by linear_combination (norm := bits) -g1 10#4) (by linear_combination (norm := bits) g1 11#4)
    (by linear_combination (norm := bits) -g1 12#4) (by linear_combination (norm := bits) g1 13#4)
    (by linear_combination (norm := bits) g1 14#4) (by linear_combination (norm := bits) -g1 15#4)
    (by linear_combination (norm := bits) g2 0#4) (by linear_combination (norm := bits) -g2 1#4)
    (by linear_combination (norm := bits) -g2 2#4) (by linear_combination (norm := bits) g2 3#4)
    (by linear_combination (norm := bits) -g2 4#4) (by linear_combination (norm := bits) g2 5#4)
    (by linear_combination (norm := bits) g2 6#4) (by linear_combination (norm := bits) -g2 7#4)
    (by linear_combination (norm := bits) g2 8#4) (by linear_combination (norm := bits) -g2 9#4)
    (by linear_combination (norm := bits) -g2 10#4) (by linear_combination (norm := bits) g2 11#4)
    (by linear_combination (norm := bits) -g2 12#4) (by linear_combination (norm := bits) g2 13#4)
    (by linear_combination (norm := bits) g2 14#4) (by linear_combination (norm := bits) -g2 15#4)
    (by linear_combination (norm := bits) g3 0#4) (by linear_combination (norm := bits) -g3 1#4)
    (by linear_combination (norm := bits) -g3 2#4) (by linear_combination (norm := bits) g3 3#4)
    (by linear_combination (norm := bits) -g3 4#4) (by linear_combination (norm := bits) g3 5#4)
    (by linear_combination (norm := bits) g3 6#4) (by linear_combination (norm := bits) -g3 7#4)
    (by linear_combination (norm := bits) g3 8#4) (by linear_combination (norm := bits) -g3 9#4)
    (by linear_combination (norm := bits) -g3 10#4) (by linear_combination (norm := bits) g3 11#4)
    (by linear_combination (norm := bits) -g3 12#4) (by linear_combination (norm := bits) g3 13#4)
    (by linear_combination (norm := bits) g3 14#4) (by linear_combination (norm := bits) -g3 15#4)
    (by linear_combination (norm := bits) g4 0#4) (by linear_combination (norm := bits) -g4 1#4)
    (by linear_combination (norm := bits) -g4 2#4) (by linear_combination (norm := bits) g4 3#4)
    (by linear_combination (norm := bits) -g4 4#4) (by linear_combination (norm := bits) g4 5#4)
    (by linear_combination (norm := bits) g4 6#4) (by linear_combination (norm := bits) -g4 7#4)
    (by linear_combination (norm := bits) g4 8#4) (by linear_combination (norm := bits) -g4 9#4)
    (by linear_combination (norm := bits) -g4 10#4) (by linear_combination (norm := bits) g4 11#4)
    (by linear_combination (norm := bits) -g4 12#4) (by linear_combination (norm := bits) g4 13#4)
    (by linear_combination (norm := bits) g4 14#4) (by linear_combination (norm := bits) -g4 15#4)
  obtain ⟨k1, k2, k3, k4⟩ := key
  exact ⟨(basis R 4).ext_elem fun w => by
      have h := k1 w
      split_ifs at h <;> simpa using h,
    (basis R 4).ext_elem fun w => by
      have h := k2 w
      split_ifs at h <;> simpa using h,
    (basis R 4).ext_elem fun w => by
      have h := k3 w
      split_ifs at h <;> simpa using h,
    (basis R 4).ext_elem fun w => by
      have h := k4 w
      split_ifs at h <;> simpa using h⟩


omit [TrivialStar R] in
theorem lift_smul_lift (j : ℕ) : ∀ (m : ℕ) (r : R) (x : Tower R j),
    lift j m (r • x) = r • lift j m x
  | 0, _, _ => rfl
  | m + 1, r, x => by
    change mk (lift j m (r • x)) 0 = r • mk (lift j m x) 0
    rw [lift_smul_lift j m r x, smul_mk, smul_zero]

omit [TrivialStar R] in
/-- The basis element of index `i` as an element of the first half of the next level. -/
theorem mk_e_ofNat_zero {k i : ℕ} (hi : i < 2 ^ k) :
    mk (e R k (BitVec.ofNat k i)) 0 = e R (k + 1) (BitVec.ofNat (k + 1) i) := by
  have h1 : i < 2 ^ (k + 1) := hi.trans (Nat.pow_lt_pow_succ (by norm_num))
  rw [e_succ_of_not_msb (by
    rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
    simpa using hi)]
  congr 2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]

omit [TrivialStar R] in
/-- The basis element of index `i` as an element of the second half of the next level. -/
theorem mk_zero_e_ofNat {k i : ℕ} (hi : i < 2 ^ k) :
    mk 0 (e R k (BitVec.ofNat k i)) = e R (k + 1) (BitVec.ofNat (k + 1) (2 ^ k + i)) := by
  have h1 : 2 ^ k + i < 2 ^ (k + 1) := by rw [pow_succ]; omega
  rw [e_succ_of_msb (by
    rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
    simp)]
  congr 2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1,
    Nat.add_mod_left]

omit [TrivialStar R] in
theorem lift_e_ofNat {j i : ℕ} (hi : i < 2 ^ j) : ∀ m : ℕ,
    lift j m (e R j (BitVec.ofNat j i)) = e R (j + m) (BitVec.ofNat (j + m) i)
  | 0 => rfl
  | m + 1 => by
    change mk (lift j m _) 0 = _
    rw [lift_e_ofNat hi m,
      mk_e_ofNat_zero (hi.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right j m)))]
    rfl

variable (R) in
/-- The first half of the invertible Stiefel element: `e_12 + e_15 + e_s + e_(s + 7)` with
`s = 2 ^ (4 + m)`. -/
def stiefelP (m : ℕ) : Tower R (4 + m + 1) :=
  mk (lift 4 m (e R 4 12#4 + e R 4 15#4)) (lift 4 m (1 + e R 4 7#4))

variable (R) in
/-- The second half of the invertible Stiefel element: `2 e_2`. -/
def stiefelQ (m : ℕ) : Tower R (4 + m + 1) := mk (lift 4 m ((2 : R) • e R 4 2#4)) 0

omit [TrivialStar R] in
/-- The element in the basis of level `n = 4 + m + 2`: with `h = 2 ^ (n - 1)` and `s = h / 2` it is
`e_12 + e_15 + e_s + e_(s + 7) + 2 e_(h + 2)`. -/
theorem mk_stiefelP_stiefelQ (m : ℕ) :
    mk (stiefelP R m) (stiefelQ R m) =
      e R (4 + m + 1 + 1) (BitVec.ofNat _ 12) + e R (4 + m + 1 + 1) (BitVec.ofNat _ 15) +
        e R (4 + m + 1 + 1) (BitVec.ofNat _ (2 ^ (4 + m))) +
        e R (4 + m + 1 + 1) (BitVec.ofNat _ (2 ^ (4 + m) + 7)) +
        (2 : R) • e R (4 + m + 1 + 1) (BitVec.ofNat _ (2 ^ (4 + m + 1) + 2)) := by
  have h16 : 16 ≤ 2 ^ (4 + m) := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (4 + m) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right 4 m)
  have h32 : 2 ^ (4 + m + 1) = 2 * 2 ^ (4 + m) := by rw [pow_succ, mul_comm]
  have hone : (1 : Tower R 4) = e R 4 (BitVec.ofNat 4 0) := by simp
  rw [stiefelP, stiefelQ, hone, lift_add, lift_add, lift_smul_lift,
    lift_e_ofNat (by norm_num), lift_e_ofNat (by norm_num), lift_e_ofNat (by norm_num),
    lift_e_ofNat (by norm_num), lift_e_ofNat (by norm_num),
    ← mk_e_ofNat_zero (i := 12) (by omega), ← mk_e_ofNat_zero (i := 12) (by omega),
    ← mk_e_ofNat_zero (i := 15) (by omega), ← mk_e_ofNat_zero (i := 15) (by omega),
    ← mk_e_ofNat_zero (i := 2 ^ (4 + m)) (by omega),
    ← mk_e_ofNat_zero (i := 2 ^ (4 + m) + 7) (by omega),
    ← mk_zero_e_ofNat (i := 7) (by omega), ← mk_zero_e_ofNat (i := 2) (by omega),
    ← mk_e_ofNat_zero (i := 2) (by omega)]
  have hs : mk 0 (e R (4 + m) (BitVec.ofNat (4 + m) 0)) =
      e R (4 + m + 1) (BitVec.ofNat (4 + m + 1) (2 ^ (4 + m))) := by
    simpa only [Nat.add_zero] using mk_zero_e_ofNat (R := R) (k := 4 + m) (i := 0) (by omega)
  rw [← hs]
  simp only [smul_mk, add_mk, smul_zero, add_zero, zero_add]

omit [TrivialStar R] in
/-- The two halves of the element in the basis: `e_12 + e_15 + e_s + e_(s + 7)` and `2 e_2` with
`s = 2 ^ (4 + m)`. -/
theorem stiefelP_stiefelQ_eq (m : ℕ) :
    stiefelP R m = e R (4 + m + 1) (BitVec.ofNat _ 12) + e R (4 + m + 1) (BitVec.ofNat _ 15) +
        e R (4 + m + 1) (BitVec.ofNat _ (2 ^ (4 + m))) +
        e R (4 + m + 1) (BitVec.ofNat _ (2 ^ (4 + m) + 7)) ∧
      stiefelQ R m = (2 : R) • e R (4 + m + 1) (BitVec.ofNat _ 2) := by
  have h16 : 16 ≤ 2 ^ (4 + m) := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (4 + m) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right 4 m)
  have hone : (1 : Tower R 4) = e R 4 (BitVec.ofNat 4 0) := by simp
  have hs : mk 0 (e R (4 + m) (BitVec.ofNat (4 + m) 0)) =
      e R (4 + m + 1) (BitVec.ofNat (4 + m + 1) (2 ^ (4 + m))) := by
    simpa only [Nat.add_zero] using mk_zero_e_ofNat (R := R) (k := 4 + m) (i := 0) (by omega)
  refine ⟨?_, ?_⟩
  · rw [stiefelP, hone, lift_add, lift_add, lift_e_ofNat (by norm_num), lift_e_ofNat (by norm_num),
      lift_e_ofNat (by norm_num), lift_e_ofNat (by norm_num),
      ← mk_e_ofNat_zero (i := 12) (by omega), ← mk_e_ofNat_zero (i := 15) (by omega),
      ← mk_zero_e_ofNat (i := 7) (by omega), ← hs]
    simp only [add_mk, add_zero, zero_add]
  · rw [stiefelQ, lift_smul_lift, lift_e_ofNat (by norm_num),
      ← mk_e_ofNat_zero (i := 2) (by omega), smul_mk, smul_zero]

omit [TrivialStar R] in
theorem re_lift (j : ℕ) : ∀ (m : ℕ) (x : Tower R j), re (j + m) (lift j m x) = re j x
  | 0, _ => rfl
  | m + 1, x => re_lift j m x

omit [TrivialStar R] in
/-- The element is a Stiefel element: both halves are pure, orthogonal and of squared norm `4`. -/
theorem stiefelP_stiefelQ_conditions (m : ℕ) :
    re _ (stiefelP R m) = 0 ∧ re _ (stiefelQ R m) = 0 ∧
      dot _ (stiefelP R m) (stiefelP R m) = 4 ∧ dot _ (stiefelQ R m) (stiefelQ R m) = 4 ∧
      dot _ (stiefelP R m) (stiefelQ R m) = 0 := by
  have h1 : (1 : Tower R 4) = e R 4 0#4 := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [stiefelP, re_mk, re_lift, re_add, re_e, re_e]
    exact add_zero 0
  · rw [stiefelQ, re_mk, re_lift, re_smul, re_e]
    exact mul_zero 2
  · rw [stiefelP, dot_mk, dot_lift, dot_lift, h1]
    simp only [dot_add_left, dot_add_right, dot_e_e]
    norm_num
  · rw [stiefelQ, dot_mk, dot_lift, dot_zero_left, dot_smul_left, dot_smul_right, dot_e_e]
    norm_num
  · rw [stiefelP, stiefelQ, dot_mk, dot_lift, dot_zero_right, dot_smul_right, dot_add_left, dot_e_e,
      dot_e_e]
    norm_num

/-- For every `m`, left multiplication by the Stiefel element is injective. -/
theorem stiefel_mul_eq_zero [IsDomain R] [CharZero R] (m : ℕ) {x : Tower R (4 + m + 1 + 1)}
    (hx : mk (stiefelP R m) (stiefelQ R m) * x = 0) : x = 0 :=
  (regular_lift left_base right_base right_base_star m).1.mul_eq_zero hx

/-- The answer to the question of Moreno from dimension 64 on: for every `k ≥ 5` the level `k + 1`
has a Stiefel element (pure, orthogonal halves of equal nonzero norm) that is not a left zero
divisor. -/
theorem exists_stiefel_regular [IsDomain R] [CharZero R] {k : ℕ} (hk : 5 ≤ k) :
    ∃ p q : Tower R k, re k p = 0 ∧ re k q = 0 ∧ dot k p p = dot k q q ∧ dot k p p ≠ 0 ∧
      dot k p q = 0 ∧ ∀ x : Tower R (k + 1), mk p q * x = 0 → x = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = 4 + m + 1 := ⟨k - 5, by omega⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := stiefelP_stiefelQ_conditions (R := R) m
  exact ⟨stiefelP R m, stiefelQ R m, h1, h2, h3.trans h4.symm, by rw [h3]; norm_num, h5,
    fun x => stiefel_mul_eq_zero m⟩

end Base

/-- The Stiefel element is no left zero divisor, and five basis indices hold all coordinates of its
two halves. -/
theorem exists_stiefel_regular_card_le_five {k : ℕ} (hk : 5 ≤ k) :
    ∃ (p q : Tower ℝ k) (S : Finset (BitVec k)), S.card ≤ 5 ∧
      (∀ b ∉ S, (basis ℝ k).repr p b = 0) ∧ (∀ b ∉ S, (basis ℝ k).repr q b = 0) ∧
      re k p = 0 ∧ re k q = 0 ∧ dot k p p = dot k q q ∧ dot k p p ≠ 0 ∧ dot k p q = 0 ∧
      ∀ x : Tower ℝ (k + 1), mk p q * x = 0 → x = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = 4 + m + 1 := ⟨k - 5, by omega⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := stiefelP_stiefelQ_conditions (R := ℝ) m
  obtain ⟨hP, hQ⟩ := stiefelP_stiefelQ_eq (R := ℝ) m
  refine ⟨stiefelP ℝ m, stiefelQ ℝ m, {BitVec.ofNat _ 12, BitVec.ofNat _ 15,
    BitVec.ofNat _ (2 ^ (4 + m)), BitVec.ofNat _ (2 ^ (4 + m) + 7), BitVec.ofNat _ 2},
    Finset.card_le_five, fun b hb => ?_, fun b hb => ?_, h1, h2, h3.trans h4.symm,
    by rw [h3]; norm_num, h5, fun x => stiefel_mul_eq_zero m⟩
  all_goals
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    obtain ⟨b1, b2, b3, b4, b5⟩ := hb
  · rw [hP]
    simp only [_root_.map_add, add_apply, repr_e, ite_eq_right (Ne.symm b1),
      ite_eq_right (Ne.symm b2), ite_eq_right (Ne.symm b3), ite_eq_right (Ne.symm b4),
      add_zero]
  · rw [hQ]
    simp only [_root_.map_smul, smul_apply, repr_e, ite_eq_right (Ne.symm b5), smul_zero]

/-- Over the real numbers the Stiefel element is no zero divisor on either side, and left
multiplication by it is bijective. -/
theorem exists_stiefel_invertible_real {k : ℕ} (hk : 5 ≤ k) :
    ∃ p q : Tower ℝ k, re k p = 0 ∧ re k q = 0 ∧ dot k p p = dot k q q ∧ dot k p p ≠ 0 ∧
      dot k p q = 0 ∧ (∀ x : Tower ℝ (k + 1), mk p q * x = 0 → x = 0) ∧
      (∀ x : Tower ℝ (k + 1), x * mk p q = 0 → x = 0) ∧
      Function.Bijective (mulLeft ℝ (k + 1) (mk p q)) := by
  obtain ⟨p, q, h1, h2, h3, h4, h5, h6⟩ := exists_stiefel_regular (R := ℝ) hk
  have hinj : Function.Injective (mulLeft ℝ (k + 1) (mk p q)) :=
    (injective_iff_map_eq_zero _).2 fun x hx => h6 x hx
  exact ⟨p, q, h1, h2, h3, h4, h5, h6,
    fun x hx => h6 x (mul_eq_zero_rev mul_self_nonneg hx),
    hinj, LinearMap.injective_iff_surjective.1 hinj⟩

end Tower

end CayleyDickson
