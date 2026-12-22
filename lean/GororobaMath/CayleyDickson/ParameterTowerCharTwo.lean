/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.ParameterTower
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.CharP.Two
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Square-zero elements with doubling parameters in characteristic two

Convention: `ParamTower γ k` is the tower of `GororobaMath.CayleyDickson.ParameterTower`, with the
product `(a, b) (c, d) = (a c + γ j • (star d b), d a + b star c)` from level `j` to level `j + 1`,
over a commutative ring `F` of characteristic two whose star is the identity. The parameters are
arbitrary, zero included.

When `2 = 0` the quadratic identity reads `x * x = -N(x) • 1`. If every coefficient `weight γ k p`
of the norm is a square `s p * s p`, with `s 0 = 1`, then `N(x) = (∑ p, s p * x_p) ^ 2`, since
squaring is additive. Over a reduced ring the square-zero elements are then the zeros of a linear
form whose coefficient at index `0` is `1`, and the coordinates at the nonzero indices determine
them freely. Every element of a finite field of characteristic two is a square, so the count is
independent of the parameters.

## Main results

* `ParamTower.card_mul_self_eq_zero_of_isSquare`: `|F| ^ (2 ^ k - 1)` square-zero elements over a
  finite reduced ring of characteristic two in which every element is a square. For an infinite ring
  and `k ≥ 1` both sides are `0` by the convention of `Nat.card`; there
  `ParamTower.mul_self_eq_zero_iff_sum_eq_zero` carries the content.
* `ParamTower.card_mul_self_eq_zero_of_charTwo`: the same over a finite field of characteristic two,
  for every parameter vector.
-/

@[expose] public section

namespace CayleyDickson

namespace ParamTower

universe u

section Ring

variable {F : Type u} [CommRing F] [StarRing F] [TrivialStar F] [IsReduced F] [CharP F 2]
  {γ : ℕ → F} {k : ℕ}

/-- If `s p * s p` is the coefficient of `x_p ^ 2` in the norm for every `p`, then `x * x = 0`
exactly when `∑ p, s p * x_p = 0`. -/
theorem mul_self_eq_zero_iff_sum_eq_zero {s : BitVec k → F} (hs : ∀ p, weight γ k p = s p * s p)
    (x : ParamTower γ k) : x * x = 0 ↔ ∑ p, s p * (basis γ k).repr x p = 0 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hsq : x * x = (-normSq x) • (1 : ParamTower γ k) := by
    rw [mul_self_eq_smul_sub x, h2, zero_mul, zero_smul, zero_sub, neg_smul]
  have hN : normSq x = (∑ p, s p * (basis γ k).repr x p) ^ 2 := by
    rw [normSq_eq_sum_repr, sum_pow_char]
    exact Finset.sum_congr rfl fun p _ => by rw [hs]; ring
  constructor
  · intro h
    have hre := congrArg re (hsq.symm.trans h)
    rw [map_smul, re_one, smul_eq_mul, mul_one, map_zero, neg_eq_zero, hN] at hre
    exact IsReduced.eq_zero _ ⟨2, hre⟩
  · intro h
    rw [hsq, hN, h, zero_pow two_ne_zero, neg_zero, zero_smul]

/-- Over a reduced ring of characteristic two in which every element is a square, the square-zero
elements of `ParamTower γ k` number `|F| ^ (2 ^ k - 1)`, at every parameter vector. The count has
content for a finite ring alone, since `Nat.card` of an infinite type is `0`. -/
theorem card_mul_self_eq_zero_of_isSquare (hF : ∀ a : F, IsSquare a) (γ : ℕ → F) (k : ℕ) :
    Nat.card {x : ParamTower γ k // x * x = 0} = Nat.card F ^ (2 ^ k - 1) := by
  let s : BitVec k → F := fun p => if p = 0#k then 1 else (hF (weight γ k p)).choose
  have hs0 : s 0#k = 1 := by simp [s]
  have hs : ∀ p, weight γ k p = s p * s p := fun p => by
    by_cases hp : p = 0#k
    · rw [hp, hs0, weight_zero, mul_one]
    · simp only [s, hp, ↓reduceIte]
      exact (hF (weight γ k p)).choose_spec
  let S := {i : BitVec k // i ≠ 0#k}
  have split : ∀ f : BitVec k → F, ∑ p, s p * f p = f 0#k + ∑ j : S, s j.1 * f j.1 := fun f => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0#k)), hs0, one_mul,
      Finset.sum_subtype (Finset.univ.erase (0#k)) (p := (· ≠ 0#k)) (fun x => by simp)]
  let coords : ParamTower γ k ≃ F × (S → F) :=
    (basis γ k).equivFun.toEquiv.trans (Equiv.piSplitAt (0#k) (fun _ => F))
  have key : ∀ x : ParamTower γ k,
      x * x = 0 ↔ (coords x).1 = -∑ j : S, s j.1 * (coords x).2 j := fun x => by
    rw [mul_self_eq_zero_iff_sum_eq_zero hs, split, add_eq_zero_iff_eq_neg]
    rfl
  let iso : {x : ParamTower γ k // x * x = 0} ≃ (S → F) :=
    { toFun := fun x => (coords x.1).2
      invFun := fun g => ⟨coords.symm (-∑ j : S, s j.1 * g j, g), by
        rw [key, coords.apply_symm_apply]⟩
      left_inv := fun x => by
        apply Subtype.ext
        apply coords.injective
        rw [coords.apply_symm_apply]
        exact Prod.ext ((key x.1).1 x.2).symm rfl
      right_inv := fun g => by
        simp only [coords.apply_symm_apply] }
  have hbv : Fintype.card (BitVec k) = 2 ^ k := by
    rw [← Fintype.card_fin (2 ^ k)]
    exact Fintype.card_congr ⟨BitVec.toFin, BitVec.ofFin, BitVec.ofFin_toFin, BitVec.toFin_ofFin⟩
  rw [Nat.card_congr iso, Nat.card_fun, Nat.card_eq_fintype_card (α := S),
    Fintype.card_subtype_compl, Fintype.card_subtype_eq, hbv]

end Ring

/-- Over a finite field of characteristic two with `q` elements, level `n` has `q ^ (2 ^ n - 1)`
square-zero elements at every parameter vector, zero parameters included. -/
theorem card_mul_self_eq_zero_of_charTwo {F : Type u} [Field F] [Finite F] [CharP F 2] [StarRing F]
    [TrivialStar F] (γ : ℕ → F) (n : ℕ) :
    Nat.card {x : ParamTower γ n // x * x = 0} = Nat.card F ^ (2 ^ n - 1) := by
  classical
  let := Fintype.ofFinite F
  exact card_mul_self_eq_zero_of_isSquare
    (fun a => FiniteField.isSquare_of_char_two (ringChar.eq F 2) a) γ n

end ParamTower

end CayleyDickson
