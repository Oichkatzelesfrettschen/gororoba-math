/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.SquareZero
public import GororobaMath.CayleyDickson.TowerModule
public import GororobaMath.CayleyDickson.TraceForm
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.CharP.Two
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Square-zero elements in characteristic two

Convention: `Tower F k` is the `k`-fold Cayley-Dickson double of a commutative ring `F` with
the identity as star, `Tower.basis F k` its standard basis indexed by `BitVec k`, and `Tower.dot`
the trace form, so `dot k x x` is the norm `N(x)`.

When `2 = 0` the quadratic relation `x * x = (2 re x) • x - N(x) • 1` reads `x * x = -N(x) • 1`,
and `N(x)`, the sum of the squared coordinates (`Tower.dot_eq_sum_repr`), is the square of the sum
of the coordinates, since squaring is additive in characteristic two (`sum_pow_char`). Over a
reduced ring `x * x = 0` is then exactly the vanishing of that sum, and the square-zero elements
correspond to the coordinate vectors with sum `0`, which the coordinates at the nonzero indices
determine freely.

## Main results

* `Tower.coordSum`: the sum of the coordinates, a linear form.
* `Tower.mul_self_eq_zero_iff_coordSum_eq_zero`: over a reduced ring of characteristic two,
  `x * x = 0` exactly when `coordSum k x = 0`.
* `Tower.card_mul_self_eq_zero_of_charTwo`: over a reduced ring of characteristic two the
  square-zero elements number `|F|^(2^k - 1)`; over `F_q` with `q` even this is `q^(2^n - 1)` at
  level `n`, the characteristic-two counterpart of gororoba-quantum's findings row A5-662, and over
  `F_2 × F_2` it is `4^(2^n - 1)`.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

universe u

variable {F : Type u} [CommRing F] [StarRing F] [TrivialStar F]

/-- The sum of the coordinates of an element in the standard basis. -/
noncomputable def coordSum (k : ℕ) : Tower F k →ₗ[F] F :=
  ∑ i, (basis F k).coord i

omit [TrivialStar F] in
/-- `coordSum k x` is the sum of the coordinates `(basis F k).repr x i`. -/
theorem coordSum_apply (k : ℕ) (x : Tower F k) :
    coordSum k x = ∑ i, (basis F k).repr x i := by
  simp only [coordSum, LinearMap.sum_apply, Module.Basis.coord_apply]

/-- Over a reduced ring of characteristic two, `x * x = 0` exactly when the coordinates of `x` sum
to `0`: `x * x = -N(x) • 1` and `N(x) = (coordSum k x)²`, and a square vanishes only at `0`. -/
theorem mul_self_eq_zero_iff_coordSum_eq_zero [IsReduced F] [CharP F 2] {k : ℕ} (x : Tower F k) :
    x * x = 0 ↔ coordSum k x = 0 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hsq : x * x = (-dot k x x) • (1 : Tower F k) := by
    rw [mul_self_eq_smul_sub x, h2, zero_mul, zero_smul, zero_sub, neg_smul]
  have hdot : dot k x x = coordSum k x ^ 2 := by
    rw [dot_eq_sum_repr, coordSum_apply, sum_pow_char]
    simp only [sq]
  constructor
  · intro h
    have hre := congrArg (re k) (hsq.symm.trans h)
    rw [re_smul, re_one, mul_one, re_zero, neg_eq_zero, hdot] at hre
    exact IsReduced.eq_zero _ ⟨2, hre⟩
  · intro h
    rw [hsq, hdot, h, zero_pow two_ne_zero, neg_zero, zero_smul]

/-- Over a reduced ring of characteristic two the square-zero elements of `Tower F k` number
`|F|^(2^k - 1)`: they correspond to the coordinate vectors `f` with `∑ i, f i = 0`, and such an
`f` is any choice of the coordinates at the `2^k - 1` nonzero indices with
`f 0 = -∑_{i ≠ 0} f i`. Over an infinite ring both sides read `0` once `k ≥ 1`. -/
theorem card_mul_self_eq_zero_of_charTwo [IsReduced F] [CharP F 2] (k : ℕ) :
    Nat.card {x : Tower F k // x * x = 0} = Nat.card F ^ (2 ^ k - 1) := by
  have hker : {x : Tower F k // x * x = 0} ≃ {f : BitVec k → F // ∑ i, f i = 0} :=
    (Equiv.subtypeEquivRight fun x => mul_self_eq_zero_iff_coordSum_eq_zero x).trans
      (Equiv.subtypeEquiv (basis F k).equivFun.toEquiv fun x => by
        simp only [coordSum, LinearMap.sum_apply, Module.Basis.coord_apply,
          LinearEquiv.coe_toEquiv, Module.Basis.equivFun_apply])
  let S := {i : BitVec k // i ≠ 0#k}
  have hsum_eq : ∀ f : BitVec k → F, ∑ j : S, f j.1 = ∑ x ∈ Finset.univ.erase (0#k), f x :=
    fun f => (Finset.sum_subtype (Finset.univ.erase (0#k)) (p := (· ≠ 0#k))
      (fun x => by simp) f).symm
  have hhyper : {f : BitVec k → F // ∑ i, f i = 0} ≃ (S → F) :=
    { toFun := fun f i => f.1 i.1
      invFun := fun g =>
        ⟨fun i => if hi : i = 0#k then -∑ j : S, g j else g ⟨i, hi⟩, by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0#k))]
          simp only [↓reduceDIte]
          rw [← hsum_eq]
          have : ∑ j : S, (if hi : j.1 = 0#k then -∑ j : S, g j else g ⟨j.1, hi⟩) =
              ∑ j : S, g j :=
            Finset.sum_congr rfl fun j _ => by simp only [j.2, ↓reduceDIte]; rfl
          rw [this, neg_add_cancel]⟩
      left_inv := fun ⟨f, hf⟩ => by
        ext i
        dsimp only
        by_cases hi : i = 0#k
        · subst hi
          simp only [↓reduceDIte]
          rw [hsum_eq]
          have hsum := Finset.add_sum_erase Finset.univ f (Finset.mem_univ (0#k))
          rw [hf] at hsum
          exact (eq_neg_of_add_eq_zero_left hsum).symm
        · simp only [hi, ↓reduceDIte]
      right_inv := fun g => by
        ext ⟨i, hi⟩
        simp only [hi, ↓reduceDIte] }
  rw [Nat.card_congr (hker.trans hhyper), Nat.card_fun]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hbv : Fintype.card (BitVec k) = 2 ^ k := by
    rw [← Fintype.card_fin (2 ^ k)]
    exact Fintype.card_congr ⟨BitVec.toFin, BitVec.ofFin, BitVec.ofFin_toFin, BitVec.toFin_ofFin⟩
  rw [hbv]

end Tower

end CayleyDickson
