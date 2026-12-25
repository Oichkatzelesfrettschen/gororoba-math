/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.SplitCoordinates

/-!
# Linear spaces of zeros of the cofactor polynomial

Let `f_n = cofactorPolynomial (n - 1)` be the cofactor polynomial of level `n = k + 2`, whose
zeros at `z = p + i q` are the doubly pure zero divisors, and let `ι` be a square root of `-1` in
a field `K` of characteristic zero. In the split coordinates `(a, b, t)` of
`GororobaMath.CayleyDickson.SplitCoordinates`, the constant coefficient in `t` of `f_n` is
`± (a · b) f_(n-1)(a) f_(n-1)(b)` (`Tower.splitCofactor_coeff_zero`). So a zero `b` of
`f_(n-1)` makes `f_n` vanish on the whole linear space `t = 0`, `b` fixed, `a` free. In the
unit sphere this places the sphere of the coordinates `a` inside a sphere of two more dimensions,
the step that makes the unit zero divisors of every level from 32 on a retract of a suspension
(`docs/evidence/cd-zero-divisor-links` of gororoba-quantum).

## Main results

* `Tower.evalSplit_zero_splitCofactor_eq_zero`: `f_n(a, 0, b) = 0` whenever `f_(n-1)(b) = 0`.
* `Tower.evalSplit_zero_splitCofactor_eq_zero_left`: the same with `a` and `b` exchanged.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

open MvPolynomial

variable {K : Type*} [Field K] [CharZero K] {k : ℕ}

theorem evalSplit_zero_splitCofactor_of_coeff {ι : K} (hι : ι * ι = -1) (hk : 2 ≤ k)
    (a b : NonzeroIndex k → K) :
    evalSplit a b 0 (splitCofactor ι (show 2 ≤ k + 1 by omega)) =
        evalPair a b (splitDot K k) * (aeval a (cofactorPolynomial k hk) *
          aeval b (cofactorPolynomial k hk)) ∨
      evalSplit a b 0 (splitCofactor ι (show 2 ≤ k + 1 by omega)) =
        -(evalPair a b (splitDot K k) * (aeval a (cofactorPolynomial k hk) *
          aeval b (cofactorPolynomial k hk))) := by
  rw [evalSplit_apply, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
  rcases splitCofactor_coeff_zero hι hk with h | h
  · left
    rw [h]
    simp [evalPair_splitLeft, evalPair_splitRight, aeval_cofactorOver]
  · right
    rw [h]
    simp [evalPair_splitLeft, evalPair_splitRight, aeval_cofactorOver]

theorem evalSplit_zero_splitCofactor_eq_zero {ι : K} (hι : ι * ι = -1) (hk : 2 ≤ k)
    (a b : NonzeroIndex k → K) (hb : aeval b (cofactorPolynomial k hk) = 0) :
    evalSplit a b 0 (splitCofactor ι (show 2 ≤ k + 1 by omega)) = 0 := by
  rcases evalSplit_zero_splitCofactor_of_coeff hι hk a b with h | h <;>
    rw [h, hb] <;> simp

theorem evalSplit_zero_splitCofactor_eq_zero_left {ι : K} (hι : ι * ι = -1) (hk : 2 ≤ k)
    (a b : NonzeroIndex k → K) (ha : aeval a (cofactorPolynomial k hk) = 0) :
    evalSplit a b 0 (splitCofactor ι (show 2 ≤ k + 1 by omega)) = 0 := by
  rcases evalSplit_zero_splitCofactor_of_coeff hι hk a b with h | h <;>
    rw [h, ha] <;> simp

end Tower

end CayleyDickson
