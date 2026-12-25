/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.MulNormBound

/-!
# Nested products of unit elements

Convention: `Tower ℝ n` is the Cayley-Dickson tower of `GororobaMath.CayleyDickson.Tower` and
`Tower.dot n` its trace form, the squared Euclidean norm on the basis of `Tower.basis`.
`Tower.nestedProduct a l` is the right-nested product `a (b₁ (b₂ (⋯ bₘ)))` of `a` and the list
`l = [b₁, …, bₘ]`.

Each multiplication at level `n ≥ 3` multiplies the squared norm by at most `2 ^ (n - 3)`
(`Tower.dot_mul_self_le`), so a nested product of `m + 1` units has squared norm at most
`2 ^ ((n - 3) m)`. For the sedenions, `n = 4`, the norm of a product of `m + 1` units is at most
`√2 ^ m`. The record `docs/evidence/sedenion-product-norm` of gororoba-quantum holds a chain
of twelve unit sedenions that reaches the bound at every length.

## Main results

* `Tower.dot_nestedProduct_le`: the bound at every level `n ≥ 3`.
* `Tower.dot_nestedProduct_le_sedenion`: `dot ≤ 2 ^ m` at level 4.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

/-- The right-nested product `a (b₁ (b₂ (⋯ bₘ)))` of `a` and `l = [b₁, …, bₘ]`. -/
def nestedProduct {n : ℕ} : Tower ℝ n → List (Tower ℝ n) → Tower ℝ n
  | a, [] => a
  | a, b :: l => a * nestedProduct b l

theorem dot_nestedProduct_le {n : ℕ} (hn : 3 ≤ n) : ∀ (a : Tower ℝ n) (l : List (Tower ℝ n)),
    (∀ x ∈ a :: l, dot n x x = 1) →
    dot n (nestedProduct a l) (nestedProduct a l) ≤ 2 ^ ((n - 3) * l.length)
  | a, [], h => by
    simp only [nestedProduct, List.length_nil, mul_zero, pow_zero]
    exact (h a (by simp)).le
  | a, b :: l, h => by
    have ha : dot n a a = 1 := h a (by simp)
    have ih := dot_nestedProduct_le hn b l (fun x hx => h x (by simp [hx]))
    have hb := dot_mul_self_le hn a (nestedProduct b l)
    rw [ha, one_mul] at hb
    simp only [nestedProduct, List.length_cons]
    calc dot n (a * nestedProduct b l) (a * nestedProduct b l)
        ≤ 2 ^ (n - 3) * dot n (nestedProduct b l) (nestedProduct b l) := hb
      _ ≤ 2 ^ (n - 3) * 2 ^ ((n - 3) * l.length) := by gcongr
      _ = 2 ^ ((n - 3) * (l.length + 1)) := by rw [← pow_add]; congr 1; ring

theorem dot_nestedProduct_le_sedenion (a : Tower ℝ 4) (l : List (Tower ℝ 4))
    (h : ∀ x ∈ a :: l, dot 4 x x = 1) :
    dot 4 (nestedProduct a l) (nestedProduct a l) ≤ 2 ^ l.length := by
  have := dot_nestedProduct_le (by norm_num) a l h
  simpa only [Nat.reduceSub, one_mul] using this

end Tower

end CayleyDickson
