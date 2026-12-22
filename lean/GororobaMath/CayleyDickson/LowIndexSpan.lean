/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.ScalarMutation

/-!
# The span of the first `2 ^ j` basis units is closed under the product

Convention: `Tower R k` is the Cayley-Dickson tower of `GororobaMath.CayleyDickson.Tower` over a
commutative ring whose star is the identity, with basis units `e R k p` indexed by `p : BitVec k`,
and `p.toNat` is the index of the unit as a number.

The product of two basis units is a unit up to sign, `e p * e q = ± e (p ^^^ q)`
(`Tower.e_mul_e`), and the indices below `2 ^ j` are closed under `^^^`. The span of
`e 0, ..., e (2 ^ j - 1)` is therefore closed under the product at every level. For `j = 2` it is
the quaternion subalgebra `span (e 0, e 1, e 2, e 3)`. The scalar mutation
`mutMul t x y = (1 + t) • (x * y) + (1 - t) • (y * x)` is a combination of two products, so the same
span is closed under it.

## Main results

* `Tower.lowSpan`: the span of the basis units with index below `2 ^ j`.
* `Tower.mul_mem_lowSpan`, `Tower.mutMul_mem_lowSpan`: closure under the product and under each
  scalar mutation.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

universe u

variable {R : Type u} [CommRing R] [StarRing R] [TrivialStar R] {k : ℕ}

/-- The span of the basis units with index below `2 ^ j`. -/
def lowSpan (R : Type u) [CommRing R] [StarRing R] (j k : ℕ) : Submodule R (Tower R k) :=
  Submodule.span R (e R k '' {p | p.toNat < 2 ^ j})

omit [TrivialStar R] in
theorem e_mem_lowSpan {j : ℕ} {p : BitVec k} (hp : p.toNat < 2 ^ j) : e R k p ∈ lowSpan R j k :=
  Submodule.subset_span ⟨p, hp, rfl⟩

/-- The span of the first `2 ^ j` basis units is closed under the product. -/
theorem mul_mem_lowSpan {j : ℕ} {x y : Tower R k} (hx : x ∈ lowSpan R j k)
    (hy : y ∈ lowSpan R j k) : x * y ∈ lowSpan R j k := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, hp, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨q, hq, rfl⟩ := hy
      have hpq : e R k (p ^^^ q) ∈ lowSpan R j k :=
        e_mem_lowSpan (by rw [BitVec.toNat_xor]; exact Nat.xor_lt_two_pow hp hq)
      rw [e_mul_e]
      split
      · exact Submodule.neg_mem _ hpq
      · exact hpq
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul r y _ hy => rw [mul_smul_comm']; exact Submodule.smul_mem _ r hy
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [add_mul]; exact Submodule.add_mem _ hx hz
  | smul r x _ hx => rw [smul_mul_assoc']; exact Submodule.smul_mem _ r hx

/-- The span of the first `2 ^ j` basis units is closed under each scalar mutation. -/
theorem mutMul_mem_lowSpan {j : ℕ} (t : R) {x y : Tower R k} (hx : x ∈ lowSpan R j k)
    (hy : y ∈ lowSpan R j k) : mutMul t x y ∈ lowSpan R j k :=
  Submodule.add_mem _ (Submodule.smul_mem _ _ (mul_mem_lowSpan hx hy))
    (Submodule.smul_mem _ _ (mul_mem_lowSpan hy hx))

end Tower

end CayleyDickson
