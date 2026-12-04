/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.LinearAlgebra.PfaffianBlock

/-!
# Schur reduction of a Pfaffian modulo the ideal of four-Pfaffians

Convention: as in `GororobaMath.LinearAlgebra.Pfaffian`, a matrix `A` is skew when
`A i j = -A j i` for all indices and alternating when also `A i i = 0`, and `pfaffianAux A l` is
the Pfaffian on the indices of the list `l` in list order. The block-diagonal matrix
`fromBlocks B 0 0 S` carries `B` on the left indices `Sum.inl i` and `S` on the right indices
`Sum.inr k`.

On a list of left indices followed by a list of right indices, the Pfaffian of the
block-diagonal matrix is the Pfaffian of `B` on the first list times the Pfaffian of `S` on the
second: the zero off-diagonal block decouples the two lists by `pfaffianAux_append_of_zero`, and
`pfaffianAux_reindex` reads each factor on its own block.

## Main results

* `Matrix.pfaffianAux_fromBlocks_zero_append`: the Pfaffian of `fromBlocks B 0 0 S` on
  `l₁.map Sum.inl ++ l₂.map Sum.inr` is `pfaffianAux B l₁ * pfaffianAux S l₂`, for any index
  types and without skewness.
-/

@[expose] public section

namespace Matrix

variable {R : Type*} [CommRing R]

/-- The Pfaffian of a block-diagonal matrix on a list of left indices followed by a list of right
indices is the product of the Pfaffians of the two blocks on the two lists: every entry between a
left and a right index lies in a zero block. -/
theorem pfaffianAux_fromBlocks_zero_append {ι κ : Type*} (B : Matrix ι ι R) (S : Matrix κ κ R)
    (l₁ : List ι) (l₂ : List κ) :
    pfaffianAux (fromBlocks B 0 0 S) (l₁.map Sum.inl ++ l₂.map Sum.inr) =
      pfaffianAux B l₁ * pfaffianAux S l₂ := by
  rw [pfaffianAux_append_of_zero (fromBlocks B 0 0 S)]
  · rw [← pfaffianAux_reindex (fromBlocks B 0 0 S) Sum.inl _ l₁ rfl,
      ← pfaffianAux_reindex (fromBlocks B 0 0 S) Sum.inr _ l₂ rfl]
    rfl
  · intro x hx y hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    rfl

end Matrix
