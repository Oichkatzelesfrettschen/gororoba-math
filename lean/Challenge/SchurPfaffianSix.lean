/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib

/-!
# Challenge: the six-block Schur-Pfaffian identity over every commutative ring

This file restates, with `sorry` as each proof, the two theorems of
`GororobaMath.LinearAlgebra.PfaffianBlockSpecialization`, together with the definitions
`Matrix.pfaffianFuel`, `Matrix.pfaffianAux` and `Matrix.pfaffian` of
`GororobaMath.LinearAlgebra.Pfaffian` that the statements use, copied from that module.
`pfaffianAux A l` is the Pfaffian on the indices of the list `l` in list order, by expansion
along the first index with the sign `(-1) ^ k` on the `k`-th remaining index. A matrix is
alternating when `A i j = -A j i` and `A i i = 0`.

`lake comparator --config` with the JSON file beside this one checks that each named theorem of the
solution module has the statement written here and depends only on `propext`, `Classical.choice`
and `Quot.sound`. The configuration names the three Pfaffian definitions as definition holes: the
bound proof of `rest[k]` in `pfaffianFuel` is an auxiliary theorem that refers to a private
auxiliary declaration of its own module, so a copy in another module elaborates to a different
constant (`Const does not match ... 'Matrix.pfaffianFuel._proof_4'`, Lean 4.35.0). The comparator
therefore reads the definitions of the solution in place of these copies, and
`ci/compare_pfaffian.sh` binds `Matrix.pfaffianAux` to `pf` of `rocq/quantum/Pfaffian.v`. No
library module imports this file, and the admission gate does not build it.
-/

@[expose] public section

namespace Matrix

section Definitions

variable {ι R S : Type*} [CommRing R] [CommRing S]

/-- The expansion along the first index with a fuel `n` that bounds the recursion depth; a
fuel of at least the length of the list gives the Pfaffian. -/
def pfaffianFuel (A : ι → ι → R) : ℕ → List ι → R
  | _, [] => 1
  | 0, _ :: _ => 0
  | n + 1, i :: rest =>
      ∑ k : Fin rest.length, (-1) ^ (k : ℕ) * A i rest[k] * pfaffianFuel A n (rest.eraseIdx k)

/-- The Pfaffian of the entries of `A` on the indices of a list, by expansion along the first
index. -/
def pfaffianAux (A : ι → ι → R) (l : List ι) : R :=
  pfaffianFuel A l.length l

/-- The Pfaffian of an `n × n` matrix, taken on the list of all indices in increasing order. -/
def pfaffian {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : R :=
  pfaffianAux A (List.finRange n)

end Definitions

section Identity

variable {R : Type*} [CommRing R]

/-- For alternating `B` of size `6` and `D` of size `4` over any commutative ring, the
Pfaffian of `det B • D + Xᵀ * adjugate B * X` is `Pf B ^ 3` times the Pfaffian of
`T = [[B, X], [-Xᵀ, D]]`. -/
theorem schur_pfaffian_six_universal_fin4 (B : Matrix (Fin 6) (Fin 6) R)
    (X : Matrix (Fin 6) (Fin 4) R) (D : Matrix (Fin 4) (Fin 4) R) (hBs : ∀ i j, B i j = -B j i)
    (hBd : ∀ i, B i i = 0) (hDs : ∀ i j, D i j = -D j i) (hDd : ∀ i, D i i = 0) :
    pfaffianAux (B.det • D + Xᵀ * B.adjugate * X) [0, 1, 2, 3] =
      pfaffian B ^ 3 * pfaffianAux (fromBlocks B X (-Xᵀ) D)
        ((List.finRange 6).map Sum.inl ++ [Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3]) := by
  sorry

/-- The same identity on four complement indices `a, b, c, d` of any type, read in that order
and possibly repeated. -/
theorem schur_pfaffian_six_universal {κ : Type*} (B : Matrix (Fin 6) (Fin 6) R)
    (X : Matrix (Fin 6) κ R) (D : Matrix κ κ R) (hBs : ∀ i j, B i j = -B j i)
    (hBd : ∀ i, B i i = 0) (hDs : ∀ i j, D i j = -D j i) (hDd : ∀ i, D i i = 0) (a b c d : κ) :
    pfaffianAux (B.det • D + Xᵀ * B.adjugate * X) [a, b, c, d] =
      pfaffian B ^ 3 * pfaffianAux (Matrix.fromBlocks B X (-Xᵀ) D)
        ((List.finRange 6).map Sum.inl ++ [Sum.inr a, Sum.inr b, Sum.inr c, Sum.inr d]) := by
  sorry

end Identity

end Matrix
