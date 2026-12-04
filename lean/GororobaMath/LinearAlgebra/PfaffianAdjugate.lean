/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.LinearAlgebra.PfaffianBlockSpecialization

/-!
# The Pfaffian adjugate of an alternating matrix

Convention: as in `GororobaMath.LinearAlgebra.PfaffianBlock`, a matrix is alternating when
`A i j = -A j i` and `A i i = 0` for all indices, and `pfaffianAux A l` is the Pfaffian on the
indices of the list `l` in list order. `pfAdj B` is the matrix of signed complementary Pfaffians
of a square matrix `B`: its entry `(i, j)` with `i ≠ j` is `(-1) ^ (i + j + [j < i])` times the
Pfaffian of `B` on the increasing list of the indices other than `i` and `j`, and its diagonal is
`0`. The sign is the one of the expansion of the Pfaffian along a row, so that
`B * pfAdj B = Pf(B) • 1` for alternating `B`.

## Main results

* `Matrix.mul_pfAdj_six`: for alternating `B` of size `6` over any commutative ring,
  `B * pfAdj B = Pf(B) • 1`, entry by entry from the fifteen-term expansion of `Pf(B)` and the
  three-term expansions of the complementary Pfaffians.
-/

@[expose] public section

namespace Matrix

variable {R : Type*} [CommRing R]

/-- The matrix of signed complementary Pfaffians: the entry `(i, j)` with `i ≠ j` is
`(-1) ^ (i + j + [j < i])` times the Pfaffian of `B` on the indices other than `i` and `j` in
increasing order, and the diagonal is `0`. -/
def pfAdj {n : ℕ} (B : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if i = j then 0 else
    (-1) ^ ((i : ℕ) + j + if j < i then 1 else 0) *
      pfaffianAux (fun a b => B a b) (((List.finRange n).erase i).erase j)

/-- For alternating `B` of size `6` over any commutative ring, `B * pfAdj B = Pf(B) • 1`: the
diagonal entries are the expansions of `Pf(B)` along a row, and each entry off the diagonal is
the expansion of a Pfaffian with a repeated row, which cancels term by term. -/
theorem mul_pfAdj_six (B : Matrix (Fin 6) (Fin 6) R) (hBs : ∀ i j, B i j = -B j i)
    (hBd : ∀ i, B i i = 0) : B * pfAdj B = pfaffian B • 1 := by
  have e : pfaffian B = _ := pfaffianAux_six B
  rw [e]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp +decide [mul_apply, Fin.sum_univ_succ, pfAdj, pfaffianAux_four,
      show List.finRange 6 = [0, 1, 2, 3, 4, 5] from rfl, hBd, hBs 1 0, hBs 2 0, hBs 3 0,
      hBs 4 0, hBs 5 0, hBs 2 1, hBs 3 1, hBs 4 1, hBs 5 1, hBs 3 2, hBs 4 2, hBs 5 2, hBs 4 3,
      hBs 5 3, hBs 5 4] <;>
    ring

end Matrix
