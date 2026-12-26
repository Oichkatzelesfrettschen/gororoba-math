/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.OctonionAssociatorKernel

/-!
# The dimension of the associator space of two octonions

Convention: `Tower K 3` is the octonion level of `GororobaMath.CayleyDickson.Tower` over a field
`K` whose star is the identity, `[a, u, b]` is the associator `(a u) b - a (u b)`,
`T u = [a, u, b]` and `assocSpace K 3 a b` is the kernel of `T`. In the coordinates of
`Tower.octOfCoords` the matrix `W` of `T` (`Tower.assocMatrix`) is skew, and each entry is twice a
signed sum of two of the minors `a i * b j - a j * b i`. For pure `a`, `b` two facts about `W` hold
over every commutative ring, and each is stated below as the vanishing that the rank argument uses:

* the minors `a i * b j - a j * b i` are recovered from `W` up to the factor `4`
  (`Tower.pluck_of_assocMatrix`: if `W = 0`, the minors times `4` vanish);
* the Pfaffian of `W` on four imaginary indices is `4` or `-4` times the `3 x 3` minor of the
  pure parts of `a`, `b`, `a b` on the other three (`Tower.minor_of_pfaffian`: if the
  Pfaffians vanish, so do the minors times `4`; `Tower.pfaffian_of_minor`: the converse).

A skew matrix with a nonzero Pfaffian on four indices has rank at least `4`, and a nonzero skew
matrix all of whose Pfaffians on four indices vanish has rank `2`. So over a field with `2 ≠ 0` the
dimension of `assocSpace K 3 a b` for pure `a`, `b` is

* `4` when `1`, `a`, `b`, `a b` are independent, and the space is their span;
* `6` when `1`, `a`, `b` are independent and `a b` lies in their span.

Neither statement has a condition on `G = N(a) N(b) - dot a b ^ 2`, so the case `G = 0`, which
`Tower.assocSpace_le_span` leaves out, is included.

## Main results

* `Tower.finrank_assocSpace_eq_four`, `Tower.assocSpace_eq_span`: the first case.
* `Tower.finrank_assocSpace_eq_six`: the second case.
-/

@[expose] public section

open Module

namespace CayleyDickson

namespace Tower

section Coordinates

variable {R : Type*} [CommRing R]

/-- The minor of the coordinate vectors `a` and `b` at the columns `i` and `j`. -/
def pluck (a b : Fin 8 → R) (i j : Fin 8) : R := a i * b j - a j * b i

/-- The matrix of `u ↦ [a, u, b]`: row `i` holds the coordinates of the image of the unit `i`. -/
def assocMatrix (a b : Fin 8 → R) : Fin 8 → Fin 8 → R :=
  ![
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 2 * (pluck a b 7 4 + pluck a b 5 6), 2 * (pluck a b 4 6 + pluck a b 5 7),
      2 * (pluck a b 2 7 + pluck a b 6 3), 2 * (pluck a b 6 2 + pluck a b 7 3),
      2 * (pluck a b 2 5 + pluck a b 3 4), 2 * (pluck a b 4 2 + pluck a b 3 5)],
    ![0, 2 * (pluck a b 4 7 + pluck a b 6 5), 0, 2 * (pluck a b 5 4 + pluck a b 6 7),
      2 * (pluck a b 7 1 + pluck a b 3 5), 2 * (pluck a b 1 6 + pluck a b 4 3),
      2 * (pluck a b 5 1 + pluck a b 7 3), 2 * (pluck a b 1 4 + pluck a b 3 6)],
    ![0, 2 * (pluck a b 6 4 + pluck a b 7 5), 2 * (pluck a b 4 5 + pluck a b 7 6), 0,
      2 * (pluck a b 1 6 + pluck a b 5 2), 2 * (pluck a b 1 7 + pluck a b 2 4),
      2 * (pluck a b 4 1 + pluck a b 2 7), 2 * (pluck a b 5 1 + pluck a b 6 2)],
    ![0, 2 * (pluck a b 7 2 + pluck a b 3 6), 2 * (pluck a b 1 7 + pluck a b 5 3),
      2 * (pluck a b 6 1 + pluck a b 2 5), 0, 2 * (pluck a b 3 2 + pluck a b 6 7),
      2 * (pluck a b 1 3 + pluck a b 7 5), 2 * (pluck a b 2 1 + pluck a b 5 6)],
    ![0, 2 * (pluck a b 2 6 + pluck a b 3 7), 2 * (pluck a b 6 1 + pluck a b 3 4),
      2 * (pluck a b 7 1 + pluck a b 4 2), 2 * (pluck a b 2 3 + pluck a b 7 6), 0,
      2 * (pluck a b 1 2 + pluck a b 4 7), 2 * (pluck a b 1 3 + pluck a b 6 4)],
    ![0, 2 * (pluck a b 5 2 + pluck a b 4 3), 2 * (pluck a b 1 5 + pluck a b 3 7),
      2 * (pluck a b 1 4 + pluck a b 7 2), 2 * (pluck a b 3 1 + pluck a b 5 7),
      2 * (pluck a b 2 1 + pluck a b 7 4), 0, 2 * (pluck a b 2 3 + pluck a b 4 5)],
    ![0, 2 * (pluck a b 2 4 + pluck a b 5 3), 2 * (pluck a b 4 1 + pluck a b 6 3),
      2 * (pluck a b 1 5 + pluck a b 2 6), 2 * (pluck a b 1 2 + pluck a b 6 5),
      2 * (pluck a b 3 1 + pluck a b 4 6), 2 * (pluck a b 3 2 + pluck a b 5 4), 0]]

/-- The coordinates of the product of two pure octonions. -/
def productCoords (a b : Fin 8 → R) : Fin 8 → R :=
  ![-a 1 * b 1 - a 2 * b 2 - a 3 * b 3 - a 4 * b 4 - a 5 * b 5 - a 6 * b 6 - a 7 * b 7,
    a 2 * b 3 - a 3 * b 2 + a 4 * b 5 - a 5 * b 4 - a 6 * b 7 + a 7 * b 6,
    -a 1 * b 3 + a 3 * b 1 + a 4 * b 6 + a 5 * b 7 - a 6 * b 4 - a 7 * b 5,
    a 1 * b 2 - a 2 * b 1 + a 4 * b 7 - a 5 * b 6 + a 6 * b 5 - a 7 * b 4,
    -a 1 * b 5 - a 2 * b 6 - a 3 * b 7 + a 5 * b 1 + a 6 * b 2 + a 7 * b 3,
    a 1 * b 4 - a 2 * b 7 + a 3 * b 6 - a 4 * b 1 - a 6 * b 3 + a 7 * b 2,
    a 1 * b 7 + a 2 * b 4 - a 3 * b 5 - a 4 * b 2 + a 5 * b 3 - a 7 * b 1,
    -a 1 * b 6 + a 2 * b 5 + a 3 * b 4 - a 4 * b 3 - a 5 * b 2 + a 6 * b 1]

/-- The Pfaffian of a skew matrix on four indices. -/
def assocPfaffian (W : Fin 8 → Fin 8 → R) (i j k l : Fin 8) : R :=
  W i j * W k l - W i k * W j l + W i l * W j k

/-- The minor of three coordinate vectors at the columns `p`, `q`, `r`. -/
def assocMinor (a b c : Fin 8 → R) (p q r : Fin 8) : R :=
  c p * pluck a b q r - c q * pluck a b p r + c r * pluck a b p q

theorem assocMatrix_skew (a b : Fin 8 → R) (i j : Fin 8) :
    assocMatrix a b j i = -assocMatrix a b i j := by
  fin_cases i <;> fin_cases j <;>
    simp only [assocMatrix, pluck, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    ring

theorem assocMatrix_self (a b : Fin 8 → R) (i : Fin 8) : assocMatrix a b i i = 0 := by
  fin_cases i <;> rfl

theorem assocMatrix_zero_left (a b : Fin 8 → R) (i : Fin 8) : assocMatrix a b 0 i = 0 := by
  fin_cases i <;> rfl

/-- Close an identity between coordinates of `a` and `b`. -/
local macro "coords" : tactic =>
  `(tactic| (simp only [assocMinor, assocPfaffian, assocMatrix, productCoords, pluck,
    Matrix.cons_val]; ring))

private theorem sorted_pairs : ∀ p q : Fin 8, 0 < p → p < q →
      (p = 1 ∧ q = 2) ∨ (p = 1 ∧ q = 3) ∨ (p = 1 ∧ q = 4) ∨ (p = 1 ∧ q = 5) ∨ (p = 1 ∧ q = 6) ∨
      (p = 1 ∧ q = 7) ∨ (p = 2 ∧ q = 3) ∨ (p = 2 ∧ q = 4) ∨ (p = 2 ∧ q = 5) ∨ (p = 2 ∧ q = 6) ∨
      (p = 2 ∧ q = 7) ∨ (p = 3 ∧ q = 4) ∨ (p = 3 ∧ q = 5) ∨ (p = 3 ∧ q = 6) ∨ (p = 3 ∧ q = 7) ∨
      (p = 4 ∧ q = 5) ∨ (p = 4 ∧ q = 6) ∨ (p = 4 ∧ q = 7) ∨ (p = 5 ∧ q = 6) ∨ (p = 5 ∧ q = 7) ∨
      (p = 6 ∧ q = 7) := by
  decide

set_option synthInstance.maxSize 1000 in
-- The instance of the 35 cases exceeds the default size.
private theorem sorted_triples : ∀ p q r : Fin 8, 0 < p → p < q → q < r →
      (p = 1 ∧ q = 2 ∧ r = 3) ∨ (p = 1 ∧ q = 2 ∧ r = 4) ∨ (p = 1 ∧ q = 2 ∧ r = 5) ∨
      (p = 1 ∧ q = 2 ∧ r = 6) ∨ (p = 1 ∧ q = 2 ∧ r = 7) ∨ (p = 1 ∧ q = 3 ∧ r = 4) ∨
      (p = 1 ∧ q = 3 ∧ r = 5) ∨ (p = 1 ∧ q = 3 ∧ r = 6) ∨ (p = 1 ∧ q = 3 ∧ r = 7) ∨
      (p = 1 ∧ q = 4 ∧ r = 5) ∨ (p = 1 ∧ q = 4 ∧ r = 6) ∨ (p = 1 ∧ q = 4 ∧ r = 7) ∨
      (p = 1 ∧ q = 5 ∧ r = 6) ∨ (p = 1 ∧ q = 5 ∧ r = 7) ∨ (p = 1 ∧ q = 6 ∧ r = 7) ∨
      (p = 2 ∧ q = 3 ∧ r = 4) ∨ (p = 2 ∧ q = 3 ∧ r = 5) ∨ (p = 2 ∧ q = 3 ∧ r = 6) ∨
      (p = 2 ∧ q = 3 ∧ r = 7) ∨ (p = 2 ∧ q = 4 ∧ r = 5) ∨ (p = 2 ∧ q = 4 ∧ r = 6) ∨
      (p = 2 ∧ q = 4 ∧ r = 7) ∨ (p = 2 ∧ q = 5 ∧ r = 6) ∨ (p = 2 ∧ q = 5 ∧ r = 7) ∨
      (p = 2 ∧ q = 6 ∧ r = 7) ∨ (p = 3 ∧ q = 4 ∧ r = 5) ∨ (p = 3 ∧ q = 4 ∧ r = 6) ∨
      (p = 3 ∧ q = 4 ∧ r = 7) ∨ (p = 3 ∧ q = 5 ∧ r = 6) ∨ (p = 3 ∧ q = 5 ∧ r = 7) ∨
      (p = 3 ∧ q = 6 ∧ r = 7) ∨ (p = 4 ∧ q = 5 ∧ r = 6) ∨ (p = 4 ∧ q = 5 ∧ r = 7) ∨
      (p = 4 ∧ q = 6 ∧ r = 7) ∨ (p = 5 ∧ q = 6 ∧ r = 7) := by
  decide

set_option synthInstance.maxSize 1000 in
-- The instance of the 35 cases exceeds the default size.
/-- The increasing quadruples of imaginary indices, by evaluation over the 4096 quadruples of
`Fin 8`; the kernel checks it in 0.58 s (Lean 4.38.0-rc2, four-core cloud host). -/
private theorem sorted_quadruples : ∀ i j k l : Fin 8, 0 < i → i < j → j < k → k < l →
      (i = 1 ∧ j = 2 ∧ k = 3 ∧ l = 4) ∨ (i = 1 ∧ j = 2 ∧ k = 3 ∧ l = 5) ∨
      (i = 1 ∧ j = 2 ∧ k = 3 ∧ l = 6) ∨ (i = 1 ∧ j = 2 ∧ k = 3 ∧ l = 7) ∨
      (i = 1 ∧ j = 2 ∧ k = 4 ∧ l = 5) ∨ (i = 1 ∧ j = 2 ∧ k = 4 ∧ l = 6) ∨
      (i = 1 ∧ j = 2 ∧ k = 4 ∧ l = 7) ∨ (i = 1 ∧ j = 2 ∧ k = 5 ∧ l = 6) ∨
      (i = 1 ∧ j = 2 ∧ k = 5 ∧ l = 7) ∨ (i = 1 ∧ j = 2 ∧ k = 6 ∧ l = 7) ∨
      (i = 1 ∧ j = 3 ∧ k = 4 ∧ l = 5) ∨ (i = 1 ∧ j = 3 ∧ k = 4 ∧ l = 6) ∨
      (i = 1 ∧ j = 3 ∧ k = 4 ∧ l = 7) ∨ (i = 1 ∧ j = 3 ∧ k = 5 ∧ l = 6) ∨
      (i = 1 ∧ j = 3 ∧ k = 5 ∧ l = 7) ∨ (i = 1 ∧ j = 3 ∧ k = 6 ∧ l = 7) ∨
      (i = 1 ∧ j = 4 ∧ k = 5 ∧ l = 6) ∨ (i = 1 ∧ j = 4 ∧ k = 5 ∧ l = 7) ∨
      (i = 1 ∧ j = 4 ∧ k = 6 ∧ l = 7) ∨ (i = 1 ∧ j = 5 ∧ k = 6 ∧ l = 7) ∨
      (i = 2 ∧ j = 3 ∧ k = 4 ∧ l = 5) ∨ (i = 2 ∧ j = 3 ∧ k = 4 ∧ l = 6) ∨
      (i = 2 ∧ j = 3 ∧ k = 4 ∧ l = 7) ∨ (i = 2 ∧ j = 3 ∧ k = 5 ∧ l = 6) ∨
      (i = 2 ∧ j = 3 ∧ k = 5 ∧ l = 7) ∨ (i = 2 ∧ j = 3 ∧ k = 6 ∧ l = 7) ∨
      (i = 2 ∧ j = 4 ∧ k = 5 ∧ l = 6) ∨ (i = 2 ∧ j = 4 ∧ k = 5 ∧ l = 7) ∨
      (i = 2 ∧ j = 4 ∧ k = 6 ∧ l = 7) ∨ (i = 2 ∧ j = 5 ∧ k = 6 ∧ l = 7) ∨
      (i = 3 ∧ j = 4 ∧ k = 5 ∧ l = 6) ∨ (i = 3 ∧ j = 4 ∧ k = 5 ∧ l = 7) ∨
      (i = 3 ∧ j = 4 ∧ k = 6 ∧ l = 7) ∨ (i = 3 ∧ j = 5 ∧ k = 6 ∧ l = 7) ∨
      (i = 4 ∧ j = 5 ∧ k = 6 ∧ l = 7) := by
  decide +kernel

private theorem zero_or_pos (p : Fin 8) : p = 0 ∨ 0 < p := by
  omega

theorem pluck_of_assocMatrix {a b : Fin 8 → R} (h : ∀ i j, assocMatrix a b i j = 0) {p q : Fin 8}
    (hp : 0 < p) (hq : p < q) : 4 * pluck a b p q = 0 := by
  rcases sorted_pairs p q hp hq with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · linear_combination (norm := coords) 1 * h 1 2 - 1 * h 4 7 + 1 * h 5 6
  · linear_combination (norm := coords) 1 * h 1 3 + 1 * h 4 6 + 1 * h 5 7
  · linear_combination (norm := coords) 1 * h 1 4 + 1 * h 2 7 - 1 * h 3 6
  · linear_combination (norm := coords) 1 * h 1 5 - 1 * h 2 6 - 1 * h 3 7
  · linear_combination (norm := coords) 1 * h 1 6 + 1 * h 2 5 + 1 * h 3 4
  · linear_combination (norm := coords) 1 * h 1 7 - 1 * h 2 4 + 1 * h 3 5
  · linear_combination (norm := coords) 1 * h 2 3 - 1 * h 4 5 + 1 * h 6 7
  · linear_combination (norm := coords) -1 * h 1 7 + 1 * h 2 4 + 1 * h 3 5
  · linear_combination (norm := coords) 1 * h 1 6 + 1 * h 2 5 - 1 * h 3 4
  · linear_combination (norm := coords) -1 * h 1 5 + 1 * h 2 6 - 1 * h 3 7
  · linear_combination (norm := coords) 1 * h 1 4 + 1 * h 2 7 + 1 * h 3 6
  · linear_combination (norm := coords) 1 * h 1 6 - 1 * h 2 5 + 1 * h 3 4
  · linear_combination (norm := coords) 1 * h 1 7 + 1 * h 2 4 + 1 * h 3 5
  · linear_combination (norm := coords) -1 * h 1 4 + 1 * h 2 7 + 1 * h 3 6
  · linear_combination (norm := coords) -1 * h 1 5 - 1 * h 2 6 + 1 * h 3 7
  · linear_combination (norm := coords) -1 * h 2 3 + 1 * h 4 5 + 1 * h 6 7
  · linear_combination (norm := coords) 1 * h 1 3 + 1 * h 4 6 - 1 * h 5 7
  · linear_combination (norm := coords) -1 * h 1 2 + 1 * h 4 7 + 1 * h 5 6
  · linear_combination (norm := coords) 1 * h 1 2 + 1 * h 4 7 + 1 * h 5 6
  · linear_combination (norm := coords) 1 * h 1 3 - 1 * h 4 6 + 1 * h 5 7
  · linear_combination (norm := coords) 1 * h 2 3 + 1 * h 4 5 + 1 * h 6 7

theorem minor_of_pfaffian {a b : Fin 8 → R}
    (h : ∀ i j k l, assocPfaffian (assocMatrix a b) i j k l = 0) {p q r : Fin 8} (hp : 0 < p)
    (hq : p < q) (hr : q < r) : 4 * assocMinor a b (productCoords a b) p q r = 0 := by
  rcases sorted_triples p q r hp hq hr with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · linear_combination (norm := coords) -1 * h 4 5 6 7
  · linear_combination (norm := coords) h 3 5 6 7
  · linear_combination (norm := coords) -1 * h 3 4 6 7
  · linear_combination (norm := coords) h 3 4 5 7
  · linear_combination (norm := coords) -1 * h 3 4 5 6
  · linear_combination (norm := coords) -1 * h 2 5 6 7
  · linear_combination (norm := coords) h 2 4 6 7
  · linear_combination (norm := coords) -1 * h 2 4 5 7
  · linear_combination (norm := coords) h 2 4 5 6
  · linear_combination (norm := coords) -1 * h 2 3 6 7
  · linear_combination (norm := coords) h 2 3 5 7
  · linear_combination (norm := coords) -1 * h 2 3 5 6
  · linear_combination (norm := coords) -1 * h 2 3 4 7
  · linear_combination (norm := coords) h 2 3 4 6
  · linear_combination (norm := coords) -1 * h 2 3 4 5
  · linear_combination (norm := coords) h 1 5 6 7
  · linear_combination (norm := coords) -1 * h 1 4 6 7
  · linear_combination (norm := coords) h 1 4 5 7
  · linear_combination (norm := coords) -1 * h 1 4 5 6
  · linear_combination (norm := coords) h 1 3 6 7
  · linear_combination (norm := coords) -1 * h 1 3 5 7
  · linear_combination (norm := coords) h 1 3 5 6
  · linear_combination (norm := coords) h 1 3 4 7
  · linear_combination (norm := coords) -1 * h 1 3 4 6
  · linear_combination (norm := coords) h 1 3 4 5
  · linear_combination (norm := coords) -1 * h 1 2 6 7
  · linear_combination (norm := coords) h 1 2 5 7
  · linear_combination (norm := coords) -1 * h 1 2 5 6
  · linear_combination (norm := coords) -1 * h 1 2 4 7
  · linear_combination (norm := coords) h 1 2 4 6
  · linear_combination (norm := coords) -1 * h 1 2 4 5
  · linear_combination (norm := coords) h 1 2 3 7
  · linear_combination (norm := coords) -1 * h 1 2 3 6
  · linear_combination (norm := coords) h 1 2 3 5
  · linear_combination (norm := coords) -1 * h 1 2 3 4

theorem pfaffian_of_minor {a b : Fin 8 → R}
    (h : ∀ p q r, 0 < p → 0 < q → 0 < r → assocMinor a b (productCoords a b) p q r = 0)
    {i j k l : Fin 8} (hi : 0 < i) (hj : i < j) (hk : j < k) (hl : k < l) :
    assocPfaffian (assocMatrix a b) i j k l = 0 := by
  rcases sorted_quadruples i j k l hi hj hk hl with
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · linear_combination (norm := coords) -4 * h 5 6 7 (by decide) (by decide) (by decide)
  · linear_combination (norm := coords) 4 * h 4 6 7 (by decide) (by decide) (by decide)
  · linear_combination (norm := coords) -4 * h 4 5 7 (by decide) (by decide) (by decide)
  · linear_combination (norm := coords) 4 * h 4 5 6 (by decide) (by decide) (by decide)
  · linear_combination (norm := coords) -4 * h 3 6 7 (by decide) (by decide) (by decide)
  · linear_combination (norm := coords) 4 * h 3 5 7 (by decide) (by decide) (by decide)
  · linear_combination (norm := coords) -4 * h 3 5 6 (by decide) (by decide) (by decide)
  · linear_combination (norm := coords) -4 * h 3 4 7 (by decide) (by decide) (by decide)
  · linear_combination (norm := coords) 4 * h 3 4 6 (by decide) (by decide) (by decide)
  · linear_combination (norm := coords) -4 * h 3 4 5 (by decide) (by decide) (by decide)
  · linear_combination (norm := coords) 4 * h 2 6 7 (by decide) (by decide) (by decide)
  · linear_combination (norm := coords) -4 * h 2 5 7 (by decide) (by decide) (by decide)
  · linear_combination (norm := coords) 4 * h 2 5 6 (by decide) (by decide) (by decide)
  · linear_combination (norm := coords) 4 * h 2 4 7 (by decide) (by decide) (by decide)
  · linear_combination (norm := coords) -4 * h 2 4 6 (by decide) (by decide) (by decide)
  · linear_combination (norm := coords) 4 * h 2 4 5 (by decide) (by decide) (by decide)
  · linear_combination (norm := coords) -4 * h 2 3 7 (by decide) (by decide) (by decide)
  · linear_combination (norm := coords) 4 * h 2 3 6 (by decide) (by decide) (by decide)
  · linear_combination (norm := coords) -4 * h 2 3 5 (by decide) (by decide) (by decide)
  · linear_combination (norm := coords) 4 * h 2 3 4 (by decide) (by decide) (by decide)
  · linear_combination (norm := coords) -4 * h 1 6 7 (by decide) (by decide) (by decide)
  · linear_combination (norm := coords) 4 * h 1 5 7 (by decide) (by decide) (by decide)
  · linear_combination (norm := coords) -4 * h 1 5 6 (by decide) (by decide) (by decide)
  · linear_combination (norm := coords) -4 * h 1 4 7 (by decide) (by decide) (by decide)
  · linear_combination (norm := coords) 4 * h 1 4 6 (by decide) (by decide) (by decide)
  · linear_combination (norm := coords) -4 * h 1 4 5 (by decide) (by decide) (by decide)
  · linear_combination (norm := coords) 4 * h 1 3 7 (by decide) (by decide) (by decide)
  · linear_combination (norm := coords) -4 * h 1 3 6 (by decide) (by decide) (by decide)
  · linear_combination (norm := coords) 4 * h 1 3 5 (by decide) (by decide) (by decide)
  · linear_combination (norm := coords) -4 * h 1 3 4 (by decide) (by decide) (by decide)
  · linear_combination (norm := coords) -4 * h 1 2 7 (by decide) (by decide) (by decide)
  · linear_combination (norm := coords) 4 * h 1 2 6 (by decide) (by decide) (by decide)
  · linear_combination (norm := coords) -4 * h 1 2 5 (by decide) (by decide) (by decide)
  · linear_combination (norm := coords) 4 * h 1 2 4 (by decide) (by decide) (by decide)
  · linear_combination (norm := coords) -4 * h 1 2 3 (by decide) (by decide) (by decide)

/-- A function on quadruples that changes sign under the three adjacent swaps and vanishes when two
adjacent arguments agree is zero once it is zero on increasing quadruples. -/
private theorem eq_zero_of_sorted {f : Fin 8 → Fin 8 → Fin 8 → Fin 8 → R}
    (s1 : ∀ i j k l, f j i k l = -f i j k l) (s2 : ∀ i j k l, f i k j l = -f i j k l)
    (s3 : ∀ i j k l, f i j l k = -f i j k l) (d1 : ∀ i k l, f i i k l = 0)
    (d2 : ∀ i j l, f i j j l = 0) (d3 : ∀ i j k, f i j k k = 0)
    (h : ∀ i j k l, i < j → j < k → k < l → f i j k l = 0) (i j k l : Fin 8) :
    f i j k l = 0 := by
  have A : ∀ i j k l, i < j → j < k → f i j k l = 0 := by
    intro i j k l hij hjk
    rcases lt_trichotomy k l with h1 | rfl | h1
    · exact h i j k l hij hjk h1
    · exact d3 i j k
    rw [s3 i j l k, neg_eq_zero]
    rcases lt_trichotomy j l with h2 | rfl | h2
    · exact h i j l k hij h2 h1
    · exact d2 i j k
    rw [s2 i l j k, neg_eq_zero]
    rcases lt_trichotomy i l with h3 | rfl | h3
    · exact h i l j k h3 h2 hjk
    · exact d1 i j k
    rw [s1 l i j k, neg_eq_zero]
    exact h l i j k h3 hij hjk
  have B : ∀ i j k l, i < j → f i j k l = 0 := by
    intro i j k l hij
    rcases lt_trichotomy j k with h1 | rfl | h1
    · exact A i j k l hij h1
    · exact d2 i j l
    rw [s2 i k j l, neg_eq_zero]
    rcases lt_trichotomy i k with h2 | rfl | h2
    · exact A i k j l h2 h1
    · exact d1 i j l
    rw [s1 k i j l, neg_eq_zero]
    exact A k i j l h2 hij
  rcases lt_trichotomy i j with h1 | rfl | h1
  · exact B i j k l h1
  · exact d1 i k l
  rw [s1 j i k l, neg_eq_zero]
  exact B j i k l h1

theorem pfaffian_eq_zero_of_minor {a b : Fin 8 → R}
    (h : ∀ p q r, 0 < p → 0 < q → 0 < r → assocMinor a b (productCoords a b) p q r = 0)
    (i j k l : Fin 8) : assocPfaffian (assocMatrix a b) i j k l = 0 := by
  have sk := assocMatrix_skew a b
  have dg := assocMatrix_self a b
  refine eq_zero_of_sorted (f := assocPfaffian (assocMatrix a b)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ i j k l
  · intro i j k l
    simp only [assocPfaffian]
    rw [sk i j]
    ring
  · intro i j k l
    simp only [assocPfaffian]
    rw [sk j k]
    ring
  · intro i j k l
    simp only [assocPfaffian]
    rw [sk k l]
    ring
  · intro i k l
    simp only [assocPfaffian]
    rw [dg i]
    ring
  · intro i j l
    simp only [assocPfaffian]
    rw [dg j]
    ring
  · intro i j k
    simp only [assocPfaffian]
    rw [dg k]
    ring
  · intro i j k l hij hjk hkl
    rcases zero_or_pos i with rfl | hi
    · simp only [assocPfaffian, assocMatrix_zero_left]
      ring
    · exact pfaffian_of_minor h hi hij hjk hkl

variable [StarRing R] [TrivialStar R]

omit [TrivialStar R] in
theorem octOfCoords_add (a b : Fin 8 → R) :
    octOfCoords (a + b) = octOfCoords a + octOfCoords b := rfl

omit [TrivialStar R] in
theorem octOfCoords_smul (r : R) (a : Fin 8 → R) :
    octOfCoords (r • a) = r • octOfCoords a := rfl

omit [CommRing R] [StarRing R] [TrivialStar R] in
theorem octOfCoords_injective : Function.Injective (octOfCoords : (Fin 8 → R) → Tower R 3) := by
  intro a b h
  funext i
  fin_cases i
  · exact congrArg (fun x => CayleyDickson.re (CayleyDickson.re (CayleyDickson.re x))) h
  · exact congrArg (fun x => CayleyDickson.im (CayleyDickson.re (CayleyDickson.re x))) h
  · exact congrArg (fun x => CayleyDickson.re (CayleyDickson.im (CayleyDickson.re x))) h
  · exact congrArg (fun x => CayleyDickson.im (CayleyDickson.im (CayleyDickson.re x))) h
  · exact congrArg (fun x => CayleyDickson.re (CayleyDickson.re (CayleyDickson.im x))) h
  · exact congrArg (fun x => CayleyDickson.im (CayleyDickson.re (CayleyDickson.im x))) h
  · exact congrArg (fun x => CayleyDickson.re (CayleyDickson.im (CayleyDickson.im x))) h
  · exact congrArg (fun x => CayleyDickson.im (CayleyDickson.im (CayleyDickson.im x))) h

omit [CommRing R] [StarRing R] [TrivialStar R] in
theorem octOfCoords_surjective (a : Tower R 3) : ∃ v : Fin 8 → R, octOfCoords v = a := by
  obtain ⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ⟨⟨a4, a5⟩, ⟨a6, a7⟩⟩⟩ := a
  exact ⟨![a0, a1, a2, a3, a4, a5, a6, a7], rfl⟩

omit [TrivialStar R] in
theorem octOfCoords_zero : octOfCoords (0 : Fin 8 → R) = 0 := rfl

omit [TrivialStar R] in
theorem octOfCoords_single_zero : octOfCoords (Pi.single 0 1 : Fin 8 → R) = 1 := rfl

set_option linter.unusedSimpArgs false in
-- The rfl lemmas `ofBase_mul`, `ofBase_add`, `ofBase_sub` and `ofBase_neg` move the level-0
-- arithmetic into `R`, and `linter.unusedSimpArgs` reports some of them as unused.
theorem octOfCoords_mul (a b : Fin 8 → R) (ha : a 0 = 0) (hb : b 0 = 0) :
    octOfCoords a * octOfCoords b = octOfCoords (productCoords a b) := by
  simp only [octOfCoords, productCoords, mk_mul_mk, star_mk, mk_sub_mk, mk_add_mk, neg_mk,
    ofBase_mul, ofBase_add, ofBase_sub, ofBase_neg, star_ofBase, ha, hb, mk_inj, ofBase_inj,
    Matrix.cons_val]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> ring

set_option linter.unusedSimpArgs false in
-- As for `octOfCoords_mul`.
theorem associator_octOfCoords (a u b : Fin 8 → R) :
    associator (octOfCoords a) (octOfCoords u) (octOfCoords b) =
      octOfCoords (fun j => ∑ i, u i * assocMatrix a b i j) := by
  simp only [octOfCoords, associator, assocMatrix, pluck, mk_mul_mk, star_mk, mk_sub_mk,
    mk_add_mk, neg_mk, ofBase_mul, ofBase_add, ofBase_sub, ofBase_neg, star_ofBase, mk_inj,
    ofBase_inj, Fin.sum_univ_eight, Matrix.cons_val]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> ring

theorem associatorMap_octOfCoords (a u b : Fin 8 → R) :
    associatorMap R 3 (octOfCoords a) (octOfCoords b) (octOfCoords u) =
      octOfCoords (fun j => ∑ i, u i * assocMatrix a b i j) :=
  associator_octOfCoords a u b

theorem octOfCoords_assocMatrix_mem_range (a b : Fin 8 → R) (i : Fin 8) :
    octOfCoords (assocMatrix a b i) ∈
      LinearMap.range (associatorMap R 3 (octOfCoords a) (octOfCoords b)) := by
  refine ⟨octOfCoords (Pi.single i 1), ?_⟩
  rw [associatorMap_octOfCoords]
  congr 1
  funext j
  simp [Pi.single_apply]

end Coordinates

section Field

variable {K : Type*} [Field K]

theorem exists_pluck_ne_zero [StarRing K] {a b : Fin 8 → K} (ha : a 0 = 0) (hb : b 0 = 0)
    (hind : LinearIndependent K ![1, octOfCoords a, octOfCoords b]) :
    ∃ p q : Fin 8, 0 < p ∧ p < q ∧ pluck a b p q ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ p q, pluck a b p q = 0 := by
    intro p q
    rcases zero_or_pos p with rfl | hp
    · simp [pluck, ha, hb]
    rcases zero_or_pos q with rfl | hq
    · simp [pluck, ha, hb]
    rcases lt_trichotomy p q with h | rfl | h
    · exact hcon p q hp h
    · simp [pluck]
    · have := hcon q p hq h
      simp only [pluck] at this ⊢
      linear_combination -this
  have hne : a ≠ 0 := by
    rintro rfl
    exact hind.ne_zero 1 rfl
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  have h0 : (0 : K) • (1 : Tower K 3) + (-b i) • octOfCoords a + a i • octOfCoords b = 0 := by
    rw [zero_smul, zero_add, ← octOfCoords_smul, ← octOfCoords_smul, ← octOfCoords_add]
    have : (-b i) • a + a i • b = 0 := by
      funext j
      have := hall i j
      simp only [pluck] at this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination this
    rw [this]
    rfl
  have := Fintype.linearIndependent_iff.1 hind ![0, -b i, a i]
    (by simpa [Fin.sum_univ_three] using h0) 2
  exact hi this

variable [StarRing K] [TrivialStar K]

omit [StarRing K] [TrivialStar K] in
private theorem four_ne_zero_of_two (h2 : (2 : K) ≠ 0) : (4 : K) ≠ 0 := by
  rw [show (4 : K) = 2 * 2 by norm_num]
  exact mul_ne_zero h2 h2

theorem exists_pfaffian_ne_zero (h2 : (2 : K) ≠ 0) {a b : Fin 8 → K} (ha : a 0 = 0)
    (hb : b 0 = 0) (hind : LinearIndependent K ![1, octOfCoords a, octOfCoords b,
      octOfCoords a * octOfCoords b]) :
    ∃ i j k l, assocPfaffian (assocMatrix a b) i j k l ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hind3 : LinearIndependent K ![1, octOfCoords a, octOfCoords b] := by
    have := hind.comp (![0, 1, 2] : Fin 3 → Fin 4) (by decide)
    convert this using 1
    funext i
    fin_cases i <;> rfl
  obtain ⟨p, q, hp, hpq, hne⟩ := exists_pluck_ne_zero ha hb hind3
  set c := productCoords a b with hc
  have hsorted : ∀ {p q r : Fin 8}, 0 < p → p < q → q < r → assocMinor a b c p q r = 0 :=
    fun h1 h3 h4 =>
      (mul_eq_zero.1 (minor_of_pfaffian hcon h1 h3 h4)).resolve_left (four_ne_zero_of_two h2)
  have hr : ∀ r, 0 < r → assocMinor a b c p q r = 0 := by
    intro r hr
    rcases lt_trichotomy q r with h | rfl | h
    · exact hsorted hp hpq h
    · simp only [assocMinor, pluck]
      ring
    rcases lt_trichotomy p r with h' | rfl | h'
    · have := hsorted hp h' h
      simp only [assocMinor, pluck] at this ⊢
      linear_combination -this
    · simp only [assocMinor, pluck]
      ring
    · have := hsorted hr h' hpq
      simp only [assocMinor, pluck] at this ⊢
      linear_combination this
  have hrel : (-(c 0 * pluck a b p q)) • (Pi.single 0 1 : Fin 8 → K) +
      (-(c p * b q - c q * b p)) • a + (c p * a q - c q * a p) • b + pluck a b p q • c = 0 := by
    funext r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rcases zero_or_pos r with rfl | h
    · rw [ha, hb, Pi.single_eq_same]
      ring
    · have := hr r h
      rw [Pi.single_eq_of_ne h.ne']
      simp only [assocMinor, pluck] at this ⊢
      linear_combination this
  have hrel' := congrArg (octOfCoords : (Fin 8 → K) → Tower K 3) hrel
  rw [octOfCoords_add, octOfCoords_add, octOfCoords_add, octOfCoords_smul, octOfCoords_smul,
    octOfCoords_smul, octOfCoords_smul, octOfCoords_single_zero, hc,
    ← octOfCoords_mul a b ha hb, octOfCoords_zero] at hrel'
  have := Fintype.linearIndependent_iff.1 hind ![_, _, _, _]
    (by simpa only [Fin.sum_univ_four, Matrix.cons_val] using hrel') 3
  exact hne this

theorem four_le_finrank_range_of_pfaffian {a b : Fin 8 → K} {i j k l : Fin 8}
    (h : assocPfaffian (assocMatrix a b) i j k l ≠ 0) :
    4 ≤ finrank K (LinearMap.range (associatorMap K 3 (octOfCoords a) (octOfCoords b))) := by
  set W := assocMatrix a b with hW
  have sk := assocMatrix_skew a b
  have dg := assocMatrix_self a b
  rw [← hW] at sk dg
  have hind : LinearIndependent K ![octOfCoords (W i), octOfCoords (W j), octOfCoords (W k),
      octOfCoords (W l)] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_four, Matrix.cons_val] at hg
    rw [← octOfCoords_smul, ← octOfCoords_smul, ← octOfCoords_smul, ← octOfCoords_smul,
      ← octOfCoords_add, ← octOfCoords_add, ← octOfCoords_add] at hg
    have hg' := octOfCoords_injective (hg.trans octOfCoords_zero.symm)
    have e : ∀ m, g 0 * W i m + g 1 * W j m + g 2 * W k m + g 3 * W l m = 0 :=
      fun m => congrFun hg' m
    have e1 := e i
    have e2 := e j
    have e3 := e k
    have e4 := e l
    rw [dg, sk i j, sk i k, sk i l] at e1
    rw [dg, sk j k, sk j l] at e2
    rw [dg, sk k l] at e3
    rw [dg] at e4
    simp only [assocPfaffian] at h
    have r0 : g 0 = 0 := (mul_eq_zero.1 (show g 0 * _ = 0 by
      linear_combination W k l * e2 - W j l * e3 + W j k * e4)).resolve_right h
    have r1 : g 1 = 0 := (mul_eq_zero.1 (show g 1 * _ = 0 by
      linear_combination -W k l * e1 + W i l * e3 - W i k * e4)).resolve_right h
    have r2 : g 2 = 0 := (mul_eq_zero.1 (show g 2 * _ = 0 by
      linear_combination W j l * e1 - W i l * e2 + W i j * e4)).resolve_right h
    have r3 : g 3 = 0 := (mul_eq_zero.1 (show g 3 * _ = 0 by
      linear_combination -W j k * e1 + W i k * e2 - W i j * e3)).resolve_right h
    intro m
    fin_cases m
    exacts [r0, r1, r2, r3]
  have hle : Submodule.span K (Set.range ![octOfCoords (W i), octOfCoords (W j),
      octOfCoords (W k), octOfCoords (W l)]) ≤
      LinearMap.range (associatorMap K 3 (octOfCoords a) (octOfCoords b)) := by
    rw [Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    fin_cases m <;> exact octOfCoords_assocMatrix_mem_range a b _
  have := Submodule.finrank_mono hle
  rwa [finrank_span_eq_card hind, Fintype.card_fin] at this

theorem finrank_range_eq_two_of_pfaffian {a b : Fin 8 → K}
    (h : ∀ i j k l, assocPfaffian (assocMatrix a b) i j k l = 0) {i j : Fin 8}
    (hij : assocMatrix a b i j ≠ 0) :
    finrank K (LinearMap.range (associatorMap K 3 (octOfCoords a) (octOfCoords b))) = 2 := by
  set W := assocMatrix a b with hW
  have sk := assocMatrix_skew a b
  have dg := assocMatrix_self a b
  rw [← hW] at sk dg
  have hspan : LinearMap.range (associatorMap K 3 (octOfCoords a) (octOfCoords b)) =
      Submodule.span K (Set.range ![octOfCoords (W i), octOfCoords (W j)]) := by
    apply le_antisymm
    · have hrow : ∀ m, octOfCoords (W m) ∈
          Submodule.span K (Set.range ![octOfCoords (W i), octOfCoords (W j)]) := by
        intro m
        have hm : W m = (-(W i j)⁻¹ * W j m) • W i + ((W i j)⁻¹ * W i m) • W j := by
          funext z
          have hp := h i j m z
          simp only [assocPfaffian] at hp
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          field_simp
          linear_combination hp
        rw [hm, octOfCoords_add, octOfCoords_smul, octOfCoords_smul]
        exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      rintro _ ⟨x, rfl⟩
      obtain ⟨u, rfl⟩ := octOfCoords_surjective x
      rw [associatorMap_octOfCoords]
      have hsum : octOfCoords (fun m => ∑ n, u n * W n m) =
          u 0 • octOfCoords (W 0) + u 1 • octOfCoords (W 1) + u 2 • octOfCoords (W 2) +
          u 3 • octOfCoords (W 3) + u 4 • octOfCoords (W 4) + u 5 • octOfCoords (W 5) +
          u 6 • octOfCoords (W 6) + u 7 • octOfCoords (W 7) := by
        simp only [← octOfCoords_smul, ← octOfCoords_add]
        congr 1
        funext m
        rw [Fin.sum_univ_eight]
        rfl
      rw [hsum]
      exact add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem
        (Submodule.smul_mem _ _ (hrow 0)) (Submodule.smul_mem _ _ (hrow 1)))
        (Submodule.smul_mem _ _ (hrow 2))) (Submodule.smul_mem _ _ (hrow 3)))
        (Submodule.smul_mem _ _ (hrow 4))) (Submodule.smul_mem _ _ (hrow 5)))
        (Submodule.smul_mem _ _ (hrow 6))) (Submodule.smul_mem _ _ (hrow 7))
    · rw [Submodule.span_le]
      rintro _ ⟨m, rfl⟩
      fin_cases m <;> exact octOfCoords_assocMatrix_mem_range a b _
  have hind : LinearIndependent K ![octOfCoords (W i), octOfCoords (W j)] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    rw [← octOfCoords_smul, ← octOfCoords_smul, ← octOfCoords_add] at hst
    have hst' := octOfCoords_injective (hst.trans octOfCoords_zero.symm)
    have e : ∀ m, s * W i m + t * W j m = 0 := fun m => congrFun hst' m
    have e1 := e i
    have e2 := e j
    rw [dg, sk i j] at e1
    rw [dg] at e2
    exact ⟨(mul_eq_zero.1 (show s * W i j = 0 by linear_combination e2)).resolve_right hij,
      (mul_eq_zero.1 (show t * W i j = 0 by linear_combination -e1)).resolve_right hij⟩
  rw [hspan, finrank_span_eq_card hind, Fintype.card_fin]

private theorem finrank_range_add_finrank_assocSpace (a b : Tower K 3) :
    finrank K (LinearMap.range (associatorMap K 3 a b)) + finrank K (assocSpace K 3 a b) = 8 := by
  have h := LinearMap.finrank_range_add_finrank_ker (associatorMap K 3 a b)
  rw [finrank_eq K 3] at h
  exact h

theorem finrank_assocSpace_eq_four (h2 : (2 : K) ≠ 0) {a b : Tower K 3} (ha : re 3 a = 0)
    (hb : re 3 b = 0) (hind : LinearIndependent K ![1, a, b, a * b]) :
    finrank K (assocSpace K 3 a b) = 4 := by
  apply le_antisymm _ (four_le_finrank_assocSpace hind)
  obtain ⟨v, rfl⟩ := octOfCoords_surjective a
  obtain ⟨w, rfl⟩ := octOfCoords_surjective b
  obtain ⟨i, j, k, l, h⟩ := exists_pfaffian_ne_zero h2 (a := v) (b := w) ha hb hind
  have h4 := four_le_finrank_range_of_pfaffian h
  have h8 := finrank_range_add_finrank_assocSpace (octOfCoords v) (octOfCoords w)
  omega

theorem assocSpace_eq_span (h2 : (2 : K) ≠ 0) {a b : Tower K 3} (ha : re 3 a = 0)
    (hb : re 3 b = 0) (hind : LinearIndependent K ![1, a, b, a * b]) :
    assocSpace K 3 a b = Submodule.span K (Set.range ![1, a, b, a * b]) := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq (span_four_le_assocSpace a b)
  rw [finrank_span_eq_card hind, Fintype.card_fin, finrank_assocSpace_eq_four h2 ha hb hind]

theorem finrank_assocSpace_eq_six (h2 : (2 : K) ≠ 0) {a b : Tower K 3} (ha : re 3 a = 0)
    (hb : re 3 b = 0) (hind : LinearIndependent K ![1, a, b]) {l m : K}
    (hrow : a * b - re 3 (a * b) • 1 = l • a + m • b) :
    finrank K (assocSpace K 3 a b) = 6 := by
  obtain ⟨v, rfl⟩ := octOfCoords_surjective a
  obtain ⟨w, rfl⟩ := octOfCoords_surjective b
  have hv : v 0 = 0 := ha
  have hw : w 0 = 0 := hb
  rw [octOfCoords_mul v w hv hw, sub_eq_iff_eq_add, ← octOfCoords_single_zero, ← octOfCoords_smul,
    ← octOfCoords_smul, ← octOfCoords_smul, ← octOfCoords_add, ← octOfCoords_add] at hrow
  have hrow' := octOfCoords_injective hrow
  have hc : ∀ r, 0 < r → productCoords v w r = l * v r + m * w r := by
    intro r hr
    have := congrFun hrow' r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hr.ne', mul_zero,
      add_zero] at this
    exact this
  have hmin : ∀ p q r, 0 < p → 0 < q → 0 < r →
      assocMinor v w (productCoords v w) p q r = 0 := by
    intro p q r hp hq hr
    simp only [assocMinor, pluck, hc p hp, hc q hq, hc r hr]
    ring
  have hpf := pfaffian_eq_zero_of_minor hmin
  obtain ⟨p, q, hp, hpq, hne⟩ := exists_pluck_ne_zero hv hw hind
  have hex : ∃ i j, assocMatrix v w i j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne ((mul_eq_zero.1 (pluck_of_assocMatrix hcon hp hpq)).resolve_left
      (four_ne_zero_of_two h2))
  obtain ⟨i, j, hij⟩ := hex
  have h2' := finrank_range_eq_two_of_pfaffian hpf hij
  have h8 := finrank_range_add_finrank_assocSpace (octOfCoords v) (octOfCoords w)
  omega

end Field

end Tower

end CayleyDickson
