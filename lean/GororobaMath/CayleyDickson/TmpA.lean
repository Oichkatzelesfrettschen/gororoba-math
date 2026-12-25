/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Data.Int.Notation
public import Mathlib.Tactic.Common

@[expose] public section

namespace CayleyDickson

namespace SignPattern

universe u

/-- Four bits for each ordered pair `(i, j)` of indices below 8 at position `4 (8 i + j)`: the
number of the line `{i, j, i ^^^ j}` and, as the fourth bit, whether the pair runs against its orientation.
The value 15 marks the pairs with `i = 0`, `j = 0` or `i = j`. -/
def lineTable : ℕ :=
  0xfa45dc2f2f6be3afcef9641fd31f5b9f56edf80f4bc30f8fa29180ffffffffff

/-- Four bits for each pattern: the index of the character that is trivial on the one line where the
pattern leaves an octonion pattern, and 0 for the 16 octonion patterns. -/
def twistTable : ℕ :=
  0x4266240153773515173371540622604371551732604406262400426735115377 <<< 252 +
    0x351153762400426260440623715517340622604517337151537735104266240

/-- The sign of the pair `(i, j)` in the pattern whose seven line signs are the bits of `x`. -/
def sg (x i j : ℕ) : ℤ :=
  let v := (lineTable >>> (4 * (8 * i + j))) &&& 15
  if v = 15 then 0 else if ((x >>> (v &&& 7)) ^^^ (v >>> 3)) &&& 1 = 1 then -1 else 1

/-- The sign of the twisted product. The bits of 150 are the parities of 0, ..., 7. -/
def tw (x j m : ℕ) : ℤ :=
  if (150 >>> (((twistTable >>> (4 * x)) &&& 15) &&& j)) &&& 1 = 1 then -sg x j m else sg x j m

/-- The coefficient of `A i * A j * B m * B (r ^^^ i ^^^ j ^^^ m)` before symmetrization. -/
def coef (x r i j m : ℕ) : ℤ :=
  let f := j ^^^ m
  let e := i ^^^ f
  sg x (r ^^^ e) e * sg x i f * tw x j m + if i ≠ 0 ∧ f = r then tw x j m else 0

/-- The symmetrized coefficient. -/
def symCoef (x r i j m : ℕ) : ℤ :=
  let l := r ^^^ i ^^^ j ^^^ m
  coef x r i j m + coef x r j i m + (coef x r i j l + coef x r j i l)

/-- The octonion pattern 0 and its seven neighbors, one for each line. -/
def representatives : List ℕ := [0, 1, 2, 4, 8, 16, 32, 64]

/-- The identity of the kernel vector for the eight representatives, coefficient by coefficient:
`8 * 8 ^ 4` values. -/
theorem symCoef_eq_zero : ∀ x ∈ [0], ∀ r < 8, ∀ i < 8, ∀ j < 8, ∀ m < 8,
    symCoef x r i j m = 0 := by
  decide +kernel


end SignPattern

end CayleyDickson
