/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.Tower

/-!
# The volume element of the eleven-unit chain of the 128-dimensional tower

Convention: `Tower R 7` is the 128-dimensional algebra of `GororobaMath.CayleyDickson.Tower`,
`e R 7 p` its basis element of index `p : BitVec 7`, and the chain is the eleven units
`e_1, ..., e_7, e_8, e_16, e_32, e_64`. Left multiplication by a basis element sends a basis
element to a signed basis element (`Tower.e_mul_e`), so the composite
`ω = L(e_1) ∘ L(e_2) ∘ ... ∘ L(e_64)` acts on signed basis indices, and `leftAct` records that
action with `true` for the negative sign. The exclusive or of the eleven chain indices is `120`.

## Main results

* `Tower.chainOmega_e`: `ω (e x)` is the signed basis element `chainAct x`, of index
  `x ^^^ 120`.
* `Tower.chainOmega_chainOmega_e`: `ω (ω (e x)) = e x` for every basis element.
* `Tower.chainAct_index_ne`: `ω` moves every basis index, so its matrix in the basis has a zero
  diagonal.
* `Tower.e_mul_chainOmega_e`: `ω` commutes with left multiplication by each chain unit on
  every basis element.
-/

@[expose] public section

namespace CayleyDickson.Tower

/-- The indices of the chain units `e_1, ..., e_7, e_8, e_16, e_32, e_64`. -/
def chainIndex : List (BitVec 7) := [1#7, 2#7, 3#7, 4#7, 5#7, 6#7, 7#7, 8#7, 16#7, 32#7, 64#7]

/-- Left multiplication by `e k p` on a signed basis index, `true` marking the negative sign. -/
def leftAct (k : ℕ) (p : BitVec k) (s : Bool × BitVec k) : Bool × BitVec k :=
  (xor s.1 (negSign k p s.2), p ^^^ s.2)

/-- The signed basis index of `ω (e x)`: the chain units act from the left, `e_64` first. -/
def chainAct (x : BitVec 7) : Bool × BitVec 7 := chainIndex.foldr (leftAct 7) (false, x)

/-- The 128 indices take the exclusive or with `120`: 128 goals of eleven sign steps each. -/
theorem chainAct_index : ∀ x : BitVec 7, (chainAct x).2 = x ^^^ 120#7 := by
  decide +kernel

/-- No index is fixed: 128 goals of eleven sign steps each. -/
theorem chainAct_index_ne : ∀ x : BitVec 7, (chainAct x).2 ≠ x := by
  decide +kernel

/-- Applying the chain action twice returns every index with a positive sign: 128 goals of 22
sign steps each. -/
theorem chainAct_twice :
    ∀ x : BitVec 7, chainIndex.foldr (leftAct 7) (chainAct x) = (false, x) := by
  decide +kernel

/-- Each chain unit commutes with the chain action on every signed index of positive sign:
1408 goals of 13 sign steps each. -/
theorem leftAct_chainAct : ∀ p ∈ chainIndex, ∀ x : BitVec 7,
    leftAct 7 p (chainAct x) = chainIndex.foldr (leftAct 7) (leftAct 7 p (false, x)) := by
  decide +kernel

variable (R : Type*) [NonAssocRing R] [StarRing R]

/-- The signed basis element of a signed index. -/
def signedE (k : ℕ) (s : Bool × BitVec k) : Tower R k := if s.1 then -e R k s.2 else e R k s.2

theorem signedE_false (k : ℕ) (x : BitVec k) : signedE R k (false, x) = e R k x := by
  simp [signedE]

theorem e_mul_signedE (k : ℕ) (p : BitVec k) (s : Bool × BitVec k) :
    e R k p * signedE R k s = signedE R k (leftAct k p s) := by
  obtain ⟨b, x⟩ := s
  cases b <;> cases h : negSign k p x <;> simp [signedE, leftAct, e_mul_e, h, mul_neg]

theorem foldr_e_mul_signedE (k : ℕ) (l : List (BitVec k)) (s : Bool × BitVec k) :
    l.foldr (fun p w => e R k p * w) (signedE R k s) = signedE R k (l.foldr (leftAct k) s) := by
  induction l with
  | nil => rfl
  | cons p l ih => simp only [List.foldr_cons, ih, e_mul_signedE]

/-- `ω v`: the chain units multiply `v` from the left, `e_64` first. -/
def chainOmega (v : Tower R 7) : Tower R 7 := chainIndex.foldr (fun p w => e R 7 p * w) v

theorem chainOmega_signedE (s : Bool × BitVec 7) :
    chainOmega R (signedE R 7 s) = signedE R 7 (chainIndex.foldr (leftAct 7) s) :=
  foldr_e_mul_signedE R 7 chainIndex s

theorem chainOmega_e (x : BitVec 7) : chainOmega R (e R 7 x) = signedE R 7 (chainAct x) := by
  rw [← signedE_false R 7 x, chainOmega_signedE]
  rfl

theorem chainOmega_chainOmega_e (x : BitVec 7) :
    chainOmega R (chainOmega R (e R 7 x)) = e R 7 x := by
  rw [chainOmega_e, chainOmega_signedE, chainAct_twice, signedE_false]

theorem e_mul_chainOmega_e {p : BitVec 7} (hp : p ∈ chainIndex) (x : BitVec 7) :
    e R 7 p * chainOmega R (e R 7 x) = chainOmega R (e R 7 p * e R 7 x) := by
  rw [chainOmega_e, e_mul_signedE, ← signedE_false R 7 x, e_mul_signedE, chainOmega_signedE,
    leftAct_chainAct p hp x]

end CayleyDickson.Tower
