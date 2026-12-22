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
action with `true` for the negative sign. The exclusive or of the eleven chain indices is `120`,
and the mask `chainSign` tabulates the sign of `ω (e x)`. The Clifford sign rule gives
`chainOmega_chainOmega_e` and `e_mul_chainOmega_e` for any eleven pairwise anticommuting
operators of square `-1`; this module evaluates the signs of the tower instead. Kernel times are
three runs of Lean 4.35.0 on an x86-64 workstation.

## Main results

* `Tower.chainOmega_e`: `ω (e x)` is the signed basis element `chainAct x`.
* `Tower.chainAct_index`: its index is `x ^^^ 120`.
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

/-- The signed basis index of `ω (e x)`: the chain units act from the left, `e_64` first. The matrix
that `chain_volume_element` of gororoba-quantum's `scripts/gpt_ada_crosswalk_checks.py` composes
has this sign and index in column `x` (`ci/compare_chain_volume.sh`). -/
def chainAct (x : BitVec 7) : Bool × BitVec 7 := chainIndex.foldr (leftAct 7) (false, x)

/-- Bit `x` is set when `ω (e x)` carries the negative sign; `chainAct_eq` binds the mask to
`chainAct`. -/
def chainSign : BitVec 128 := 0xfeff0000ffff00000000ffff0000fffe#128

/-- The chain action takes the exclusive or of the index with `120` and reads its sign from
`chainSign`: 128 goals of eleven sign steps each, 1.3 to 1.5 s of kernel checking. -/
theorem chainAct_eq :
    ∀ x : BitVec 7, chainAct x = (chainSign.getLsbD x.toNat, x ^^^ 120#7) := by
  decide +kernel

theorem chainAct_index (x : BitVec 7) : (chainAct x).2 = x ^^^ 120#7 := by rw [chainAct_eq]

/-- No index is fixed, since `120` is not zero. -/
theorem chainAct_index_ne (x : BitVec 7) : (chainAct x).2 ≠ x := by
  rw [chainAct_index]
  intro h
  have h' : x ^^^ (x ^^^ 120#7) = x ^^^ x := congrArg (x ^^^ ·) h
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at h'
  exact absurd h' (by decide)

/-- The sign of the starting index factors out of every composite of left multiplications. -/
theorem foldr_leftAct (k : ℕ) (l : List (BitVec k)) (b : Bool) (x : BitVec k) :
    l.foldr (leftAct k) (b, x) =
      (xor b (l.foldr (leftAct k) (false, x)).1, (l.foldr (leftAct k) (false, x)).2) := by
  induction l with
  | nil => simp
  | cons p l ih => simp only [List.foldr_cons, ih, leftAct, Bool.xor_assoc]

/-- The sign mask is invariant under the exclusive or with `120`: 128 goals of two bit reads
each, 25 to 36 ms of kernel checking. -/
theorem chainSign_xor : ∀ x : BitVec 7,
    chainSign.getLsbD (x ^^^ 120#7).toNat = chainSign.getLsbD x.toNat := by
  decide +kernel

/-- Applying the chain action twice returns every index with a positive sign. -/
theorem chainAct_twice (x : BitVec 7) :
    chainIndex.foldr (leftAct 7) (chainAct x) = (false, x) := by
  rw [chainAct_eq, foldr_leftAct]
  change (xor _ (chainAct (x ^^^ 120#7)).1, (chainAct (x ^^^ 120#7)).2) = _
  rw [chainAct_eq, chainSign_xor, Bool.xor_self, BitVec.xor_assoc, BitVec.xor_self,
    BitVec.xor_zero]

/-- The signs of `L(e_p) ∘ ω` and `ω ∘ L(e_p)` agree for each chain unit: 1408 goals of two sign
steps and two bit reads each, 1.4 to 2.1 s of kernel checking. -/
theorem negSign_chainSign : ∀ p ∈ chainIndex, ∀ x : BitVec 7,
    xor (chainSign.getLsbD x.toNat) (negSign 7 p (x ^^^ 120#7)) =
      xor (negSign 7 p x) (chainSign.getLsbD (p ^^^ x).toNat) := by
  decide +kernel

/-- Each chain unit commutes with the chain action on every signed index of positive sign. -/
theorem leftAct_chainAct (p : BitVec 7) (hp : p ∈ chainIndex) (x : BitVec 7) :
    leftAct 7 p (chainAct x) = chainIndex.foldr (leftAct 7) (leftAct 7 p (false, x)) := by
  rw [leftAct, leftAct, foldr_leftAct]
  change _ = (xor _ (chainAct (p ^^^ x)).1, (chainAct (p ^^^ x)).2)
  rw [chainAct_eq, chainAct_eq, Bool.false_xor, ← negSign_chainSign p hp, BitVec.xor_assoc]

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
