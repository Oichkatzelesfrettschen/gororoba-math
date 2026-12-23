/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.ChainVolumeElement
public import GororobaMath.Clifford.RadonBound

/-!
# Symbolic halving of the eleven-unit chain on the 128-dimensional tower

`CayleyDickson.Tower.chainOmega` (`ChainVolumeElement.lean`) composes the eleven left
multiplications `L(e_1) ∘ ... ∘ L(e_7) ∘ L(e_8) ∘ L(e_16) ∘ L(e_32) ∘ L(e_64)` on
`Tower ℝ 7` (dimension `128`). On the doubled tower `Tower R (k + 1)`, the half-reflection
`halfReflect : (a, b) ↦ (a, -b)` commutes with left multiplication by `(u, 0)` and anticommutes
with left multiplication by `(0, 1)`. Ten of the eleven chain indices satisfy `p.msb = false`
(`e_1` through `e_32`) and one satisfies `p = 64#7` (`mk 0 1`), so `halfReflect` anticommutes with
`chainOmegaLin`. Multiplying `halfReflect` by `mulLeft ℝ 7 (e ℝ 7 1#7)` produces an operator of
square `-1` that still anticommutes with `chainOmegaLin`, and `Clifford.RadonBound.halve` then
yields a 64-dimensional submodule of `Tower ℝ 7` stabilized by all eleven chain generators without
adding kernel-evaluated tables.

## Main results

* `CayleyDickson.Tower.halfReflect`: linear involution `(a, b) ↦ (a, -b)` on `Tower R (k + 1)`.
* `CayleyDickson.Tower.chainOmegaLin`: `chainOmega` bundled as an `R`-linear endomorphism of
  `Tower R 7`.
* `CayleyDickson.Tower.anti_halfReflect_chainOmegaLin`: `halfReflect ℝ 6` anticommutes with
  `chainOmegaLin ℝ`.
* `CayleyDickson.Tower.exists_sixtyFour_dim_clifford_eleven_submodule`: there exists a
  64-dimensional real submodule of `Tower ℝ 7` stabilized by `mulLeft ℝ 7 (e ℝ 7 p)` for every
  `p ∈ chainIndex`, carrying eleven pairwise anticommuting operators of square `-1`.
-/

@[expose] public section

namespace CayleyDickson.Tower

open Module

section HalfReflect

variable (R : Type*) [CommRing R] [StarRing R]

/-- The linear reflection `(a, b) ↦ (a, -b)` on the doubled tower `Tower R (k + 1)`. -/
def halfReflect (k : ℕ) : Module.End R (Tower R (k + 1)) where
  toFun x := Tower.mk x.1 (-x.2)
  map_add' x y := by
    change Tower.mk (x.1 + y.1) (-(x.2 + y.2)) =
      Tower.mk x.1 (-x.2) + Tower.mk y.1 (-y.2)
    rw [neg_add]
    rfl
  map_smul' r x := by
    change Tower.mk (r • x.1) (-(r • x.2)) = r • Tower.mk x.1 (-x.2)
    rw [smul_neg]
    rfl

@[simp] theorem halfReflect_mk {k : ℕ} (a b : Tower R k) :
    halfReflect R k (Tower.mk a b) = Tower.mk a (-b) := rfl

theorem halfReflect_sq (k : ℕ) : halfReflect R k * halfReflect R k = 1 := by
  ext ⟨a, b⟩
  change Tower.mk a (-(-b)) = Tower.mk a b
  rw [neg_neg]

variable [TrivialStar R]

/-- Left multiplication by `(u, 0)` commutes with `halfReflect`. -/
theorem commute_mulLeft_mk_zero {k : ℕ} (u : Tower R k) :
    Commute (mulLeft R (k + 1) (Tower.mk u 0)) (halfReflect R k) := by
  ext ⟨c, d⟩
  change Tower.mk u 0 * Tower.mk c (-d) = halfReflect R k (Tower.mk u 0 * Tower.mk c d)
  rw [mk_mul_mk, mk_mul_mk, halfReflect_mk, star_neg, mul_zero, mul_zero, zero_mul, zero_mul,
    sub_zero, sub_zero, add_zero, add_zero, neg_mul]

/-- Left multiplication by `(0, 1)` anticommutes with `halfReflect`. -/
theorem mulLeft_unit_mul_halfReflect (k : ℕ) :
    mulLeft R (k + 1) (Tower.mk 0 1) * halfReflect R k =
      -(halfReflect R k * mulLeft R (k + 1) (Tower.mk 0 1)) := by
  ext ⟨c, d⟩
  change Tower.mk 0 1 * Tower.mk c (-d) = -(halfReflect R k (Tower.mk 0 1 * Tower.mk c d))
  rw [mk_mul_mk, mk_mul_mk, halfReflect_mk, neg_mk, star_neg, zero_mul, zero_mul, mul_zero,
    mul_zero, zero_sub, zero_sub, zero_add, zero_add, neg_mul, neg_neg, one_mul, one_mul,
    neg_neg]

theorem commute_mulLeft_e_of_not_msb {k : ℕ} {p : BitVec (k + 1)} (hp : p.msb = false) :
    Commute (mulLeft R (k + 1) (e R (k + 1) p)) (halfReflect R k) := by
  rw [e_succ_of_not_msb hp]
  exact commute_mulLeft_mk_zero R (e R k (p.setWidth k))

theorem mulLeft_e_msb_zero_mul_halfReflect (k : ℕ) :
    mulLeft R (k + 1) (e R (k + 1) (BitVec.cons true 0#k)) * halfReflect R k =
      -(halfReflect R k * mulLeft R (k + 1) (e R (k + 1) (BitVec.cons true 0#k))) := by
  rw [e_succ_of_msb (by simp), BitVec.setWidth_cons, e_zero]
  exact mulLeft_unit_mul_halfReflect R k

end HalfReflect

section ChainOmegaLin

variable (R : Type*) [CommRing R] [StarRing R] [TrivialStar R]

/-- The volume element `ω = L(e_1) ∘ ... ∘ L(e_64)` as an `R`-linear endomorphism of
`Tower R 7`. -/
def chainOmegaLin : Module.End R (Tower R 7) :=
  chainIndex.foldr (fun p acc => mulLeft R 7 (e R 7 p) * acc) 1

private theorem foldr_mulLeft_apply (l : List (BitVec 7)) (v : Tower R 7) :
    (l.foldr (fun p acc => mulLeft R 7 (e R 7 p) * acc) (1 : Module.End R (Tower R 7))) v =
      l.foldr (fun p w => e R 7 p * w) v := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.foldr_cons, Module.End.mul_apply, mulLeft_apply, ih]

theorem chainOmegaLin_apply (v : Tower R 7) : chainOmegaLin R v = chainOmega R v :=
  foldr_mulLeft_apply R chainIndex v

/-- `ω² = 1` as an endomorphism of `Tower R 7`. -/
theorem chainOmegaLin_sq : chainOmegaLin R * chainOmegaLin R = 1 := by
  apply (Tower.basis R 7).ext
  intro x
  rw [Tower.basis_apply, Module.End.mul_apply, Module.End.one_apply, chainOmegaLin_apply,
    chainOmegaLin_apply, chainOmega_chainOmega_e]

/-- Every chain generator commutes with `ω` as an endomorphism of `Tower R 7`. -/
theorem commute_mulLeft_chainOmegaLin {p : BitVec 7} (hp : p ∈ chainIndex) :
    Commute (mulLeft R 7 (e R 7 p)) (chainOmegaLin R) := by
  change mulLeft R 7 (e R 7 p) * chainOmegaLin R = chainOmegaLin R * mulLeft R 7 (e R 7 p)
  apply (Tower.basis R 7).ext
  intro x
  rw [Tower.basis_apply, Module.End.mul_apply, Module.End.mul_apply, mulLeft_apply,
    mulLeft_apply, chainOmegaLin_apply, chainOmegaLin_apply, e_mul_chainOmega_e R hp x]

private theorem commute_foldr_of_commute {A : Type*} [Ring A] (l : List A) (H : A)
    (h : ∀ x ∈ l, Commute x H) : Commute (l.foldr (· * ·) 1) H := by
  induction l with
  | nil => exact Commute.one_left H
  | cons x l ih =>
    simp only [List.foldr_cons]
    exact (h x (List.mem_cons_self ..)).mul_left (ih fun y hy => h y (List.mem_cons_of_mem x hy))

/-- The ten low-half chain indices `e_1, ..., e_7, e_8, e_16, e_32`. -/
private def lowChainIndex : List (BitVec 7) :=
  [1#7, 2#7, 3#7, 4#7, 5#7, 6#7, 7#7, 8#7, 16#7, 32#7]

private theorem chainOmegaLin_eq_low_mul_sixtyFour :
    chainOmegaLin R =
      (lowChainIndex.map (fun p => mulLeft R 7 (e R 7 p))).foldr (· * ·) 1 *
        mulLeft R 7 (e R 7 64#7) := by
  simp only [chainOmegaLin, chainIndex, lowChainIndex, List.map_cons, List.map_nil,
    List.foldr_cons, List.foldr_nil, mul_one, mul_assoc]

/-- `halfReflect ℝ 6` anticommutes with `chainOmegaLin ℝ`. -/
theorem anti_halfReflect_chainOmegaLin :
    Clifford.RadonBound.anti (halfReflect ℝ 6) (chainOmegaLin ℝ) := by
  have hlow : Commute
      ((lowChainIndex.map (fun p => mulLeft ℝ 7 (e ℝ 7 p))).foldr (· * ·) 1)
      (halfReflect ℝ 6) := by
    refine commute_foldr_of_commute _ _ ?_
    intro op hop
    rw [List.mem_map] at hop
    rcases hop with ⟨p, hp, rfl⟩
    have hmsb : p.msb = false := by
      simp only [lowChainIndex, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact commute_mulLeft_e_of_not_msb ℝ hmsb
  have h64 : mulLeft ℝ 7 (e ℝ 7 64#7) * halfReflect ℝ 6 =
      -(halfReflect ℝ 6 * mulLeft ℝ 7 (e ℝ 7 64#7)) := by
    have heq : (64#7 : BitVec 7) = BitVec.cons true 0#6 := by decide
    rw [heq]
    exact mulLeft_e_msb_zero_mul_halfReflect ℝ 6
  have hrev : chainOmegaLin ℝ * halfReflect ℝ 6 = -(halfReflect ℝ 6 * chainOmegaLin ℝ) := by
    rw [chainOmegaLin_eq_low_mul_sixtyFour, mul_assoc, h64, mul_neg, ← mul_assoc, hlow.eq,
      mul_assoc]
  exact (Clifford.RadonBound.anti.flip hrev)

private theorem mulLeft_e_sq_neg_one (p : BitVec 7) (hp : p ≠ 0#7) :
    mulLeft ℝ 7 (e ℝ 7 p) * mulLeft ℝ 7 (e ℝ 7 p) = -1 := by
  apply (Tower.basis ℝ 7).ext
  intro x
  rw [Tower.basis_apply, Module.End.mul_apply, mulLeft_apply, mulLeft_apply,
    LinearMap.neg_apply, Module.End.one_apply, e_mul_e, mul_neg_eq_neg_mul_symm,
    e_mul_e]
  have hneg := negSign_xor_right 7 p x
  have hne : decide (p ≠ 0#7) = true := decide_eq_true hp
  rw [hne, BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at hneg
  cases h : negSign 7 p x <;> simp [h, hneg]

/-- The real 128-dimensional tower `Tower ℝ 7` admits a 64-dimensional submodule stabilized by all
eleven chain left-multiplication operators `L(e_1), ..., L(e_7), L(e_8), L(e_16), L(e_32), L(e_64)`,
each squaring to `-1`. -/
theorem exists_sixtyFour_dim_clifford_eleven_submodule :
    ∃ U : Submodule ℝ (Tower ℝ 7),
      Module.finrank ℝ U = 64 ∧
      ∀ p ∈ chainIndex, Clifford.RadonBound.stable U (mulLeft ℝ 7 (e ℝ 7 p)) := by
  let L1 : Module.End ℝ (Tower ℝ 7) := mulLeft ℝ 7 (e ℝ 7 1#7)
  let A : Module.End ℝ (Tower ℝ 7) := L1 * halfReflect ℝ 6
  let B : Module.End ℝ (Tower ℝ 7) := chainOmegaLin ℝ
  have hL1H : Commute L1 (halfReflect ℝ 6) :=
    commute_mulLeft_e_of_not_msb ℝ (p := 1#7) (by decide)
  have hL1sq : L1 * L1 = -1 := mulLeft_e_sq_neg_one 1#7 (by decide)
  have hAA : A * A = -1 := by
    change (L1 * halfReflect ℝ 6) * (L1 * halfReflect ℝ 6) = -1
    rw [mul_assoc, ← mul_assoc (halfReflect ℝ 6) L1, ← hL1H.eq, mul_assoc L1 (halfReflect ℝ 6),
      halfReflect_sq, mul_one, hL1sq]
  have hBB : B * B = 1 := chainOmegaLin_sq ℝ
  have hL1B : Commute L1 B := commute_mulLeft_chainOmegaLin ℝ (by simp [chainIndex])
  have hAB : Clifford.RadonBound.anti A B := by
    change (L1 * halfReflect ℝ 6) * B = -(B * (L1 * halfReflect ℝ 6))
    rw [mul_assoc, anti_halfReflect_chainOmegaLin, mul_neg, ← mul_assoc, hL1B.eq, mul_assoc]
  have htop : Module.finrank ℝ (⊤ : Submodule ℝ (Tower ℝ 7)) = 128 := by
    rw [finrank_top, Tower.finrank_eq]
    norm_num
  obtain ⟨U, hdim, hstab⟩ :=
    Clifford.RadonBound.halve (W := ⊤) (A := A) (B := B)
      (fun _ _ => trivial) (fun _ _ => trivial) hAA hBB hAB
  refine ⟨U, by omega, fun p hp => ?_⟩
  exact hstab (mulLeft ℝ 7 (e ℝ 7 p)) (fun _ _ => trivial)
    (commute_mulLeft_chainOmegaLin ℝ hp)

end ChainOmegaLin

end CayleyDickson.Tower
