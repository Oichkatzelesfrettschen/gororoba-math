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
  `p ∈ chainIndex` (whose pairwise anticommutation and square `-1` on `Tower ℝ 7` are proved in
  `ChainVolumeElement`).
-/

@[expose] public section

namespace CayleyDickson.Tower

open Module

section HalfReflect

variable (R : Type*) [CommRing R] [StarRing R]

/-- The linear reflection `(a, b) ↦ (a, -b)` on the doubled tower `Tower R (k + 1)`. -/
def halfReflect (k : ℕ) : Module.End R (Tower R (k + 1)) where
  toFun
    | ⟨a, b⟩ => Tower.mk a (-b)
  map_add'
    | ⟨a, b⟩, ⟨c, d⟩ => by
      change Tower.mk (a + c) (-(b + d)) = Tower.mk (a + c) (-b + -d)
      rw [neg_add]
  map_smul'
    | r, ⟨a, b⟩ => by
      change Tower.mk (r • a) (-(r • b)) = Tower.mk (r • a) (r • -b)
      rw [smul_neg]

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
  simp only [mk_mul_mk, halfReflect_mk, mul_zero, zero_mul, sub_zero, add_zero, neg_mul]

/-- Left multiplication by `(0, 1)` anticommutes with `halfReflect`. -/
theorem mulLeft_unit_mul_halfReflect (k : ℕ) :
    mulLeft R (k + 1) (Tower.mk 0 1) * halfReflect R k =
      -(halfReflect R k * mulLeft R (k + 1) (Tower.mk 0 1)) := by
  ext ⟨c, d⟩
  change Tower.mk 0 1 * Tower.mk c (-d) = -(halfReflect R k (Tower.mk 0 1 * Tower.mk c d))
  simp only [mk_mul_mk, halfReflect_mk, neg_mk, star_neg, zero_mul, mul_zero, zero_sub, zero_add,
    neg_mul, neg_neg]

theorem commute_mulLeft_e_of_not_msb {k : ℕ} {p : BitVec (k + 1)} (hp : p.msb = false) :
    Commute (mulLeft R (k + 1) (e R (k + 1) p)) (halfReflect R k) := by
  rw [e_succ_of_not_msb hp]
  exact commute_mulLeft_mk_zero R (e R k (p.setWidth k))

theorem mulLeft_e_msb_zero_mul_halfReflect (k : ℕ) :
    mulLeft R (k + 1) (e R (k + 1) (BitVec.cons true 0#k)) * halfReflect R k =
      -(halfReflect R k * mulLeft R (k + 1) (e R (k + 1) (BitVec.cons true 0#k))) := by
  rw [e_succ_of_msb (by simp), BitVec.setWidth_cons, e_zero]
  exact mulLeft_unit_mul_halfReflect R k

/-- Composition of left multiplications by basis elements in a list, bundled directly as an
`R`-linear endomorphism of `Tower R k`. -/
def foldrMulLeft (k : ℕ) (l : List (BitVec k)) : Module.End R (Tower R k) where
  toFun v := l.foldr (fun p w => e R k p * w) v
  map_add' x y := by
    induction l with
    | nil => rfl
    | cons p l ih => simp only [List.foldr_cons, ih, mul_add]
  map_smul' r x := by
    induction l with
    | nil => rfl
    | cons p l ih => simp only [List.foldr_cons, ih, mul_smul_comm', RingHom.id_apply]

theorem foldrMulLeft_apply (k : ℕ) (l : List (BitVec k)) (v : Tower R k) :
    foldrMulLeft R k l v = l.foldr (fun p w => e R k p * w) v := rfl

theorem foldrMulLeft_nil (k : ℕ) : foldrMulLeft R k [] = 1 := rfl

theorem foldrMulLeft_cons (k : ℕ) (p : BitVec k) (l : List (BitVec k)) :
    foldrMulLeft R k (p :: l) = mulLeft R k (e R k p) * foldrMulLeft R k l := by
  ext v
  rfl

theorem foldrMulLeft_append (k : ℕ) (l₁ l₂ : List (BitVec k)) :
    foldrMulLeft R k (l₁ ++ l₂) = foldrMulLeft R k l₁ * foldrMulLeft R k l₂ := by
  induction l₁ with
  | nil => rw [List.nil_append, foldrMulLeft_nil, one_mul]
  | cons p l₁ ih =>
    rw [List.cons_append, foldrMulLeft_cons, foldrMulLeft_cons, ih, mul_assoc]

theorem commute_foldrMulLeft_halfReflect {k : ℕ} (l : List (BitVec (k + 1)))
    (hl : ∀ p ∈ l, p.msb = false) :
    Commute (foldrMulLeft R (k + 1) l) (halfReflect R k) := by
  induction l with
  | nil =>
    rw [foldrMulLeft_nil]
    exact Commute.one_left _
  | cons p l ih =>
    rw [foldrMulLeft_cons]
    have hp : p.msb = false := hl p (List.mem_cons_self ..)
    have hl' : ∀ q ∈ l, q.msb = false := fun q hq => hl q (List.mem_cons_of_mem p hq)
    exact (commute_mulLeft_e_of_not_msb R hp).mul_left (ih hl')

end HalfReflect

section RealHalving

theorem anti_halfReflect_foldrMulLeft_append_msb {k : ℕ} (l : List (BitVec (k + 1)))
    (hl : ∀ p ∈ l, p.msb = false) :
    Clifford.RadonBound.anti (halfReflect ℝ k)
      (foldrMulLeft ℝ (k + 1) (l ++ [BitVec.cons true 0#k])) := by
  have hlow := commute_foldrMulLeft_halfReflect ℝ l hl
  have hmsb := mulLeft_e_msb_zero_mul_halfReflect ℝ k
  have hsplit : foldrMulLeft ℝ (k + 1) (l ++ [BitVec.cons true 0#k]) =
      foldrMulLeft ℝ (k + 1) l * mulLeft ℝ (k + 1) (e ℝ (k + 1) (BitVec.cons true 0#k)) := by
    rw [foldrMulLeft_append, foldrMulLeft_cons, foldrMulLeft_nil, mul_one]
  have hrev :
      foldrMulLeft ℝ (k + 1) (l ++ [BitVec.cons true 0#k]) * halfReflect ℝ k =
        -(halfReflect ℝ k * foldrMulLeft ℝ (k + 1) (l ++ [BitVec.cons true 0#k])) := by
    rw [hsplit, mul_assoc, hmsb, mul_neg, ← mul_assoc, hlow.eq, mul_assoc]
  exact Clifford.RadonBound.anti.flip hrev

private theorem mulLeft_e_sq_neg_one (k : ℕ) (p : BitVec k) (hp : p ≠ 0#k) :
    mulLeft ℝ k (e ℝ k p) * mulLeft ℝ k (e ℝ k p) = -1 := by
  apply (Tower.basis ℝ k).ext
  intro x
  rw [Tower.basis_apply, _root_.mul_apply_eq_comp, mulLeft_apply, mulLeft_apply,
    LinearMap.neg_apply, _root_.one_apply_eq_self, e_mul_e]
  have hneg := negSign_xor_right k p x
  have hne : decide (p ≠ 0#k) = true := decide_eq_true hp
  rw [hne] at hneg
  cases h : negSign k p x
  · simp only [Bool.false_eq_true, ↓reduceIte, e_mul_e, Tower.xor_xor_cancel_left]
    rw [h] at hneg
    simp only [Bool.xor_false] at hneg
    rw [hneg]
    rfl
  · simp only [↓reduceIte, mul_neg, e_mul_e, Tower.xor_xor_cancel_left]
    rw [h] at hneg
    simp only [Bool.xor_true, Bool.not_true] at hneg
    rw [hneg]
    rfl

/-- Polymorphic halving of `Tower ℝ (k + 1)` by any involution `B` anticommuting with
`halfReflect ℝ k` and commuting with some low-half imaginary unit `L(e_{p₁})`. -/
private theorem halve_of_halfReflect (k : ℕ) (p₁ : BitVec (k + 1)) (hp₁0 : p₁ ≠ 0#(k + 1))
    (hp₁m : p₁.msb = false) (B : Module.End ℝ (Tower ℝ (k + 1)))
    (hBB : B * B = 1) (hHB : Clifford.RadonBound.anti (halfReflect ℝ k) B)
    (hL1B : Commute (mulLeft ℝ (k + 1) (e ℝ (k + 1) p₁)) B) :
    ∃ U : Submodule ℝ (Tower ℝ (k + 1)),
      2 * Module.finrank ℝ U = 2 ^ (k + 1) ∧
      ∀ T, Commute T B → Clifford.RadonBound.stable U T := by
  let L1 : Module.End ℝ (Tower ℝ (k + 1)) := mulLeft ℝ (k + 1) (e ℝ (k + 1) p₁)
  let A : Module.End ℝ (Tower ℝ (k + 1)) := L1 * halfReflect ℝ k
  have hL1H : Commute L1 (halfReflect ℝ k) := commute_mulLeft_e_of_not_msb ℝ hp₁m
  have hL1sq : L1 * L1 = -1 := mulLeft_e_sq_neg_one (k + 1) p₁ hp₁0
  have hAA : A * A = -1 := by
    change (L1 * halfReflect ℝ k) * (L1 * halfReflect ℝ k) = -1
    rw [mul_assoc, ← mul_assoc (halfReflect ℝ k) L1, ← hL1H.eq, mul_assoc L1 (halfReflect ℝ k),
      halfReflect_sq, mul_one, hL1sq]
  have hAB : Clifford.RadonBound.anti A B := by
    change (L1 * halfReflect ℝ k) * B = -(B * (L1 * halfReflect ℝ k))
    rw [mul_assoc, hHB, mul_neg, ← mul_assoc, hL1B.eq, mul_assoc]
  have htop : Module.finrank ℝ (⊤ : Submodule ℝ (Tower ℝ (k + 1))) = 2 ^ (k + 1) := by
    rw [finrank_top, Tower.finrank_eq ℝ (k + 1)]
  obtain ⟨U, hdim, hstab⟩ :=
    Clifford.RadonBound.halve (W := ⊤) (A := A) (B := B)
      (fun _ _ => trivial) (fun _ _ => trivial) hAA hBB hAB
  exact ⟨U, by rw [← hdim, htop], fun T hT => hstab T (fun _ _ => trivial) hT⟩

end RealHalving

section ChainOmegaLin

variable (R : Type*) [CommRing R] [StarRing R] [TrivialStar R]

/-- The volume element `ω = L(e_1) ∘ ... ∘ L(e_64)` as an `R`-linear endomorphism of
`Tower R 7`. -/
def chainOmegaLin : Module.End R (Tower R 7) :=
  foldrMulLeft R 7 chainIndex

theorem chainOmegaLin_apply (v : Tower R 7) : chainOmegaLin R v = chainOmega R v := rfl

/-- `ω² = 1` as an endomorphism of `Tower R 7`. -/
theorem chainOmegaLin_sq : chainOmegaLin R * chainOmegaLin R = 1 := by
  apply (Tower.basis R 7).ext
  intro x
  rw [Tower.basis_apply, _root_.mul_apply_eq_comp, _root_.one_apply_eq_self, chainOmegaLin_apply,
    chainOmegaLin_apply, chainOmega_chainOmega_e]

/-- Every chain generator commutes with `ω` as an endomorphism of `Tower R 7`. -/
theorem commute_mulLeft_chainOmegaLin {p : BitVec 7} (hp : p ∈ chainIndex) :
    Commute (mulLeft R 7 (e R 7 p)) (chainOmegaLin R) := by
  change mulLeft R 7 (e R 7 p) * chainOmegaLin R = chainOmegaLin R * mulLeft R 7 (e R 7 p)
  apply (Tower.basis R 7).ext
  intro x
  rw [Tower.basis_apply, _root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp, mulLeft_apply,
    mulLeft_apply, chainOmegaLin_apply, chainOmegaLin_apply, e_mul_chainOmega_e R hp x]

/-- The ten low-half chain indices `e_1, ..., e_7, e_8, e_16, e_32`. -/
private def lowChainIndex : List (BitVec 7) :=
  [1#7, 2#7, 3#7, 4#7, 5#7, 6#7, 7#7, 8#7, 16#7, 32#7]

private theorem chainIndex_eq_low_append :
    chainIndex = lowChainIndex ++ [BitVec.cons true 0#6] := by
  decide

private theorem lowChainIndex_msb : ∀ p ∈ lowChainIndex, p.msb = false := by
  decide

/-- `halfReflect ℝ 6` anticommutes with `chainOmegaLin ℝ`. -/
theorem anti_halfReflect_chainOmegaLin :
    Clifford.RadonBound.anti (halfReflect ℝ 6) (chainOmegaLin ℝ) := by
  rw [chainOmegaLin, chainIndex_eq_low_append]
  exact anti_halfReflect_foldrMulLeft_append_msb lowChainIndex lowChainIndex_msb

/-- The real 128-dimensional tower `Tower ℝ 7` admits a 64-dimensional submodule stabilized by all
eleven chain left-multiplication operators `L(e_1), ..., L(e_7), L(e_8), L(e_16), L(e_32), L(e_64)`,
each squaring to `-1`. -/
theorem exists_sixtyFour_dim_clifford_eleven_submodule :
    ∃ U : Submodule ℝ (Tower ℝ 7),
      Module.finrank ℝ U = 64 ∧
      ∀ p ∈ chainIndex, Clifford.RadonBound.stable U (mulLeft ℝ 7 (e ℝ 7 p)) := by
  obtain ⟨U, hdim, hstab⟩ :=
    halve_of_halfReflect 6 1#7 (by decide) (by decide) (chainOmegaLin ℝ)
      (chainOmegaLin_sq ℝ) anti_halfReflect_chainOmegaLin
      (commute_mulLeft_chainOmegaLin ℝ (by decide))
  have hdim64 : Module.finrank ℝ U = 64 := by
    change 2 * Module.finrank ℝ U = 128 at hdim
    omega
  refine ⟨U, hdim64, fun p hp => hstab _ (commute_mulLeft_chainOmegaLin ℝ hp)⟩

end ChainOmegaLin

end CayleyDickson.Tower
