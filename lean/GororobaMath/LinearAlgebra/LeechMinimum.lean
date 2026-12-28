/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Data.ZMod.Basic

/-!
# The minimum of the Leech lattice

Notice of modification (Apache-2.0 section 4(b)): the Golay code, the integer model `leechInt`, the
weight count and the basis are adapted from `lattices/proof/QL/P01/Claims/Lattices/Leech.lean` and
`lattices/proof/QLStatement/P01/Side/Eleven.lean` of https://github.com/anthropics/formal-math at
commit 6bb031d7. This file modifies them for Lean 4.35.0 and Mathlib v4.35.0: it keeps the finite
part, makes the integer statements public and derives the minimum without that project's covolume
library. Dates of changes: 2026-12-21; 2026-12-23 (export `mem_leechInt`). The header of the source
and the lines of its `NOTICE` that concern it read:

    Copyright (c) 2026 Anthropic, PBC. All rights reserved.
    Released under Apache 2.0 license as described in the file LICENSE.

    lattices: a Lean 4 formalization of four papers on lattice problems and lattice-based
    cryptography
    Copyright 2026 Anthropic, PBC

A vector of `leechInt` is `x = (m, …, m) + 2 y` with `y mod 2` in the extended binary Golay code and
`∑ x_i ≡ 4 m` modulo `8`. The Leech lattice `leech` holds the `x / √8`.

## Main results

* `Leech.golay_weight`: the weight of a Golay word is a multiple of `4` other than `4`.
* `Leech.normSq_leechInt`: on `leechInt` the sum of squares is a multiple of `16`, and at least `32`
  for a nonzero vector.
* `Leech.leechBasis_mem`, `Leech.det_leechBasis`: 24 vectors of `leechInt` with determinant `2^36`.
* `Leech.even_leech`, `Leech.inner_leech`: the lattice is even and integral.
* `Leech.isLeast_norm`: the least norm of a nonzero vector of `leech` is `2`.
* `Leech.infDist_leech_eq_one`: every unit vector lies at distance exactly `1` from `leech`, so a
  decoder that normalizes its input to the unit sphere never meets a deep hole, whose distance is
  `√2`.

The file does not prove that the 24 vectors span `leechInt`, that `leech` is unimodular or that it
is unique, and it cites the covering radius `√2` without a proof.
-/

public section

namespace Leech

/-- `f n`, by a recursion that makes the kernel evaluate `n` first. -/
private def strict {β : Type} (n : ℕ) (f : ℕ → β) : β := Nat.rec (f 0) (fun k _ => f (k + 1)) n

@[simp] private theorem strict_eq {β : Type} (n : ℕ) (f : ℕ → β) : strict n f = f n := by
  cases n <;> rfl

/-- The shift `xⁱ g` of `g = 1 + x² + x⁴ + x⁵ + x⁶ + x¹⁰ + x¹¹`, with the check bit `1` in the last
place. -/
@[expose] def golayRow (i : ℕ) (j : Fin 24) : ZMod 2 :=
  if j.1 ∈ 23 :: [0, 2, 4, 5, 6, 10, 11].map (i + ·) then 1 else 0

/-- The extended binary Golay code. -/
@[expose] def golay : Submodule (ZMod 2) (Fin 24 → ZMod 2) :=
  .span _ (Set.range fun i : Fin 12 => golayRow i)

/-- `x = (m, …, m) + 2 y` with `y mod 2` in the Golay code and `∑ x_i ≡ 4 m` modulo `8`. -/
@[expose] def IsLeechWord (x : Fin 24 → ℤ) : Prop :=
  ∃ (m : ℤ) (y : Fin 24 → ℤ), (∀ i, x i = m + 2 * y i) ∧
    (fun i => (y i : ZMod 2)) ∈ golay ∧ ∑ i, x i ≡ 4 * m [ZMOD 8]

/-- The word whose entries are the binary digits of `w`. -/
private def word (w : ℕ) : Fin 24 → ZMod 2 := fun j => if w.testBit j then 1 else 0

/-- The number that spells `golayRow i`; `3189 = 1 + 2² + 2⁴ + 2⁵ + 2⁶ + 2¹⁰ + 2¹¹`. -/
private def rowNum (i : ℕ) : ℕ := 3189 * 2 ^ i + 2 ^ 23

/-- The two forms of the 12 rows agree at 288 entries (under 0.1 s); the kernel rejects the table
with the exponent 11 changed to 12. -/
private theorem word_rowNum (i : Fin 12) : word (rowNum i) = golayRow i := by
  revert i
  decide +kernel

/-- `√8` times the Leech lattice: the vectors `(m, …, m) + 2 y` with `y mod 2` in the Golay code and
`∑ x_i ≡ 4 m` modulo `8`. -/
def leechInt : Submodule ℤ (Fin 24 → ℤ) where
  carrier := {x | IsLeechWord x}
  add_mem' := by
    rintro x x' ⟨m, y, h₁, h₂, h₃⟩ ⟨m', y', h₁', h₂', h₃'⟩
    refine ⟨m + m', y + y', fun i => by simp only [Pi.add_apply, h₁, h₁']; ring, ?_, ?_⟩
    · simpa [Pi.add_def] using golay.add_mem h₂ h₂'
    · simpa [Finset.sum_add_distrib, mul_add] using h₃.add h₃'
  zero_mem' := ⟨0, 0, by simp, by simp [← Pi.zero_def], by simp⟩
  smul_mem' := by
    rintro c x ⟨m, y, h₁, h₂, h₃⟩
    refine ⟨c * m, c • y, fun i => by simp only [Pi.smul_apply, h₁, smul_eq_mul]; ring, ?_, ?_⟩
    · simpa [Pi.smul_def] using golay.smul_mem (c : ZMod 2) h₂
    · simpa [← Finset.mul_sum, mul_left_comm] using h₃.mul_left c

/-- Membership in `leechInt` is `IsLeechWord`. -/
theorem mem_leechInt {x : Fin 24 → ℤ} : x ∈ leechInt ↔ IsLeechWord x := Iff.rfl

/-- The number of digits `1` among the first `k` binary digits of `w`. -/
private def ones (w : ℕ) : ℕ → ℕ := Nat.rec 0 fun k n => n + w / 2 ^ k % 2

/-- All sums of `w` and members of the list have weight `0` or a multiple of `4` that is at least
`8`. -/
private def allGood : List ℕ → ℕ → Bool
  | [], w => strict (ones w 24) fun n => n % 4 == 0 && n != 4
  | r :: l, w => allGood l w && strict (w ^^^ r) (allGood l)

private theorem word_xor (v w : ℕ) : word (v ^^^ w) = word v + word w := by
  ext j
  simp only [word, Nat.testBit_xor, Pi.add_apply]
  cases v.testBit j <;> cases w.testBit j <;> decide

private theorem ones_eq (w k : ℕ) :
    ones w k = ∑ j ∈ Finset.range k, if w.testBit j then 1 else 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact congrArg (ones w k + ·)
      ((Nat.toNat_testBit w k).symm.trans (by cases w.testBit k <;> rfl))

private theorem good_of_allGood {l : List ℕ} {w : ℕ} (h : allGood l w) {c : Fin 24 → ZMod 2}
    (hc : c ∈ Submodule.span (ZMod 2) {x | x ∈ l.map word}) :
    (∑ j, ((word w + c) j).val) % 4 = 0 ∧ ∑ j, ((word w + c) j).val ≠ 4 := by
  induction l generalizing w c with
  | nil =>
    obtain rfl : c = 0 := by simpa using hc
    have : ∑ j, (word w j).val = ones w 24 := by
      rw [ones_eq, Finset.sum_range]
      exact Finset.sum_congr rfl fun j _ => by unfold word; split_ifs <;> rfl
    simpa [this, allGood] using h
  | cons r l ih =>
    rw [allGood, Bool.and_eq_true, strict_eq] at h
    rw [show {x | x ∈ (r :: l).map word} = insert (word r) {x | x ∈ l.map word} by ext; simp,
      Submodule.mem_span_insert] at hc
    obtain ⟨a, c, hc, rfl⟩ := hc
    obtain rfl | rfl : a = 0 ∨ a = 1 := by revert a; decide
    · simpa only [zero_smul, zero_add] using ih h.1 hc
    · simpa only [one_smul, word_xor, add_assoc] using ih h.2 hc

/-- The weights of the Golay code are multiples of `4` other than `4`. The kernel visits the `2^12`
words, each a sum of 24 digits (3.3 s). -/
theorem golay_weight {c : Fin 24 → ZMod 2} (hc : c ∈ golay) :
    (∑ j, (c j).val) % 4 = 0 ∧ ∑ j, (c j).val ≠ 4 := by
  have rows : (Set.range fun i : Fin 12 => golayRow i) ⊆
      {x | x ∈ ((List.range 12).map rowNum).map word} := by
    rintro _ ⟨i, rfl⟩
    exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨i, by simp, rfl⟩, word_rowNum i⟩
  have := good_of_allGood (w := 0) (by decide +kernel) (Submodule.span_mono rows hc)
  rwa [show word 0 = 0 by ext; simp [word], zero_add] at this

private theorem word_rowNum_mem (i : Fin 12) : word (rowNum i) ∈ golay :=
  Submodule.subset_span ⟨i, (word_rowNum i).symm⟩

/-- The all-one word is a sum of seven rows, compared at 24 entries (under 0.1 s). -/
private theorem one_mem_golay : (fun _ => 1) ∈ golay := by
  rw [show (fun _ => 1) = ∑ i ∈ ({0, 1, 5, 6, 7, 9, 11} : Finset (Fin 12)), word (rowNum i) by
    decide +kernel]
  exact golay.sum_mem fun i _ => word_rowNum_mem i

/-- A vector of `√8 Λ` is `ε + 2 c + 4 z` with `ε ∈ {0, 1}` and a word `c` of the code. -/
private theorem exists_form {x : Fin 24 → ℤ} (hx : x ∈ leechInt) :
    ∃ (ε : ℤ) (c : Fin 24 → ZMod 2) (z : Fin 24 → ℤ), (ε = 0 ∨ ε = 1) ∧ c ∈ golay ∧
      (∀ i, x i = ε + 2 * (c i).val + 4 * z i) ∧ ∑ i, z i ≡ ε [ZMOD 2] := by
  obtain ⟨m, y, h₁, h₂, h₃⟩ := hx
  have hc := golay.add_mem h₂ (golay.smul_mem ((m / 2 : ℤ) : ZMod 2) one_mem_golay)
  have e (i) :
      x i = m % 2 + 2 * (((y i + m / 2 : ℤ) : ZMod 2).val : ℤ) + 4 * ((y i + m / 2) / 2) := by
    rw [ZMod.val_intCast, h₁]
    omega
  have hc' : (fun i => ((y i + m / 2 : ℤ) : ZMod 2)) ∈ golay := by
    simpa [Pi.add_def, Pi.smul_def] using hc
  refine ⟨m % 2, _, _, by omega, hc', e, ?_⟩
  have h4 := (golay_weight hc').1
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
    ← Nat.cast_sum] at h₃
  simp only [Int.ModEq, nsmul_eq_mul] at h₃ ⊢
  omega

/-- The squared norms in `√8 Λ` are multiples of `16`, and at least `32`. -/
theorem normSq_leechInt {x : Fin 24 → ℤ} (hx : x ∈ leechInt) :
    16 ∣ ∑ i, x i ^ 2 ∧ (x ≠ 0 → 32 ≤ ∑ i, x i ^ 2) := by
  obtain ⟨ε, c, z, hε, hc, e, hz⟩ := exists_form hx
  obtain ⟨h4, h8⟩ := golay_weight hc
  have hv (i) : ((c i).val : ℤ) = 0 ∨ ((c i).val : ℤ) = 1 := by have := (c i).val_lt; omega
  have key : ∑ i, x i ^ 2 = 24 * ε + (4 + 4 * ε) * (∑ i, (c i).val : ℕ) + 8 * ε * ∑ i, z i +
      16 * ∑ i, ((c i).val * z i + z i ^ 2) := by
    have : 24 * ε = ∑ _i : Fin 24, ε := by simp
    simp only [this, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e]
    rcases hε with rfl | rfl <;> rcases hv i with h | h <;> rw [h] <;> ring
  have h16 : 16 ∣ ∑ i, x i ^ 2 := by
    rw [key]
    rcases hε with rfl | rfl <;> simp only [Int.ModEq] at hz <;> omega
  refine ⟨h16, fun h0 => ?_⟩
  have hp (i) : 0 ≤ ((c i).val * z i + z i ^ 2 : ℤ) := by
    rcases hv i with h | h <;> rw [h]
    · nlinarith [sq_nonneg (z i)]
    · nlinarith [sq_nonneg (2 * z i + 1), Int.one_le_abs (show 2 * z i + 1 ≠ 0 by omega),
        sq_abs (2 * z i + 1)]
  rcases hε with rfl | rfl
  · by_cases hw : ∑ i, (c i).val = 0
    · have hc0 (i) : (c i).val = 0 := Finset.sum_eq_zero_iff.1 hw i (Finset.mem_univ i)
      have h2 : ∑ i, z i ^ 2 ≡ ∑ i, z i [ZMOD 2] := by
        rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun i _ => ?_
        rw [show z i - z i ^ 2 = -(z i * (z i - 1)) by ring]
        exact (Int.even_mul_pred_self _).two_dvd.neg_right
      have h3 : 0 < ∑ i, x i ^ 2 :=
        have ⟨i, hi⟩ := Function.ne_iff.1 h0
        Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
      simp only [hc0, Nat.cast_zero, zero_mul, zero_add, Finset.sum_const_zero, mul_zero,
        Int.ModEq] at key h2 hz
      omega
    · have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hp i
      omega
  · have : ∑ _i : Fin 24, (1 : ℤ) ≤ ∑ i, x i ^ 2 := Finset.sum_le_sum fun i _ =>
      (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs (by rw [e]; omega))
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at this
    omega

/-- 24 vectors of `leechInt`, as the rows of an upper triangular matrix. -/
def leechBasis : Matrix (Fin 24) (Fin 24) ℤ := .of fun i j =>
  if i = 0 then (if j = 23 then -3 else 1)
  else if i.1 < 12 then (if (rowNum i).testBit j then 2 else 0)
  else (if j = i then 4 else 0) + if j = 23 then 4 else 0

/-- Each row satisfies the congruence modulo `8`, checked on two families of 24 rows (0.2 s each at
most). -/
theorem leechBasis_mem (i : Fin 24) : leechBasis i ∈ leechInt := by
  by_cases h0 : i = 0
  · subst h0
    exact ⟨1, fun j => if j = 23 then -2 else 0, by decide, by
      convert golay.zero_mem using 1; decide, by decide⟩
  by_cases h : i.1 < 12
  · refine ⟨0, fun j => if (rowNum i).testBit j then 1 else 0, fun j => ?_, ?_,
      by revert i; decide +kernel⟩
    · simp [leechBasis, h0, h]
    · convert word_rowNum_mem ⟨i, h⟩ using 1
      ext j
      simp [word]
  · refine ⟨0, fun j => 2 * ((if j = i then 1 else 0) + if j = 23 then 1 else 0), fun j => ?_, ?_,
      by revert i; decide +kernel⟩
    · simp only [leechBasis, Matrix.of_apply, h0, h, ite_false]
      split_ifs <;> rfl
    · convert golay.zero_mem using 1
      ext j
      rw [Int.cast_mul]
      exact mul_eq_zero_of_left rfl _

/-- The basis has determinant `2^36 = √8^24`, so the rows divided by `√8` span a sublattice of
covolume `1`. The kernel checks 576 entries and a product of 24 (0.25 s at most). -/
theorem det_leechBasis : leechBasis.det = 2 ^ 36 := by
  have : ∀ i j : Fin 24, j.1 < i.1 → leechBasis i j = 0 := fun i j h =>
    ((by decide +kernel : ∀ p : Fin 24 × Fin 24, p.1.1 ≤ p.2.1 ∨ leechBasis p.1 p.2 = 0)
      (i, j)).resolve_left h.not_ge
  rw [Matrix.det_of_isUpperTriangular fun i j h => this i j h]
  decide +kernel

/-- `x ↦ x / √8`. -/
@[expose] noncomputable def scale8 : (Fin 24 → ℤ) →ₗ[ℤ] EuclideanSpace ℝ (Fin 24) where
  toFun x := WithLp.toLp 2 fun i => x i / √8
  map_add' x y := by ext; simp [add_div]
  map_smul' c x := by ext; simp [mul_div_assoc]

/-- The Leech lattice. -/
@[expose] noncomputable def leech : Submodule ℤ (EuclideanSpace ℝ (Fin 24)) := leechInt.map scale8

theorem norm_sq_scale8 (x : Fin 24 → ℤ) : ‖scale8 x‖ ^ 2 = (∑ i, x i ^ 2 : ℤ) / 8 := by
  simp [EuclideanSpace.norm_sq_eq, scale8, div_pow, Finset.sum_div]

/-- The Leech lattice is even. -/
theorem even_leech {x : EuclideanSpace ℝ (Fin 24)} (hx : x ∈ leech) : ∃ z : ℤ, ‖x‖ ^ 2 = 2 * z := by
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨a, ha⟩ := (normSq_leechInt hy).1
  exact ⟨a, by rw [norm_sq_scale8, ha]; push_cast; ring⟩

/-- The Leech lattice is integral, by polarization of `even_leech`. -/
theorem inner_leech {x y : EuclideanSpace ℝ (Fin 24)} (hx : x ∈ leech) (hy : y ∈ leech) :
    ∃ z : ℤ, inner ℝ x y = (z : ℝ) := by
  obtain ⟨a, ha⟩ := even_leech hx
  obtain ⟨b, hb⟩ := even_leech hy
  obtain ⟨c, hc⟩ := even_leech (add_mem hx hy)
  refine ⟨c - a - b, ?_⟩
  rw [norm_add_sq_real, ha, hb] at hc
  push_cast
  linarith

/-- A nonzero vector of the Leech lattice has norm at least `2`. -/
theorem two_le_norm {x : EuclideanSpace ℝ (Fin 24)} (hx : x ∈ leech) (h0 : x ≠ 0) : 2 ≤ ‖x‖ := by
  obtain ⟨y, hy, rfl⟩ := hx
  have h := (normSq_leechInt hy).2 fun h => h0 (by rw [h, map_zero])
  have h' : (32 : ℝ) ≤ (∑ i, y i ^ 2 : ℤ) := by exact_mod_cast h
  refine (sq_le_sq₀ zero_le_two (norm_nonneg _)).1 ?_
  rw [norm_sq_scale8]
  linarith

/-- The least norm of a nonzero vector of the Leech lattice is `2`; a row of `leechBasis` attains it
(a sum of 24 squares, under 0.1 s). -/
theorem isLeast_norm : IsLeast (norm '' {x | x ∈ leech ∧ x ≠ 0}) 2 := by
  have attained : ‖scale8 (leechBasis 12)‖ = 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_two, norm_sq_scale8,
      show ∑ i, leechBasis 12 i ^ 2 = 32 by decide +kernel]
    norm_num
  refine ⟨⟨_, ⟨⟨_, leechBasis_mem 12, rfl⟩, norm_ne_zero_iff.1 (by simp [attained])⟩, attained⟩, ?_⟩
  rintro _ ⟨x, ⟨hx, h0⟩, rfl⟩
  exact two_le_norm hx h0

/-- If the nonzero vectors of `L` have norm at least `2` and `0 ∈ L`, a unit vector lies at distance
`1` from `L`: `‖u - v‖ ≥ ‖v‖ - ‖u‖`. -/
theorem infDist_eq_one {E : Type*} [NormedAddCommGroup E] {L : Set E} (h0 : 0 ∈ L)
    (hL : ∀ v ∈ L, v ≠ 0 → 2 ≤ ‖v‖) {u : E} (hu : ‖u‖ = 1) : Metric.infDist u L = 1 := by
  refine le_antisymm ((Metric.infDist_le_dist_of_mem h0).trans_eq (by simp [hu]))
    ((Metric.le_infDist ⟨0, h0⟩).2 fun v hv => ?_)
  by_cases hv0 : v = 0
  · simp [hv0, hu]
  · have h := norm_sub_norm_le v u
    rw [dist_comm, dist_eq_norm]
    linarith [hL v hv hv0]

/-- Every unit vector lies at distance exactly `1` from the Leech lattice. -/
theorem infDist_leech_eq_one {u : EuclideanSpace ℝ (Fin 24)} (hu : ‖u‖ = 1) :
    Metric.infDist u (leech : Set (EuclideanSpace ℝ (Fin 24))) = 1 :=
  infDist_eq_one leech.zero_mem (fun _ hv h => two_le_norm hv h) hu

end Leech
