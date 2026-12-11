/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# The quartic moment bound from the block structure of a spectrum

Convention: for a unit `a` of the Cayley-Dickson algebra of dimension `d = 2 ^ n`, `n ≥ 3`,
`M_a = (L_a)ᵀ L_a` is symmetric and positive semidefinite (BCDI Proposition 3.9), so its eigenvalues
listed with multiplicity form a family `ev : Fin d → ℝ` with `tr M_a ^ 2 = ∑ i, ev i ^ 2`. The
theorems here are about such a family; the identification of `ev` with the spectrum of `M_a` is not
proved in this module. BCDI (Biss, Christensen, Dugger and Isaksen, arXiv 0905.2987) give four facts
about it, taken here as hypotheses: `1` is an eigenvalue (Proposition 3.13), the eigenvalues sum to
`d` (Proposition 3.17), every eigenspace has dimension a multiple of `4` (Proposition 3.20), and
every eigenvalue lies in `[0, d / 8]` (Corollary 4.8). The third fact is the hypothesis that a map
`blk : Fin d → Fin m` with `d = 4 m` has fibers of four indices on which `ev` is constant.

The sum of squares is convex, so on the polytope of block values its maximum sits at a vertex: for
`m ≥ 3` blocks, the block at `1`, one block at `d / 8`, one at `d / 8 - 1` and the rest at `0`; for
`m = 2` (`d = 8`), both blocks at `1`. The proof reaches that
bound without sorting: the largest value `x k` of a family in `[0, c]` with sum `S` bounds every
other value by `min (x k) (S - x k)`.

## Main results

* `CayleyDickson.sum_sq_le_of_box`: values in `[0, c]` with sum `S ≤ 2 c` have sum of squares
  at most `c ^ 2 + (S - c) ^ 2`.
* `CayleyDickson.four_mul_sum_sq_le_of_blocks`: `m ≥ 2` block values in `[0, m / 2]` with sum `m`,
  one of them `1`, satisfy `4 ∑ μ ^ 2 ≤ 2 m ^ 2 - 4 m + 8`.
* `CayleyDickson.sum_sq_le_of_spectrum`: under the four facts, `∑ ev ^ 2 ≤ d ^ 2 / 8 - d + 8`,
  which is `8`, `24`, `104` and `456` at `d = 8`, `16`, `32` and `64`.
-/

@[expose] public section

namespace CayleyDickson

open Finset

/-- Reals in `[0, c]` with sum `S ≤ 2 c` have sum of squares at most `c ^ 2 + (S - c) ^ 2`. When
`c ≤ S`, a family of at least two members attains it with one entry `c`, one entry `S - c` and the
rest `0`; a family of one member attains it only at `S = c`, and the empty family only at
`c = S = 0`. -/
theorem sum_sq_le_of_box {ι : Type*} (s : Finset ι) (x : ι → ℝ) {c S : ℝ}
    (hbox : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ c) (hsum : ∑ i ∈ s, x i = S) (hS : S ≤ 2 * c) :
    ∑ i ∈ s, x i ^ 2 ≤ c ^ 2 + (S - c) ^ 2 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · rw [sum_empty]
    positivity
  obtain ⟨k, hk, hmax⟩ := s.exists_max_image x hne
  have hxk := hbox k hk
  have hsplit : x k + ∑ i ∈ s.erase k, x i = ∑ i ∈ s, x i := add_sum_erase s x hk
  have hsplit2 : x k ^ 2 + ∑ i ∈ s.erase k, x i ^ 2 = ∑ i ∈ s, x i ^ 2 :=
    add_sum_erase s (fun i => x i ^ 2) hk
  have hrest : ∑ i ∈ s.erase k, x i = S - x k := by linarith
  have hnn : ∀ i ∈ s.erase k, 0 ≤ x i := fun i hi => (hbox i (mem_of_mem_erase hi)).1
  have hle1 : ∀ i ∈ s.erase k, x i ≤ S - x k := fun i hi => hrest ▸ single_le_sum hnn hi
  have hle2 : ∀ i ∈ s.erase k, x i ≤ x k := fun i hi => hmax i (mem_of_mem_erase hi)
  have hS0 : 0 ≤ S - x k := hrest ▸ sum_nonneg hnn
  have key : ∀ b, (∀ i ∈ s.erase k, x i ≤ b) → ∑ i ∈ s.erase k, x i ^ 2 ≤ b * (S - x k) := by
    intro b hb
    rw [← hrest, mul_sum]
    refine sum_le_sum fun i hi => ?_
    have h0 := hnn i hi
    have h1 := hb i hi
    nlinarith
  rw [← hsplit2]
  rcases le_total (S - x k) (x k) with h | h
  · have hb := key (S - x k) hle1
    nlinarith [mul_nonneg (sub_nonneg.2 hxk.2) (by linarith : (0 : ℝ) ≤ c + x k - S)]
  · have hb := key (x k) hle2
    nlinarith [sq_nonneg (2 * c - S), mul_le_mul_of_nonneg_right (by linarith : x k * 2 ≤ S)
      (by linarith : (0 : ℝ) ≤ S)]

/-- Block values: `m ≥ 2` reals in `[0, m / 2]` with sum `m`, one of them `1`, satisfy
`4 ∑ μ ^ 2 ≤ 2 m ^ 2 - 4 m + 8`. -/
theorem four_mul_sum_sq_le_of_blocks {m : ℕ} (hm : 2 ≤ m) (μ : Fin m → ℝ) (i₀ : Fin m)
    (hone : μ i₀ = 1) (hsum : ∑ i, μ i = m) (hbox : ∀ i, 0 ≤ μ i ∧ μ i ≤ (m : ℝ) / 2) :
    4 * ∑ i, μ i ^ 2 ≤ 2 * (m : ℝ) ^ 2 - 4 * m + 8 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : μ i₀ + ∑ i ∈ univ.erase i₀, μ i = ∑ i, μ i := add_sum_erase univ μ (mem_univ i₀)
  have hs2 : μ i₀ ^ 2 + ∑ i ∈ univ.erase i₀, μ i ^ 2 = ∑ i, μ i ^ 2 :=
    add_sum_erase univ (fun i => μ i ^ 2) (mem_univ i₀)
  rw [hone, hsum] at hs
  rw [hone] at hs2
  have hrest := sum_sq_le_of_box (univ.erase i₀) μ (c := (m : ℝ) / 2) (S := (m : ℝ) - 1)
    (fun i _ => hbox i) (by linarith) (by linarith)
  rw [← hs2]
  nlinarith

/-- The quartic moment bound under the four BCDI facts about the spectrum `ev` of `M_a`: an
eigenvalue `1`, sum `d`, eigenspaces in blocks of four (the fibers of `blk`, on which `ev` is
`μ`), and every eigenvalue in `[0, d / 8]`. -/
theorem sum_sq_le_of_spectrum {d m : ℕ} (hd : d = 4 * m) (hm : 2 ≤ m) (ev : Fin d → ℝ)
    (blk : Fin d → Fin m) (μ : Fin m → ℝ) (hfib : ∀ j, #{i | blk i = j} = 4)
    (hval : ∀ i, ev i = μ (blk i)) (hone : ∃ i, ev i = 1) (hsum : ∑ i, ev i = d)
    (hbox : ∀ i, 0 ≤ ev i ∧ ev i ≤ (d : ℝ) / 8) :
    ∑ i, ev i ^ 2 ≤ (d : ℝ) ^ 2 / 8 - d + 8 := by
  have hcomp : ∀ f : Fin m → ℝ, ∑ i, f (blk i) = 4 * ∑ j, f j := by
    intro f
    rw [← sum_fiberwise univ blk (fun i => f (blk i)), mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2], sum_const, hfib j, nsmul_eq_mul]
    norm_num
  have hdR : (d : ℝ) = 4 * m := by exact_mod_cast hd
  have hpre : ∀ j, ∃ i, blk i = j := by
    intro j
    obtain ⟨i, hi⟩ := card_pos.1 (by rw [hfib j]; norm_num : 0 < #{i | blk i = j})
    exact ⟨i, (mem_filter.1 hi).2⟩
  obtain ⟨i₁, hi₁⟩ := hone
  have hμbox : ∀ j, 0 ≤ μ j ∧ μ j ≤ (m : ℝ) / 2 := by
    intro j
    obtain ⟨i, rfl⟩ := hpre j
    have := hbox i
    rw [hval i, hdR] at this
    constructor <;> linarith [this.1, this.2]
  have hμsum : ∑ j, μ j = m := by
    have h := hcomp μ
    simp only [← hval] at h
    rw [hsum, hdR] at h
    linarith
  have hsq : ∑ i, ev i ^ 2 = 4 * ∑ j, μ j ^ 2 := by
    simp only [hval]
    exact hcomp (fun j => μ j ^ 2)
  have hb := four_mul_sum_sq_le_of_blocks hm μ (blk i₁) (by rw [← hval]; exact hi₁) hμsum hμbox
  rw [hsq, hdR]
  nlinarith

end CayleyDickson


