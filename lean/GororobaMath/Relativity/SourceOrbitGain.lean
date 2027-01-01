/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# A smooth sum over cycles that lies in no Gevrey class

Cycles `k = 0, 1, ...` run through blocks `ℓ₀, ℓ₀ + 1, ...`. A cycle of block `ℓ` damps a wave by
`exp (-P)` and multiplies its frequency by `exp (gain b ℓ)`, where `gain b ℓ = -log (1 - 2 b / √ℓ)`
tends to zero. Block `ℓ` holds at least `exp (2 ^ (β ℓ))` cycles. The function `signal` is the sum
over
all cycles of one smooth profile `g` with bounded derivatives, damped and with its frequency
multiplied.

* `contDiff_signal`: the sum is smooth.
* `iteratedDeriv_signal_zero`: its derivatives at `0` are those of `g` times series of exponentials.
* `not_gevrey_signal`: no bound `C ^ (j + 1) * j! ^ s` holds for its derivatives at `0`, when
  infinitely many derivatives of `g` at `0` have absolute value at least one.

* `exists_smooth_not_gevrey`: blocks of this kind exist, and the cosine is such a profile.

The blocks, the gain and the damping are those of the source orbit in Paper I of openai/math family
390 (Proposition 5.1 and Section 2.3). The statements concern this sum; no field equation enters.
-/

@[expose] public section
namespace Relativity.SourceOrbitGain

open Filter Topology Finset
open scoped ContDiff Nat

/-- The logarithmic frequency gain of a cycle in block `ℓ`. -/
noncomputable def gain (b : ℝ) (ℓ : ℕ) : ℝ := -Real.log (1 - 2 * b / √ℓ)

/-- The frequency factor that the cycles `0, ..., k` collect. -/
noncomputable def factor (b : ℝ) (block : ℕ → ℕ) (k : ℕ) : ℝ :=
  Real.exp (∑ i ∈ range (k + 1), gain b (block i))

/-- The contribution of cycle `k`: the profile, damped and with its frequency multiplied. -/
noncomputable def cycle (P b : ℝ) (block : ℕ → ℕ) (g : ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-(P * (k + 1))) * g (factor b block k * x)

/-- The sum over the cycles. -/
noncomputable def signal (P b : ℝ) (block : ℕ → ℕ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' k, cycle P b block g k x

/-- The blocks of the schedule: cycles run through them in order, each block from `ℓ₀` on is
finite and
holds at least `exp (2 ^ (β ℓ))` cycles, and the gain is defined from `ℓ₀` on. -/
structure IsSchedule (b β : ℝ) (ℓ₀ : ℕ) (block : ℕ → ℕ) : Prop where
  mono : Monotone block
  first : ∀ k, ℓ₀ ≤ block k
  large : 4 * b ^ 2 < ℓ₀
  finite : ∀ ℓ, {k | block k = ℓ}.Finite
  long : ∀ ℓ, ℓ₀ ≤ ℓ → Real.exp (2 ^ (β * ℓ)) ≤ {k | block k = ℓ}.ncard

variable {P b β : ℝ} {ℓ₀ : ℕ} {block : ℕ → ℕ} {g : ℝ → ℝ}

theorem IsSchedule.tendsto (h : IsSchedule b β ℓ₀ block) : Tendsto block atTop atTop := by
  rw [← Nat.cofinite_eq_atTop]
  exact Tendsto.cofinite_of_finite_preimage_singleton fun ℓ => h.finite ℓ

theorem tendsto_gain (b : ℝ) : Tendsto (gain b) atTop (𝓝 0) := by
  have h1 : Tendsto (fun ℓ : ℕ => √(ℓ : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun ℓ : ℕ => 1 - 2 * b / √(ℓ : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (h1.const_div_atTop (2 * b))
  have h3 := ((Real.continuousAt_log one_ne_zero).tendsto.comp h2).neg
  rw [Real.log_one, neg_zero] at h3
  exact h3

/-- The size of the `j`th derivative of the term of cycle `k`, for a profile of size one. -/
noncomputable def weight (P b : ℝ) (block : ℕ → ℕ) (j k : ℕ) : ℝ :=
  Real.exp (∑ i ∈ range (k + 1), (j * gain b (block i) - P))

theorem weight_eq (j k : ℕ) :
    weight P b block j k = Real.exp (-(P * (k + 1))) * factor b block k ^ j := by
  rw [weight, factor, ← Real.exp_natCast_mul, ← Real.exp_add, sum_sub_distrib, ← mul_sum]
  congr 1
  simp only [sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

theorem summable_weight (hP : 0 < P) (h : IsSchedule b β ℓ₀ block) (j : ℕ) :
    Summable (weight P b block j) := by
  have hl : Real.exp (-P) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  refine summable_of_ratio_test_tendsto_lt_one hl
    (Eventually.of_forall fun k => (Real.exp_pos _).ne') ?_
  have h1 : Tendsto (fun k => j * gain b (block (k + 1)) - P) atTop (𝓝 (j * 0 - P)) :=
    ((((tendsto_gain b).comp h.tendsto).comp (tendsto_add_atTop_nat 1)).const_mul _).sub_const P
  have h2 := (Real.continuous_exp.tendsto _).comp h1
  rw [mul_zero, zero_sub] at h2
  refine h2.congr fun k => ?_
  simp only [Function.comp_def, weight, Real.norm_eq_abs, Real.abs_exp]
  rw [← Real.exp_sub, sum_range_succ _ (k + 1), add_sub_cancel_left]

theorem contDiff_term (hg : ContDiff ℝ ∞ g) (k : ℕ) :
    ContDiff ℝ ∞ (cycle P b block g k) :=
  contDiff_const.mul (hg.comp (contDiff_const.mul contDiff_id))

theorem iteratedDeriv_term (hg : ContDiff ℝ ∞ g) (j k : ℕ) (x : ℝ) :
    iteratedDeriv j (cycle P b block g k) x =
      weight P b block j k * iteratedDeriv j g (factor b block k * x) := by
  have hj : ContDiff ℝ j g := hg.of_le (by exact_mod_cast le_top)
  change iteratedDeriv j (fun x => Real.exp (-(P * (k + 1))) * g (factor b block k * x)) x = _
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul hj, weight_eq, mul_assoc]

theorem norm_term_le (hg : ContDiff ℝ ∞ g) {M : ℕ → ℝ} (hM : ∀ j x, |iteratedDeriv j g x| ≤ M j)
    (j k : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ j (cycle P b block g k) x‖ ≤ weight P b block j k * M j := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_term hg, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, weight, Real.abs_exp]
  exact mul_le_mul_of_nonneg_left (hM j _) (Real.exp_pos _).le

/-- The sum over all cycles is smooth. -/
theorem contDiff_signal (hP : 0 < P) (h : IsSchedule b β ℓ₀ block) (hg : ContDiff ℝ ∞ g)
    (hb : ∀ j, ∃ M, ∀ x, |iteratedDeriv j g x| ≤ M) : ContDiff ℝ ∞ (signal P b block g) := by
  choose M hM using hb
  exact contDiff_tsum (N := ⊤) (fun k => contDiff_term hg k)
    (fun j _ => (summable_weight hP h j).mul_right (M j)) fun j k x _ => norm_term_le hg hM j k x

/-- The derivatives of the sum at `0` are those of the profile times series of
exponentials. -/
theorem iteratedDeriv_signal_zero (hP : 0 < P) (h : IsSchedule b β ℓ₀ block) (hg : ContDiff ℝ ∞ g)
    (hb : ∀ j, ∃ M, ∀ x, |iteratedDeriv j g x| ≤ M) (j : ℕ) :
    iteratedDeriv j (signal P b block g) 0 =
      (∑' k, weight P b block j k) * iteratedDeriv j g 0 := by
  choose M hM using hb
  have key := iteratedFDeriv_tsum_apply (𝕜 := ℝ) (N := ⊤)
    (fun k => contDiff_term (P := P) (b := b) (block := block) hg k)
    (fun j _ => (summable_weight hP h j).mul_right (M j))
    (fun j k x _ => norm_term_le hg hM j k x) (k := j) le_top 0
  have hs : Summable fun k => iteratedFDeriv ℝ j (cycle P b block g k) 0 :=
    .of_norm_bounded ((summable_weight hP h j).mul_right (M j)) fun k => norm_term_le hg hM j k 0
  change iteratedDeriv j (fun x => ∑' k, cycle P b block g k x) 0 = _
  rw [iteratedDeriv_eq_iteratedFDeriv, key, tsum_apply hs, ← tsum_mul_right]
  refine tsum_congr fun k => ?_
  rw [← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_term hg, mul_zero]

theorem le_gain {ℓ : ℕ} (hb : 0 < b) (hℓ : 4 * b ^ 2 < ℓ) : 2 * b / √ℓ ≤ gain b ℓ := by
  have h0 : 0 < √(ℓ : ℝ) := Real.sqrt_pos.2 (lt_of_le_of_lt (by positivity) hℓ)
  have h1 : 2 * b < √ℓ := Real.lt_sqrt_of_sq_lt (by nlinarith)
  have h2 : 0 < 1 - 2 * b / √ℓ := by rw [sub_pos, div_lt_one h0]; exact h1
  have := Real.log_le_sub_one_of_pos h2
  rw [gain]; linarith

/-- The cycles up to the end of a block that still amplifies give one large term. -/
theorem exp_le_weight (hP : 0 < P) (hb : 0 < b) (h : IsSchedule b β ℓ₀ block) {j ℓ : ℕ}
    (hℓ : ℓ₀ ≤ ℓ) (hj : (ℓ : ℝ) ≤ (b * j / P) ^ 2) :
    ∃ k, Real.exp (P * Real.exp (2 ^ (β * ℓ))) ≤ weight P b block j k := by
  set S := (h.finite ℓ).toFinset with hS
  have hcard : Real.exp (2 ^ (β * ℓ)) ≤ S.card := by
    rw [hS, ← Set.ncard_eq_toFinset_card _ (h.finite ℓ)]; exact h.long ℓ hℓ
  have hne : S.Nonempty := by
    rw [← card_pos]; exact_mod_cast (Real.exp_pos _).trans_le hcard
  set m := S.max' hne with hm
  have hmS : block m = ℓ := by simpa [hS] using S.max'_mem hne
  have hsub : S ⊆ range (m + 1) := fun k hk => by
    rw [mem_range]; exact Nat.lt_succ_of_le (S.le_max' k hk)
  have hlen : Real.exp (2 ^ (β * ℓ)) ≤ (m + 1 : ℕ) := hcard.trans (by
    exact_mod_cast (card_le_card hsub).trans_eq (card_range _))
  refine ⟨m, Real.exp_le_exp.2 ?_⟩
  have hpos : (0 : ℝ) < ℓ :=
    lt_of_le_of_lt (by positivity) (h.large.trans_le (by exact_mod_cast hℓ))
  have hj0 : (0 : ℝ) < j := by
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · rw [Nat.cast_zero, mul_zero, zero_div, zero_pow two_ne_zero] at hj; linarith
    · exact_mod_cast h0
  have step : ∀ i ∈ range (m + 1), P ≤ j * gain b (block i) - P := fun i hi => by
    have hi' : block i ≤ ℓ := hmS ▸ h.mono (Nat.lt_succ_iff.1 (mem_range.1 hi))
    have hlarge : 4 * b ^ 2 < (block i : ℝ) := h.large.trans_le (by exact_mod_cast h.first i)
    have hbi : (0 : ℝ) < block i := lt_of_le_of_lt (by positivity) hlarge
    have hs : √(block i : ℝ) ≤ b * j / P :=
      (Real.sqrt_le_sqrt (by exact_mod_cast hi')).trans ((Real.sqrt_le_left (by positivity)).2 hj)
    have h1 : 2 * P ≤ j * (2 * b / √(block i : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ (Real.sqrt_pos.2 hbi)]
      calc 2 * P * √(block i : ℝ) ≤ 2 * P * (b * j / P) := by gcongr
        _ = j * (2 * b) := by field_simp
    have h2 := mul_le_mul_of_nonneg_left (le_gain hb hlarge) hj0.le
    linarith
  calc P * Real.exp (2 ^ (β * ℓ)) ≤ P * (m + 1 : ℕ) := by gcongr
    _ = ∑ _i ∈ range (m + 1), P := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
    _ ≤ _ := sum_le_sum step

/-- A double exponential passes every linear function of the block. -/
theorem eventually_linear_lt (hP : 0 < P) (hβ : 0 < β) (A B : ℝ) :
    ∀ᶠ ℓ : ℕ in atTop, A * ℓ + B < P * Real.exp (2 ^ (β * ℓ)) := by
  have hc : 0 < β * Real.log 2 := mul_pos hβ (Real.log_pos one_lt_two)
  have h1 := ((Real.tendsto_exp_div_pow_atTop 1).comp (tendsto_id.const_mul_atTop hc)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h2 := h1.eventually_ge_atTop ((|A| + |B| + 1) / (P * (β * Real.log 2)))
  filter_upwards [h2, eventually_ge_atTop 1] with ℓ hℓ h1ℓ
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast h1ℓ
  simp only [Function.comp_def, pow_one, id_eq] at hℓ
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hℓ
  replace hℓ : (|A| + |B| + 1) * ℓ ≤ Real.exp (β * Real.log 2 * ℓ) * P :=
    le_of_mul_le_mul_right (by linarith) hc
  have h3 : (2 : ℝ) ^ (β * ℓ) = Real.exp (β * Real.log 2 * ℓ) := by
    rw [Real.rpow_def_of_pos two_pos]; ring_nf
  have h4 : Real.exp (β * Real.log 2 * ℓ) ≤ Real.exp (2 ^ (β * ℓ)) := by
    rw [← h3]; linarith [Real.add_one_le_exp ((2 : ℝ) ^ (β * ℓ))]
  have h5 := mul_le_mul_of_nonneg_left h4 hP.le
  nlinarith [le_abs_self A, le_abs_self B, abs_nonneg A, abs_nonneg B]

/-- The logarithm of a Gevrey bound grows at most like the square of the order. -/
theorem gevrey_bound_le (C s : ℝ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ j : ℕ, 1 ≤ j →
    C ^ (j + 1) * (j ! : ℝ) ^ s ≤ Real.exp (D * (j : ℝ) ^ 2) := by
  set L := Real.log (max |C| 1)
  have hL : 0 ≤ L := Real.log_nonneg (le_max_right _ _)
  refine ⟨2 * L + max s 0, by positivity, fun j hj => ?_⟩
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hf : (1 : ℝ) ≤ j ! := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero j)
  have h1 : C ^ (j + 1) ≤ Real.exp (2 * L * (j : ℝ) ^ 2) := by
    calc C ^ (j + 1) ≤ |C| ^ (j + 1) := (le_abs_self _).trans_eq (abs_pow C _)
      _ ≤ max |C| 1 ^ (j + 1) := by gcongr; exact le_max_left _ _
      _ = Real.exp ((j + 1 : ℕ) * L) := by
        rw [Real.exp_natCast_mul, Real.exp_log (lt_of_lt_of_le one_pos (le_max_right _ _))]
      _ ≤ _ := Real.exp_le_exp.2 (by push_cast; nlinarith [mul_nonneg hL (sub_nonneg.2 hj1)])
  have h2 : (j ! : ℝ) ^ s ≤ Real.exp (max s 0 * (j : ℝ) ^ 2) := by
    have hlog : Real.log (j ! : ℝ) ≤ (j : ℝ) ^ 2 := by
      have h3 : (j ! : ℝ) ≤ (j : ℝ) ^ j := by exact_mod_cast Nat.factorial_le_pow j
      calc Real.log (j ! : ℝ) ≤ Real.log ((j : ℝ) ^ j) := Real.log_le_log (by linarith) h3
        _ = j * Real.log j := Real.log_pow _ _
        _ ≤ j * j := by gcongr; exact Real.log_le_self (by linarith)
        _ = _ := (sq _).symm
    calc (j ! : ℝ) ^ s ≤ (j ! : ℝ) ^ max s 0 :=
          Real.rpow_le_rpow_of_exponent_le hf (le_max_left _ _)
      _ = Real.exp (Real.log (j !) * max s 0) := Real.rpow_def_of_pos (by linarith) _
      _ ≤ _ := Real.exp_le_exp.2 (by rw [mul_comm]; gcongr)
  calc C ^ (j + 1) * (j ! : ℝ) ^ s
      ≤ Real.exp (2 * L * (j : ℝ) ^ 2) * Real.exp (max s 0 * (j : ℝ) ^ 2) := by gcongr
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-- The sum over the cycles lies in no Gevrey class at `0`. -/
theorem not_gevrey_signal (hP : 0 < P) (hb : 0 < b) (hβ : 0 < β) (h : IsSchedule b β ℓ₀ block)
    (hg : ContDiff ℝ ∞ g) (hbd : ∀ j, ∃ M, ∀ x, |iteratedDeriv j g x| ≤ M)
    (hlarge : ∃ᶠ j in atTop, 1 ≤ |iteratedDeriv j g 0|) (C s : ℝ) :
    ∃ᶠ j in atTop, C ^ (j + 1) * (j ! : ℝ) ^ s < |iteratedDeriv j (signal P b block g) 0| := by
  obtain ⟨D, hD, hbound⟩ := gevrey_bound_le C s
  set q := b / P with hq
  have hq0 : 0 < q := div_pos hb hP
  have hsq : Tendsto (fun j : ℕ => (b * j / P) ^ 2) atTop atTop := by
    have : Tendsto (fun j : ℕ => q * (j : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hq0
    refine ((tendsto_pow_atTop two_ne_zero).comp this).congr fun j => ?_
    simp only [Function.comp_def, hq]; ring
  have hfl : Tendsto (fun j : ℕ => ⌊(b * j / P) ^ 2⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp hsq
  have ev := hfl.eventually ((eventually_linear_lt hP hβ (D / q ^ 2) (D / q ^ 2)).and
    (eventually_ge_atTop ℓ₀))
  refine (hlarge.and_eventually (ev.and (eventually_ge_atTop 1))).mono ?_
  rintro j ⟨hgj, ⟨hlin, hℓ⟩, hj⟩
  set ℓ := ⌊(b * j / P) ^ 2⌋₊
  obtain ⟨k, hk⟩ := exp_le_weight hP hb h hℓ (Nat.floor_le (sq_nonneg _))
  have hsum := summable_weight hP h j
  have hterm : weight P b block j k ≤ ∑' k, weight P b block j k :=
    hsum.le_tsum k fun i _ => (Real.exp_pos _).le
  have hpos : 0 ≤ ∑' k, weight P b block j k := (Real.exp_pos _).le.trans hterm
  have hj2 : D * (j : ℝ) ^ 2 ≤ D / q ^ 2 * ℓ + D / q ^ 2 := by
    have h1 : (b * j / P) ^ 2 < ℓ + 1 := Nat.lt_floor_add_one _
    have h2 : (b * j / P) ^ 2 = q ^ 2 * (j : ℝ) ^ 2 := by rw [hq]; ring
    rw [h2] at h1
    calc D * (j : ℝ) ^ 2 = D / q ^ 2 * (q ^ 2 * (j : ℝ) ^ 2) := by field_simp
      _ ≤ D / q ^ 2 * (ℓ + 1) := by gcongr
      _ = _ := by ring
  rw [iteratedDeriv_signal_zero hP h hg hbd, abs_mul, abs_of_nonneg hpos]
  calc C ^ (j + 1) * (j ! : ℝ) ^ s ≤ Real.exp (D * (j : ℝ) ^ 2) := hbound j hj
    _ < Real.exp (P * Real.exp (2 ^ (β * ℓ))) := Real.exp_lt_exp.2 (hj2.trans_lt hlin)
    _ ≤ ∑' k, weight P b block j k := hk.trans hterm
    _ ≤ _ := le_mul_of_one_le_right hpos hgj

/-- Blocks as the schedule asks exist for all real `b` and `β`. -/
theorem exists_isSchedule (b β : ℝ) : ∃ ℓ₀ block, IsSchedule b β ℓ₀ block := by
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_nat_gt (4 * b ^ 2)
  set c : ℕ → ℕ := fun n => ⌈Real.exp (2 ^ (β * ((ℓ₀ + n : ℕ) : ℝ)))⌉₊ with hc
  have hc0 : ∀ n, 0 < c n := fun n => Nat.ceil_pos.2 (Real.exp_pos _)
  set T : ℕ → ℕ := fun n => ∑ i ∈ range n, c i with hT
  have hT1 : ∀ n, T (n + 1) = T n + c n := fun n => sum_range_succ _ _
  have hmono : StrictMono T := strictMono_nat_of_lt_succ fun n => by
    rw [hT1]; exact Nat.lt_add_of_pos_right (hc0 n)
  set idx : ℕ → ℕ := fun k => Nat.findGreatest (fun n => T n ≤ k) k with hidx
  have hiff : ∀ k n, idx k = n ↔ T n ≤ k ∧ k < T (n + 1) := fun k n => by
    rw [hidx, Nat.findGreatest_eq_iff]
    constructor
    · rintro ⟨-, h1, h2⟩
      have hn : T n ≤ k := by
        rcases Nat.eq_zero_or_pos n with rfl | h0
        · simp [hT]
        · exact h1 h0.ne'
      refine ⟨hn, not_le.1 fun hle => ?_⟩
      exact h2 (Nat.lt_succ_self n) ((hmono.le_apply).trans hle) hle
    · rintro ⟨h1, h2⟩
      exact ⟨(hmono.le_apply).trans h1, fun _ => h1, fun m hm _ hle =>
        absurd (h2.trans_le (hmono.monotone hm)) (not_lt.2 hle)⟩
  have hfib : ∀ n, {k | ℓ₀ + idx k = ℓ₀ + n} = Ico (T n) (T (n + 1)) := fun n => by
    ext k; simp [hiff]
  have hlow : ∀ ℓ < ℓ₀, {k | ℓ₀ + idx k = ℓ} = ∅ := fun ℓ hℓ => by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; omega
  refine ⟨ℓ₀, fun k => ℓ₀ + idx k, ⟨fun k k' hk => ?_, fun k => Nat.le_add_right _ _, hℓ₀,
    fun ℓ => ?_, fun ℓ hℓ => ?_⟩⟩
  · refine Nat.add_le_add_left (not_lt.1 fun hlt => ?_) _
    have h1 := (hiff k _).1 rfl
    have h2 := (hiff k' _).1 rfl
    have h3 := hmono.monotone (Nat.succ_le_of_lt hlt)
    exact absurd (h2.2.trans_le (h3.trans h1.1)) (not_lt.2 hk)
  · rcases lt_or_ge ℓ ℓ₀ with h | h
    · rw [hlow ℓ h]; exact Set.finite_empty
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [hfib]; exact (Ico _ _).finite_toSet
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hℓ
    rw [hfib, Set.ncard_coe_finset, Nat.card_Ico, hT1, Nat.add_sub_cancel_left]
    exact Nat.le_ceil _

/-- For all positive rates a schedule exists, and the sum of cosines over it is smooth and lies in
no
Gevrey class at `0`. -/
theorem exists_smooth_not_gevrey (hP : 0 < P) (hb : 0 < b) (hβ : 0 < β) :
    ∃ ℓ₀ block, IsSchedule b β ℓ₀ block ∧ ContDiff ℝ ∞ (signal P b block Real.cos) ∧
      ∀ C s : ℝ, ∃ᶠ j in atTop, C ^ (j + 1) * (j ! : ℝ) ^ s <
        |iteratedDeriv j (signal P b block Real.cos) 0| := by
  obtain ⟨ℓ₀, block, h⟩ := exists_isSchedule b β
  have hbd : ∀ j, ∃ M, ∀ x, |iteratedDeriv j Real.cos x| ≤ M := fun j =>
    ⟨1, Real.abs_iteratedDeriv_cos_le_one j⟩
  have hlarge : ∃ᶠ j in atTop, 1 ≤ |iteratedDeriv j Real.cos 0| := by
    refine frequently_atTop.2 fun n => ⟨2 * n, by omega, ?_⟩
    rw [Real.iteratedDeriv_even_cos]
    simp
  exact ⟨ℓ₀, block, h, contDiff_signal hP h Real.contDiff_cos hbd,
    not_gevrey_signal hP hb hβ h Real.contDiff_cos hbd hlarge⟩

end Relativity.SourceOrbitGain
