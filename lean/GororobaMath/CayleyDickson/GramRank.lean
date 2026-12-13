/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import GororobaMath.CayleyDickson.GramTransition

/-!
# Integral scales for rank-decreasing transfers

A character sum with nonzero self-loop divides the signed sum over strict
children by 2 ^ r - 1. A canceled row also satisfies that equation with all
coefficients zero. The product through rank r clears every denominator.
-/

@[expose] public section

namespace GramLimit

def rankScale : ℕ → ℕ
  | 0 => 1
  | n + 1 => rankScale n * (2^(n+1) - 1)

theorem rankScale_dvd {i j : ℕ} (h : i ≤ j) : rankScale i ∣ rankScale j := by
  induction h with
  | refl => exact dvd_refl _
  | step _ ih => exact dvd_trans ih (dvd_mul_right _ _)

variable {S I : Type*}

theorem integral_transfer (rank : S → ℕ) (child : S → Finset I) (next : S → I → S)
    (coeff : S → I → ℤ) (v : S → ℚ)
    (base : ∀ s, rank s = 0 → v s = 1)
    (desc : ∀ s t, t ∈ child s → rank (next s t) < rank s)
    (eqn : ∀ s, 0 < rank s → ((2 ^ rank s - 1 : ℕ) : ℚ) * v s =
      ∑ t ∈ child s, (coeff s t : ℚ) * v (next s t))
    (s : S) : ∃ z : ℤ, (rankScale (rank s) : ℚ) * v s = z := by
  suffices aux : ∀ n : ℕ, ∀ x, rank x ≤ n → ∃ z : ℤ, (rankScale n : ℚ) * v x = z by
    exact aux _ s le_rfl
  intro n
  induction n with
  | zero =>
    intro x hx
    exact ⟨1, by simp [rankScale, base x (Nat.eq_zero_of_le_zero hx)]⟩
  | succ n ih =>
    intro x hx
    rcases Nat.eq_or_lt_of_le hx with h|h
    · have hs (t : I) (ht : t ∈ child x) :=
        ih (next x t) (Nat.le_of_lt_succ (h ▸ desc x t ht :
        rank (next x t) < n + 1))
      choose z hz using hs
      refine ⟨∑ t ∈ (child x).attach, coeff x t.val * z t.val t.property, ?_⟩
      rw [rankScale, Nat.cast_mul, mul_assoc, ← h, eqn x (by omega), Finset.mul_sum,
        ← Finset.sum_attach, Int.cast_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [Int.cast_mul, ← hz t.val t.property]
      ring
    · obtain ⟨z, hz⟩ := ih x (Nat.le_of_lt_succ h)
      refine ⟨z * ((2^(n+1) - 1 : ℕ) : ℤ), ?_⟩
      rw [rankScale, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, ← hz]
      ring

theorem rankScale_pos (r : ℕ) : 0 < rankScale r := by
  induction r with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [rankScale]
    exact Nat.mul_pos ih (Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (by omega)))

theorem rank_denominator (rank : S → ℕ) (child : S → Finset I) (next : S → I → S)
    (coeff : S → I → ℤ) (v : S → ℚ)
    (base : ∀ s, rank s = 0 → v s = 1)
    (desc : ∀ s t, t ∈ child s → rank (next s t) < rank s)
    (eqn : ∀ s, 0 < rank s → ((2 ^ rank s - 1 : ℕ) : ℚ) * v s =
      ∑ t ∈ child s, (coeff s t : ℚ) * v (next s t))
    (s : S) : (v s).den ∣ rankScale (rank s) := by
  obtain ⟨z, hz⟩ := integral_transfer rank child next coeff v base desc eqn s
  have h : v s = Rat.divInt z (rankScale (rank s)) := by
    rw [Rat.divInt_eq_div, Int.cast_natCast, eq_div_iff, mul_comm]
    · exact hz
    · exact_mod_cast (rankScale_pos (rank s)).ne'
  rw [h]
  exact_mod_cast Rat.den_dvd z (rankScale (rank s))

section Fiber

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Fintype V] [DecidableEq W]
    (A : V →+ W) (χ : V → ℤ)

def fiberWeight (b : W) : ℤ := ∑ x, if A x = b then χ x else 0

theorem translate_weight (mul : ∀ x y, χ (x + y) = χ x * χ y) (x : V) :
    fiberWeight A χ (A x) = χ x * fiberWeight A χ 0 := by
  unfold fiberWeight
  rw [← Equiv.sum_comp (Equiv.addLeft x), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  change (if A (x + y) = A x then χ (x + y) else 0) = _
  simp [map_add, mul, mul_ite]

theorem character_fiber (mul : ∀ x y, χ (x + y) = χ x * χ y) (x : V) :
    fiberWeight A χ (A x) =
      if ∀ y, A y = 0 → χ y = 1 then χ x * (Finset.univ.filter fun y => A y = 0).card
      else 0 := by
  rw [translate_weight A χ mul x]
  split
  next h =>
    congr 1
    unfold fiberWeight
    rw [← Finset.sum_filter]
    simp [Finset.sum_congr (s₁ := Finset.univ.filter fun y => A y = 0) rfl
      (fun y hy => h y (Finset.mem_filter.mp hy).2)]
  next h =>
    push Not at h
    obtain ⟨y, hy, hn⟩ := h
    have eq := translate_weight A χ mul y
    rw [hy] at eq
    have cancel : (χ y - 1) * fiberWeight A χ 0 = 0 := by
      rw [sub_mul, one_mul, ← eq, sub_self]
    rw [(mul_eq_zero.mp cancel).resolve_left (sub_ne_zero.mpr hn), mul_zero]

end Fiber
end GramLimit

namespace CayleyDickson.Tower.Projection

variable {A : Type*}

theorem flip_decompose (s r : A → Bool) (w : List (Edge A)) :
    parity (flip s r) w =
      (parity (flip (fun _ => false) r) w ^^ parity (correction s r) w) := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    obtain ⟨a,b,c⟩ := e
    rw [parity, ih, parity, parity, flip_eq, flip_eq]
    simp [correction, Bool.xor_left_comm, Bool.xor_comm]

theorem correction_add (s r q : A → Bool) (w : List (Edge A)) :
    parity (correction s (fun a => r a ^^ q a)) w =
      (parity (correction s r) w ^^ parity (correction s q) w) := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    obtain ⟨a,b,c⟩ := e
    rw [parity, ih, parity, parity]
    have mix : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
      decide
    rw [← mix]
    congr 1
    simp only [correction]
    split
    · exact mix _ _ _ _
    · split <;> rfl

theorem signed_character {V : Type*} [Add V] (row : V → A → Bool)
    (add : ∀ x y a, row (x + y) a = (row x a ^^ row y a))
    (w : List (Edge A)) (terminal : ∀ x, parity (flip (fun _ => false) (row x)) w = false)
    (s : A → Bool) (x y : V) :
    (if parity (flip s (row (x + y))) w then (-1 : ℤ) else 1) =
      (if parity (flip s (row x)) w then (-1 : ℤ) else 1) *
      (if parity (flip s (row y)) w then (-1 : ℤ) else 1) := by
  simp only [flip_decompose s, terminal, Bool.false_xor]
  rw [show row (x + y) = fun a => row x a ^^ row y a from funext (add x y), correction_add]
  cases parity (correction s (row x)) w <;> cases parity (correction s (row y)) w <;> decide

end CayleyDickson.Tower.Projection

namespace GramLimit

theorem strict_rank {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (s : Set V) (r : V →ₗ[K] K)
    (h : ∃ x ∈ s, r x ≠ 0) :
    Module.finrank K (Submodule.span K {x ∈ s | r x = 0}) <
      Module.finrank K (Submodule.span K s) := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge (Submodule.span_mono fun x hx => hx.1) ?_
  intro incl
  have hk : Submodule.span K {x ∈ s | r x = 0} ≤ LinearMap.ker r :=
    Submodule.span_le.mpr fun x hx => LinearMap.mem_ker.mpr hx.2
  obtain ⟨x, hx, hn⟩ := h
  exact hn (LinearMap.mem_ker.mp (hk (incl (Submodule.subset_span hx))))

end GramLimit

namespace GramLimit

open Finset

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Fintype V] [DecidableEq W]

theorem group_rows (A : V →+ W) (χ : V → ℤ) (v : W → ℚ) :
    ∑ x, (χ x : ℚ) * v (A x) =
      ∑ y ∈ univ.image A, (fiberWeight A χ y : ℚ) * v y := by
  have hm : ∀ x ∈ (univ : Finset V), A x ∈ univ.image A :=
    fun x hx => mem_image_of_mem A hx
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro y _
  rw [fiberWeight, ← sum_filter, Int.cast_sum, sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

theorem divide_fibers (A : V →+ W) (χ : V → ℤ) (v : W → ℚ) (r : ℕ)
    (mul : ∀ x y, χ (x + y) = χ x * χ y)
    (size : Fintype.card V = 2 ^ r * (univ.filter fun x => A x = 0).card)
    (eqn : ∑ x, (χ x : ℚ) * v (A x) = (Fintype.card V : ℚ) * v 0) :
    ∃ c : W → ℤ, ((2 ^ r - 1 : ℕ) : ℚ) * v 0 =
      ∑ y ∈ (univ.image A).erase 0, (c y : ℚ) * v y := by
  rw [group_rows] at eqn
  let d := (univ.filter fun x => A x = 0).card
  have hd : 0 < d := card_pos.mpr ⟨0, by simp⟩
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  by_cases h : ∀ x, A x = 0 → χ x = 1
  · have each (y : W) (hy : y ∈ univ.image A) : ∃ z : ℤ, fiberWeight A χ y = d * z := by
      obtain ⟨x, _, rfl⟩ := mem_image.mp hy
      exact ⟨χ x, by rw [character_fiber A χ mul, ite_eq_left h, mul_comm]⟩
    let c := fun y => fiberWeight A χ y / d
    have zero : (0 : W) ∈ univ.image A := mem_image.mpr ⟨0, mem_univ _, map_zero A⟩
    have atzero : fiberWeight A χ 0 = d := by
      have e := character_fiber A χ mul 0
      rw [map_zero, ite_eq_left h, h 0 (map_zero A), one_mul] at e
      exact e
    rw [← add_sum_erase _ _ zero, atzero, size, Nat.cast_mul, Int.cast_natCast] at eqn
    refine ⟨c, mul_left_cancel₀ hd' ?_⟩
    rw [mul_sum]
    have lift (y : W) (hy : y ∈ (univ.image A).erase 0) :
        (d : ℚ) * ((c y : ℚ) * v y) = (fiberWeight A χ y : ℚ) * v y := by
      obtain ⟨z, hz⟩ := each y (mem_of_mem_erase hy)
      have cz : c y = z := by
        unfold c
        rw [hz, Int.mul_ediv_cancel_left _ (by exact_mod_cast hd.ne')]
      rw [hz, Int.cast_mul, Int.cast_natCast, cz, mul_assoc]
    rw [sum_congr rfl lift, Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_one]
    change (d : ℚ) * v 0 + _ = _ * d * v 0 at eqn
    rw [eq_sub_of_add_eq' eqn]
    ring
  · have vanish (y : W) (hy : y ∈ univ.image A) :
        (fiberWeight A χ y : ℚ) * v y = 0 := by
      obtain ⟨x, _, rfl⟩ := mem_image.mp hy
      rw [character_fiber A χ mul, ite_eq_right h, Int.cast_zero, zero_mul]
    rw [sum_eq_zero vanish] at eqn
    have hz := (mul_eq_zero.mp eqn.symm).resolve_left
      (show (Fintype.card V : ℚ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)
    exact ⟨fun _ => 0, by simp [hz]⟩

/-- A raw signed average clears denominators by rank. The state index can be
infinite. Only the row space and its image at each state need to be finite. -/
theorem raw_denominator {S : Type*} (rank : S → ℕ) (A : S → V →+ W)
    (χ : S → V → ℤ)
    (next : S → W → S) (v : S → ℚ)
    (base : ∀ s, rank s = 0 → v s = 1)
    (self : ∀ s, next s 0 = s)
    (mul : ∀ s x y, χ s (x + y) = χ s x * χ s y)
    (size : ∀ s, Fintype.card V = 2 ^ rank s * (univ.filter fun x => A s x = 0).card)
    (desc : ∀ s x, A s x ≠ 0 → rank (next s (A s x)) < rank s)
    (eqn : ∀ s, ∑ x, (χ s x : ℚ) * v (next s (A s x)) = (Fintype.card V : ℚ) * v s)
    (s : S) : (v s).den ∣ rankScale (rank s) := by
  have aux (t : S) := divide_fibers (A t) (χ t) (fun y => v (next t y)) (rank t)
    (mul t) (size t) (by rw [self]; exact eqn t)
  choose c hc using aux
  refine rank_denominator rank (fun t => (univ.image (A t)).erase 0) next c v base ?_ ?_ s
  · intro t y hy
    obtain ⟨hn, hi⟩ := mem_erase.mp hy
    obtain ⟨x, _, rfl⟩ := mem_image.mp hi
    exact desc t x hn
  · intro t _
    simpa only [self] using hc t

end GramLimit
