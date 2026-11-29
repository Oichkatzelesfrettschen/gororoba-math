/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib

/-!
# Dyadic rationals as the surreal_algebra coefficient type

`SurrealDyadic` of `crates/surreal_algebra/src/dyadic.rs` in gororoba-open stores a dyadic
rational as a numerator `num` and a shift `shift`, with value `num / 2 ^ shift`. This file models
that type over the unbounded integers: the Rust fields are `i128` and `u32`, and the model
agrees with the Rust code on every input whose intermediate numerators stay inside `i128`.

## Rust functions mirrored

* `SurrealDyadic::new` and `SurrealDyadic::normalize`: `Dyadic.normalize`, which halves an even
  numerator while the shift is positive.
* `SurrealDyadic::align`: `Dyadic.align`.
* `Add::add`, `Sub::sub`, `Mul::mul` and `Neg::neg` of `SurrealDyadic`: `Dyadic.add`,
  `Dyadic.sub`, `Dyadic.mul` and `Dyadic.neg`.
* `SurrealDyadic::zero`, `one` and `from_int`: `Dyadic.zero`, `Dyadic.one`, `Dyadic.ofInt`.

`to_f64`, `birthday` and `Display` carry no coefficient arithmetic and are not modeled.
`ci/compare_surreal_coefficients.sh` runs this model and the Rust type on the same inputs.

## Main results

* `Dyadic.value_normalize`: normalization preserves the value `num / 2 ^ shift` in `ℚ`.
* `Dyadic.value_add`, `value_sub`, `value_mul`, `value_neg`: each operation computes the
  corresponding operation of `ℚ` on the values.
* `Dyadic.IsNormalized` with `normalize_isNormalized`, `add_isNormalized`, `mul_isNormalized`
  and `neg_isNormalized`: the operations return normalized pairs.
* `Dyadic.eq_of_value_eq`: two normalized pairs with equal value are equal, so the derived
  `PartialEq` of the Rust type agrees with equality in `ℚ` on its normalized values.
-/

@[expose] public section

namespace Surreal

/-- A dyadic rational `num / 2 ^ shift` (`SurrealDyadic` of dyadic.rs). -/
structure Dyadic where
  /-- Numerator. -/
  num : ℤ
  /-- Shift: the value is `num / 2 ^ shift`. -/
  shift : ℕ
  deriving DecidableEq, Repr

namespace Dyadic

/-- The value in `ℚ`. -/
def value (d : Dyadic) : ℚ := (d.num : ℚ) / 2 ^ d.shift

/-- `normalize` of dyadic.rs: halve an even numerator while the shift is positive. -/
def normalize : ℤ → ℕ → Dyadic
  | n, 0 => ⟨n, 0⟩
  | n, s + 1 => if n % 2 = 0 then normalize (n / 2) s else ⟨n, s + 1⟩

/-- `SurrealDyadic::new`. -/
def new (n : ℤ) (s : ℕ) : Dyadic := normalize n s

/-- `SurrealDyadic::from_int`. -/
def ofInt (n : ℤ) : Dyadic := ⟨n, 0⟩

/-- `SurrealDyadic::zero`. -/
def zero : Dyadic := ⟨0, 0⟩

/-- `SurrealDyadic::one`. -/
def one : Dyadic := ⟨1, 0⟩

/-- `SurrealDyadic::align`: both numerators over the larger shift, as `(a, b, shift)`. -/
def align (a b : Dyadic) : ℤ × ℤ × ℕ :=
  if b.shift ≤ a.shift then (a.num, b.num * 2 ^ (a.shift - b.shift), a.shift)
  else (a.num * 2 ^ (b.shift - a.shift), b.num, b.shift)

/-- `Add::add`. -/
def add (a b : Dyadic) : Dyadic :=
  let t := align a b
  new (t.1 + t.2.1) t.2.2

/-- `Sub::sub`. -/
def sub (a b : Dyadic) : Dyadic :=
  let t := align a b
  new (t.1 - t.2.1) t.2.2

/-- `Mul::mul`. -/
def mul (a b : Dyadic) : Dyadic := new (a.num * b.num) (a.shift + b.shift)

/-- `Neg::neg`. -/
def neg (a : Dyadic) : Dyadic := ⟨-a.num, a.shift⟩

/-- Normalization preserves the value. -/
theorem value_normalize (n : ℤ) (s : ℕ) : (normalize n s).value = (n : ℚ) / 2 ^ s := by
  induction s generalizing n with
  | zero => simp only [normalize, value, pow_zero, div_one]
  | succ s ih =>
    simp only [normalize]
    split_ifs with h
    · rw [ih]
      obtain ⟨k, hk⟩ : (2 : ℤ) ∣ n := Int.dvd_of_emod_eq_zero h
      have hk2 : n / 2 = k := by omega
      rw [hk2, hk, pow_succ]
      push_cast
      field_simp
    · rfl

theorem value_new (n : ℤ) (s : ℕ) : (new n s).value = (n : ℚ) / 2 ^ s := value_normalize n s

theorem value_align (a b : Dyadic) :
    (a.value = ((align a b).1 : ℚ) / 2 ^ (align a b).2.2) ∧
    (b.value = ((align a b).2.1 : ℚ) / 2 ^ (align a b).2.2) := by
  unfold align value
  split_ifs with h
  · obtain ⟨d, hd⟩ : ∃ d, a.shift = b.shift + d := ⟨a.shift - b.shift, by omega⟩
    have hs : a.shift - b.shift = d := by omega
    rw [hs, hd]
    refine ⟨rfl, ?_⟩
    push_cast
    rw [pow_add]
    field_simp
  · obtain ⟨d, hd⟩ : ∃ d, b.shift = a.shift + d := ⟨b.shift - a.shift, by omega⟩
    have hs : b.shift - a.shift = d := by omega
    rw [hs, hd]
    refine ⟨?_, rfl⟩
    push_cast
    rw [pow_add]
    field_simp

/-- Addition computes the sum of the values. -/
theorem value_add (a b : Dyadic) : (add a b).value = a.value + b.value := by
  obtain ⟨ha, hb⟩ := value_align a b
  unfold add
  rw [value_new, ha, hb]
  push_cast
  ring

/-- Subtraction computes the difference of the values. -/
theorem value_sub (a b : Dyadic) : (sub a b).value = a.value - b.value := by
  obtain ⟨ha, hb⟩ := value_align a b
  unfold sub
  rw [value_new, ha, hb]
  push_cast
  ring

/-- Multiplication computes the product of the values. -/
theorem value_mul (a b : Dyadic) : (mul a b).value = a.value * b.value := by
  unfold mul
  rw [value_new]
  unfold value
  push_cast
  rw [pow_add]
  field_simp

/-- Negation computes the negative of the value. -/
theorem value_neg (a : Dyadic) : (neg a).value = -a.value := by
  unfold neg value
  push_cast
  ring

/-- The normal form of dyadic.rs: shift zero, or an odd numerator. -/
def IsNormalized (d : Dyadic) : Prop := d.shift = 0 ∨ d.num % 2 ≠ 0

theorem normalize_isNormalized (n : ℤ) (s : ℕ) : (normalize n s).IsNormalized := by
  induction s generalizing n with
  | zero => exact Or.inl rfl
  | succ s ih =>
    simp only [normalize]
    split_ifs with h
    · exact ih (n / 2)
    · exact Or.inr h

theorem add_isNormalized (a b : Dyadic) : (add a b).IsNormalized := normalize_isNormalized _ _

theorem sub_isNormalized (a b : Dyadic) : (sub a b).IsNormalized := normalize_isNormalized _ _

theorem mul_isNormalized (a b : Dyadic) : (mul a b).IsNormalized := normalize_isNormalized _ _

theorem neg_isNormalized {a : Dyadic} (h : a.IsNormalized) : (neg a).IsNormalized := by
  unfold neg IsNormalized at *
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (by change (-a.num) % 2 ≠ 0; omega)

/-- If `a.shift ≤ b.shift` and both are normalized with equal value, the pairs are equal. -/
private theorem eq_of_value_eq_aux {a b : Dyadic} (ha : a.IsNormalized) (hb : b.IsNormalized)
    (hle : a.shift ≤ b.shift) (h : a.value = b.value) : a = b := by
  obtain ⟨d, hd⟩ : ∃ d, b.shift = a.shift + d := ⟨b.shift - a.shift, by omega⟩
  unfold value at h
  rw [hd, pow_add] at h
  have h2 : (a.num : ℚ) * 2 ^ d = b.num := by
    field_simp at h
    linear_combination h
  have h3 : a.num * 2 ^ d = b.num := by exact_mod_cast h2
  rcases Nat.eq_zero_or_pos d with hd0 | hd0
  · subst hd0
    simp only [pow_zero, mul_one] at h3
    cases a
    cases b
    simp only [Dyadic.mk.injEq] at *
    omega
  · exfalso
    have hev : b.num % 2 = 0 := by
      rw [← h3]
      exact Int.emod_eq_zero_of_dvd (Dvd.dvd.mul_left (dvd_pow_self 2 (by omega)) _)
    rcases hb with hb | hb
    · omega
    · exact hb hev

/-- Two normalized pairs with equal value are equal. -/
theorem eq_of_value_eq {a b : Dyadic} (ha : a.IsNormalized) (hb : b.IsNormalized)
    (h : a.value = b.value) : a = b := by
  rcases le_total a.shift b.shift with hle | hle
  · exact eq_of_value_eq_aux ha hb hle h
  · exact (eq_of_value_eq_aux hb ha hle h.symm).symm

end Dyadic

end Surreal
