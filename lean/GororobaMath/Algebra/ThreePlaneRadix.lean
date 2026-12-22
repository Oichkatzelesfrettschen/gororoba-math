/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Algebra.ThreePlaneDigits

/-!
# Balanced digits of radix B

`ThreePlane.split` of `ThreePlaneDigits` writes a balanced residue `v` as `128 h + l` with the
third digit `s = h + l`. `splitRadix B` is the same split with the radix `B` in place of 128. For
every radix `B ≥ 2` and modulus `p ≥ 2`, the three digits of all balanced residues of `p` lie in
`[-(B-1), B-1]` exactly when `p ≤ 2 B (B-1) + 1` (`digits_abs_iff`). Above that modulus the
residue `B (B-1) + 1` has `h = B` (`splitRadix_witness`). `int8_iff_of_digits_iff` recovers the
statement of `ThreePlane.int8_iff` as the instance `B = 128`.
-/

@[expose] public section

namespace ThreePlane

/-- The digits (h, l, s) of radix `B`: `split` with `B` in place of 128. -/
def splitRadix (B v : ℤ) : ℤ × ℤ × ℤ :=
  let q₀ := if 0 ≤ v then v.tdiv B else -((B - 1 - v).tdiv B)
  let r₀ := v - B * q₀
  if q₀ + r₀ > B - 1 then (q₀ + 1, r₀ - B, (q₀ + 1) + (r₀ - B)) else (q₀, r₀, q₀ + r₀)

/-- The split of radix 128 is `split`. -/
theorem splitRadix_128 : splitRadix 128 = split := by
  funext v
  rfl

/-- The truncating quotient of radix `B` is floor division by `B`. -/
theorem quotient_radix_eq_floor {B : ℤ} (hB : 0 < B) (v : ℤ) :
    (if 0 ≤ v then v.tdiv B else -((B - 1 - v).tdiv B)) = v / B := by
  split_ifs with hv
  · exact Int.tdiv_eq_ediv_of_nonneg hv
  · have r1 := Int.emod_nonneg v hB.ne'
    have r2 := Int.emod_lt_of_pos v hB
    have h : B - 1 - v = (B - 1 - v % B) + B * (-(v / B)) := by
      have e := Int.emod_def v B
      linear_combination e
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega), h, Int.add_mul_ediv_left _ _ hB.ne',
      Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    ring

/-- The digits of radix `B` in terms of floor quotient and remainder. -/
theorem splitRadix_eq {B : ℤ} (hB : 0 < B) (v : ℤ) : splitRadix B v =
    if v / B + v % B > B - 1 then (v / B + 1, v % B - B, (v / B + 1) + (v % B - B))
    else (v / B, v % B, v / B + v % B) := by
  have hr : v - B * (v / B) = v % B := (Int.emod_def v B).symm
  unfold splitRadix
  dsimp only
  rw [quotient_radix_eq_floor hB, hr]

/-- On [-B (B-1), B (B-1)] every digit of radix `B` has magnitude at most `B - 1`. -/
theorem splitRadix_bound {B v : ℤ} (hB : 0 < B) (hv : |v| ≤ B * (B - 1)) :
    |(splitRadix B v).1| ≤ B - 1 ∧ |(splitRadix B v).2.1| ≤ B - 1 ∧
      |(splitRadix B v).2.2| ≤ B - 1 := by
  rw [abs_le] at hv
  have r1 := Int.emod_nonneg v hB.ne'
  have r2 := Int.emod_lt_of_pos v hB
  have hvq : v = B * (v / B) + v % B := by
    have e := Int.emod_def v B
    linear_combination -e
  have q_le : v / B ≤ B - 1 :=
    le_of_mul_le_mul_left (show B * (v / B) ≤ B * (B - 1) by omega) hB
  have le_q : -(B - 1) < v / B + 1 := by
    have e1 : B * (-(B - 1)) = -(B * (B - 1)) := by ring
    have e2 : B * (v / B + 1) = B * (v / B) + B := by ring
    exact lt_of_mul_lt_mul_left (show B * (-(B - 1)) < B * (v / B + 1) by omega) hB.le
  have r_top : v / B = B - 1 → v % B = 0 := by
    intro h
    rw [h] at hvq
    omega
  rw [splitRadix_eq hB]
  generalize v / B = q at q_le le_q r_top ⊢
  generalize v % B = r at r1 r2 r_top ⊢
  split_ifs <;> (try dsimp only) <;> simp only [abs_le] <;>
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega

/-- The residue `B (B-1) + 1` has the digit `h = B`. -/
theorem splitRadix_witness {B : ℤ} (hB : 2 ≤ B) :
    splitRadix B (B * (B - 1) + 1) = (B, 1 - B, 1) := by
  have hB0 : 0 < B := by omega
  have hq : (B * (B - 1) + 1) / B = B - 1 := by
    rw [add_comm, Int.add_mul_ediv_left _ _ hB0.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega),
      zero_add]
  have hr : (B * (B - 1) + 1) % B = 1 := by
    rw [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [splitRadix_eq hB0, hq, hr, ite_eq_left (by omega)]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> omega

/-- Balancing a residue of a modulus 2 ≤ p ≤ 2 B (B-1) + 1 lands in [-B (B-1), B (B-1)]. -/
theorem balance_abs_le_radix {B p v : ℤ} (hp : 2 ≤ p) (hp' : p ≤ 2 * B * (B - 1) + 1)
    (hv : 0 ≤ v) (hvp : v < p) : |balance p v| ≤ B * (B - 1) := by
  have e : 2 * B * (B - 1) = 2 * (B * (B - 1)) := by ring
  rw [e] at hp'
  have h2 : p.tdiv 2 = p / 2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  unfold balance
  rw [h2, abs_le]
  split_ifs <;> constructor <;> omega

/-- For a radix `B ≥ 2`, a modulus `p ≥ 2` and any lower end `-c ≤ -(B-1)`, every residue of `p` has
all three digits in [-c, B-1] exactly when `p ≤ 2 B (B-1) + 1`. -/
theorem digits_iff {B p c : ℤ} (hB : 2 ≤ B) (hp : 2 ≤ p) (hc : B - 1 ≤ c) :
    (∀ v, 0 ≤ v → v < p →
      (-c ≤ (splitRadix B (balance p v)).1 ∧ (splitRadix B (balance p v)).1 ≤ B - 1) ∧
      (-c ≤ (splitRadix B (balance p v)).2.1 ∧ (splitRadix B (balance p v)).2.1 ≤ B - 1) ∧
      (-c ≤ (splitRadix B (balance p v)).2.2 ∧ (splitRadix B (balance p v)).2.2 ≤ B - 1)) ↔
      p ≤ 2 * B * (B - 1) + 1 := by
  have hB0 : 0 < B := by omega
  constructor
  · intro hall
    by_contra hcon
    have e : 2 * B * (B - 1) = 2 * (B * (B - 1)) := by ring
    rw [e] at hcon
    have hN : 0 ≤ B * (B - 1) := mul_nonneg hB0.le (by omega)
    have hb : balance p (B * (B - 1) + 1) = B * (B - 1) + 1 := by
      have h2 : p.tdiv 2 = p / 2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
      unfold balance
      rw [h2, ite_eq_right (by omega)]
    have h := (hall (B * (B - 1) + 1) (by omega) (by omega)).1.2
    rw [hb, splitRadix_witness hB] at h
    dsimp only at h
    omega
  · intro hp' v hv hvp
    obtain ⟨h1, h2, h3⟩ := splitRadix_bound hB0 (balance_abs_le_radix hp hp' hv hvp)
    rw [abs_le] at h1 h2 h3
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega

/-- Every residue of `p` has all three digits of magnitude at most `B - 1` exactly when
`p ≤ 2 B (B-1) + 1`. -/
theorem digits_abs_iff {B p : ℤ} (hB : 2 ≤ B) (hp : 2 ≤ p) :
    (∀ v, 0 ≤ v → v < p →
      |(splitRadix B (balance p v)).1| ≤ B - 1 ∧ |(splitRadix B (balance p v)).2.1| ≤ B - 1 ∧
      |(splitRadix B (balance p v)).2.2| ≤ B - 1) ↔ p ≤ 2 * B * (B - 1) + 1 := by
  simpa only [abs_le] using digits_iff hB hp (le_refl (B - 1))

/-- The statement of `int8_iff`, obtained as the instance `B = 128` of `digits_iff`. -/
theorem int8_iff_of_digits_iff {p : ℤ} (hp : 2 ≤ p) :
    (∀ v, 0 ≤ v → v < p → InInt8 (split (balance p v)).1 ∧ InInt8 (split (balance p v)).2.1 ∧
      InInt8 (split (balance p v)).2.2) ↔ p ≤ 32513 := by
  have h := digits_iff (B := 128) (p := p) (c := 128) (by norm_num) hp (by norm_num)
  have e : (2 : ℤ) * 128 * (128 - 1) + 1 = 32513 := by norm_num
  have e' : (128 : ℤ) - 1 = 127 := by norm_num
  rw [splitRadix_128, e, e'] at h
  exact h

end ThreePlane
