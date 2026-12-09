/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib

/-!
# Closed forms of two-qubit quantum energy teleportation

Convention: Hotta's minimal model with real couplings `h` and `k` and `r = √(h^2 + k^2)`. The
Hamiltonian is `H = -h (Z ⊗ I + I ⊗ Z) + 2 k X ⊗ X + (2 h^2 / r + 2 k^2 / r) I`, written in the
basis `|00⟩, |01⟩, |10⟩, |11⟩` with `Z |0⟩ = |0⟩`. Alice measures `X_A` and injects `E_A = h^2 / r`;
Bob's local energy falls by at most `E_B = √(h^2 + 4 k^2) - (h^2 + 2 k^2) / r`; when Alice's
reported bit flips with probability `q`, Bob's optimum is `E_B(q) = √(C^2 + (1 - 2 q)^2 A^2) - C`
with `C = (h^2 + 2 k^2) / r` and `A = h k / r`. These are the closed forms of
`scripts/qet_two_qubit_reference.py` in gororoba-quantum.

Scope: identities, signs and orderings of the closed forms, and the ground energy of the 4 × 4
Hamiltonian. The derivation of `E_A`, `E_B` and `E_B(q)` from the measurement and Bob's rotation is
not formalized here; the values are dimensionless spin-model energies.

Key theorems:

* `key_identity`: `(h^2 + 2 k^2)^2 + h^2 k^2 = (h^2 + k^2)(h^2 + 4 k^2)`.
* `injected_pos`, `bobDrop_pos` and `bobDrop_lt_injected`: `0 < E_A`, `0 < E_B` and `E_B < E_A`.
* `four_mul_bobDrop_lt_injected` and `bobDrop_mul_lt_injected`: `4 E_B < E_A`, and
  `(4 k^2 + 2 h^2) E_B < k^2 E_A` for `k ≠ 0`.
* `bobDrop_eq_rationalized`: `E_B = h^2 k^2 / (r (r √(h^2 + 4 k^2) + h^2 + 2 k^2))`.
* `noisyDrop_half`, `noisyDrop_zero`, `noisyDrop_le` and `noisyDrop_symm`: `E_B(1/2) = 0`,
  `E_B(0) = E_B`, `E_B(q) ≤ E_B` on `[0, 1]`, and `E_B(q) = E_B(1 - q)`.
* `hamiltonian_mulVec_groundVec`, `groundVec_ne_zero` and `hamiltonian_posSemidef`:
  `H (k, 0, 0, h - r) = 0` with the vector nonzero for `k ≠ 0`, and `H` is positive semidefinite
  at every real `h` and `k`, so its ground energy is `0`.
* `bobHamiltonian`: Bob's local Hamiltonian `H_B + V`, the operator whose energy falls by `E_B`.
-/

@[expose] public section

namespace QuantumEnergy

open Matrix

/-- `r = √(h^2 + k^2)`. -/
noncomputable def coupR (h k : ℝ) : ℝ :=
  Real.sqrt (h ^ 2 + k ^ 2)

/-- Energy that Alice's `X_A` measurement injects on average, `E_A = h^2 / r`. It is the
`"injected"` value of `protocol` of gororoba-quantum `scripts/qet_two_qubit_reference.py`,
compared by `ci/compare_qet_closed_forms.sh`. -/
noncomputable def injected (h k : ℝ) : ℝ :=
  h ^ 2 / coupR h k

/-- Bob's maximal local energy drop `E_B = √(h^2 + 4 k^2) - (h^2 + 2 k^2) / r`. It is the
`"extracted"` value of `protocol` of gororoba-quantum `scripts/qet_two_qubit_reference.py`,
compared by `ci/compare_qet_closed_forms.sh`. -/
noncomputable def bobDrop (h k : ℝ) : ℝ :=
  Real.sqrt (h ^ 2 + 4 * k ^ 2) - (h ^ 2 + 2 * k ^ 2) / coupR h k

/-- Bob's optimal drop when the reported bit flips with probability `q`,
`E_B(q) = √(C^2 + (1 - 2 q)^2 A^2) - C` with `C = (h^2 + 2 k^2) / r` and `A = h k / r`. It is the
`"extracted"` value of `protocol` with `flip = q` of gororoba-quantum
`scripts/qet_two_qubit_reference.py`, compared by `ci/compare_qet_closed_forms.sh`. -/
noncomputable def noisyDrop (h k q : ℝ) : ℝ :=
  Real.sqrt (((h ^ 2 + 2 * k ^ 2) / coupR h k) ^ 2 + (1 - 2 * q) ^ 2 * (h * k / coupR h k) ^ 2) -
    (h ^ 2 + 2 * k ^ 2) / coupR h k

theorem key_identity (h k : ℝ) :
    (h ^ 2 + 2 * k ^ 2) ^ 2 + h ^ 2 * k ^ 2 = (h ^ 2 + k ^ 2) * (h ^ 2 + 4 * k ^ 2) := by
  ring

theorem coupR_sq (h k : ℝ) : coupR h k ^ 2 = h ^ 2 + k ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem coupR_pos {h : ℝ} (k : ℝ) (hh : h ≠ 0) : 0 < coupR h k :=
  Real.sqrt_pos.2 (by positivity)

theorem injected_pos {h : ℝ} (k : ℝ) (hh : h ≠ 0) : 0 < injected h k :=
  div_pos (by positivity) (coupR_pos k hh)

theorem bobDrop_pos {h k : ℝ} (hh : h ≠ 0) (hk : k ≠ 0) : 0 < bobDrop h k := by
  have hr := coupR_pos k hh
  unfold bobDrop
  rw [sub_pos, div_lt_iff₀ hr, coupR,
    ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ h ^ 2 + 4 * k ^ 2),
    Real.lt_sqrt (by positivity)]
  have hpos : 0 < h ^ 2 * k ^ 2 := by positivity
  nlinarith [key_identity h k]

theorem bobDrop_lt_injected {h : ℝ} (k : ℝ) (hh : h ≠ 0) : bobDrop h k < injected h k := by
  have hr := coupR_pos k hh
  have hr2 := coupR_sq h k
  have hsum : injected h k + (h ^ 2 + 2 * k ^ 2) / coupR h k = 2 * coupR h k := by
    unfold injected
    field_simp
    linear_combination -2 * hr2
  have hlt : Real.sqrt (h ^ 2 + 4 * k ^ 2) < 2 * coupR h k := by
    rw [Real.sqrt_lt' (by positivity)]
    have : 0 < h ^ 2 := by positivity
    nlinarith
  unfold bobDrop
  linarith

theorem bobDrop_eq_rationalized {h : ℝ} (k : ℝ) (hh : h ≠ 0) :
    bobDrop h k = h ^ 2 * k ^ 2 /
      (coupR h k * (coupR h k * Real.sqrt (h ^ 2 + 4 * k ^ 2) + h ^ 2 + 2 * k ^ 2)) := by
  have hr := coupR_pos k hh
  have hr2 := coupR_sq h k
  have hs2 : Real.sqrt (h ^ 2 + 4 * k ^ 2) ^ 2 = h ^ 2 + 4 * k ^ 2 := Real.sq_sqrt (by positivity)
  have hs : 0 ≤ Real.sqrt (h ^ 2 + 4 * k ^ 2) := Real.sqrt_nonneg _
  have hden : 0 < coupR h k * Real.sqrt (h ^ 2 + 4 * k ^ 2) + h ^ 2 + 2 * k ^ 2 := by positivity
  unfold bobDrop
  rw [eq_div_iff (by positivity)]
  field_simp
  linear_combination coupR h k ^ 2 * hs2 + (h ^ 2 + 4 * k ^ 2) * hr2

/-- Bob recovers less than a quarter of the injected energy: `4 E_B < E_A`. -/
theorem four_mul_bobDrop_lt_injected {h : ℝ} (k : ℝ) (hh : h ≠ 0) :
    4 * bobDrop h k < injected h k := by
  have hr := coupR_pos k hh
  have hr2 := coupR_sq h k
  have hs2 : Real.sqrt (h ^ 2 + 4 * k ^ 2) ^ 2 = h ^ 2 + 4 * k ^ 2 := Real.sq_sqrt (by positivity)
  have hs : 0 ≤ Real.sqrt (h ^ 2 + 4 * k ^ 2) := Real.sqrt_nonneg _
  have hh2 : 0 < h ^ 2 := by positivity
  have hrs : 2 * k ^ 2 < coupR h k * Real.sqrt (h ^ 2 + 4 * k ^ 2) := by
    have hsq : (2 * k ^ 2) ^ 2 < (coupR h k * Real.sqrt (h ^ 2 + 4 * k ^ 2)) ^ 2 := by
      have e : (coupR h k * Real.sqrt (h ^ 2 + 4 * k ^ 2)) ^ 2 =
          (h ^ 2 + k ^ 2) * (h ^ 2 + 4 * k ^ 2) := by rw [mul_pow, hr2, hs2]
      rw [e]
      nlinarith [mul_pos hh2 hh2, mul_nonneg hh2.le (sq_nonneg k)]
    exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hr.le hs) hsq
  have hD : 0 < coupR h k * Real.sqrt (h ^ 2 + 4 * k ^ 2) + h ^ 2 + 2 * k ^ 2 := by
    linarith [mul_nonneg hr.le hs, sq_nonneg k]
  rw [bobDrop_eq_rationalized k hh]
  unfold injected
  rw [← mul_div_assoc, div_lt_div_iff₀ (mul_pos hr hD) hr]
  nlinarith [mul_pos (mul_pos hh2 hr) (by linarith :
    0 < coupR h k * Real.sqrt (h ^ 2 + 4 * k ^ 2) + h ^ 2 + 2 * k ^ 2 - 4 * k ^ 2)]

/-- Bob's share of the injected energy obeys `(4 k^2 + 2 h^2) E_B < k^2 E_A` for `h ≠ 0` and
`k ≠ 0`; since `k^2 / (4 k^2 + 2 h^2) < 1 / 4`, this sharpens `four_mul_bobDrop_lt_injected`. -/
theorem bobDrop_mul_lt_injected {h k : ℝ} (hh : h ≠ 0) (hk : k ≠ 0) :
    (4 * k ^ 2 + 2 * h ^ 2) * bobDrop h k < k ^ 2 * injected h k := by
  have hr := coupR_pos k hh
  have hr2 := coupR_sq h k
  have hs2 : Real.sqrt (h ^ 2 + 4 * k ^ 2) ^ 2 = h ^ 2 + 4 * k ^ 2 := Real.sq_sqrt (by positivity)
  have hs : 0 ≤ Real.sqrt (h ^ 2 + 4 * k ^ 2) := Real.sqrt_nonneg _
  have hh2 : 0 < h ^ 2 := by positivity
  have hk2 : 0 < k ^ 2 := by positivity
  have hrs : h ^ 2 + 2 * k ^ 2 < coupR h k * Real.sqrt (h ^ 2 + 4 * k ^ 2) := by
    have hsq : (h ^ 2 + 2 * k ^ 2) ^ 2 < (coupR h k * Real.sqrt (h ^ 2 + 4 * k ^ 2)) ^ 2 := by
      rw [mul_pow, hr2, hs2]
      nlinarith [mul_pos hh2 hk2]
    exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hr.le hs) hsq
  have hD : 0 < coupR h k * Real.sqrt (h ^ 2 + 4 * k ^ 2) + h ^ 2 + 2 * k ^ 2 := by
    linarith [mul_nonneg hr.le hs, sq_nonneg k]
  rw [bobDrop_eq_rationalized k hh]
  unfold injected
  rw [mul_div_assoc', mul_div_assoc', div_lt_div_iff₀ (mul_pos hr hD) hr]
  nlinarith [mul_pos (mul_pos (mul_pos hh2 hk2) hr) (sub_pos.2 hrs)]

theorem noisyDrop_half {h : ℝ} (k : ℝ) (hh : h ≠ 0) : noisyDrop h k (1 / 2) = 0 := by
  have hC : 0 ≤ (h ^ 2 + 2 * k ^ 2) / coupR h k := div_nonneg (by positivity) (coupR_pos k hh).le
  unfold noisyDrop
  norm_num [Real.sqrt_sq hC]

theorem noisyDrop_zero {h : ℝ} (k : ℝ) (hh : h ≠ 0) : noisyDrop h k 0 = bobDrop h k := by
  have hr := coupR_pos k hh
  have hr2 := coupR_sq h k
  have hsum : ((h ^ 2 + 2 * k ^ 2) / coupR h k) ^ 2 + (1 - 2 * 0) ^ 2 * (h * k / coupR h k) ^ 2 =
      h ^ 2 + 4 * k ^ 2 := by
    field_simp
    rw [hr2]
    ring
  unfold noisyDrop bobDrop
  rw [hsum]

theorem noisyDrop_le {h : ℝ} (k : ℝ) {q : ℝ} (hh : h ≠ 0) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    noisyDrop h k q ≤ bobDrop h k := by
  rw [← noisyDrop_zero k hh]
  unfold noisyDrop
  have hq : (1 - 2 * q) ^ 2 ≤ (1 - 2 * 0) ^ 2 := by nlinarith
  have hA : 0 ≤ (h * k / coupR h k) ^ 2 := sq_nonneg _
  have := Real.sqrt_le_sqrt (by linarith [mul_le_mul_of_nonneg_right hq hA] :
    ((h ^ 2 + 2 * k ^ 2) / coupR h k) ^ 2 + (1 - 2 * q) ^ 2 * (h * k / coupR h k) ^ 2 ≤
      ((h ^ 2 + 2 * k ^ 2) / coupR h k) ^ 2 + (1 - 2 * 0) ^ 2 * (h * k / coupR h k) ^ 2)
  linarith

theorem noisyDrop_symm (h k q : ℝ) : noisyDrop h k q = noisyDrop h k (1 - q) := by
  unfold noisyDrop
  rw [show (1 - 2 * (1 - q)) ^ 2 = (1 - 2 * q) ^ 2 by ring]

/-- Ground-energy offset `2 h^2 / r + 2 k^2 / r` of the Hamiltonian. -/
noncomputable def hamConst (h k : ℝ) : ℝ :=
  2 * h ^ 2 / coupR h k + 2 * k ^ 2 / coupR h k

/-- `H = -h (Z ⊗ I + I ⊗ Z) + 2 k X ⊗ X + (2 h^2 / r + 2 k^2 / r) I` in the basis
`|00⟩, |01⟩, |10⟩, |11⟩`: `Z ⊗ I + I ⊗ Z` is `diag(2, 0, 0, -2)` and `X ⊗ X` is the
anti-diagonal permutation matrix. It is the first matrix `hamiltonians` of gororoba-quantum
`scripts/qet_two_qubit_reference.py` returns, compared entrywise by
`ci/compare_qet_closed_forms.sh`. -/
noncomputable def hamiltonian (h k : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-2 * h + hamConst h k, 0, 0, 2 * k;
    0, hamConst h k, 2 * k, 0;
    0, 2 * k, hamConst h k, 0;
    2 * k, 0, 0, 2 * h + hamConst h k]

/-- Bob's local Hamiltonian `H_B + V = -h (I ⊗ Z) + 2 k X ⊗ X + ((h^2 + 2 k^2) / r) I` in the basis
`|00⟩, |01⟩, |10⟩, |11⟩`, with Bob's qubit the second factor: `I ⊗ Z` is `diag(1, -1, 1, -1)`, so
the diagonal entries at `|01⟩` and `|10⟩` differ by `2 h` and fix the order of the two middle
basis vectors, which `hamiltonian` leaves symmetric. It is the second matrix `hamiltonians` of
gororoba-quantum `scripts/qet_two_qubit_reference.py` returns, compared entrywise by
`ci/compare_qet_closed_forms.sh`. -/
noncomputable def bobHamiltonian (h k : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-h + (h ^ 2 + 2 * k ^ 2) / coupR h k, 0, 0, 2 * k;
    0, h + (h ^ 2 + 2 * k ^ 2) / coupR h k, 2 * k, 0;
    0, 2 * k, -h + (h ^ 2 + 2 * k ^ 2) / coupR h k, 0;
    2 * k, 0, 0, h + (h ^ 2 + 2 * k ^ 2) / coupR h k]

/-- A ground state of `hamiltonian`, unnormalized: `k |00⟩ + (h - r) |11⟩`. -/
noncomputable def groundVec (h k : ℝ) : Fin 4 → ℝ :=
  ![k, 0, 0, h - coupR h k]

/-- `hamConst h k = 2 r` at every `h` and `k`; at `h = k = 0` both sides are `0`. -/
theorem hamConst_eq (h k : ℝ) : hamConst h k = 2 * coupR h k := by
  have e : hamConst h k = 2 * (coupR h k * coupR h k) / coupR h k := by
    unfold hamConst
    rw [← pow_two, coupR_sq]
    ring
  rw [e, mul_div_assoc, mul_self_div_self]

theorem groundVec_ne_zero (h : ℝ) {k : ℝ} (hk : k ≠ 0) : groundVec h k ≠ 0 := fun hv =>
  hk (by simpa [groundVec] using congrFun hv 0)

theorem hamiltonian_mulVec_groundVec (h k : ℝ) : hamiltonian h k *ᵥ groundVec h k = 0 := by
  have hr2 := coupR_sq h k
  have hK := hamConst_eq h k
  funext i
  fin_cases i
  · simp only [mulVec, dotProduct, hamiltonian, neg_mul, hK, Fin.zero_eta, Fin.isValue,
      of_apply, cons_val', cons_val_fin_one, cons_val_zero, groundVec,
      Fin.sum_univ_four, cons_val_one, mul_zero, add_zero, cons_val, Pi.zero_apply]
    ring
  · simp only [mulVec, dotProduct, hamiltonian, neg_mul, hK, Fin.mk_one, Fin.isValue,
      of_apply, cons_val', cons_val_fin_one, cons_val_one, cons_val_zero, groundVec,
      Fin.sum_univ_four, zero_mul, mul_zero, add_zero, cons_val, Pi.zero_apply]
  · simp only [mulVec, dotProduct, hamiltonian, neg_mul, hK, Fin.reduceFinMk, of_apply,
      Fin.isValue, cons_val', cons_val_fin_one, cons_val, cons_val_one, cons_val_zero,
      groundVec, Fin.sum_univ_four, zero_mul, mul_zero, add_zero, Pi.zero_apply]
  · simp only [mulVec, dotProduct, hamiltonian, neg_mul, hK, Fin.reduceFinMk, of_apply,
      Fin.isValue, cons_val', cons_val_fin_one, cons_val, cons_val_one, groundVec,
      Fin.sum_univ_four, cons_val_zero, mul_zero, add_zero, Pi.zero_apply]
    linear_combination -2 * hr2

theorem hamiltonian_posSemidef (h k : ℝ) : (hamiltonian h k).PosSemidef := by
  have hr0 : 0 ≤ coupR h k := Real.sqrt_nonneg _
  have hr2 := coupR_sq h k
  have hK := hamConst_eq h k
  have hk : -coupR h k ≤ k ∧ k ≤ coupR h k :=
    abs_le.1 (Real.abs_le_sqrt (by nlinarith [sq_nonneg h] : k ^ 2 ≤ h ^ 2 + k ^ 2))
  have hh : -coupR h k ≤ h ∧ h ≤ coupR h k :=
    abs_le.1 (Real.abs_le_sqrt (by nlinarith [sq_nonneg k] : h ^ 2 ≤ h ^ 2 + k ^ 2))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [hamiltonian]
  · intro x
    have hQ1 : 0 ≤ (2 * coupR h k - 2 * h) * x 0 ^ 2 + 4 * k * x 0 * x 3 +
        (2 * coupR h k + 2 * h) * x 3 ^ 2 := by
      have e : 2 * coupR h k * ((2 * coupR h k - 2 * h) * x 0 ^ 2 + 4 * k * x 0 * x 3 +
          (2 * coupR h k + 2 * h) * x 3 ^ 2) =
          2 * ((coupR h k + h) * x 3 + k * x 0) ^ 2 +
            2 * ((coupR h k - h) * x 0 + k * x 3) ^ 2 := by
        linear_combination (2 * x 0 ^ 2 + 2 * x 3 ^ 2) * hr2
      rcases hr0.lt_or_eq with hpos | hzero
      · exact (mul_nonneg_iff_of_pos_left (by linarith : (0 : ℝ) < 2 * coupR h k)).1
          (e ▸ by positivity)
      · have h0 : h = 0 := by linarith [hh.1, hh.2]
        have k0 : k = 0 := by linarith [hk.1, hk.2]
        rw [← hzero, h0, k0]
        norm_num
    have hQ2 := mul_nonneg (by linarith : 0 ≤ coupR h k + k) (sq_nonneg (x 1 + x 2))
    have hQ3 := mul_nonneg (by linarith : 0 ≤ coupR h k - k) (sq_nonneg (x 1 - x 2))
    simp only [dotProduct, Pi.star_apply, star_trivial, Matrix.mulVec, hamiltonian, neg_mul,
      hK, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_four,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul,
      add_zero, zero_add, ge_iff_le]
    nlinarith [hQ1, hQ2, hQ3]

end QuantumEnergy
