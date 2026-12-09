/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib

/-!
# Closed forms of two-qubit quantum energy teleportation

Convention: Hotta's minimal model with real couplings `h` and `k` and `r = √(h^2 + k^2)`. The
Hamiltonian is `H = -h (Z ⊗ I + I ⊗ Z) + 2 k X ⊗ X + (2 h^2 / r + 2 k^2 / r) I`, written in the
basis `|00⟩, |01⟩, |10⟩, |11⟩` with `Z |0⟩ = |0⟩`. Alice measures `X_A` and injects `E_A = h^2 / r`;
Bob's local energy falls by at most `E_B = √(h^2 + 4 k^2) - (h^2 + 2 k^2) / r`; when Alice's
reported bit flips with probability `q`, Bob's optimum over the feedback rotations is
`E_B(q) = √(C^2 + (1 - 2 q)^2 A^2) - C` with `C = (h^2 + 2 k^2) / r` and `A = h k / r`.
These are the closed forms of `scripts/qet_two_qubit_reference.py` in gororoba-quantum.

Scope: identities, signs and orderings of the closed forms, the ground energy of the 4 × 4
Hamiltonian, and the derivation of `E_A` and `E_B` from Alice's projectors `aliceProj μ` and Bob's
rotation `bobRot φ = 1 ⊗ exp (-i φ Y / 2)`, which is a real matrix, so the protocol is stated over
`ℝ`; the per-branch bound on Bob's local energy extends to every complex final vector
(`bobDrop_upper_complex`), hence to every local unitary of Bob's. Energies are quadratic forms
`energy M v = v ⬝ᵥ (M *ᵥ v)` on the unnormalized ground vector `g = groundVec h k`: the reference's
branch state `P ρ P / p` with `ρ = g gᵀ / (g ⬝ᵥ g)` has energy `energy M (P g) / (P g ⬝ᵥ P g)` and
weight `p = (P g ⬝ᵥ P g) / (g ⬝ᵥ g)`, so the weighted sum over the two outcomes is
`(energy M (P₊ g) + energy M (P₋ g)) / (g ⬝ᵥ g)` and the identities are stated multiplied through by
`g ⬝ᵥ g = 2 r (r - h)`, which vanishes at `k = 0, h ≥ 0`, so the normalized forms take
`k ≠ 0 ∨ h < 0` and the axis `k = 0, h ≥ 0` uses the ground state `axisVec = |00⟩`. At
`h = 0, k ≠ 0` the ground space is two-dimensional and `groundVec` is one of its vectors; at
`h = k = 0` the Hamiltonian is zero. When the reported bit flips with probability `q`, Bob's
weighted drop at angle `θ` is `dropAtAngle ((1 - 2 q) A) C θ (g ⬝ᵥ g)`, whose maximum over the
rotation angle is `E_B(q)`; the optimum over every local operation of Bob's under flipped reports is
not stated; the values are dimensionless spin-model energies.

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
* `injected_derived` and `injected_eq_average`: the post-measurement energy summed over both
  outcomes is `E_A (g ⬝ᵥ g)`, each outcome with probability `1 / 2` (`aliceProj_dotProduct_self`).
* `bobEnergy_aliceBranch`, `bobDrop_at_angle` and `totalDrop_at_angle`: Bob's local energy of each
  branch is `0`, and rotating branch `μ` by `-μ θ` changes his local energy, and the total energy,
  by the signed decrease `(A sin θ - C (1 - cos θ)) (g ⬝ᵥ g)` with `A = h k / r` and
  `C = (h^2 + 2 k^2) / r`.
* `bobShift_posSemidef`, `bobDrop_upper`, `bobDrop_upper_sum` and `bobDrop_upper_complex`:
  `H_B + V + E_B` is positive semidefinite, so from a branch of Alice's measurement no real final
  vector `v` lowers Bob's local energy by more than `E_B (v ⬝ᵥ v)`, and no complex final vector by
  more than `E_B` times its squared norm; over both branches, real final vectors of the branches'
  norms lower it by at most `E_B (g ⬝ᵥ g)`.
* `axisVec`, `injected_derived_axis`, `bobDrop_axis` and `bobDrop_upper_axis_complex`: on the axis
  `k = 0, h ≥ 0`, where `groundVec` is zero, the ground state `|00⟩` gives `E_A = h` and `E_B = 0`.
* `dropAtAngle_arctan`, `bobDrop_attained` and `bobDrop_eq_average`: the angle
  `arctan (h k / (h^2 + 2 k^2))` attains `E_B`.
* `dropAtAngle_le` and `dropAtAngle_arctan_div`: `A sin θ - C (1 - cos θ) ≤ √(A^2 + C^2) - C`,
  attained at `arctan (A / C)` for `C > 0`.
* `noisyDrop_at_angle`, `noisyDrop_upper`, `noisyDrop_attained` and `noisyDrop_attained_energy`:
  under reports flipped with probability `q` the drop is `dropAtAngle ((1 - 2 q) A) C θ (g ⬝ᵥ g)`,
  at most `E_B(q) (g ⬝ᵥ g)`, with equality at `arctan ((1 - 2 q) h k / (h^2 + 2 k^2))`.
* `postProtocol_energy` and `postProtocol_energy_nonneg`: after the optimal rotation the total
  energy is `(E_A - E_B) (g ⬝ᵥ g) ≥ 0`.
* `oppositeDrop_at_angle`, `dropAtAngle_opposite_neg`, `oppositeDrop_lt` and
  `oppositeDrop_lt_bobDrop`: the opposite feedback `+μ θ*` raises Bob's local energy for `h k ≠ 0`,
  so it extracts less than `E_B`.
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

/-- Bob's best drop over the feedback rotations when the reported bit flips with probability `q`,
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

/-! ### Derivation of `E_A` and `E_B` from Alice's measurement and Bob's rotation -/

theorem coupR_pos_iff (h k : ℝ) : 0 < coupR h k ↔ h ≠ 0 ∨ k ≠ 0 := by
  rw [coupR, Real.sqrt_pos]
  constructor
  · intro hp
    by_contra hc
    push Not at hc
    rw [hc.1, hc.2] at hp
    norm_num at hp
  · rintro (hh | hk) <;> positivity

/-- `x / r * r = x` for every `x` that vanishes at `h = k = 0`, the only point where `r = 0`. -/
theorem div_coupR_mul_coupR {h k x : ℝ} (hx : h = 0 → k = 0 → x = 0) :
    x / coupR h k * coupR h k = x := by
  by_cases hr : coupR h k = 0
  · have hsum : h ^ 2 + k ^ 2 = 0 := by rw [← coupR_sq, hr]; ring
    have hh : h = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg h, sq_nonneg k])
    have hk : k = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg h, sq_nonneg k])
    rw [hr, hx hh hk]
    simp
  · exact div_mul_cancel₀ x hr

/-- Energy `v ⬝ᵥ (M *ᵥ v)` of an unnormalized real vector. For a unit vector `v` it is `Tr (v vᵀ
M)`, the energy of the pure state `v`. -/
noncomputable def energy (M : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ) : ℝ :=
  v ⬝ᵥ (M *ᵥ v)

/-- Alice's projector `((1 + μ X) / 2) ⊗ 1` onto outcome `μ` of her `X_A` measurement, for `μ = ±1`.
-/
noncomputable def aliceProj (μ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 / 2, 0, μ / 2, 0;
    0, 1 / 2, 0, μ / 2;
    μ / 2, 0, 1 / 2, 0;
    0, μ / 2, 0, 1 / 2]

/-- Bob's rotation `1 ⊗ exp (-i φ Y / 2)`; `exp (-i φ Y / 2) = !![cos (φ/2), -sin (φ/2); sin (φ/2),
cos (φ/2)]` is real. -/
noncomputable def bobRot (φ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.cos (φ / 2), -Real.sin (φ / 2), 0, 0;
    Real.sin (φ / 2), Real.cos (φ / 2), 0, 0;
    0, 0, Real.cos (φ / 2), -Real.sin (φ / 2);
    0, 0, Real.sin (φ / 2), Real.cos (φ / 2)]

/-- Alice's local Hamiltonian `H_A = H - (H_B + V)`. -/
noncomputable def aliceHamiltonian (h k : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  hamiltonian h k - bobHamiltonian h k

/-- Bob's energy drop at rotation angle `θ`, `a sin θ - c (1 - cos θ)`. -/
noncomputable def dropAtAngle (a c θ : ℝ) : ℝ :=
  a * Real.sin θ - c * (1 - Real.cos θ)

theorem aliceProj_mul_self {μ : ℝ} (hμ : μ ^ 2 = 1) : aliceProj μ * aliceProj μ = aliceProj μ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [aliceProj, one_div, Fin.zero_eta, Fin.isValue,
      Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val_zero,
      Fin.sum_univ_four, cons_val_one, mul_zero, add_zero, cons_val, Fin.mk_one, zero_mul,
      Fin.reduceFinMk, zero_add] <;>
    first | ring1 | linear_combination (1 / 4 : ℝ) * hμ

theorem aliceProj_add : aliceProj 1 + aliceProj (-1) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [aliceProj, one_div, Fin.zero_eta, Fin.isValue,
      Matrix.add_apply, of_apply, cons_val', cons_val_zero, cons_val_fin_one, one_apply_eq,
      Fin.mk_one, cons_val_one, add_zero, ne_eq, zero_ne_one, not_false_eq_true, one_apply_ne,
      Fin.reduceFinMk, cons_val, Fin.reduceEq, one_ne_zero] <;> norm_num

theorem aliceProj_mul_neg : aliceProj 1 * aliceProj (-1) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [aliceProj, one_div, Fin.zero_eta, Fin.isValue,
      Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val_zero,
      Fin.sum_univ_four, cons_val_one, mul_zero, add_zero, cons_val, Matrix.zero_apply,
      Fin.mk_one, zero_mul, Fin.reduceFinMk, zero_add] <;> norm_num

theorem aliceProj_transpose (μ : ℝ) : (aliceProj μ)ᵀ = aliceProj μ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [aliceProj]

theorem bobRot_transpose_mul (φ : ℝ) : (bobRot φ)ᵀ * bobRot φ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [bobRot, Fin.zero_eta, Fin.isValue, Matrix.mul_apply, transpose_apply, of_apply,
        cons_val', cons_val_zero, cons_val_fin_one, Fin.sum_univ_four, cons_val_one, cons_val,
        mul_zero, add_zero, one_apply_eq, Fin.mk_one, mul_neg, ne_eq, zero_ne_one,
        not_false_eq_true, one_apply_ne, Fin.reduceFinMk, zero_mul, Fin.reduceEq, neg_zero,
        neg_mul, one_ne_zero, neg_neg, zero_add] <;>
    first | ring1 | linear_combination Real.cos_sq_add_sin_sq (φ / 2)

theorem aliceProj_mulVec_groundVec (μ h k : ℝ) :
    aliceProj μ *ᵥ groundVec h k =
      ![k / 2, μ * (h - coupR h k) / 2, μ * k / 2, (h - coupR h k) / 2] := by
  funext i
  fin_cases i <;> simp only [mulVec, dotProduct, aliceProj, one_div, Fin.zero_eta,
      Fin.isValue, of_apply, cons_val', cons_val_fin_one, cons_val_zero, groundVec,
      Fin.sum_univ_four, cons_val_one, mul_zero, add_zero, cons_val, zero_mul,
      Nat.succ_eq_add_one, Nat.reduceAdd, Fin.mk_one, zero_add, Fin.reduceFinMk] <;> ring

theorem groundVec_dotProduct_self (h k : ℝ) :
    groundVec h k ⬝ᵥ groundVec h k = 2 * coupR h k * (coupR h k - h) := by
  have hr2 := coupR_sq h k
  simp only [dotProduct, groundVec, Fin.sum_univ_four, Fin.isValue, cons_val_zero,
      cons_val_one, mul_zero, add_zero, cons_val]
  linear_combination (-1 : ℝ) * hr2

theorem groundVec_dotProduct_self_pos {h k : ℝ} (hhk : k ≠ 0 ∨ h < 0) :
    0 < groundVec h k ⬝ᵥ groundVec h k := by
  simp only [dotProduct, groundVec, Fin.sum_univ_four, Fin.isValue, cons_val_zero,
      cons_val_one, mul_zero, add_zero, cons_val]
  rcases hhk with hk | hh
  · nlinarith [mul_self_pos.2 hk, mul_self_nonneg (h - coupR h k)]
  · have hr : 0 ≤ coupR h k := Real.sqrt_nonneg _
    have hne : h - coupR h k ≠ 0 := by linarith
    nlinarith [mul_self_nonneg k, mul_self_pos.2 hne]

/-- Each outcome of Alice's measurement has probability `1 / 2`. -/
theorem aliceProj_dotProduct_self {μ : ℝ} (hμ : μ ^ 2 = 1) (h k : ℝ) :
    (aliceProj μ *ᵥ groundVec h k) ⬝ᵥ (aliceProj μ *ᵥ groundVec h k) =
      groundVec h k ⬝ᵥ groundVec h k / 2 := by
  rw [aliceProj_mulVec_groundVec]
  simp only [dotProduct, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.sum_univ_four, Fin.isValue,
      cons_val_zero, cons_val_one, cons_val, groundVec, mul_zero, add_zero]
  linear_combination ((h ^ 2 - 2 * h * coupR h k + k ^ 2 + coupR h k ^ 2) / 4) * hμ

theorem energy_hamiltonian_groundVec (h k : ℝ) : energy (hamiltonian h k) (groundVec h k) = 0 := by
  rw [energy, hamiltonian_mulVec_groundVec, dotProduct_zero]

theorem energy_sub_left (M N : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ) :
    energy (M - N) v = energy M v - energy N v := by
  simp [energy, sub_mulVec, dotProduct_sub]

/-- Alice's measurement injects `E_A = h^2 / r`: the post-measurement energy summed over both
outcomes, with the ground energy `0`, equals `injected h k` times `g ⬝ᵥ g`, at every `h` and `k`. -/
theorem injected_derived (h k : ℝ) :
    energy (hamiltonian h k) (aliceProj 1 *ᵥ groundVec h k) +
        energy (hamiltonian h k) (aliceProj (-1) *ᵥ groundVec h k) =
      injected h k * (groundVec h k ⬝ᵥ groundVec h k) := by
  have hr2 := coupR_sq h k
  have hI : h ^ 2 / coupR h k * coupR h k = h ^ 2 :=
    div_coupR_mul_coupR fun hh _ => by rw [hh]; ring
  rw [aliceProj_mulVec_groundVec, aliceProj_mulVec_groundVec]
  simp only [energy, dotProduct, Nat.succ_eq_add_one, Nat.reduceAdd, one_mul, mulVec,
      hamiltonian, neg_mul, hamConst_eq, of_apply, cons_val', cons_val_fin_one,
      Fin.sum_univ_four, Fin.isValue, cons_val_zero, cons_val_one, cons_val, zero_mul,
      add_zero, zero_add, neg_sub, injected, groundVec, mul_zero]
  generalize h ^ 2 / coupR h k = I at hI ⊢
  generalize coupR h k = r at hI hr2 ⊢
  linear_combination (-2 * (-h + r)) * hI + (I - 3 * h + 2 * r) * hr2

/-- Bob's local energy `H_B + V` of each branch of Alice's measurement is `0`. -/
theorem bobEnergy_aliceBranch {μ : ℝ} (hμ : μ ^ 2 = 1) (h k : ℝ) :
    energy (bobHamiltonian h k) (aliceProj μ *ᵥ groundVec h k) = 0 := by
  have hr2 := coupR_sq h k
  have hC : (h ^ 2 + 2 * k ^ 2) / coupR h k * coupR h k = h ^ 2 + 2 * k ^ 2 :=
    div_coupR_mul_coupR fun hh hk => by rw [hh, hk]; ring
  rw [aliceProj_mulVec_groundVec]
  simp only [energy, dotProduct, Nat.succ_eq_add_one, Nat.reduceAdd, mulVec, bobHamiltonian,
      of_apply, cons_val', cons_val_fin_one, Fin.sum_univ_four, Fin.isValue, cons_val_zero,
      cons_val_one, cons_val, zero_mul, add_zero, zero_add]
  generalize (h ^ 2 + 2 * k ^ 2) / coupR h k = C at hC ⊢
  generalize coupR h k = r at hC hr2 ⊢
  linear_combination ((-2 * h * μ ^ 2 - 2 * h + μ ^ 2 * r + 3 * r) / 4) * hC +
    ((C * h ^ 2 + C * k ^ 2 - h ^ 3 - h ^ 2 * r - h * k ^ 2 + h * r ^ 2 - 2 * k ^ 2 * r) / 4) * hμ +
    ((-C + h) / 2) * hr2

/-- Bob's signed energy drop summed over both branches, with branch `μ` rotated by `-μ θ`, is
`dropAtAngle A C θ * (g ⬝ᵥ g)` with `A = h k / r` and `C = (h^2 + 2 k^2) / r`, at every `h`, `k` and
`θ`. -/
theorem bobDrop_at_angle (h k θ : ℝ) :
    (energy (bobHamiltonian h k) (aliceProj 1 *ᵥ groundVec h k) -
        energy (bobHamiltonian h k) (bobRot (-θ) *ᵥ (aliceProj 1 *ᵥ groundVec h k))) +
      (energy (bobHamiltonian h k) (aliceProj (-1) *ᵥ groundVec h k) -
        energy (bobHamiltonian h k) (bobRot θ *ᵥ (aliceProj (-1) *ᵥ groundVec h k))) =
      dropAtAngle (h * k / coupR h k) ((h ^ 2 + 2 * k ^ 2) / coupR h k) θ *
        (groundVec h k ⬝ᵥ groundVec h k) := by
  have hr2 := coupR_sq h k
  have hC : (h ^ 2 + 2 * k ^ 2) / coupR h k * coupR h k = h ^ 2 + 2 * k ^ 2 :=
    div_coupR_mul_coupR fun hh hk => by rw [hh, hk]; ring
  have hA : h * k / coupR h k * coupR h k = h * k :=
    div_coupR_mul_coupR fun hh _ => by rw [hh]; ring
  obtain ⟨t, rfl⟩ : ∃ t, θ = 2 * t := ⟨θ / 2, by ring⟩
  have ht : 2 * t / 2 = t := by ring
  have hnt : -(2 * t) / 2 = -t := by ring
  have hcs := Real.sin_sq_add_cos_sq t
  rw [aliceProj_mulVec_groundVec, aliceProj_mulVec_groundVec]
  simp only [bobRot, ht, hnt, Real.cos_neg, Real.sin_neg, dropAtAngle, Real.sin_two_mul,
      Real.cos_two_mul]
  simp only [energy, dotProduct, Nat.succ_eq_add_one, Nat.reduceAdd, one_mul, mulVec,
      bobHamiltonian, of_apply, cons_val', cons_val_fin_one, Fin.sum_univ_four, Fin.isValue,
      cons_val_zero, cons_val_one, cons_val, zero_mul, add_zero, zero_add, neg_neg, neg_mul,
      neg_sub, groundVec, mul_zero]
  generalize (h ^ 2 + 2 * k ^ 2) / coupR h k = C at hC ⊢
  generalize h * k / coupR h k = A at hA ⊢
  generalize coupR h k = r at hC hA hr2 ⊢
  generalize Real.cos t = c at hcs ⊢
  generalize Real.sin t = s at hcs ⊢
  linear_combination
    (6 * c ^ 2 * h - 3 * c ^ 2 * r + 2 * h * s ^ 2 - 6 * h + r * s ^ 2 + 3 * r) * hC +
    (-4 * c * s * (-h + r)) * hA +
    (2 * A * c * s - 2 * C * s ^ 2 - c ^ 2 * h - 4 * c * k * s + h * s ^ 2 + h) * hr2 +
    (-3 * C * h ^ 2 - 3 * C * k ^ 2 + 4 * h ^ 3 - h ^ 2 * r + 8 * h * k ^ 2 - 2 * k ^ 2 * r) * hcs

/-- Bob's rotation leaves Alice's local energy unchanged. -/
theorem energy_aliceHamiltonian_bobRot (h k φ : ℝ) (v : Fin 4 → ℝ) :
    energy (aliceHamiltonian h k) (bobRot φ *ᵥ v) = energy (aliceHamiltonian h k) v := by
  have hcs := Real.sin_sq_add_cos_sq (φ / 2)
  simp only [energy, dotProduct, mulVec, bobRot, of_apply, cons_val', cons_val_fin_one,
      Fin.sum_univ_four, Fin.isValue, cons_val_zero, cons_val_one, cons_val, aliceHamiltonian,
      hamiltonian, neg_mul, hamConst_eq, bobHamiltonian, Matrix.sub_apply, zero_mul, add_zero,
      zero_add, sub_self]
  generalize (h ^ 2 + 2 * k ^ 2) / coupR h k = C
  generalize coupR h k = r
  generalize Real.cos (φ / 2) = c at hcs ⊢
  generalize Real.sin (φ / 2) = s at hcs ⊢
  linear_combination
    ((2 * r - h - C) * (v 0 ^ 2 + v 1 ^ 2) + (2 * r + h - C) * (v 2 ^ 2 + v 3 ^ 2)) * hcs

/-- Bob's rotation keeps the norm. -/
theorem bobRot_dotProduct_self (φ : ℝ) (v : Fin 4 → ℝ) :
    (bobRot φ *ᵥ v) ⬝ᵥ (bobRot φ *ᵥ v) = v ⬝ᵥ v := by
  have hcs := Real.sin_sq_add_cos_sq (φ / 2)
  simp only [dotProduct, mulVec, bobRot, of_apply, cons_val', cons_val_fin_one,
      Fin.sum_univ_four, Fin.isValue, cons_val_zero, cons_val_one, cons_val, neg_mul,
      zero_mul, add_zero, zero_add]
  generalize Real.cos (φ / 2) = c at hcs ⊢
  generalize Real.sin (φ / 2) = s at hcs ⊢
  linear_combination (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) * hcs

/-- The drop of the total energy equals the drop of Bob's local energy at every angle. -/
theorem totalDrop_at_angle (h k θ : ℝ) :
    (energy (hamiltonian h k) (aliceProj 1 *ᵥ groundVec h k) -
        energy (hamiltonian h k) (bobRot (-θ) *ᵥ (aliceProj 1 *ᵥ groundVec h k))) +
      (energy (hamiltonian h k) (aliceProj (-1) *ᵥ groundVec h k) -
        energy (hamiltonian h k) (bobRot θ *ᵥ (aliceProj (-1) *ᵥ groundVec h k))) =
      dropAtAngle (h * k / coupR h k) ((h ^ 2 + 2 * k ^ 2) / coupR h k) θ *
        (groundVec h k ⬝ᵥ groundVec h k) := by
  have hsplit : ∀ v, energy (hamiltonian h k) v =
      energy (aliceHamiltonian h k) v + energy (bobHamiltonian h k) v := by
    intro v
    rw [aliceHamiltonian, energy_sub_left]
    ring
  rw [← bobDrop_at_angle]
  simp only [hsplit, energy_aliceHamiltonian_bobRot]
  ring

/-- `H_B + V + E_B` has nonnegative energy on every real vector: Bob's local energy is never below
`-E_B`. -/
theorem bobShift_energy_nonneg (h k : ℝ) (v : Fin 4 → ℝ) :
    0 ≤ energy (bobHamiltonian h k) v + bobDrop h k * (v ⬝ᵥ v) := by
  have hs2 : Real.sqrt (h ^ 2 + 4 * k ^ 2) ^ 2 = h ^ 2 + 4 * k ^ 2 := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ Real.sqrt (h ^ 2 + 4 * k ^ 2) := Real.sqrt_nonneg _
  have hsh : |h| ≤ Real.sqrt (h ^ 2 + 4 * k ^ 2) :=
    Real.abs_le_sqrt (by nlinarith [sq_nonneg k])
  have hh := abs_le.1 hsh
  simp only [energy, dotProduct, mulVec, bobHamiltonian, of_apply, cons_val',
      cons_val_fin_one, Fin.sum_univ_four, Fin.isValue, cons_val_zero, cons_val_one, cons_val,
      zero_mul, add_zero, zero_add, bobDrop, ge_iff_le]
  generalize (h ^ 2 + 2 * k ^ 2) / coupR h k = C
  generalize Real.sqrt (h ^ 2 + 4 * k ^ 2) = s at hs2 hs0 hh ⊢
  have quad : ∀ x y : ℝ, 0 ≤ (s - h) * x ^ 2 + 4 * k * x * y + (s + h) * y ^ 2 := by
    intro x y
    have e : 2 * s * ((s - h) * x ^ 2 + 4 * k * x * y + (s + h) * y ^ 2) =
        ((s - h) * x + 2 * k * y) ^ 2 + (2 * k * x + (s + h) * y) ^ 2 := by
      linear_combination (x ^ 2 + y ^ 2) * hs2
    rcases hs0.lt_or_eq with hpos | hzero
    · exact (mul_nonneg_iff_of_pos_left (by linarith : (0 : ℝ) < 2 * s)).1 (e ▸ by positivity)
    · have h0 : h = 0 := by linarith [hh.1, hh.2]
      have k0 : k = 0 := by
        have : k ^ 2 = 0 := by rw [← hzero] at hs2; nlinarith [hs2]
        exact pow_eq_zero_iff two_ne_zero |>.1 this
      rw [← hzero, h0, k0]
      norm_num
  have q1 := quad (v 0) (v 3)
  have q2 := quad (v 2) (v 1)
  nlinarith [q1, q2]

/-- `H_B + V + E_B` is positive semidefinite, so `-E_B` is the lowest energy of Bob's local
Hamiltonian. -/
theorem bobShift_posSemidef (h k : ℝ) : (bobHamiltonian h k + bobDrop h k • 1).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [bobHamiltonian]
  · intro x
    have := bobShift_energy_nonneg h k x
    simpa [energy, add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, mul_comm] using this

/-- The energy of a real matrix on a complex vector `z = x + i y` is the sum of its energies on the
real parts `x` and `y`. -/
theorem re_energy_complex (M : Matrix (Fin 4) (Fin 4) ℝ) (z : Fin 4 → ℂ) :
    (star z ⬝ᵥ (M.map Complex.ofReal *ᵥ z)).re =
      energy M (fun i => (z i).re) + energy M (fun i => (z i).im) := by
  simp only [energy, dotProduct, mulVec, Fin.sum_univ_four, Matrix.map_apply, Pi.star_apply,
    Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.mul_im]
  ring

/-- The squared norm of a complex vector is the sum of the squared norms of its real parts. -/
theorem re_dotProduct_star_self (z : Fin 4 → ℂ) :
    (star z ⬝ᵥ z).re = (fun i => (z i).re) ⬝ᵥ (fun i => (z i).re) +
      (fun i => (z i).im) ⬝ᵥ (fun i => (z i).im) := by
  simp only [dotProduct, Fin.sum_univ_four, Pi.star_apply, Complex.add_re, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- `H_B + V + E_B` has nonnegative energy on every complex vector, so no complex state, and no
local unitary of Bob's, takes his local energy below `-E_B`. -/
theorem bobShift_energy_nonneg_complex (h k : ℝ) (z : Fin 4 → ℂ) :
    0 ≤ (star z ⬝ᵥ ((bobHamiltonian h k).map Complex.ofReal *ᵥ z)).re +
      bobDrop h k * (star z ⬝ᵥ z).re := by
  rw [re_energy_complex, re_dotProduct_star_self, mul_add]
  linarith [bobShift_energy_nonneg h k (fun i => (z i).re),
    bobShift_energy_nonneg h k (fun i => (z i).im)]

/-- Bob's local energy falls by at most `E_B` times the squared norm of his final vector, whatever
complex final vector `w` he prepares from a branch of Alice's measurement. -/
theorem bobDrop_upper_complex {μ : ℝ} (hμ : μ ^ 2 = 1) (h k : ℝ) (w : Fin 4 → ℂ) :
    energy (bobHamiltonian h k) (aliceProj μ *ᵥ groundVec h k) -
        (star w ⬝ᵥ ((bobHamiltonian h k).map Complex.ofReal *ᵥ w)).re ≤
      bobDrop h k * (star w ⬝ᵥ w).re := by
  rw [bobEnergy_aliceBranch hμ]
  linarith [bobShift_energy_nonneg_complex h k w]

/-- Bob's local energy falls by at most `E_B` times the squared norm `v ⬝ᵥ v` of his final vector,
whatever real final vector `v` he prepares from a branch of Alice's measurement. -/
theorem bobDrop_upper {μ : ℝ} (hμ : μ ^ 2 = 1) (h k : ℝ) (v : Fin 4 → ℝ) :
    energy (bobHamiltonian h k) (aliceProj μ *ᵥ groundVec h k) - energy (bobHamiltonian h k) v ≤
      bobDrop h k * (v ⬝ᵥ v) := by
  rw [bobEnergy_aliceBranch hμ]
  linarith [bobShift_energy_nonneg h k v]

/-- Summed over both branches, any norm-preserving choice of Bob's final vectors lowers his local
energy by at most `E_B * (g ⬝ᵥ g)`. -/
theorem bobDrop_upper_sum (h k : ℝ) (wp wm : Fin 4 → ℝ)
    (hp : wp ⬝ᵥ wp = (aliceProj 1 *ᵥ groundVec h k) ⬝ᵥ (aliceProj 1 *ᵥ groundVec h k))
    (hm : wm ⬝ᵥ wm = (aliceProj (-1) *ᵥ groundVec h k) ⬝ᵥ (aliceProj (-1) *ᵥ groundVec h k)) :
    (energy (bobHamiltonian h k) (aliceProj 1 *ᵥ groundVec h k) - energy (bobHamiltonian h k) wp) +
        (energy (bobHamiltonian h k) (aliceProj (-1) *ᵥ groundVec h k) -
          energy (bobHamiltonian h k) wm) ≤
      bobDrop h k * (groundVec h k ⬝ᵥ groundVec h k) := by
  have h1 := bobDrop_upper (μ := 1) (by norm_num) h k wp
  have h2 := bobDrop_upper (μ := -1) (by norm_num) h k wm
  rw [hp, aliceProj_dotProduct_self (μ := 1) (by norm_num)] at h1
  rw [hm, aliceProj_dotProduct_self (μ := -1) (by norm_num)] at h2
  linarith

/-- At `θ* = arctan (h k / (h^2 + 2 k^2))` the per-angle drop equals `E_B`. -/
theorem dropAtAngle_arctan {h k : ℝ} (hhk : h ≠ 0 ∨ k ≠ 0) :
    dropAtAngle (h * k / coupR h k) ((h ^ 2 + 2 * k ^ 2) / coupR h k)
        (Real.arctan (h * k / (h ^ 2 + 2 * k ^ 2))) = bobDrop h k := by
  have hr := (coupR_pos_iff h k).2 hhk
  have hr2 := coupR_sq h k
  have hD : 0 < h ^ 2 + 2 * k ^ 2 := by rcases hhk with hh | hk <;> positivity
  have hs : 0 < Real.sqrt (h ^ 2 + 4 * k ^ 2) :=
    Real.sqrt_pos.2 (by rcases hhk with hh | hk <;> positivity)
  have hs2 : Real.sqrt (h ^ 2 + 4 * k ^ 2) ^ 2 = h ^ 2 + 4 * k ^ 2 := Real.sq_sqrt (by positivity)
  have e : (coupR h k * Real.sqrt (h ^ 2 + 4 * k ^ 2)) ^ 2 =
      (h ^ 2 + 2 * k ^ 2) ^ 2 + (h * k) ^ 2 := by
    rw [mul_pow, hr2, hs2]
    ring
  have hroot : Real.sqrt (1 + (h * k / (h ^ 2 + 2 * k ^ 2)) ^ 2) =
      coupR h k * Real.sqrt (h ^ 2 + 4 * k ^ 2) / (h ^ 2 + 2 * k ^ 2) := by
    have e2 : 1 + (h * k / (h ^ 2 + 2 * k ^ 2)) ^ 2 =
        (coupR h k * Real.sqrt (h ^ 2 + 4 * k ^ 2) / (h ^ 2 + 2 * k ^ 2)) ^ 2 := by
      rw [div_pow, div_pow, e, add_div, div_self (pow_ne_zero 2 hD.ne')]
    rw [e2, Real.sqrt_sq (by positivity)]
  have hsin : Real.sin (Real.arctan (h * k / (h ^ 2 + 2 * k ^ 2))) =
      h * k / (coupR h k * Real.sqrt (h ^ 2 + 4 * k ^ 2)) := by
    rw [Real.sin_arctan, hroot, div_div_div_cancel_right₀ hD.ne']
  have hcos : Real.cos (Real.arctan (h * k / (h ^ 2 + 2 * k ^ 2))) =
      (h ^ 2 + 2 * k ^ 2) / (coupR h k * Real.sqrt (h ^ 2 + 4 * k ^ 2)) := by
    rw [Real.cos_arctan, hroot, one_div_div]
  unfold dropAtAngle bobDrop
  rw [hsin, hcos]
  generalize coupR h k = r at hr hr2 e ⊢
  generalize Real.sqrt (h ^ 2 + 4 * k ^ 2) = s at hs hs2 e ⊢
  have hr0 := hr.ne'
  have hs0 := hs.ne'
  field_simp
  linear_combination (-1 : ℝ) * e

/-- Bob attains `E_B`: at `θ* = arctan (h k / (h^2 + 2 k^2))`, with branch `μ` rotated by `-μ θ*`,
the summed drop of his local energy is `E_B * (g ⬝ᵥ g)`. -/
theorem bobDrop_attained {h k : ℝ} (hhk : h ≠ 0 ∨ k ≠ 0) :
    (energy (bobHamiltonian h k) (aliceProj 1 *ᵥ groundVec h k) -
        energy (bobHamiltonian h k)
          (bobRot (-Real.arctan (h * k / (h ^ 2 + 2 * k ^ 2))) *ᵥ
            (aliceProj 1 *ᵥ groundVec h k))) +
      (energy (bobHamiltonian h k) (aliceProj (-1) *ᵥ groundVec h k) -
        energy (bobHamiltonian h k)
          (bobRot (Real.arctan (h * k / (h ^ 2 + 2 * k ^ 2))) *ᵥ
            (aliceProj (-1) *ᵥ groundVec h k))) =
      bobDrop h k * (groundVec h k ⬝ᵥ groundVec h k) := by
  rw [bobDrop_at_angle, dropAtAngle_arctan hhk]

/-- Normalized `E_A`: with each outcome at probability `1 / 2`, the average post-measurement energy
of the normalized ground state is `h^2 / r`. -/
theorem injected_eq_average {h k : ℝ} (hhk : k ≠ 0 ∨ h < 0) :
    (energy (hamiltonian h k) (aliceProj 1 *ᵥ groundVec h k) +
        energy (hamiltonian h k) (aliceProj (-1) *ᵥ groundVec h k)) /
      (groundVec h k ⬝ᵥ groundVec h k) = injected h k := by
  rw [injected_derived, mul_div_assoc, div_self (groundVec_dotProduct_self_pos hhk).ne', mul_one]

/-- Normalized `E_B`: Bob's attained drop in the normalized protocol is `bobDrop h k`. -/
theorem bobDrop_eq_average {h k : ℝ} (hhk : k ≠ 0 ∨ h < 0) :
    ((energy (bobHamiltonian h k) (aliceProj 1 *ᵥ groundVec h k) -
        energy (bobHamiltonian h k)
          (bobRot (-Real.arctan (h * k / (h ^ 2 + 2 * k ^ 2))) *ᵥ
            (aliceProj 1 *ᵥ groundVec h k))) +
      (energy (bobHamiltonian h k) (aliceProj (-1) *ᵥ groundVec h k) -
        energy (bobHamiltonian h k)
          (bobRot (Real.arctan (h * k / (h ^ 2 + 2 * k ^ 2))) *ᵥ
            (aliceProj (-1) *ᵥ groundVec h k)))) /
      (groundVec h k ⬝ᵥ groundVec h k) = bobDrop h k := by
  rw [bobDrop_attained (hhk.elim Or.inr fun hh => Or.inl hh.ne), mul_div_assoc,
    div_self (groundVec_dotProduct_self_pos hhk).ne', mul_one]

/-! ### Flipped reports, the post-protocol energy and the feedback sign -/

/-- `A sin θ - C (1 - cos θ) ≤ √(A^2 + C^2) - C` at every `A`, `C` and `θ`, by Cauchy-Schwarz on
`(A, C) · (sin θ, cos θ)`. -/
theorem dropAtAngle_le (a c θ : ℝ) : dropAtAngle a c θ ≤ Real.sqrt (a ^ 2 + c ^ 2) - c := by
  have key : (a * Real.sin θ + c * Real.cos θ) ^ 2 + (a * Real.cos θ - c * Real.sin θ) ^ 2 =
      (a ^ 2 + c ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
  rw [Real.sin_sq_add_cos_sq, mul_one] at key
  have hsq : (a * Real.sin θ + c * Real.cos θ) ^ 2 ≤ a ^ 2 + c ^ 2 := by
    nlinarith [sq_nonneg (a * Real.cos θ - c * Real.sin θ)]
  have habs := Real.abs_le_sqrt hsq
  unfold dropAtAngle
  linarith [le_abs_self (a * Real.sin θ + c * Real.cos θ)]

/-- For `C > 0` the angle `arctan (A / C)` attains the bound of `dropAtAngle_le`. -/
theorem dropAtAngle_arctan_div (a : ℝ) {c : ℝ} (hc : 0 < c) :
    dropAtAngle a c (Real.arctan (a / c)) = Real.sqrt (a ^ 2 + c ^ 2) - c := by
  have hS2 : Real.sqrt (a ^ 2 + c ^ 2) ^ 2 = a ^ 2 + c ^ 2 := Real.sq_sqrt (by positivity)
  have hS : 0 < Real.sqrt (a ^ 2 + c ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hroot : Real.sqrt (1 + (a / c) ^ 2) = Real.sqrt (a ^ 2 + c ^ 2) / c := by
    have e : 1 + (a / c) ^ 2 = (Real.sqrt (a ^ 2 + c ^ 2) / c) ^ 2 := by
      rw [div_pow, div_pow, hS2]
      field_simp
      ring
    rw [e, Real.sqrt_sq (by positivity)]
  unfold dropAtAngle
  rw [Real.sin_arctan, Real.cos_arctan, hroot]
  generalize Real.sqrt (a ^ 2 + c ^ 2) = S at hS2 hS ⊢
  field_simp
  linear_combination (-1 : ℝ) * hS2

/-- Flipped reports: when Alice's reported bit flips with probability `q`, branch `μ` is rotated by
`-μ θ` with weight `1 - q` and by `μ θ` with weight `q`, and Bob's weighted drop is
`dropAtAngle ((1 - 2 q) A) C θ * (g ⬝ᵥ g)` at every `h`, `k`, `q` and `θ`. -/
theorem noisyDrop_at_angle (h k q θ : ℝ) :
    (1 - q) * ((energy (bobHamiltonian h k) (aliceProj 1 *ᵥ groundVec h k) -
          energy (bobHamiltonian h k) (bobRot (-θ) *ᵥ (aliceProj 1 *ᵥ groundVec h k))) +
        (energy (bobHamiltonian h k) (aliceProj (-1) *ᵥ groundVec h k) -
          energy (bobHamiltonian h k) (bobRot θ *ᵥ (aliceProj (-1) *ᵥ groundVec h k)))) +
      q * ((energy (bobHamiltonian h k) (aliceProj 1 *ᵥ groundVec h k) -
          energy (bobHamiltonian h k) (bobRot θ *ᵥ (aliceProj 1 *ᵥ groundVec h k))) +
        (energy (bobHamiltonian h k) (aliceProj (-1) *ᵥ groundVec h k) -
          energy (bobHamiltonian h k) (bobRot (-θ) *ᵥ (aliceProj (-1) *ᵥ groundVec h k)))) =
      dropAtAngle ((1 - 2 * q) * (h * k / coupR h k)) ((h ^ 2 + 2 * k ^ 2) / coupR h k) θ *
        (groundVec h k ⬝ᵥ groundVec h k) := by
  have h2 := bobDrop_at_angle h k (-θ)
  rw [neg_neg] at h2
  rw [bobDrop_at_angle, h2]
  unfold dropAtAngle
  rw [Real.sin_neg, Real.cos_neg]
  ring

theorem groundVec_dotProduct_self_nonneg (h k : ℝ) : 0 ≤ groundVec h k ⬝ᵥ groundVec h k :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (groundVec h k i)

/-- No rotation angle gives Bob more than `E_B(q) * (g ⬝ᵥ g)` under flipped reports. -/
theorem noisyDrop_upper (h k q θ : ℝ) :
    (1 - q) * ((energy (bobHamiltonian h k) (aliceProj 1 *ᵥ groundVec h k) -
          energy (bobHamiltonian h k) (bobRot (-θ) *ᵥ (aliceProj 1 *ᵥ groundVec h k))) +
        (energy (bobHamiltonian h k) (aliceProj (-1) *ᵥ groundVec h k) -
          energy (bobHamiltonian h k) (bobRot θ *ᵥ (aliceProj (-1) *ᵥ groundVec h k)))) +
      q * ((energy (bobHamiltonian h k) (aliceProj 1 *ᵥ groundVec h k) -
          energy (bobHamiltonian h k) (bobRot θ *ᵥ (aliceProj 1 *ᵥ groundVec h k))) +
        (energy (bobHamiltonian h k) (aliceProj (-1) *ᵥ groundVec h k) -
          energy (bobHamiltonian h k) (bobRot (-θ) *ᵥ (aliceProj (-1) *ᵥ groundVec h k)))) ≤
      noisyDrop h k q * (groundVec h k ⬝ᵥ groundVec h k) := by
  rw [noisyDrop_at_angle]
  have hle :=
    dropAtAngle_le ((1 - 2 * q) * (h * k / coupR h k)) ((h ^ 2 + 2 * k ^ 2) / coupR h k) θ
  rw [show ((1 - 2 * q) * (h * k / coupR h k)) ^ 2 + ((h ^ 2 + 2 * k ^ 2) / coupR h k) ^ 2 =
      ((h ^ 2 + 2 * k ^ 2) / coupR h k) ^ 2 + (1 - 2 * q) ^ 2 * (h * k / coupR h k) ^ 2 by ring]
    at hle
  exact mul_le_mul_of_nonneg_right hle (groundVec_dotProduct_self_nonneg h k)

/-- The angle `arctan ((1 - 2 q) h k / (h^2 + 2 k^2))` attains `E_B(q)` under flipped reports. -/
theorem noisyDrop_attained {h k : ℝ} (q : ℝ) (hhk : h ≠ 0 ∨ k ≠ 0) :
    dropAtAngle ((1 - 2 * q) * (h * k / coupR h k)) ((h ^ 2 + 2 * k ^ 2) / coupR h k)
        (Real.arctan ((1 - 2 * q) * (h * k) / (h ^ 2 + 2 * k ^ 2))) = noisyDrop h k q := by
  have hr := (coupR_pos_iff h k).2 hhk
  have hD : 0 < h ^ 2 + 2 * k ^ 2 := by rcases hhk with hh | hk <;> positivity
  have hang : (1 - 2 * q) * (h * k) / (h ^ 2 + 2 * k ^ 2) =
      (1 - 2 * q) * (h * k / coupR h k) / ((h ^ 2 + 2 * k ^ 2) / coupR h k) := by
    field_simp
  rw [hang, dropAtAngle_arctan_div _ (div_pos hD hr), noisyDrop]
  congr 2
  ring

/-- The flipped-report drop in energy form: at `θ_q = arctan ((1 - 2 q) h k / (h^2 + 2 k^2))` the
weighted drop of `noisyDrop_at_angle` equals `E_B(q) (g ⬝ᵥ g)`. -/
theorem noisyDrop_attained_energy {h k : ℝ} (q : ℝ) (hhk : h ≠ 0 ∨ k ≠ 0) :
    let θ := Real.arctan ((1 - 2 * q) * (h * k) / (h ^ 2 + 2 * k ^ 2))
    (1 - q) * ((energy (bobHamiltonian h k) (aliceProj 1 *ᵥ groundVec h k) -
          energy (bobHamiltonian h k) (bobRot (-θ) *ᵥ (aliceProj 1 *ᵥ groundVec h k))) +
        (energy (bobHamiltonian h k) (aliceProj (-1) *ᵥ groundVec h k) -
          energy (bobHamiltonian h k) (bobRot θ *ᵥ (aliceProj (-1) *ᵥ groundVec h k)))) +
      q * ((energy (bobHamiltonian h k) (aliceProj 1 *ᵥ groundVec h k) -
          energy (bobHamiltonian h k) (bobRot θ *ᵥ (aliceProj 1 *ᵥ groundVec h k))) +
        (energy (bobHamiltonian h k) (aliceProj (-1) *ᵥ groundVec h k) -
          energy (bobHamiltonian h k) (bobRot (-θ) *ᵥ (aliceProj (-1) *ᵥ groundVec h k)))) =
      noisyDrop h k q * (groundVec h k ⬝ᵥ groundVec h k) := by
  intro θ
  rw [noisyDrop_at_angle, noisyDrop_attained q hhk]

/-- The energy left after the protocol: with Bob's optimal rotation the summed total energy is
`(E_A - E_B) (g ⬝ᵥ g)`. On `k = 0, h ≥ 0` the vector `g` vanishes and both sides read `0`; `axisVec`
carries that axis. -/
theorem postProtocol_energy {h k : ℝ} (hhk : h ≠ 0 ∨ k ≠ 0) :
    energy (hamiltonian h k)
          (bobRot (-Real.arctan (h * k / (h ^ 2 + 2 * k ^ 2))) *ᵥ
            (aliceProj 1 *ᵥ groundVec h k)) +
        energy (hamiltonian h k)
          (bobRot (Real.arctan (h * k / (h ^ 2 + 2 * k ^ 2))) *ᵥ
            (aliceProj (-1) *ᵥ groundVec h k)) =
      (injected h k - bobDrop h k) * (groundVec h k ⬝ᵥ groundVec h k) := by
  have t := totalDrop_at_angle h k (Real.arctan (h * k / (h ^ 2 + 2 * k ^ 2)))
  rw [dropAtAngle_arctan hhk] at t
  linear_combination injected_derived h k - t

theorem energy_hamiltonian_nonneg (h k : ℝ) (v : Fin 4 → ℝ) : 0 ≤ energy (hamiltonian h k) v := by
  simpa [energy] using (hamiltonian_posSemidef h k).dotProduct_mulVec_nonneg v

/-- The ground-energy floor after the protocol: the total energy stays nonnegative, since `H` is
positive semidefinite, so Bob extracts at most what Alice injected. -/
theorem postProtocol_energy_nonneg {h k : ℝ} (hhk : h ≠ 0 ∨ k ≠ 0) :
    0 ≤ (injected h k - bobDrop h k) * (groundVec h k ⬝ᵥ groundVec h k) := by
  rw [← postProtocol_energy hhk]
  exact add_nonneg (energy_hamiltonian_nonneg h k _) (energy_hamiltonian_nonneg h k _)

/-- Opposite feedback: rotating branch `μ` by `+μ θ*` changes Bob's local energy by
`dropAtAngle A C (-θ*) * (g ⬝ᵥ g)`. -/
theorem oppositeDrop_at_angle (h k : ℝ) :
    (energy (bobHamiltonian h k) (aliceProj 1 *ᵥ groundVec h k) -
        energy (bobHamiltonian h k)
          (bobRot (Real.arctan (h * k / (h ^ 2 + 2 * k ^ 2))) *ᵥ
            (aliceProj 1 *ᵥ groundVec h k))) +
      (energy (bobHamiltonian h k) (aliceProj (-1) *ᵥ groundVec h k) -
        energy (bobHamiltonian h k)
          (bobRot (-Real.arctan (h * k / (h ^ 2 + 2 * k ^ 2))) *ᵥ
            (aliceProj (-1) *ᵥ groundVec h k))) =
      dropAtAngle (h * k / coupR h k) ((h ^ 2 + 2 * k ^ 2) / coupR h k)
          (-Real.arctan (h * k / (h ^ 2 + 2 * k ^ 2))) *
        (groundVec h k ⬝ᵥ groundVec h k) := by
  have e := bobDrop_at_angle h k (-Real.arctan (h * k / (h ^ 2 + 2 * k ^ 2)))
  rw [neg_neg] at e
  exact e

/-- For `h k ≠ 0` the opposite feedback has a negative drop: it raises Bob's local energy. -/
theorem dropAtAngle_opposite_neg {h k : ℝ} (hh : h ≠ 0) (hk : k ≠ 0) :
    dropAtAngle (h * k / coupR h k) ((h ^ 2 + 2 * k ^ 2) / coupR h k)
        (-Real.arctan (h * k / (h ^ 2 + 2 * k ^ 2))) < 0 := by
  have hr := coupR_pos k hh
  have hD : 0 < h ^ 2 + 2 * k ^ 2 := by positivity
  have hx : 0 < h * k / coupR h k * (h * k / (h ^ 2 + 2 * k ^ 2)) := by
    rw [show h * k / coupR h k * (h * k / (h ^ 2 + 2 * k ^ 2)) =
        (h * k) ^ 2 / (coupR h k * (h ^ 2 + 2 * k ^ 2)) by field_simp]
    have : h * k ≠ 0 := mul_ne_zero hh hk
    positivity
  have hsin : 0 < h * k / coupR h k * Real.sin (Real.arctan (h * k / (h ^ 2 + 2 * k ^ 2))) := by
    rw [Real.sin_arctan, ← mul_div_assoc]
    exact div_pos hx (Real.sqrt_pos.2 (by positivity))
  have hcos := Real.cos_le_one (Real.arctan (h * k / (h ^ 2 + 2 * k ^ 2)))
  have hC : 0 ≤ (h ^ 2 + 2 * k ^ 2) / coupR h k := by positivity
  unfold dropAtAngle
  rw [Real.sin_neg, Real.cos_neg]
  nlinarith [mul_nonneg hC (sub_nonneg.2 hcos)]

/-- Opposite feedback raises Bob's local energy: its drop is negative for `h k ≠ 0`. -/
theorem oppositeDrop_lt {h k : ℝ} (hh : h ≠ 0) (hk : k ≠ 0) :
    (energy (bobHamiltonian h k) (aliceProj 1 *ᵥ groundVec h k) -
        energy (bobHamiltonian h k)
          (bobRot (Real.arctan (h * k / (h ^ 2 + 2 * k ^ 2))) *ᵥ
            (aliceProj 1 *ᵥ groundVec h k))) +
      (energy (bobHamiltonian h k) (aliceProj (-1) *ᵥ groundVec h k) -
        energy (bobHamiltonian h k)
          (bobRot (-Real.arctan (h * k / (h ^ 2 + 2 * k ^ 2))) *ᵥ
            (aliceProj (-1) *ᵥ groundVec h k))) < 0 := by
  rw [oppositeDrop_at_angle]
  exact mul_neg_of_neg_of_pos (dropAtAngle_opposite_neg hh hk)
    (groundVec_dotProduct_self_pos (Or.inl hk))

/-- Opposite feedback extracts strictly less than `E_B (g ⬝ᵥ g)`. -/
theorem oppositeDrop_lt_bobDrop {h k : ℝ} (hh : h ≠ 0) (hk : k ≠ 0) :
    (energy (bobHamiltonian h k) (aliceProj 1 *ᵥ groundVec h k) -
        energy (bobHamiltonian h k)
          (bobRot (Real.arctan (h * k / (h ^ 2 + 2 * k ^ 2))) *ᵥ
            (aliceProj 1 *ᵥ groundVec h k))) +
      (energy (bobHamiltonian h k) (aliceProj (-1) *ᵥ groundVec h k) -
        energy (bobHamiltonian h k)
          (bobRot (-Real.arctan (h * k / (h ^ 2 + 2 * k ^ 2))) *ᵥ
            (aliceProj (-1) *ᵥ groundVec h k))) <
      bobDrop h k * (groundVec h k ⬝ᵥ groundVec h k) :=
  (oppositeDrop_lt hh hk).trans
    (mul_pos (bobDrop_pos hh hk) (groundVec_dotProduct_self_pos (Or.inl hk)))

/-! ### The axis `k = 0` -/

/-- `|00⟩`, a ground state of `hamiltonian h 0` for `h ≥ 0`, where `groundVec h 0` is zero. -/
def axisVec : Fin 4 → ℝ :=
  ![1, 0, 0, 0]

theorem coupR_zero_right {h : ℝ} (hh : 0 ≤ h) : coupR h 0 = h := by
  rw [coupR, show h ^ 2 + (0 : ℝ) ^ 2 = h ^ 2 by ring, Real.sqrt_sq hh]

theorem hamiltonian_mulVec_axisVec {h : ℝ} (hh : 0 ≤ h) : hamiltonian h 0 *ᵥ axisVec = 0 := by
  have hK : hamConst h 0 = 2 * h := by rw [hamConst_eq, coupR_zero_right hh]
  funext i
  fin_cases i <;> simp [mulVec, dotProduct, hamiltonian, hK, axisVec, Fin.sum_univ_four]

/-- Each outcome of Alice's measurement of `|00⟩` has probability `1 / 2`. -/
theorem aliceProj_axisVec_dotProduct_self {μ : ℝ} (hμ : μ ^ 2 = 1) :
    (aliceProj μ *ᵥ axisVec) ⬝ᵥ (aliceProj μ *ᵥ axisVec) = 1 / 2 := by
  simp only [dotProduct, mulVec, aliceProj, one_div, of_apply, cons_val', cons_val_fin_one, axisVec,
      Fin.sum_univ_four, Fin.isValue, cons_val_zero, mul_one, cons_val_one, mul_zero, add_zero,
      cons_val]
  linear_combination (1 / 4 : ℝ) * hμ

/-- On the axis `k = 0, h ≥ 0`, the post-measurement energy of `|00⟩` summed over both outcomes is
`E_A = h^2 / r = h`. -/
theorem injected_derived_axis {h : ℝ} (hh : 0 ≤ h) :
    energy (hamiltonian h 0) (aliceProj 1 *ᵥ axisVec) +
      energy (hamiltonian h 0) (aliceProj (-1) *ᵥ axisVec) = injected h 0 := by
  have hK : hamConst h 0 = 2 * h := by rw [hamConst_eq, coupR_zero_right hh]
  rw [injected, coupR_zero_right hh, pow_two, mul_self_div_self]
  simp only [energy, dotProduct, mulVec, aliceProj, one_div, of_apply, cons_val', cons_val_fin_one,
      axisVec, Fin.sum_univ_four, Fin.isValue, cons_val_zero, mul_one, cons_val_one, mul_zero,
      add_zero, cons_val, hamiltonian, neg_mul, hK, neg_add_cancel, zero_mul, zero_add]
  ring

/-- Bob's local energy of each branch of `|00⟩` is `0` on the axis. -/
theorem bobEnergy_axis {h : ℝ} (hh : 0 ≤ h) (μ : ℝ) :
    energy (bobHamiltonian h 0) (aliceProj μ *ᵥ axisVec) = 0 := by
  have hd : -h + h ^ 2 / coupR h 0 = 0 := by
    rw [coupR_zero_right hh, pow_two, mul_self_div_self]
    ring
  simp only [energy, dotProduct, mulVec, aliceProj, one_div, of_apply, cons_val', cons_val_fin_one,
      axisVec, Fin.sum_univ_four, Fin.isValue, cons_val_zero, mul_one, cons_val_one, mul_zero,
      add_zero, cons_val, bobHamiltonian, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, zero_add]
  rw [hd]
  ring

theorem bobDrop_axis {h : ℝ} (hh : 0 ≤ h) : bobDrop h 0 = 0 := by
  rw [bobDrop, coupR_zero_right hh, show h ^ 2 + 4 * (0 : ℝ) ^ 2 = h ^ 2 by ring, Real.sqrt_sq hh,
    show h ^ 2 + 2 * (0 : ℝ) ^ 2 = h * h by ring, mul_self_div_self, sub_self]

/-- On the axis, no complex final vector of Bob's lowers his local energy: `E_B = 0` there, and
leaving the branch unchanged attains it. -/
theorem bobDrop_upper_axis_complex {h : ℝ} (hh : 0 ≤ h) (μ : ℝ) (w : Fin 4 → ℂ) :
    energy (bobHamiltonian h 0) (aliceProj μ *ᵥ axisVec) -
        (star w ⬝ᵥ ((bobHamiltonian h 0).map Complex.ofReal *ᵥ w)).re ≤
      bobDrop h 0 * (star w ⬝ᵥ w).re := by
  rw [bobEnergy_axis hh]
  linarith [bobShift_energy_nonneg_complex h 0 w]

end QuantumEnergy
