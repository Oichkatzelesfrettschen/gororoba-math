# Plan: derive the two-qubit energy-teleportation energies E_A and E_B in Lean

Claims row: `gororoba-quantum:docs/notes/vacuum_field_run_opportunities.md:101#two-qubit energy teleportation
closed forms` of `ci/claims/ledger.tsv`, status `partial`: its note reads "E_A and E_B are definitions; their
derivation from Alice's measurement and Bob's rotation is not formalized". Module:
`lean/GororobaMath/QuantumEnergy/TwoQubitTeleportation.lean`. Numeric reference: `scripts/qet_two_qubit_reference.py`
of gororoba-quantum, whose `protocol` evaluates the energies from 4 x 4 matrices.

Goal: the row reads `proved` because the module derives `injected h k` from Alice's measurement acting on
`groundVec`, and `bobDrop h k` as both the drop Bob's rotation attains and an upper bound on the drop of Bob's
local energy over every final state of each branch.

This revision follows the red-team reconciliation in `reconciliation.md` beside this file.

## Conventions, each fixed by the reference

- Basis `|00>, |01>, |10>, |11>`, index `2 a + b`, Alice's qubit first (the reference's `np.kron(A, B)`).
- Alice's projector for outcome `mu` with `mu ^ 2 = 1`: `P mu = ((1 + mu X) / 2) kron 1`, the matrix
  `(1/2) !![1, 0, mu, 0; 0, 1, 0, mu; mu, 0, 1, 0; 0, mu, 0, 1]`.
- Bob's rotation `exp(-i phi Y / 2) = !![c, -s; s, c]` with `c = cos (phi / 2)`, `s = sin (phi / 2)`, a real
  matrix; `U phi = 1 kron R phi`. Branch `mu` receives `phi = -mu theta`. The formalization stays over the reals.
- `energy M v = v ⬝ᵥ (M *ᵥ v)`. For a real unit vector `v`, `Tr (v vᵀ M) = energy M v`; the reference's branch state
  `P rho P / p` with `rho = g gᵀ / (g ⬝ᵥ g)` has energy `energy M (P g) / (P g ⬝ᵥ P g)` and weight
  `p = (P g ⬝ᵥ P g) / (g ⬝ᵥ g)`, so the weighted sum is `(sum over mu of energy M (P mu g)) / (g ⬝ᵥ g)` and no density
  matrix enters a statement. The docstring carries this bridge.
- `g = groundVec h k = (k, 0, 0, h - r)`, `g ⬝ᵥ g = 2 r (r - h)`: zero exactly at `k = 0, h >= 0`. Each identity is
  stated unnormalized (multiplied through by `g ⬝ᵥ g`) with no hypothesis; each normalized corollary carries
  `k ≠ 0`.
- `aliceHamiltonian = hamiltonian - bobHamiltonian`; the reference's total Hamiltonian is `H_A + (H_B + V)`.

## Theorems (exact signatures, weakest hypotheses)

1. `coupR_pos_iff (h k : ℝ) : 0 < coupR h k ↔ h ≠ 0 ∨ k ≠ 0`; `coupR_pos` stays for its callers.
2. `aliceProj_mul_self {mu} (hmu : mu ^ 2 = 1) : aliceProj mu * aliceProj mu = aliceProj mu`,
   `aliceProj_add : aliceProj 1 + aliceProj (-1) = 1`, `aliceProj_mul_neg : aliceProj 1 * aliceProj (-1) = 0`,
   `aliceProj_transpose`; `bobRot_transpose_mul (phi) : (bobRot phi)ᵀ * bobRot phi = 1`;
   `bobRot_mul_aliceHamiltonian (phi h k) : bobRot phi * aliceHamiltonian h k = aliceHamiltonian h k * bobRot phi`.
3. `groundVec_dotProduct_self (h k) : g ⬝ᵥ g = 2 * coupR h k * (coupR h k - h)`.
4. `aliceProj_dotProduct_self {mu} (hmu : mu ^ 2 = 1) (h k) : P mu g ⬝ᵥ P mu g = (g ⬝ᵥ g) / 2` (each outcome has
   probability one half).
5. `energy_groundVec (h k) : energy (hamiltonian h k) g = 0`, from `hamiltonian_mulVec_groundVec`.
6. `injected_derived (h k) : energy H (P 1 g) + energy H (P (-1) g) = injected h k * (g ⬝ᵥ g)`, no hypothesis (both
   sides are 0 at `r = 0`); corollary `injected_derived_normalized (hk : k ≠ 0)` with the weights of item 4.
7. `bobEnergy_aliceBranch {mu} (hmu : mu ^ 2 = 1) (h k) : energy (bobHamiltonian h k) (P mu g) = 0`.
8. `energy_bobRot_aliceHamiltonian`: `energy (aliceHamiltonian h k) (bobRot phi *ᵥ v) = energy (aliceHamiltonian h k) v`,
   from items 2, so the drop of the total energy equals the drop of Bob's local energy.
9. `dropAtAngle (a c θ : ℝ) := a * sin θ - c * (1 - cos θ)` and the per-angle identity
   `bobDrop_at_angle (h k θ)`: the summed drop of `bobHamiltonian` over both branches, with branch `mu` rotated by
   `-mu θ`, equals `dropAtAngle (h * k / r) ((h ^ 2 + 2 * k ^ 2) / r) θ * (g ⬝ᵥ g)`, no hypothesis; the same for
   `hamiltonian` through item 8.
10. `bobShift_posSemidef (h k) : (bobHamiltonian h k + bobDrop h k • 1).PosSemidef`: diagonal `s ∓ h` with
    `s = √(h^2 + 4 k^2)` after `(h^2 + 2 k^2) / r` cancels, off-diagonal `2 k`, `(s - h)(s + h) = 4 k^2`; the
    pattern of `hamiltonian_posSemidef`.
11. `bobDrop_upper (h k) {mu} (hmu) (v : Fin 4 → ℝ) : energy (bobHamiltonian h k) (P mu g) - energy (bobHamiltonian h k) v
    ≤ bobDrop h k * (v ⬝ᵥ v)`: over every real final vector, so over every real operation of Bob that keeps the norm.
12. `dropAtAngle_arctan (h k) (hhk : h ≠ 0 ∨ k ≠ 0)`: at `θ* = arctan (A / C)` the value is `bobDrop h k`
    (`Real.cos_arctan`, `Real.sin_arctan`, `√(A^2 + C^2) = √(h^2 + 4 k^2)` by `key_identity`), and the protocol
    theorem `bobDrop_attained`: the summed drop at `θ*` equals `bobDrop h k * (g ⬝ᵥ g)`. With item 11 this pins the
    sign: `phi = +mu θ*` gives `-A sin θ* - ...`, below `bobDrop`.

`noisyDrop` stays outside the row's statement; the Scope paragraph keeps saying `E_B(q)` is not derived, unless
its weighted-mixture identity (`(1 - q) dropAtAngle a c θ + q dropAtAngle a c (-θ)`) costs a few lines once item 9
holds. The ground-space degeneracy at `h = 0` gets a docstring sentence; uniqueness of the ground state is not in the
row.

## Acceptance

- Each theorem above compiles at the signature stated; `#print axioms` of each lists only `propext`,
  `Classical.choice`, `Quot.sound`.
- The claims row reads `proved` with the theorems of items 6, 9, 11 and 12 in its proof column, and
  `ci/check_claims_ledger.py` passes.
- `sh ci/check.sh` passes on the compute workstation; `sh ci/compare_qet_closed_forms.sh` still passes.
- Before any Lean work, `pin_reference.py` beside this file passes against gororoba-quantum's reference at the
  thirteen couplings of `ci/compare_qet_closed_forms.py` (prediction in `prediction.md`).

## Addendum: what landed

The module states the plan's content with these differences from the signatures above.

- Item 2: `bobRot_mul_aliceHamiltonian` is not declared. Item 8 lands as `energy_aliceHamiltonian_bobRot`, proved
  by expanding the quadratic form, which is the invariance `totalDrop_at_angle` needs.
- Item 5 lands as `energy_hamiltonian_groundVec`; item 6's corollary lands as `injected_eq_average`, and both
  normalized corollaries (`injected_eq_average`, `bobDrop_eq_average`) take `k ≠ 0 ∨ h < 0`, the exact set where
  `g ⬝ᵥ g = 2 r (r - h)` is positive.
- Item 11 adds `bobDrop_upper_sum` over both branches and `bobDrop_upper_complex` over every complex final vector,
  through `re_energy_complex`: the energy of a real matrix on `x + i y` is the sum of its energies on `x` and `y`.
- The axis `k = 0, h ≥ 0`, where `g` is zero, uses the ground state `axisVec = |00⟩`: `injected_derived_axis`
  (`E_A = h`), `aliceProj_axisVec_dotProduct_self`, `bobEnergy_axis`, `bobDrop_axis` (`E_B = 0`) and
  `bobDrop_upper_axis_complex`, so the claims row covers every real `h` and `k`. The proof column lists item 11 as
  `bobDrop_upper` beside the summed and complex forms.
- Item 12's scalar optimum stays specialized to `A = h k / r`, `C = (h^2 + 2 k^2) / r` (`dropAtAngle_arctan`); the
  general lemma in `(a, c)` and the `noisyDrop` mixture are not declared.
