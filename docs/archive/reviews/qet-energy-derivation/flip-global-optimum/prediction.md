# Prediction: is the rotation family Bob's best unitary under flipped reports?

Written and committed before the probe runs. Evidence class of the run: simulated (float64 numerics), never proved.

## Claim under test

Alice measures `X_A` on the ground state `g` of the two-qubit model of gororoba-quantum
`scripts/qet_two_qubit_reference.py` and reports her bit flipped with probability `q`. For each report
`r = ±1` Bob applies one unitary `U_r ∈ U(2)` on his qubit, chosen independently per report, with complex
entries. The claim: the best extracted energy over every such pair `(U_+, U_-)` equals `E_B(q)`
(`noisyDrop` in `TwoQubitTeleportation.lean`, normalized ground state), the value the Lean theorems
`noisyDrop_upper` and `noisyDrop_attained` give for the reference's rotation family `U_r = R_y(-r θ)`.

Scope: local unitaries alone. A general channel on Bob's qubit (one that dumps energy into an environment) is
outside the claim, and the Lean docstring stays as written whatever the run shows.

## First-principles reduction (the mechanism the prediction rests on)

1. `P_μ g = |μ⟩_A ⊗ φ_μ / √2` with `φ_μ ∝ k|0⟩ + μ (h - r)|1⟩`, `r = √(h² + k²)`: each branch is a product
   state, both branches equally likely.
2. For report `r`, Bob acts on `σ_r = Σ_μ p_μ w(r | μ) |μ⟩⟨μ| ⊗ |φ_μ⟩⟨φ_μ|`. Only `-h Z_B` and `2k X_A X_B`
   see his unitary, so the post-energy is `-h (R b_1)_z + 2k (R b_2)_x` plus a constant, with `R ∈ SO(3)` the
   Bloch rotation of `U`, `b_1` the Bloch vector of `Tr_A σ_r` and `b_2` that of `Tr_A[(X_A ⊗ I) σ_r]`.
   Both lie in the x-z plane because `g` and the projectors are real.
3. The post-energy is `tr(R M)` with `M = b_1 (-h ẑ)ᵀ + b_2 (2k x̂)ᵀ`, nonzero only on the x-z block `M_2`.
   Over `SO(3)` its minimum is `-(s_1 + s_2)` (Wahba's problem; `s_3 = 0` absorbs the determinant sign).
   Over y-rotations it is `-(s_1 + sgn(det M_2) s_2)`; the other branch of `SO(3)` that keeps the plane,
   π-rotations about an in-plane axis, are the reflections `U ∝ cos α X + sin α Z`.
4. `det M_2 = 32 h² k² (r - h)² q (1 - q) / N²` with `N = k² + (h - r)²`, which is nonnegative for
   `0 ≤ q ≤ 1`. So the y-rotations reach the `SO(3)` optimum for each report separately.
5. Hence the prediction: per-report independent optimization over `U(2)` gives nothing beyond `E_B(q)`.

## Inputs

- Points: the reference's 13 couplings at `h = 1` and the 8 `EXTRA_POINTS` of `pin_reference.py`
  (negative `h` and `k` included).
- Flip probabilities: 0, 0.05, 0.1, 0.25, 0.4, 0.5, 0.6, 0.75, 0.9, 1.
- Energies come from the reference module's own `hamiltonians` and `energy`, on density matrices built from its
  `eigh` ground state; the probe never uses the reduction of steps 2 to 4 for the main comparison.
- Search per report: a ZYZ Euler grid of 72 × 36 × 72 points over `SU(2)`, the explicit reflection family
  `cos α X + sin α Z` on 7200 angles, the seeds `I`, `X`, `Z`, Hadamard; then BFGS from the best 8 grid points
  and the seeds, gradient tolerance 1e-12.

## Predicted results and what counts against them

| Check | Prediction | Against |
|---|---|---|
| Baseline | `protocol(h, k, flip=q)["extracted"]` equals the `noisyDrop` closed form within 1e-12 at every point and `q` | any larger difference |
| Known-good control | at `q = 0` the global optimum equals `E_B` within 1e-8 (`bobDrop_upper_complex` bounds it) | a gap above 1e-8 |
| Main | global optimum minus `E_B(q)` at most 1e-8 at every point and `q` | any gap above 1e-8, which refutes step 4 |
| Known-bad control | state of `(h, k)`, Hamiltonian of `(h, -k)`, `q = 0.25`: `det M_2 < 0`, so the global optimum beats the best per-report y-rotation by `2 s_2` (summed over reports) | a gap below 1e-4, or a gap that differs from `2 s_2` by more than 1e-6: the optimizer cannot see a gap |
| Optimizer sanity | the reflection-family maximum never exceeds the global optimum | an excess: the search misses part of `SU(2)` |

A null in the main row means "no counterexample found by a dense grid plus local refinement", stated with the grid
size and tolerance above.
