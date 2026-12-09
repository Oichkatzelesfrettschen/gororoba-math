# Result: Bob's unitaries under flipped reports

Run of `probe.py` against `prediction.md` (both beside this file, committed before the run). Evidence class:
simulated, float64; the main row is a null of a dense search, not a proof.

## Run

- Reference: gororoba-quantum `scripts/qet_two_qubit_reference.py`, SHA-256
  `ab5911e786d7573354100896f8b5a0fa9a2a9e70ef6f296c87106fff818ffb9a` (recorded in `result.json`).
- Probe SHA-256 `73278bab2c2eae4fc83bb26526d661cd3a0b887409cd04031abd9ca204a30a70`, run on an aarch64 Linux host,
  Python 3.14, numpy 2.5.4, scipy 1.18.1, BLAS threads 1; exit 0 in 101 s.
- A first run stopped with a `TypeError` in the control's y-rotation refinement (scipy passes a length-1 array);
  the fix indexes it, and no prediction or threshold changed. The main rows of that run were not written.

## Outcome against the prediction

| Check | Predicted | Measured |
|---|---|---|
| Baseline, 130 cases | `protocol(..., flip=q)` equals `noisyDrop` within 1e-12 | largest difference 3.55e-15 |
| Known-good, `q = 0` | gap at most 1e-8 | largest gap 1.78e-15 |
| Main, 21 points × 10 flips | gap at most 1e-8 | largest gap 1.78e-15, smallest -1.33e-15 |
| Known-bad, `q = 0.25` | gap at least 1e-4 and equal to `2 s_2` within 1e-6 | (1, 1): 0.875826438 against 0.875826438; (1, 0.5): 0.553921276 against 0.553921276; (3, 4): 2.446106995 against 2.446106995 |
| Sanity | reflection family never above the global optimum | reflection best minus global at most -2.85e-10 |

Every row held. Over one independent `U(2)` per reported bit, the search found nothing above `E_B(q)` at any point
or flip probability, while the same search found the predicted gap on the planted states where `det M_2 < 0`.

## What the result supports

- Simulated: within the grid and refinement of `prediction.md`, `E_B(q)` is Bob's best extraction over every pair
  of local unitaries, one per report, in this model.
- Analytic, not machine-checked: the Wahba reduction of `prediction.md` (steps 1 to 4) gives the same statement for
  all `h`, `k` and `0 ≤ q ≤ 1`, because `det M_2 = 32 h² k² (r - h)² q (1 - q) / N² ≥ 0`. The probe's control
  confirms the reduction's other branch: when the sign of `det M_2` turns, the reflections `cos α X + sin α Z`
  beat every y-rotation by `2 s_2`.
- Prior art in the workspace: gororoba-quantum `scripts/qet_passivity_controls.py` already poses Bob's best
  record-independent unitary as a Kabsch problem in the same Bloch variables. The step added here is the
  record-dependent case under flipped reports and the sign of `det M_2`.
- Outside the result: general channels on Bob's qubit, and any Lean statement beyond the rotation family.

## Direct estimator of the extracted energy

The two readings of "spectator" get separate answers. Each step names its evidence class.

- Alice's qubit, under an operation local to Bob (exact, no-signaling): a unitary or channel on Bob's qubit leaves
  Alice's reduced state, and so `⟨H_A⟩`, unchanged. The total drop then equals the drop of `L = ⟨H_B + V⟩`, read
  from the `Z_B` and `X_A X_B` settings after Bob's operation. An unchanged reduced state still leaves
  `⟨X_A X_B⟩` free to change, and the extracted energy lives in that term together with `⟨Z_B⟩`.
- The coupling term needs Alice's true outcome `μ`, never the reported bit (exact, from the branch states):
  after her projective measurement `⟨X_A X_B⟩ = μ ⟨X_B⟩` in each branch, while the report differs from `μ` with
  probability `q`. `qet_passivity_controls.py` already requires `X_A` read again at the end of each circuit for
  that reason, since a substituted report turns a broken readout into an apparent excess.
- Alice's qubit, under an operation that changes her reduced state (inference): the operation is then not local
  to Bob (crosstalk, a stray two-qubit term, leakage). The total change stays directly estimable from two settings,
  the Z basis on both qubits (`Z_A`, `Z_B`) and the X basis on both (`X_A X_B`), but it no longer equals Bob's local drop, and the
  passivity and conservation floors that give the drop its meaning stop applying. The cheap falsifier is
  `⟨Z_A⟩` in the feedback arm against the same arm without Bob's rotation: no-signaling makes them equal, so a
  difference beyond shot noise exposes a nonlocal error before any energy is attributed to Bob.
- Idle hardware qubits outside the model (inference): they sit outside `H`, so a change of their reduced state is
  an error channel, not extracted energy. A direct estimator of the encoded `H` ignores them by construction; a
  control that measures them bounds the leakage the encoding misses.
