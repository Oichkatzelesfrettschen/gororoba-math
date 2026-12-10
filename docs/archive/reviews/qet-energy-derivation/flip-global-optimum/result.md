# Result: Bob's unitaries under flipped reports

Run of `probe.py` against `prediction.md` (both beside this file). Evidence class: simulated,
float64. The main row is a null of a dense search, not a proof.

## Runs

- Reference: gororoba-quantum `scripts/qet_two_qubit_reference.py`, SHA-256
  `ab5911e786d7573354100896f8b5a0fa9a2a9e70ef6f296c87106fff818ffb9a`.
- Points: the reference's 5 couplings at `h = 1` and the 8 `EXTRA_POINTS` of `pin_reference.py`
  (in `docs/archive/reviews/qet-energy-derivation/` here), 13 points in all, times 10 flip
  probabilities: 130 cases. `prediction.md` says "13 couplings"; the reference defines 5, and the
  probe used the reference's tuple, so the inputs are as coded, not as that line reads.
- Run 1, with the probe of commit `e3007938d` (committed with the prediction): stopped by a
  `TypeError` in the control's y-rotation refinement, since scipy passes a length-1 array. The main
  rows of that run were not written.
- Run 2: the one-line repair (`t` to `t[0]`), exit 0 in 101 s. The prediction and thresholds
  precede it; the exact probe bytes of that run were not committed before it.
- Run 3, the retained `result.json`: the main check made two-sided after review (`abs(gap)` in place
  of `gap`, since the reference rotation is feasible and a gap below `-1e-8` would mean a missed
  optimum), and the probe digest recorded. Probe SHA-256
  `c1c07355a855e2a59d0702a8d8d396447a88e50e98c68c2dca2c48780965504f`; exit 0 in 99 s with numbers identical to run 2. Host: aarch64 Linux, Python 3.14, numpy 2.5.4, scipy 1.18.1, BLAS
  threads 1.

## Outcome against the prediction

| Check | Predicted | Measured (run 3) |
|---|---|---|
| Baseline, 130 cases | `protocol(..., flip=q)` equals `noisyDrop` within 1e-12 | largest difference 3.55e-15 |
| Known-good, `q = 0` | abs(gap) at most 1e-8 | 1.78e-15 |
| Main, 13 points x 10 flips | abs(gap) at most 1e-8 | largest 1.78e-15, smallest gap -1.33e-15 |
| Known-bad, `q = 0.25` | gap at least 1e-4, equal to `2 s_2` within 1e-6 | (1, 1): 0.875826438 vs 0.875826438; (1, 0.5): 0.553921276 vs 0.553921276; (3, 4): 2.446106995 vs 2.446106995 |
| Sanity | reflection family never above the global optimum | reflection best minus global at most -2.85e-10 |

Every row held. Over one independent `U(2)` per reported bit, the search found nothing above
`E_B(q)` at any of the 130 cases, while the same search found the predicted gap on the planted
states where `det M_2 < 0`.

## Corrections to the reduction of `prediction.md`

`prediction.md` stays as committed; these corrections come from the review of the pull request.

- Normalization: `sigma_r` carries its outcome weight `p_mu = 1/2`, so `tr sigma_r = 1/2`. For
  that state `det M_2 = 8 h^2 k^2 (r - h)^2 q (1 - q) / N^2`; the coefficient 32 belongs to the
  normalized report state `2 sigma_r`. With `N = k^2 + (h - r)^2 = 2 r (r - h)` the value is
  `2 h^2 k^2 q (1 - q) / r^2`. The sign, and so the conclusion, is unchanged.
- Domain: `N > 0` exactly when `k != 0` or `h < 0`, where the ground vector is nonzero. On
  `k = 0, h >= 0` the reduction's `N` vanishes; there both drops are 0 and `axisVec` carries the
  state.
- Missing step: the per-report y-rotation optima sit at opposite angles, `phi_- = -phi_+`,
  because `1 - 2q` enters the report's state with the sign of the report. That is what lets the
  reference's tied family `R_y(-r theta)` reach the sum of the two per-report optima.
- `r` names both the report bit and `sqrt(h^2 + k^2)` in `prediction.md`; here `r` is the
  square root and the report is `r = +-1` only where the text says "report".

## What the result supports

- Simulated: within the grid and refinement of `prediction.md`, `E_B(q)` is Bob's best
  extraction over every pair of local unitaries, one per report, at the 13 points.
- Analytic, not machine-checked: the Wahba reduction (Wahba's problem: the rotation that best aligns
  two vector sets, solved by the singular values of `M`) with the corrections above gives the same
  statement for every `(h, k)` with `k != 0` or `h < 0` and every `0 <= q <= 1`, since
  `det M_2 >= 0`. The control confirms the reduction's other branch: when the sign of `det M_2`
  turns, the reflections `cos(a) X + sin(a) Z` beat every y-rotation by `2 s_2`.
- Prior art in the workspace: gororoba-quantum `scripts/qet_passivity_controls.py` poses Bob's best
  record-independent unitary as a Kabsch problem in the same Bloch variables. The step added here is
  the record-dependent case under flipped reports and the sign of `det M_2`.
- Lean (`TwoQubitTeleportation.lean`) states the optimum over the feedback rotations alone.
- Outside every statement: general channels on Bob's qubit (a channel can export energy to an
  environment), which neither the Lean file nor the probe covers.

## Direct estimator of the extracted energy

"Spectator" has two readings; each gets its own answer, with its evidence class.

- Alice's qubit, under an operation local to Bob (exact, no-signaling): a unitary or channel on
  Bob's qubit leaves Alice's reduced state, and so `<H_A>`, unchanged. The total drop then equals
  the drop of `L = <H_B + V>`, read from the `Z_B` and `X_A X_B` settings before and after Bob's
  operation. The ideal ground state has `L = 0` before, but a prepared state need not, so the
  reference arm is measured, not assumed. An unchanged reduced state still leaves `<X_A X_B>` free
  to change; the extracted energy lives in that term together with `<Z_B>`.
- The coupling term needs Alice's true outcome `mu`, never the reported bit (exact, from the branch
  states): after her projective measurement `<X_A X_B> = mu <X_B>` in each branch, while the report
  differs from `mu` with probability `q`. `qet_passivity_controls.py` already requires `X_A` read
  again at the end of each circuit, since a substituted report turns a broken readout into an
  apparent excess.
- Alice's qubit, under an operation that changes her reduced state (inference): the operation is
  then not local to Bob (crosstalk, a stray two-qubit term, leakage). The total change stays
  directly estimable from two settings, the Z basis on both qubits (`Z_A`, `Z_B`) and the X basis
  on both (`X_A X_B`), but it no longer equals Bob's local drop, and the passivity and conservation
  floors that give the drop its meaning stop applying. The cheap falsifier is `<Z_A>` in the
  feedback arm against the same arm without Bob's rotation: no-signaling makes them equal, so a
  difference beyond shot noise exposes a nonlocal error that moves `<H_A>`. An error that commutes
  with `Z_A` (a `Z_A Z_B` crosstalk term) leaves `<Z_A>` and `<H_A>` alone and passes that check,
  so an unchanged `<Z_A>` does not certify the whole reduced state.
- Idle hardware qubits outside the model (inference): they sit outside `H`, so a change of their
  reduced state is an error channel, not extracted energy. A direct estimator of the encoded `H`
  ignores them by construction; a control that measures them bounds the leakage the encoding misses.
