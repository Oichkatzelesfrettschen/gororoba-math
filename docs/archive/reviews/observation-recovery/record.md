# Review record: exact observation fibers and low-rank residue separation

Pull request 308, branch `algebra/observation-recovery`. Tier T3 (`lean/`), read by `workspace/review_tier.py` of gororoba-infrastructure.

Readers, per the owner's ruling of 2026-12-18 (codex is out of usage until 2026-12-21, so no codex reader and no hosted `@Codex review` round): `agy` on gemini-4-neon-low and the free `opencode/muse-ember-1.1-free` reader on one brief (`brief.md` beside this file), then the Advisor. Both read 1a2e7036e. Neither could run Lean; Muse could not run `git`.

| Claim | agy | Muse | Disposition |
|---|---|---|---|
| 1. `ObservationRecovery`: exact fibers, optimal scalar and coordinate precision, correct decoding on every integer | confirmed | confirmed | holds |
| 2. `LowRankObservation`: the determinant mod 2, rank subadditivity, rank-one separation at three coordinates | confirmed | confirmed as conditional on `hfiber` | holds |
| 3. No existing proof file changes; the fiber of the Cayley-Dickson observation stays a hypothesis | confirmed from the diff (3 files) | unmeasured (no git) | holds on agy's diff reading |

## Findings and dispositions

1. Muse 1, docstrings at `LowRankObservation.lean:109-110` and `:143-145` read the assumed two-class fiber as an observation result: fixed in 66f0e49c5, which states "Given the two-class fiber `hfiber`".
2. Muse 2, `rank_one_same_residues` concludes Gram residues, not vectors (`a` and `-a` share them): fixed in 66f0e49c5, whose docstring says so.
3. Muse 4 and agy's two docstring items, "correct on every integer input", the scale condition and "is full rank": fixed in 66f0e49c5 (`decode_observe` recovers the digits from the observation of every integer; division by `p^v` is exact for `v ≤ s` and the value is zero for `v > s`; the half-shift docstring states the rank sum).
4. agy's two commit-hygiene items, subjects without a component and commits without bodies on 5bc24b642 and 1a2e7036e: Boundary. gororoba-quantum pull request 1299 cites those two commits and the sha256 of `LowRankObservation.lean` at 1a2e7036e, so rewriting them would break a recorded citation; the third commit carries a `component: mechanism` subject and an evidence body.
5. Muse 3, build and byte identity unmeasured: measured below.

## Conjecture

The separation argument uses only that `2^k` times a matrix congruent to the identity mod 2 is invertible over the rationals; the same argument for an odd prime `p` and the shift `p^k I` would give the same rank bound (hypothesis; falsifier: a pair with rank sum below the dimension whose difference is `p^k` times a unit matrix mod `p^(k+1)`).

## Measured

On the compute workstation (Lean 4.35.0), on the files of 66f0e49c5: `lake build --wfail` exits 0 with no warning; the scoped axiom audit reads 18 declarations for `ObservationRecovery` and 13 for `LowRankObservation`, none outside the allow list; `lake env leanchecker --fresh` exits 0 on each module. The verified files have the sha256 of 66f0e49c5 (`ObservationRecovery.lean` d22e0f8e78d6da15…, `LowRankObservation.lean` f6acec8cfb8126b6…). The hosted `build` job is the dispatch-only `lean` route of this repository; `main-gate`, `quick` and `rocq-changed` pass on the pull request.
