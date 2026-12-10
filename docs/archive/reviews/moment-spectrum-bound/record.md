# Review: the quartic moment bound from the spectrum blocks

Pull request 201 (`cayley-dickson-moment-spectrum-bound`) adds `lean/GororobaMath/CayleyDickson/MomentSpectrumBound.lean`:
the bound tr M_a^2 <= d^2/8 - d + 8 for a family that meets the four BCDI facts about the spectrum of
M_a = (L_a)^T L_a. Tier T3 (a proof). codex (gpt-6.2-sol, high) and agy (gemini-4-neon-high) read b44ce1fa0 from one
brief; the Advisor reads last.

## Findings and outcomes

| # | Reader | Finding | Outcome |
|---|---|---|---|
| 1 | agy | `ci/claims/expected_sources.py` has no pin for the moment record, so the on-demand check exits 1 on the new row | Fixed: `QUANTUM_MOMENT` pins it at gororoba-quantum d2b6905fb; the check matches all 1473 sources |
| 2 | codex | The ledger note says the four facts are hypotheses but not that equating tr M_a^2 with the sum of squares needs a matrix-to-spectrum theorem | Fixed: the note names that step as open, with Proposition 3.9 |
| 3 | codex, agy | The equality case in the module docstring names a third block that does not exist at d = 8, and the box lemma's equality case fails for families of zero or one member | Fixed: both docstrings state the cases by size |
| 4 | agy | BCDI Proposition 3.9 (M_a symmetric and positive semidefinite, so eigenvalues listed with multiplicity) stays implicit | Fixed: the convention paragraph cites it and says the identification of the family with the spectrum is not proved here |

Both readers confirm the box lemma and its case split (agy by an exact SymPy expansion of both branch gaps and 10,000
random families; codex by 995 admissible integer families), the faithfulness of the encoding of Propositions 3.13,
3.17, 3.20 and Corollary 4.8, the sharpness arithmetic (8, 24, 104, 456), the line and digest of the ledger row, and the
proof hygiene.

## A result the review adds

codex shows that the bound is strict on actual spectra from A_5 on. Equality in the vertex case forces one block at
d/8, one at d/8 - 1 and d - 12 zero eigenvalues, and a zero eigenvalue of M_a is a kernel vector of L_a; the annihilator
bound `Tower.finrank_ker_mulLeft_add_le` caps that kernel at d - 4n + 4, which is below d - 12 for n >= 5. This is a
written deduction from a library theorem, consistent with the measured A_5 maximum 88 below the bound 104; no theorem
of the pull request states it.

## Validation

On an aarch64 Linux host with Lean 4.35.0 and Mathlib v4.35.0:
- at b44ce1fa0, `sh ci/check.sh` passed in 813 s, after a first run stopped at the replay fixture on a 0-byte
  `ReplayFixture.setup.json` that the fixture's own build, run alone, did not reproduce;
- at c70b4e41a, `lake build --wfail GororobaMath`, `lake env leanchecker GororobaMath.CayleyDickson.MomentSpectrumBound`
  and `sh ci/check.sh --quick` passed;
- `ci/claims/expected_sources.py` against both checkouts matched all 1473 sources.
