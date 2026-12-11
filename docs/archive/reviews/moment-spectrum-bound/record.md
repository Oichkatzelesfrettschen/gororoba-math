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
| 5 | agy | `sum_sq_le_of_box` assumes `c ≤ S`, which the inequality does not need | Fixed: the hypothesis is gone; `S ≥ 0` comes from the nonnegative rest of the family, and the docstring states the equality cases under `c ≤ S`. `hd` and `hm` of the spectrum theorem follow from the fibers and the sum, so keeping them loses no generality |

Both readers confirm the box lemma and its case split (agy by an exact SymPy expansion of both branch gaps and 10,000
random families; codex by 995 admissible integer families), the faithfulness of the encoding of Propositions 3.13,
3.17, 3.20 and Corollary 4.8, the sharpness arithmetic (8, 24, 104, 456), the line and digest of the ledger row, and the
proof hygiene.

## A result the review adds

codex shows that the bound is strict on actual spectra from A_5 on. Equality forces one block at d/8, one at d/8 - 1
and d - 12 zero eigenvalues, and over the reals a zero eigenvalue of M_a = (L_a)^T L_a is a kernel vector of L_a.
`Tower.finrank_ker_mulLeft_add_le` (`AnnihilatorBound.lean`, BDI Proposition 9.10) states
`finrank ker L_x + 4 n <= 2 ^ n + 4` for nonzero x at level n >= 2, a kernel of at most d - 4n + 4, which is below d - 12
for n >= 5. The library theorem is read as stated; the equality analysis is a written deduction that no theorem of the
pull request states. It agrees with the A_5 maximum 88, below the bound 104, that gororoba-quantum proves in its
four-block record.

agy names a route to each of the four facts from theorems the library holds: the trace identity
`Tower.trace_transpose_mul_toMatrix_mulLeft` for the sum, `Tower.mul_star_eq_dot` for the eigenvalue 1, an
induction from `Tower.dot_mul_self_of_le_three` for the interval, and `Module.four_dvd_finrank_of_quaternion` with
`Tower.four_dvd_finrank_ker_mulLeft_mk` for the blocks of four. These are hypotheses for later work.

## Validation

On an aarch64 Linux host with Lean 4.35.0 and Mathlib v4.35.0:
- at b44ce1fa0, `sh ci/check.sh` passed in 813 s, after a first run stopped at the replay fixture on a 0-byte
  `ReplayFixture.setup.json`. The fixture's own build, run alone, wrote a 241-byte file, and the host's user and kernel
  journals show no out-of-memory kill or scope failure in that window, so the mechanism is not identified;
- at c70b4e41a, `lake build --wfail GororobaMath`, `lake env leanchecker GororobaMath.CayleyDickson.MomentSpectrumBound`
  and `sh ci/check.sh --quick` passed;
- `ci/claims/expected_sources.py` against both checkouts matched all 1473 sources.

## Advisor

The Advisor read last. It rechecked the box lemma's two branches and the block arithmetic (c = m/2, S = m - 1). It asked
for:
- a disposition of every item of agy's report (finding 5 and the routes above);
- the removal of `c ≤ S` from the box lemma (finding 5);
- a reading of the annihilator theorem behind the strictness deduction (above);
- the review files kept out of this public checkout;
- a journal read for the empty fixture file (Validation).

Each is done. At 723ea74d2, `lake build --wfail GororobaMath`, the replay of the module and `sh ci/check.sh --quick`
pass, and both theorems depend on `propext`, `Classical.choice` and `Quot.sound` alone.
