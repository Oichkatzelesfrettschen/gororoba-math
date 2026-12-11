# Review: the Gram spectrum bound from the doubling norm bound

Pull request 204 (`cd-moment-spectrum-facts`) proves the four BCDI facts (arXiv 0905.2987) that PR 201 took as
hypotheses, and the step from M_a = (L_a)^T L_a to its eigenvalues: `Tower.trace_gram_mul_gram_le_of_unit` states
tr M_a^2 <= d^2/8 - d + 8 for every unit a at level n >= 3. Tier T3 (a proof). codex (gpt-6.2-sol, high) and agy
(gemini-4-neon-high) read e1751a5a2 from one brief; the owner declined further readers; the Advisor reads last.

## Findings and outcomes

| # | Reader | Finding | Outcome |
|---|---|---|---|
| 1 | codex, agy | The full gate had passed on 9c627d5f2, before the final theorem; the run on e1751a5a2 was in progress | Resolved: `sh ci/check.sh` passed on e1751a5a2 and again on 743c0766a (132 modules built with no warning, axiom audit, kernel replay of 132 modules with the fixture rejected) |
| 2 | codex, agy | The ledger note credits a quaternion action of L_i and L_a on every eigenspace; the proof uses L_(a')/sqrt(nu) only at nu > 0, the kernel at 0, and the shift by the complex part | Fixed in 743c0766a: the note names the shift, the kernel case and the action at nu > 0 |
| 3 | codex | The gororoba-quantum claim `cd-alternativity-spectral-bound` says zero divisors attain the bound at d = 8, where every unit octonion attains 8 and none is a zero divisor; its boundary still describes the conditional theorem of PR 201 | Boundary: gororoba-quantum's record; the citation change there after this merge corrects both |
| 4 | codex, agy | Module docs: the MulNormBound title bounds the squared norm; the quarter-family theorem takes any finite family; the shift is the unnormalized Lemma 3.5; anticommutation is the conjugate-linearity of Lemma 2.5; Lemma 3.18 gives invariance and invertibility | Fixed in 743c0766a; Lemmas 2.5, 3.5 and 3.18 checked against arXiv 0905.2987v1, and the docs cite Proposition 3.10 for the eigenspace shift |
| 5 | agy | An unused `have` in `gramEnd_add_cs`; `card_bitVec` and `finrank_tower` duplicate `Tower.finrank_eq`; `gram_mulVec_repr` is proved twice | Fixed in 743c0766a: one lemma in GramSpectrumBound serves both modules |
| 6 | agy | The norm-bound helpers and the ring identities hold over any ordered commutative ring with trivial star, not only the reals | Boundary: the claim is over the reals; a generalization is later work with no consumer yet |

Both readers trace every claim of the brief to source and refute each falsifier: the doubling induction uses only
identities true at every level; the quarter family sums to a quarter of the whole; the eigenvalues summed and the
eigenspaces counted belong to the same map `Matrix.toEuclideanLin (gram a)`; the IsScalarTower step agrees with the
submodule's real structure; the final statement assumes only n >= 3 and dot a a = 1, and `a = 1` instantiates it.

## Results and hypotheses the review adds

- Strictness for n >= 5 (codex and agy, written deductions, the same as the PR 201 record): equality forces a kernel of
  dimension d - 12, above the bound d - 4n + 4 of `Tower.finrank_ker_mulLeft_add_le`.
- Hypothesis (agy): with the reflection rho(c, d) = (c, -d), |a y|^2 + |a rho(y)|^2 is twice the sum of four level-n
  squared norms, so an eigenvector at the cap 2^(n-3) maps under rho into ker L_a. Falsifier: a pair at n >= 4 at the cap
  with a rho(y) != 0. Cheapest test: a short Lean lemma beside `dot_mul_self_le`.
- Hypothesis (agy): the top two blocks satisfy mu_1 + mu_2 <= 3 * 2^(n-4), which at n = 5 would give 88 through the same
  polytope. Falsifier: a unit of A_5 whose largest and fifth-largest eigenvalues sum above 6. Cheapest test: seeded
  maximization of lambda_1 + lambda_5 on S^31.
- Hypothesis (codex): for n >= 5 a unit at the eigenvalue cap has maximal nullity. Falsifier: an integer b at n = 5 with
  G_b - 4|b|^2 singular and rank G_b > 16.

## Advisor

The Advisor finds no defect in the proof or the statement and asks for:

- a check of the branch against current main, since PR 203 also edits the claims ledger: main holds no commit the branch
  lacks, the pull request merges cleanly, and no ledger row calls the spectral bound partial;
- this record committed and the pull-request body brought to the final head before the hosted round;
- the citation of Proposition 3.10 beside Lemma 3.5: added;
- the gororoba-quantum follow-up to carry codex finding 3 and a stray conflict marker in that repository's review index.

## Validation

On an x86-64 Linux host with Lean 4.35.0 and Mathlib v4.35.0:

- `lake build --wfail GororobaMath.CayleyDickson.GramEigenspaceQuaternion` (and its two new imports): pass on 743c0766a.
- `sh ci/check.sh` with ruff 0.14.11: pass on 9c627d5f2, e1751a5a2, 743c0766a and the head that adds this record.
- `lake comparator`: not run; no challenge module states this theorem.
