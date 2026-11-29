# Brief: gororoba-math PR 164, AnticommutatorNullity (head 862c2860b)

Read first: AGENTS.md, then the sections "Comments, commits and pull-request detail" and "Reviews and merges detail" of gororoba-infrastructure/workspace/reference.md. Work read-only: change no file except your report; never commit, push, stash, submit to a provider or start a cloud resource; spawn no subagents. This host runs no builds, Lean, Python batches or test suites (owner rule): read and reason; where a check needs computation, write the exact command and the output that would confirm or refute the claim, and the orchestrator runs it on the compute host.

Material: worktree worktrees/gororoba-math/anticommutator-nullity on branch anticommutator-nullity; `git diff origin/main...HEAD`. Files: lean/GororobaMath/CayleyDickson/AnticommutatorNullity.lean (new), lean/GororobaMath.lean (one import). Measured on the compute host: `lake build GororobaMath.CayleyDickson.AnticommutatorNullity` is warning-free (Lean 4.35.0) and `sh ci/check.sh` passes at 862c2860b (110 modules, kernel replay). Independent exact integer check (cd_core.left_mult_matrix_exact, every pair 1 <= i < j < D): ||L_i L_j + L_j L_i||_F^2 = 8 N(e_i + e_j) with zero violations at D = 8, 16, 32, 64. Companion: TwoTermGramMoment.lean (merged PR 162).

## Claims under review (each is a claim, not a fact; justify or falsify it)

1. `e_mul_e_mul_e_signed`: e p * (e q * e c) = ±e (p ^^^ (q ^^^ c)) with sign negSign q c xor negSign p (q ^^^ c). Status: proved. Falsifier: a sign convention that disagrees with `e_mul_e` or with `e_mul_e_mul_e` of AssociatorPhase.lean.
2. `anticommEntry` is entry (d, c) of the matrix of L_i L_j + L_j L_i, and `anticommEntry_eq` gives its single entry per column at partner i j c. Status: proved. Falsifier: the definition computes a different operator than the docstring names (for example L_j L_i twice, or a transposed index).
3. `xor_signs_eq_iff`: for nonzero i, j the two product signs agree exactly when `misaligned k i j c = false`. Status: proved. Question: are i ≠ 0 and j ≠ 0 both needed, and is i ≠ j needed here?
4. `sum_sq_anticommEntry`: sum of squares = 8 * alignedPairCount k i j for distinct nonzero i, j; `sum_sq_anticommEntry_eq_finrank` with the nullity of e i + e j. Status: proved. Question: is the module docstring's reading (the Clifford relation of L_i and L_j holds exactly when e_i + e_j is not a zero divisor; at i = 0 the norm is 4 * 2^k) correct, and does it overclaim over rings where 2 is a zero divisor?
5. Placement and style per gororoba-math AGENTS.md: duplicates of existing library lemmas (`e_mul_e_mul_e`, a private repr lemma that mirrors one in TwoTermGramMoment.lean), naming, docstrings, section variables and `omit` use. Falsifier: a rule broken or a library twin missed.

## Questions to answer

- Is the identity new relative to the repository (grep lean/ for anticommutator, Clifford, commPhase lemmas such as AnticommutingAssociator.lean)? Does an existing theorem already give it in another form?
- Defects with file:line.

Report ranked by consequence, each item tied to a file:line or theorem name, marked proved, computed, measured or hypothesis. Print it as your answer, under 150 lines.
