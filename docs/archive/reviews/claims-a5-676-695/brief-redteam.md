# Brief of the agy Neon red team

Scrubbed copy: local paths are repository-relative, and the paths of the shared instruction files are named by role.

# Red-team brief: gororoba-math PR 163 (head 9dbf7c2c2), claims-ledger rows for findings A5-670 and A5-676 to A5-695

Read first: the workspace `AGENTS.md`, then gororoba-math `AGENTS.md` and `ci/claims/README.md` (the placement clauses and rules).
Work read-only: change no file, never commit, push or stash, spawn no subagents, run no computation (read files and git only).
Write your report as your final answer.

Material: worktree the worktree (branch claims/a5-676-695); diff with `git -C the worktree diff origin/main...HEAD -- ci/claims/ledger.tsv ci/claims/README.md ci/claims/expected_sources.py`.
The findings rows are in gororoba-quantum at commit 36fa79c79: `git -C <gororoba-quantum checkout> show 36fa79c79:docs/evidence/a5-exceptional-fibers/ledger.tsv`
(rows A5-670, A5-676 to A5-695); the Lean declarations cited are in `lean/GororobaMath/CayleyDickson/ScalarMutation.lean` and `ScaledPairAnnihilator.lean`.

## Claims to break

1. Each of the 21 new rows has the placement, clause and status that the README clauses and the precedent rows (A5-666, A5-667, A5-668, A5-671) give it. Falsifier: a row whose findings status, quantifier or statement class calls for another placement or status.
2. Rows marked `proved` or `partial` name declarations that state what the note says they state: A5-684 (mutMul_eq_zero_iff), 685 (mutMul_eq_zero_iff_mul_scaleRe_inv), 686 (dot_mutMul_of_re_eq_zero), 687 (exists_mutMul_equiv_iff, star_mutMul, trace_mutLeft_comp_self), 688 (sum_dot_mutMul_e_self), 692 (re_halves_eq_zero_of_mk_mul_eq_zero), 693 (mutMul_scaleRe_of_re_eq_zero). Falsifier: a declaration whose statement does not cover the claimed part, or a `proved` row (687) whose declarations miss part of the findings statement.
3. Each statement cell is the findings statement cut to 30 words with `...`. Falsifier: a mismatch.
4. The README counts (668 rows: 19 lean owed, 23 lean partial, 4 lean proved, 1 both owed, 1 both partial, 195 none, 414 rocq owed, 9 rocq partial, 2 rocq proved) match the file. Falsifier: another count.

Report ranked by consequence, each finding with file:line and the rule it breaks, under 80 lines.
