# Brief: gororoba-math PR 162, TwoTermGramMoment (head f31f29ddb)

Read first: AGENTS.md, then the sections "Comments, commits and pull-request detail" and "Reviews and merges detail" of gororoba-infrastructure/workspace/reference.md, then AGENTS.md. Work read-only: change no file except your report; never commit, push, stash, submit to a provider or start a cloud resource; spawn no subagents. This host runs no builds, Lean, Python batches or test suites (owner rule): read and reason; where a check needs computation, write the exact command and the output that would confirm or refute the claim, and the orchestrator runs it on the compute host.

Material: worktree worktrees/gororoba-math/two-term-gram-moment on branch two-term-gram-moment; `git diff origin/main...HEAD`. Files: lean/GororobaMath/CayleyDickson/TwoTermGramMoment.lean (new), lean/GororobaMath.lean (one import). Measured on the compute host: `lake build GororobaMath` is warning-free (Lean 4.35.0) and `sh ci/check.sh` passes at f31f29ddb (105 modules, kernel replay). Companion: gororoba-quantum PR 1059 (gororoba_quantum/pathion_gram_moment.py in worktrees/gororoba-quantum/pathion-gram-moment).

## Claims under review (each is a claim, not a fact; justify or falsify it)

1. `repr_e_add_e_mul_e` and `gram_eq`: the coordinates of (e i + e j) * e c and the four-term form of the Gram entry. Status: proved. Falsifier: a statement that does not mean what its docstring says.
2. `gram_self` (2), `gram_partner` (s_i(c) s_j(p) + s_j(c) s_i(p)), `gram_eq_zero`: the three entry kinds for i != j. Status: proved.
3. `sq_partner_entry` and `sum_sq_gram_row`: the partner entry squares to 4 exactly when pairSign c = pairSign (partner c), the aligned condition of TwoTermNullity. Status: proved. Falsifier: a mismatch with `aligned_iff_pairSign`.
4. `sum_sq_gram`: sum over c, d of gram^2 = 4 * 2^k + 8 * alignedPairCount k i j, and `sum_sq_gram_eq_finrank` with the nullity. Status: proved. Question: is the normalization claim in the module docstring (level 5: N = 64 p_2 - 16; per coset pair 1/2 aligned, 1/4 misaligned) correct?
5. Placement and style per gororoba-math AGENTS.md: duplicates of existing library lemmas (xor lemmas, card_bitVec'), naming, docstrings, section variables. Falsifier: a rule broken or a library twin missed.

## Questions to answer

- Which hypotheses can be weakened, and should the e i - e j form be stated?
- Defects with file:line.

Report ranked by consequence, each item tied to a file:line or theorem name, marked proved, computed, measured or hypothesis. Print it as your answer, under 150 lines.
