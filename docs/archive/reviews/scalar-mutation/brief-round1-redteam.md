# Brief of the first round (agy Neon red team)

Scrubbed copy: local paths are repository-relative, and the paths of the shared instruction files are named by role.

# Brief: gororoba-math PR 160, ScalarMutation (head 385034e74)

Read first: the workspace `AGENTS.md`, then the sections "Comments, commits and pull-request detail" and "Reviews and merges detail" of the workspace reference, then gororoba-math:AGENTS.md. Work read-only: change no file except your report; never commit, push, stash, submit to a provider or start a cloud resource; spawn no subagents. This host runs no builds, Lean, Python batches or test suites (owner rule): read and reason; where a check needs computation, write the exact command and the output that would confirm or refute the claim, and the orchestrator runs it on the compute host.

Material: worktree the gororoba-math worktree on branch scalar-mutation-annihilators; `git diff origin/main...HEAD`. Files: lean/GororobaMath/CayleyDickson/ScalarMutation.lean (new), lean/GororobaMath.lean (one import). Measured on the compute host: `lake build GororobaMath` completes warning-free (Lean 4.35.0) and `sh ci/check.sh` passes (104 modules, axiom audit, kernel replay). The companion record is gororoba-quantum PR 1057, docs/evidence/a5-scalar-mutation/README.md in the gororoba-quantum worktree.

Role: red-teamer. Try to break each claim: construct counterexamples, find hidden assumptions, and attack the controls; a claim you cannot break is reported as such with what you tried.

## Claims under review (each is a claim, not a fact; justify or falsify it)

1. `mutMul_eq_zero_iff`: over an ordered field, t != 0: mutMul t x y = 0 iff x * y = 0, where mutMul t x y = (1 + t) • (x * y) + (1 - t) • (y * x). Status: proved in Lean. Falsifier: a hypothesis that is stronger than needed or vacuous, or a statement that does not say what the docstring claims.
2. `mutMul_eq_zero_iff_mul_scaleRe_inv`: for pure x over a field with 2 != 0 and t != 0, the mutated kernel is the original kernel with its real coordinate times t. Status: proved. Falsifier: as above.
3. `dot_mutMul_of_re_eq_zero`, `star_mutMul`, `dot_mutMul_left_of_re_eq_zero`, `sum_dot_mutMul_e_self` (Hilbert-Schmidt norm 4 (2 + (2^k - 2) t^2) dot u u). Status: proved.
4. `sq_eq_sq_of_mutMul_equiv`: char 0, k >= 2, a linear automorphism fixing 1 and carrying mutMul s to mutMul t forces s^2 = t^2. Status: proved. Question: is the statement the right notion of isomorphism of the algebras (x *_t y is half of mutMul), and is any hypothesis removable?
5. Placement and style per gororoba-math AGENTS.md ("Statements and proofs", the placement axes, docstrings, naming, `omit` usage, the primed lemma mul_add_mul_of_re_eq_zero' beside the existing Tower.mul_add_mul_of_re_eq_zero of PureDoublingTransport.lean). Falsifier: a rule of that file the change breaks, or a duplicate of an existing library theorem.

## Questions to answer

- Which hypotheses can be weakened (ordered field to a domain with positive-definite trace form; char 0 to 2 and 2^k - 2 invertible)?
- Does the module deserve a rows entry in docs/plans/lean-generalizations.tsv or ci/claims/ledger.tsv by the repository's rules?
- Conjecture: a classification of all unital products on Tower K k with the same zero products (beyond scalar mutation), with falsifier and cheapest test.
- Defects with file:line.

Report ranked by consequence, each item tied to a file:line or theorem name, marked proved, computed, measured or hypothesis. Print it as your answer, under 200 lines.
