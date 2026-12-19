# Brief: gororoba-math PR 371, a moment upper bound on the Gram mass beyond four

Read first: the workspace AGENTS.md, then gororoba-math/AGENTS.md ("Proof hygiene", "Statements and proofs"). Work read-only: change no file except your report; never commit, push, stash or start a cloud resource; spawn no subagents. You may run git and read files. Lean is not installed on this host, so judge by reading the source; exact arithmetic by hand or with a calculator tool is welcome. Keep the review under 20 minutes.

Material: the current worktree, branch cayleydickson/gram-upper-bound. Read it through `git diff origin/main...HEAD`: one new theorem `GramLimit.gramUpper` in lean/GororobaMath/CayleyDickson/GramTail.lean, beside the existing lower bound `gramTail` of the same file. The work row asks for an upper enclosure of the mass of the limiting Gram law above four from its moments zero to six.

## Claims under review (each is a claim, not a fact; justify or falsify it)

1. The pointwise majorant is valid: with Q(x) = 8589885241455x³ − 25645328554860x² + 13991143394370x − 12118769228, Q(4) = 195379853383612, Q(4 + y) ≥ Q(4) for y ≥ 0, and Q(4)² · 1_(4,∞)(x) ≤ Q(x)² for every real x. Status: Lean accepts the proof (warnings as errors, exit 0; axioms propext, Classical.choice, Quot.sound). Falsifier: an arithmetic error in Q(4) or in a coefficient of Q(4 + y) − Q(4), or a step that the Lean proof would not need to be true for.
2. The seven coefficients in the theorem expand Q² exactly, and the final constant 5637793722697 / 195379853383612 equals (Σ coeff_k · m_k) / Q(4)² with the stated moments m_0..m_6, reduced. Falsifier: a mismatch in any coefficient or in the final quotient.
3. The hypotheses are the right ones: integrability of x^k for k ≤ 6 and the seven moment values; no hypothesis is vacuous or contradictory (for example, the moment sequence must be a valid Hankel-positive sequence for some measure to exist). Falsifier: the stated moments admit no measure, which would make the theorem vacuous.
4. The PR body and docstring state the scope correctly: a conditional bound on the moments, not yet instantiated with the limiting law's moments. Falsifier: text that claims more.

## Report

For each claim: CONFIRMED, REFUTED or UNPROVEN, with file:line evidence and the arithmetic you checked. Then any other defect, with severity. Write plain text to stdout.
