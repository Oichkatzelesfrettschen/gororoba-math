# Brief: gororoba-math PR 308, branch algebra/observation-recovery

Read first: AGENTS.md, then gororoba-infrastructure/workspace/reference.md ("Comments, commits and pull-request detail", "Reviews and merges detail"), then gororoba-math/AGENTS.md ("Proof hygiene", "Statements and proofs"). Work read-only: change no file except your report; never commit, push, stash or start a cloud resource; spawn no subagents. You may run git and read files; Lean is not installed on this host, so judge the proofs by reading the source and the statements of the lemmas they cite. Keep the review under 20 minutes.

Material: this working directory is a detached checkout of origin/algebra/observation-recovery. Read the change through `git diff origin/main...HEAD`.

## Claims under review (each is a claim, not a fact; justify or falsify it)

1. Algebra/ObservationRecovery.lean proves exact fibers, optimal scalar and coordinate precision, and correct decoding for scaled integer recovery from a residue. Status: the PR body reports warning-free builds, the axiom audit and leanchecker replay on Lean 4.35.0. Falsifier: a precision bound that is not optimal as stated (a smaller modulus that still decodes), or a decoder correct only under an unstated input class.
2. Algebra/LowRankObservation.lean proves det(I + 2N) ≠ 0 for an integer matrix N, rational-rank subadditivity, full rank of half-modulus identity differences, and the low-rank and rank-one separation, so rank-one Gram residues are unique in dimension at least three given the two-class observation fiber. Status: as above. Falsifier: the dimension bound fails at d = 3, or the uniqueness needs primitivity or another hypothesis the docstring omits.
3. The PR states that the CD-specific Phi fiber and the Python refinement remain external hypotheses, and that the existing proof files stay byte-identical. Status: a record. Falsifier: a file of origin/main changed by the diff other than lean/GororobaMath.lean, or a statement that the CD fiber is proved.

## Questions to answer

- Is the "two-class observation fiber" hypothesis stated in the Lean theorem, or only in prose?
- Does any non-terminal simp violate "Proof hygiene" (it must be the simp only that simp? prints)? Is any option set for a whole file? Does any decide +kernel lack a stated table size and cost?
- Does any docstring, README line or PR statement overstate what the Lean declarations prove (generality, hypotheses, which source theorem)?
- Conjecture where nothing is posited, each with its falsifier and cheapest test.
- Defects: code, claims and records, with file:line.

Report ranked by consequence, every claim tied to a file:line, a command with its output, or a theorem name, each marked proved, computed, measured or hypothesis. Print it as your answer, under 120 lines.
