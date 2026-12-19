# Brief: gororoba-math PR 359, branch atg/family-385-first-order-bose

Read first: AGENTS.md, then gororoba-infrastructure/workspace/reference.md ("Comments, commits and pull-request detail", "Reviews and merges detail"), then gororoba-math/AGENTS.md ("Proof hygiene", "Statements and proofs"). Work read-only: change no file except your report; never commit, push, stash or start a cloud resource; spawn no subagents. You may run git and read files; Lean is not installed on this host, so judge the proofs by reading the source and the statements of the lemmas they cite. Keep the review under 20 minutes.

Material: this working directory is a detached checkout of origin/atg/family-385-first-order-bose. Read the change through `git diff origin/main...HEAD`.

## Claims under review (each is a claim, not a fact; justify or falsify it)

1. RingTheory/FirstOrderLift.lean proves the jet product, the power rule p^m = [p^flat]^m + xi m p^(m-1), the squaring display up to the factor xi, and dvd_first_order_iff, which separates simple from repeated factors over Z. Status: the PR body reports lake build --wfail and leanchecker pass on Lean 4.35.0. Falsifier: a statement weaker than its docstring or the doc map in docs/arithmetic-tensor-geometry.md claims, or a hypothesis that makes it vacuous.
2. Analysis/BoseFermiTail.lean proves the Bose and Fermi tails as geometric sums and as minus the log-derivative of single-mode partition functions, the capacity bound d log sum e^(-is/d) as a log partition function, and the antiderivative of the projection tail. Status: as above. Falsifier: a convergence or domain hypothesis (s > 0, summability) stated in prose but absent from or stronger in the theorem.
3. docs/arithmetic-tensor-geometry.md maps each theorem to its source line (EMW 487, 496-500, 5505; SIM 5236-5241) and lists what stays unformalized, and README.md cites it accurately. Status: a record; the sources are the openai/math checkout at d8a83e95, held in the workspace directory math/. Falsifier: a line reference that names a different display, or an unformalized item presented as proved.

## Questions to answer

- Does the README entry follow the repository's results-table rules ("Statements and proofs" in AGENTS.md: a headline result needs both provers)?
- Does any non-terminal simp violate "Proof hygiene" (it must be the simp only that simp? prints)? Is any option set for a whole file? Does any decide +kernel lack a stated table size and cost?
- Does any docstring, README line or PR statement overstate what the Lean declarations prove (generality, hypotheses, which source theorem)?
- Conjecture where nothing is posited, each with its falsifier and cheapest test.
- Defects: code, claims and records, with file:line.

Report ranked by consequence, every claim tied to a file:line, a command with its output, or a theorem name, each marked proved, computed, measured or hypothesis. Print it as your answer, under 120 lines.
