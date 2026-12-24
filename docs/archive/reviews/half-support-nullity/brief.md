# Brief: gororoba-math 5521c118c, Lean proof that nullities are divisible by 8

Read first: workspace/AGENTS.md, the section "Comments, commits and pull-request detail" of workspace/reference.md, workspace/reviews.md, then AGENTS.md of the worktree. Work read-only: edit no tracked file and add no file to the worktree; never commit, push, stash, submit to a provider or start a cloud resource; spawn no subagents. Read no credential, key, token or login file (credential paths) and nothing of the private documents repositories. Do not build Lean or Mathlib on this host; read the proof, and test small levels with exact arithmetic in Python (interpreter "$PYTHON"). Keep each computation under 5 minutes and 2 threads, with scratch files in a new directory under /tmp outside every repository.

Material: the git worktree you start in, <worktree>, a detached checkout of gororoba-math at 5521c118c. The whole change is `git diff origin/main...HEAD`.

## Claims under review (each is a claim, not a fact)

1. lean/GororobaMath/CayleyDickson/HalfSupportNullity.lean proves, for every Cayley-Dickson level over the reals, that 8 divides the nullity of left multiplication by ((p, 0), e_i) for pure p with |p| not 1 (Tower.eight_dvd_finrank_ker_mulLeft_low_e). Status: machine-checked. Falsifier: a hypothesis that makes the statement vacuous or narrower than its docstring, or an element meeting the hypotheses with another nullity.
2. The docstrings, the row in docs/literature-crosswalk.md and the pull-request claim state exactly what the four theorems state (finrank_ker_mulLeft_low_low, _low_high, _low_unit, and claim 1). Falsifier: any quantifier, level bound, norm condition or index convention that differs between text and theorem.
3. The hypothesis |p| not 1 is needed. Status: hypothesis. Falsifier: a proof for |p| = 1, or an exact example at |p| = 1 whose nullity 8 does not divide settles it the other way.

## Questions

- Does a theorem already in the library give any of the four in fewer steps? Name it.
- Which proof steps restate a lemma that Mathlib or the library holds?
- Does the module follow "Proof hygiene" of AGENTS.md?

## Report

Attack each claim: try to falsify it before you accept it. For each record script compare the self-test and --check with the code, tie each README number to a key of the result file, and list the README statements that no require() covers. Name conjectures the evidence suggests and no record states, each with its falsifier and cheapest test. Rank findings by consequence. Tie every finding to a file:line, a command with its output, or a theorem name, and mark it proved, computed, measured or hypothesis. Say which claims you could not falsify and how you tried. Print the report as your answer, under 200 lines.
