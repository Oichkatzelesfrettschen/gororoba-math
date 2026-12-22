# Brief: gororoba-math, the minimum of the Leech lattice and a table of prior formal work

Read first: workspace/AGENTS.md, then the gororoba-math worktree/AGENTS.md. Work read-only: change no file; never commit, push, stash, submit to a provider or start a cloud resource; spawn no subagents. This host takes no Lean builds: read with ls, cat, rg, git log, git diff and git show, and reason by hand or with a short calculation under 1 minute outside every repository. Print the report as your answer, under 100 lines.

Material: worktree the gororoba-math worktree (public repository gororoba-math); the change is `git diff origin/main...HEAD`: lean/GororobaMath/LinearAlgebra/LeechMinimum.lean (new), its import line, docs/literature-crosswalk.md and docs/arithmetic-tensor-geometry.md. The upstream source is https://github.com/anthropics/formal-math at 6bb031d7, a local copy of which stands at Projects/gororoba-workspace/formal-math/lattices.

## Claims under review (each is a claim, not a fact; justify or falsify it)

1. `leech` is the Leech lattice in its usual normalization (even, minimum 2, determinant 1). The file proves evenness and the minimum, and a 24-vector basis inside `leechInt` of determinant 2^36; it does not prove that the basis spans. Falsifier: a definition that gives another lattice, for example an error in `golayRow` or in the congruence modulo 8.
2. The docstrings claim no more than the theorems prove. Falsifier: a sentence without a theorem, in particular on deep holes, covolume or uniqueness.
3. `infDist_leech_eq_one` supports the sentence about gororoba-open's E-054. Falsifier: a normalization or scale in that program that differs.
4. The notice of modification meets Apache-2.0 section 4 for a port of parts of two files whose project carries a NOTICE file.
5. Each row of the new table states its upstream declaration and its relation to this library correctly. Falsifier: a counterpart in lean/ or rocq/ that a row denies, or an upstream theorem that says something else.
6. The OpenAI math pin moves without a change in any cited file or statement.

## Questions to answer

- Name existing declarations in lean/ or in Mathlib v4.35.0 that make a private lemma of the port redundant.
- Name the smallest addition that would prove that the 24 rows span `leechInt`, with its cost.
- Conjecture where nothing is stated: one statement this file makes cheap, with its falsifier and cheapest test.

Rank findings by consequence. Tie each to a file:line or a command with its output, and mark it proved, computed, measured or hypothesis. List the checks that passed.
