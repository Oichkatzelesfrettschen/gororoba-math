# Brief: docstring repair on gororoba-math branch tower/scalar-commutant

Read first: <worktree>/AGENTS.md. Work read-only: change no file, never commit, push or post, spawn no subagents, run no build. You may run git, rg, cat and sed inside <worktree>.

Material: `git -C <worktree> diff 86e4f12de 984e937be` (one commit, docstrings of lean/GororobaMath/CayleyDickson/ScalarCommutant.lean and BasisExt.lean).

## Claims (status hypothesis)

1. The commit changes docstrings and comments only: no statement, proof, declaration name or import. Falsifier: a changed line outside a `/-- ... -/` or `/-! ... -/` block.
2. Each changed docstring states only what its theorem proves: the bullet for `charTwo_nonscalar_commutant` (every nontrivial characteristic-two ring with trivial star, k >= 1) and `zmodTwo_nonscalar_commutant` (ZMod 2, k >= 3); the module paragraph on the integer separation; the docstring of `commutes_mulLeft_a5_iff`. Falsifier: a docstring whose claim the theorem's statement does not carry. Read each theorem's statement in the file.
3. Every line stays within 100 columns and follows the repository's text rules.

Report each claim's verdict with file:line evidence, under 30 lines. Print it as your answer.
