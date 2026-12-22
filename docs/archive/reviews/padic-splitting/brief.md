# Brief: gororoba-math PR 386, the split levels of the Cayley-Dickson tower over the p-adic numbers

Read first: workspace/AGENTS.md, then the worktree/AGENTS.md. Work read-only: change no file; never commit, push, stash, submit to a provider or start a cloud resource; spawn no subagents. This host takes no builds: read with ls, cat, rg, git log, git diff and git show, and reason by hand or with a short calculation under 1 minute outside every repository. Print the report as your answer, under 120 lines.

Material: worktree the worktree (public repository gororoba-math); the change is `git diff origin/main...HEAD`.

Files: lean/GororobaMath/CayleyDickson/PadicSplitting.lean (new), lean/GororobaMath.lean (one import). Definitions used: Tower, mk (Tower.lean), dot, base (AnnihilatorSymmetry.lean), star_mul_mul_of_le_three (AlternativeIdentities.lean). The kernel has checked the proofs (Lean 4.35.0, leanchecker exit 0, axioms propext, Classical.choice, Quot.sound), so spend the effort on what the statements mean, on hypotheses, and on prose.

## Claims under review (each is a claim, not a fact; justify or falsify it)

1. `Tower.exists_dot_self_eq_zero_padic_iff` is the full list of levels at which the sum of 2^k squares over Q_p has a nontrivial zero. Falsifier: a prime and a level where the known local theory of quadratic forms disagrees, p = 2 included, or a hypothesis that makes the statement vacuous (the StarRing on Q_p is a hypothesis).
2. `Tower.exists_mul_eq_zero_padic_iff` lists the levels up to 3 with zero divisors. Falsifier: a level up to 3 where the two notions differ, or a TrivialStar hypothesis that no instance can satisfy.
3. The module docstring says "Tower Q_p 2 has zero divisors for every p except 2" and "at level 1 exactly when -1 is a square, which holds for p % 4 = 1". Falsifier: a sentence that says more or less than the theorems.
4. The helper lemmas are not in Mathlib v4.35.0 or in this library in an equivalent form. Falsifier: the name and file of an existing lemma that replaces `exists_sq_eq_of_norm_lt`, `norm_lt_one_iff_toZMod_eq_zero`, `exists_sq_eq_of_toZMod` or `exists_integral_of_sum_sq_eq_zero`.
5. The names say what the lemmas prove, and none collides with a name in the library. Falsifier: a collision under `open CayleyDickson`.

## Questions to answer

- Name any place where a docstring says more than the theorem establishes.
- Name duplicated or simpler existing library lemmas, with file and line.
- Conjecture where nothing is stated: one structural statement the change suggests, with its falsifier and cheapest test.

Rank findings by consequence. Tie each to a file:line, a theorem name or a command with its output, and mark it proved, computed, measured or hypothesis. List the checks that passed.
