# Brief: gororoba-math PR 384, the largest norm-multiplicative subspace and two-term zero divisors

Read first: the workspace `AGENTS.md`, then the repository `AGENTS.md`. Work read-only: change no file; never commit, push, stash, submit to a provider or start a cloud resource; spawn no subagents. This host takes no builds: read with ls, cat, rg, git log, git diff and git show, and reason by hand or with a short calculation under 1 minute outside every repository. Print the report as your answer, under 120 lines.

Material: a worktree of gororoba-math at 38e9b3c34; the change is `git diff origin/main...HEAD`.

Files: lean/GororobaMath/CayleyDickson/NormMultiplicativeSubspace.lean, lean/GororobaMath/CayleyDickson/TwoTermSingularity.lean (new), lean/GororobaMath.lean (two imports). Definitions used: Tower, mk, mk_mul_mk (Tower.lean), dot and re (AnnihilatorSymmetry.lean), alignedPairCount (TwoTerm.lean), anticommEntry (AnticommutatorNullity.lean), hurwitzRadon (Hurwitz.lean). The kernel has checked the proofs (Lean 4.35.0, leanchecker exit 0, axioms propext, Classical.choice, Quot.sound), so spend the effort on what the statements mean, on hypotheses, and on prose.

## Claims under review (each is a claim, not a fact; justify or falsify it)

1. `Tower.isGreatest_finrank_normMul` says that n + 5 is the largest dimension of a real linear subspace of A_n all of whose elements w satisfy |w x|^2 = |w|^2 |x|^2 for every x, for n >= 3. Status: proved. Support: the theorem. Falsifier: a definition (`NormMul`, `dot`) that does not mean this, a vacuous hypothesis, or a known subspace of larger dimension.
2. The module docstring attributes to Moreno (arXiv:math/0404395) Theorem 2.3 for the dependence of p and q, Lemma 2.1 for the annihilator step, and Theorem 3.3 for the recursion. Status: read on the page by the author. Falsifier: the paper states something else under that number, or needs a hypothesis the module drops.
3. `Tower.exists_mul_eq_zero_iff` is the full two-term criterion for distinct nonzero indices and real coefficients not both zero. Status: proved. Falsifier: a case the statement leaves out while the docstring claims it.
4. `Tower.card_maximumPairFree` counts 2^(n-3) sets of size n + 5 with no aligned pair, and the docstring says that a four-member set is maximal under inclusion from level 4 on. The second half is prose with no theorem. Falsifier: an index that extends {1, e_(2^k), e_a, e_(2^k+a)} at some level k + 1 >= 4.
5. The docstring says a combination vanishes "exactly when a^2 = b^2 != 0". Falsifier: a mismatch with the theorem.
6. `Tower.PureHalves` duplicates the content of `Tower.DoublyPure` (CzComplexKernel.lean) on purpose, to keep matrix modules out of the import closure. Falsifier: an import path under which reuse costs nothing.

## Questions to answer

- Name any place where a docstring, comment or test name says more than the code or theorem establishes.
- Name duplicated or simpler existing library lemmas, with file and line.
- Conjecture where nothing is stated: one structural statement the change suggests, with its falsifier and cheapest test.

Rank findings by consequence. Tie each to a file:line, a theorem name or a command with its output, and mark it proved, computed, measured or hypothesis. List the checks that passed.
