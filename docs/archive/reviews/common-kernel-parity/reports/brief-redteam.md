# Brief: red team of gororoba-math PR 155 (common-kernel parity)

Read first: WORKSPACE/AGENTS.md, then the sections "Comments, commits and pull-request detail" and "Reviews and merges detail" of WORKSPACE/gororoba-infrastructure/workspace/reference.md, then WORKTREE/AGENTS.md. Work read-only: change no file (print your report as your answer); never commit, push, stash, submit to a provider or start a cloud resource; spawn no subagents. Computation does not run on this machine (the build host): run it over the compute workstation (`ssh the compute workstation`) in the checkout WORKTREE there, which is at commit 476dd3666 with a clean tree (`git log -1` there confirms it), writing only under a scratch directory you create in SCRATCH there, each computation under 15 minutes.

Material: gororoba-math pull request 155, branch cd-common-kernel-parity, head 476dd3666, worktree WORKTREE (the same path on the workstation, with a built Lake tree; `cd lean && PATH=$HOME/.elan/bin:$PATH lake build --wfail GororobaMath.CayleyDickson.CommonKernelParity` rebuilds in seconds). Read the change with `git -C WORKTREE diff origin/main...HEAD`. File: lean/GororobaMath/CayleyDickson/CommonKernelParity.lean and its import in lean/GororobaMath.lean. Prior art: Biss, Dugger, Isaksen, arXiv math/0511691 (Lemmas 9.5, 9.6, 9.9, Proposition 9.10).

## Claims under review (each is a claim, not a fact; justify or falsify it)

1. Module.even_finrank_of_mul_self_eq_neg_one: an operator of square -1 on a finite-dimensional space over an ordered field forces even dimension. Status: proved (build --wfail; axioms propext, Classical.choice, Quot.sound; kernel replay PASS). Falsifier: a hidden hypothesis, a non-terminal simp, a statement weaker than intended.
2. CayleyDickson.Tower.mul_iota_mul_eq_zero_of_mul_eq_zero: over the reals, x y = 0 implies x (i y) = 0 at every level j + 1. Falsifier: an unhandled case (x = 0, y = 0), a level-index mismatch with Lemma 9.6.
3. CayleyDickson.Tower.even_finrank_ker_mulLeft_inf: the common kernel of any two real elements of level j + 1 has even dimension. Falsifier: the statement says less than the sedenion evenness of gororoba-quantum A5-671; generality beyond the proof.
4. The docstring cites the paper and the library correctly, and the module follows gororoba-math AGENTS.md (proof hygiene, imports, headline rules). Falsifier: a citation that fails on the page, a rule breach.

## Your role

You are a red-teamer: try to break each claim with the cheapest decisive check (a Lean probe in a scratch file on the workstation, never in the checkout).

## Questions to answer

- Defects with file:line; whether the PR body and commit follow the workspace rules; whether the module should be a headline row.
- The next PROOF-68 target the parity theorem makes cheapest, with a statement sketch.

Report ranked by consequence, every claim tied to a file:line, a command with its output, or a theorem name, each marked proved, computed, measured or hypothesis. Print it as your answer, under 150 lines.
