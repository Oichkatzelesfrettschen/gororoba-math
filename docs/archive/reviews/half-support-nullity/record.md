# Review record: nullity divisible by 8 on two quarters (pull request 423)

Brief: [brief.md](brief.md); the second reader had the same brief with the dispositions of the first pass. Tier T3: a path under
`lean/` and more than 300 changed lines. Raw reports stay in ignored files. The tree check of the agy launcher ended the first-reader run with exit 5: a line for another branch changed in the shared git configuration while the reader ran. HEAD and `git status` of the reviewed worktree were unchanged, so the report was read without a rerun.

| Reader | Model, effort | Commit read | Outcome |
|---|---|---|---|
| agy | gemini-4-neon-high | 5521c118c | 4 findings, 3 conjectures; proof not falsified |
| opencode | opencode-go/deepseek-v4.1-flash#high | 9d3b3bf20 | 3 findings of low weight, 3 conjectures; proof not falsified |
| Advisor | advisor tool | 4315df106 | no finding on the module; asked for this record |

## Findings and dispositions

| # | Reader | Finding | Disposition |
|---|---|---|---|
| 1 | agy 1 | the crosswalk row and the commit message omit t ≠ 0, and the formula of `finrank_ker_mulLeft_low_unit` is false there (16 against 8 at p = e_1 + e_10) | Fixed in 9d3b3bf20 (row); the message of 5521c118c stays and the pull-request body states the condition |
| 2 | agy 2 | the text says every level; the theorems bound the level and exclude e_i = 1, and neither bound is needed | Fixed in 9d3b3bf20: the four theorems hold at every level and for every basis unit |
| 3 | agy 3 | the row hides the branch ⟨p, r⟩ ≠ 0 of `finrank_ker_mulLeft_low_low` | Fixed in 9d3b3bf20 |
| 4 | agy 4, opencode 1 | helpers restate library lemmas | Fixed in part in 9d3b3bf20: one helper removed, two derived from `mul_add_mul_of_star_eq_neg`, five private. Boundary: `mul_eq_neg_mul_of_orthogonal` stays as five lines, since its twins sit in modules this one does not import; `dot_self_pos` states positivity, which `dot_self_ne_zero` does not; `ComplexAxis.unbalanced_rank` gives one of the two inequalities |
| 5 | opencode 2 | the evidence at 9d3b3bf20 was the hosted build alone, without a kernel replay | Fixed: `lake build --wfail` and the kernel replay of the module pass at 4315df106 |
| 6 | opencode 3 | the crosswalk row uses N without a definition | Fixed in 4315df106 |

## Conjectures from the readers

- At |p|² = t², t ≠ 0, the nullity of ((p, 0), (0, t)) is 2 dim eigenspace(t²) - 4 (agy, with a proof sketch and exact ranks at levels 3 to 6). Open.
- At |p| = |r| > 0 and ⟨p, r⟩ = 0 the defects of the first two values lie in {0, 4}, with a solvability criterion (agy). Open.
- Positive nullities under the hypotheses of the last theorem first occur for p of level 4 (opencode, exact scans). Open.

## Checks

Hosted `quick`, `build`, `main-gate`, `rocq-changed` and `spelling` pass at 4315df106. The full Lean gate (`ci/check.sh`) and external kernels are not run.
