# Review of the common-kernel parity lemmas (pull request 155)

The change adds `lean/GororobaMath/CayleyDickson/CommonKernelParity.lean`: the evenness of the common kernel of
Cayley-Dickson elements, its determinant lemma, Lemma 9.9 of Biss, Dugger and Isaksen and the sedenion values 0, 2 and
4. The owner chose one reviewer and one red-teamer; the Advisor reviews last. Head under review: `476dd3666`. Local
paths in the retained files read `WORKTREE`, `WORKSPACE` and `SCRATCH`.

| Role | Agent | Run |
|---|---|---|
| reviewer | `codex` on gpt-daybreak-blue, high effort, read-only sandbox | [report](reports/report-codex-daybreak-blue.md), [brief](reports/brief-review.md) |
| red team | `agy` on gemini-4-neon-medium | [report](reports/report-agy-neon.md), [brief](reports/brief-redteam.md) |

## Findings and verdicts

| Finding | Source | Verdict |
|---|---|---|
| The three theorems are sound; build, axioms and kernel replay reproduce | Codex, Neon | confirmed; no change |
| The theorems sit below the generality their proofs have (AGENTS.md, "state each theorem at the generality its proof has"): the determinant lemma needs only that -1 is not a square, the invariance holds over every ordered commutative ring with nonnegative squares, and the parity over every such field and any family | Neon (compiled in scratch) | confirmed; the module states those versions, credited to the red team |
| The docstring cited Proposition 9.10 for evenness; evenness follows from Lemma 9.6, and Lemma 9.9 and Proposition 9.10 are dimension bounds | Neon | confirmed on the page; fixed |
| The sedenion values 0, 2, 4 and the sharpened Lemma 9.9 are ten-line corollaries | Codex, Neon | confirmed; both added (`finrank_ker_mulLeft_inf_sedenion`, `finrank_ker_mulLeft_mk_le_sub_two_add_inf`) |
| The PR body implied full `lean` and `rocq` runs on the head | Codex | confirmed; the body names the four hosted checks that ran |
| The commit body has a 130-column line | Codex, Neon | boundary: pushed, force-push denied; the fix commit wraps at 72 |
| No headline row: a new one needs a Rocq partner | Codex, Neon | confirmed; none added |
| Next PROOF-68 target: statement 13 of the transition record, both half-intersections equal the common kernel | Codex, Neon | recorded in the pool row |

## Advisor

The Advisor reviews last, on the findings above and the fix commit.
