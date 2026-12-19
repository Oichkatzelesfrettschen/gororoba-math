# Brief: delta review of gororoba-math PR 371, the exact corollary on the limiting law

Read first: the workspace AGENTS.md, then gororoba-math/AGENTS.md ("Proof hygiene", "Statements and proofs") and gororoba-math/ci/claims/README.md. Work read-only: change no file except your report; never commit, push, stash or start a cloud resource; spawn no subagents. You may run git and read files. Lean is not installed on this host, so judge by reading the source. Keep the review under 15 minutes.

Material: the current worktree, branch cayleydickson/gram-upper-bound. An earlier round reviewed `GramLimit.gramUpper` (commit 5a25a8833) and confirmed it. Review only what came after: `git diff 5a25a8833 HEAD -- lean/GororobaMath/CayleyDickson/GramUpperExact.lean lean/GororobaMath.lean ci/claims/ledger.tsv` (a merge of main brought in unrelated files; ignore those).

## Claims under review

1. `AllOrders.limiting_upper_exact` follows from `gramUpper` with `represents` (GramPassage.lean `Represents`: support, finite, moment, growth) and the limit theorems `second_limit`, `Third.third_limit`, `Fourth.fourth_limit`, `Fifth.fifth_limit`, `Sixth.sixth_limit`, `target_small`; it copies the identification pattern of lean/certificates/GramExactMoments.lean for orders zero to six. Status: the hosted build compiles it; not yet read back. Falsifier: a name that does not resolve in namespace CayleyDickson.Tower.Projection.AllOrders, a moment value that differs from gramUpper's hypotheses, or an import cycle (GramSupport imports GramTail).
2. The module needs no order above six and no certificate-tree module. Falsifier: an import of lean/certificates or of a seventh-order module.
3. The claims row "Upper enclosure" may move from partial to proved with that proof list. Falsifier: a statement weaker than the row ("tail mass p beyond 4 is at most 5637793722697 / 195379853383612"), or a rule of ci/claims/README.md the row breaks.

## Report

For each claim: CONFIRMED, REFUTED or UNPROVEN, with file:line evidence. Then any other defect, with severity. Write plain text to stdout.
