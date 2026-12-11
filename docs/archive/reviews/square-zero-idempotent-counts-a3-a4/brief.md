# Brief: review of the retained square-zero and idempotent counts

Read the workspace guide, then this repository's guide. Read-only adversarial review: edit nothing, run no builds or test
suites (a script's own --self-test under 30 s is allowed).

Change: the branch against origin/main. It adds `docs/archive/reviews/square-zero-idempotent-counts-a3-a4/` (script,
`results.json`, `record.md`): exhaustive counts of the square-zero and idempotent elements of A_2 to A_4 over finite
fields. The sources of the change are the summary, the corrections file and the scratch directory of the first run of 2026-12-11.

Claims and falsifiers:

1. Every number and verdict in the added records and prose is supported by the retained outputs or reproduced by the
   script. Falsifier: a value the files or a rerun contradict.
2. Nothing overclaims: finite checks carry their scope, sample construction and thresholds and never read as proofs, and
   the provenance of each prediction is stated as it happened. Falsifier: a sentence that generalizes beyond the cases run.
3. Each control can fail and each check recomputes what it compares. Falsifier: a control or check that passes on a broken
   input, or compares a file with itself.
4. The change follows the repository's record conventions (gates, ledger checkers, no absolute paths, no pinned file's
   bytes changed). Falsifier: a violated rule of the repository guide, with its line.

Report a numbered list of findings, each with file:line, the quoted text, the evidence against it and a severity
(blocking, should-fix, nit); say "no findings" if none.
