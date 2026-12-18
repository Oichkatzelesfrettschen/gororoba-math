# Adversarial brief: gororoba-math branch claims/findings-a5-757-762 (PR 365), claims-ledger pin move

Read first: <worktree>/AGENTS.md, <worktree>/ci/claims/README.md (columns, rules, placement clauses) and <worktree>/docs/statements-and-proofs.md ("Statements and proofs"). Work read-only: change no file, never commit, push or post, spawn no subagents, run no build or test (this host takes none; the checks below ran on another host). You may run git, rg, cat, sed and awk inside <worktree>, and `git -C <gororoba-quantum checkout> show 8c127f04647a46b2e422ced8e1b95277c3c465ea:docs/evidence/a5-exceptional-fibers/ledger.tsv` to read the source rows (lines 732 to 737 and the rows A5-258, A5-283, A5-325, A5-662, A5-753).

Material: `git -C <worktree> diff origin/main...HEAD` (two commits). Measured on another host: `expected_sources.py --write` and its check exit 0 (1507 sources), and `sh ci/check.sh --quick` exits 0.

## Claims under review (status hypothesis; push on each falsifier)

1. Each of the six new rows of ci/claims/ledger.tsv (A5-757 to A5-762) carries the placement, clause and status that the README clauses and its "findings ledger" paragraph give its source row, and each owed note says what a proof certifies with the findings status. Falsifier: a row whose source asserts a fixed-dimension exact statement placed in Lean, an every-level statement placed in Rocq, an open source row not reading no-proof-owed, or a statement column that is not the source statement cut to 30 words.
2. A5-762 reads proved, and the three LeftEnvelope.lean declarations it names (read <worktree>/lean/GororobaMath/CayleyDickson/LeftEnvelope.lean) together state the whole claim at its generality: at every level n >= 3 the commutant of the rational left tables is the scalars and the associative envelope is the full rational matrix algebra. Falsifier: a part of the claim no declaration states, or a convention gap the note hides.
3. The five changed source rows (A5-258, A5-283, A5-325, A5-662, A5-753) keep correct ledger rows unchanged: no status of theirs changed in a way the ledger must follow. Falsifier: a source status or statement change that moves a placement or status (for example A5-662 survives to proved, or an open row now asserted).
4. The pin comment in ci/claims/expected_sources.py, the README count and the PR body (`gh pr view 365 --repo Oichkatzelesfrettschen/gororoba-math`, if it answers) state the move accurately. Falsifier: a wrong count, commit or row range.

Report each claim's verdict (confirmed, refuted with file:line evidence, or unverified with the reason), plus any other defect with file:line, under 60 lines. Print it as your answer.
