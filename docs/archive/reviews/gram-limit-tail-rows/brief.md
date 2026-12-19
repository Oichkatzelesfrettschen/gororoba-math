# Brief: gororoba-math branch claims/gram-limit-tail-rows (claims-ledger rows for two gororoba-quantum READMEs)

Read first: AGENTS.md, then this checkout's AGENTS.md ("Statements and proofs") and ci/claims/README.md (columns, rules, placement clauses). Work read-only: change no file except your report; never commit, push or stash; spawn no subagents. Keep the review under 25 minutes.

Material: `git diff origin/main...HEAD` in this checkout (one commit: 27 rows in ci/claims/ledger.tsv and ci/claims/expected-sources.tsv, two pins in ci/claims/expected_sources.py). The two source READMEs are copied beside this brief's checkout for you at review-sources/cd-gram-limit.md and review-sources/cd-gram-tail.md (byte copies at the pinned commits 93374158d and 4d1251ce5); line numbers in each row's source refer to them. The Lean declarations live under lean/GororobaMath/CayleyDickson/ (GramAllOrders, GramSphereCoupling, GramWindowRate, GramFourthMean, GramFifthMean, GramSixthMean, GramPassage for Represents).

## Claims under review

1. Every row marked proved names declarations that together state the whole claim at its generality (ci/claims/README.md, "Rules"). Falsifier: a hypothesis in the Lean statement the claim lacks, a weaker constant, or a different object (for example a Gaussian target in place of the sphere law).
2. Every partial row's note names exactly what stays open, and no owed row has a Lean declaration that already states it. Falsifier: a declaration in the tree that proves an "open" part, or a note that understates what is open.
3. The rows cover every stated mathematical claim of the two READMEs, one row per claim, and each source line holds its claim. Falsifier: a claim the README asserts (not a method or a measurement) that has no row, or a row whose line does not carry its statement.
4. Placement and clause follow the clause table: analysis in Lean, fixed finite structures and certificates in Rocq, measurements and software outside. Falsifier: a row whose clause contradicts the table or the AGENTS.md rule it cites.
5. Each statement has at most 30 words and agrees with its source. Falsifier: a statement that changes a constant, a range or a quantifier.

## Report

Rank defects by consequence, each tied to a ledger line (grep its label) and to the README line or Lean file:line, each marked documented, proved (by reading a statement), computed or hypothesis. Then one conjecture where nothing is posited, with its falsifier and cheapest test. Print the report as your answer, under 120 lines.
