# Review: index pairs that meet the complex line (gororoba-math, branch cayley-dickson/complex-line-pair-count)

Read the workspace AGENTS.md at the workspace AGENTS.md and the repository AGENTS.md first. Read-only: change no tracked file; write scratch outside every repository; run no lake build. Diff: `git diff origin/main...HEAD`.

Claims, each with its falsifier:
C1. `CayleyDickson.card_indexPairs_zero_or_half` is a correct statement and its proof steps are valid Lean 4 with Mathlib (it built with --wfail on Lean 4.38.0-rc2). Falsifier: values of D and m with 0 < m < D where the count differs from C(D,2) - C(D-2,2), e.g. by hand at D = 4, m = 2.
C2. At D = 128, m = 64 the count is 253 and the total is 8,128. Falsifier: arithmetic.
C3. The new statement is what claims row gororoba-open:C-1796 left open, so moving the row from partial to proved is justified by the row's own statement and note and by ci/claims/README.md's status rules. Falsifier: a clause of the row's statement that neither named declaration states (read the full row in ci/claims/ledger.tsv), or a README rule the row now breaks.
C4. The module follows the repository's rules for a new Lean module (AGENTS.md: directory, namespace, root import in lean/GororobaMath.lean, proof hygiene, docstrings, license header) and the docs/layout.md inventory rules. Falsifier: a rule it breaks, or a generated inventory that now disagrees.
C5. No name clashes with an existing declaration in lean/GororobaMath. Falsifier: `git grep` hit.

Answer form: numbered findings with file:line, evidence and fix; then `VERDICT: accept` or `VERDICT: revise`.
