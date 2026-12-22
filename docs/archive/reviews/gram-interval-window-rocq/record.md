# Review record: window bound from interval bounds in Rocq

The change adds `rocq/analysis/GramWindow.v` and a real Taylor route for the uniqueness step of
[the Rocq measure plan](../../../plans/gram-rocq-measure.md). Tier T3 (`rocq/`, `ci/`).

## Checks

- `ci/check_rocq_analysis.sh` at 870b1e04f: exit 0, 2 modules, no warning, `rocq check` passes, the 96-line axiom ledger
  unchanged. Later commits change one comment, the plan and this record,
  so the check was not repeated. The implementing agent ran it on the compute workstation.
- Known-bad: the constant 5 raised to 50 in the hypotheses fails at the closing `lra` of `scale_bound`.
- `sh ci/check.sh --quick`: exit 0.

## Readers

| Reader | Commit read | Findings |
|---|---|---|
| agy, gemini-4-neon-low | 15e8ae711 | 2 nits; its wrapper exits 5 because a concurrent worktree changed the branch-tracking entries of the shared Git configuration, and the tree was unchanged |
| opencode, subq-savant-1.4-free (Go), high | 15e8ae711 | 4 nits, static reading only |

## Findings

| # | Reader | Finding | Disposition |
|---|---|---|---|
| 1 | agy | Row M7 lists `dominated_convergence`, which steps 1 to 3 do not use | Fixed in 5c5d13452: linearity and monotonicity of the integral |
| 2 | agy | The comment of `window_of_intervals` attaches "mass at most one" to the interval bound | Fixed in 5c5d13452 |
| 3 | Savant | The Isabelle line counts cannot be confirmed from the checkout | Refuted: page 37 of arXiv:1405.7012v4 (sha256 40a1c5a3f21d48c984e6e28450268fb404229c764d1147779b13a7e0139652ea) prints 170, 74, 127, 102 and 18 |
| 4 | Savant | `no_atom_of_intervals` composes two theorems and adds no content | Boundary: the corollary states the headline on the hypotheses a limiting law will supply |
| 5 | Savant | `scale_exists` and `scale_bound` restate `DyadicWindow` | Boundary: Stdlib `R` is no `realType` without rocq-mathcomp-reals-stdlib, and that package gives the result for one field and adds the axioms of the Stdlib reals |
| 6 | Savant | The checkout holds no log of a two-module kernel check | Boundary: the check compares its output with `kernel-assumptions.txt` and fails on a difference; the run above is the evidence |

Both readers tried to break steps 2 and 3 of the Taylor route and report each step sound for |h| < 1.

## Further readers and the Advisor

The owner chose no further reader (2026-12-22 UTC). The Advisor confirmed findings 1 to 6 and their dispositions.
