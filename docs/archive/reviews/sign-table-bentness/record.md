# Review record: bentness and row sums of the sign table (PR 375)

Tier T3 (a proof). Readers on one brief (local/reviews/sign-table-bent/brief.md, ignored): agy on
gemini-4-neon-low read d89bc5fa7 (PR 374, closed and republished as PR 375 with a commit body that wraps at 72
columns and carries the build evidence); opencode-go/subq-savant-1.4-free read the same module at 30b794a58 with its
shell refused; the Advisor reads last. The hosted Codex round is omitted (owner, 2026-12-18; Codex usage spent until
2026-12-21).

Build evidence: `lake build --wfail GororobaMath.CayleyDickson.SignBent` and the scoped `#audit_axioms`
(58 declarations, none outside the allow list) on Lean 4.35.0 at 02d6075af.

## agy (gemini-4-neon-low)

| Finding | Disposition |
|---|---|
| Claims 1 to 5 (transform, bentness, row sums, docstring, proof hygiene) | hold (proved by the reader) |
| The commit body of d89bc5fa7 exceeds 72 columns and omits the build evidence | survives: republished as 30b794a58 under a new branch, since the harness denies a force-push |
| The docstring omits `k ≥ 1` for `sum_abs_rowSum` | survives: stated |
| The docstring states an unproved distance corollary and loosens the recursion's signs | survives: the corollary is labeled unproved, the recursion reads `±2` and `0` or `±4` |

## Savant (opencode-go/subq-savant-1.4-free)

| Finding | Disposition |
|---|---|
| Claims 1 to 5 | hold (proved by the reader) |
| The row-sum sentence does not say where the off-diagonal 2 comes from | survives: the terms `p = 0` and `p = r` are named |
| `signWalsh_values` is missing from the main results | survives: listed |
| `simp_rw [sum_bitVec_succ]` is the one non-terminal simp-family step outside `simp only` | boundary: it rewrites by one named lemma, which no change of the simp set moves |

## agy repair pass (gemini-4-neon-low, diff 30b794a58..02d6075af)

The Advisor read the module last and found that it proved bentness of `negSign k p q` while the law reads the
translate table `sign k p (r ^^^ p)`; 02d6075af adds `shiftWalsh_eq` and `shiftWalsh_sq`. A short agy pass on that
diff reports no defect and proves its five claims (table alignment with `rowSum`, unconditional statements, parity
additivity, docstrings and hygiene, commit bodies). The run exited 5 because this record changed in the tree while
the reader ran; the state file shows that edit alone.

| Finding | Disposition |
|---|---|
| Claims 1 to 5 | hold (proved by the reader) |

Kernel replay: `lake env lean --run ../ci/replay_modules.lean GororobaMath.CayleyDickson.SignBent` prints `PASS`.

