# The complex two-term law

Pull request 392 adds `GororobaMath.CayleyDickson.TwoTermComplexNullity`.
Tier T3, since it changes `lean/`. Both readers of the first pass read
6f0f5e025.

## Readers

| Reader | Outcome |
|---|---|
| `agy`, gemini-4-neon-low | the three statements, their hypotheses and the proof confirmed; the law checked by elimination over F_5 on all 1,302 ordered pairs of levels 1 to 5; two findings |
| `opencode-go/subq-savant-1.4-free` | the law rederived from the determinant of each 2 x 2 block; its sandbox refused the shell; the same two findings |

## Findings

| # | Reader | Finding | Disposition |
|---|---|---|---|
| 1 | both | the module docstring omits the product, index and sign convention that `docs/statements-and-proofs.md` asks for | Fixed in the commit that adds this record |
| 2 | both | "none of its laws" is too wide: the operand `1 + I • e j` uses `alignedPairCount_zero_left` | Fixed in the same commit: the sentence names the two theorems it covers |
| 3 | agy | for `t` with `1 - t^2` and `1 + t^2` regular the kernel of `e i + t • e j` is zero over any such ring, without the order hypotheses of `TwoTermScalar` | Boundary: a separate statement, derived by the reader and not proved here |

## Validation of the resolved head

On Lean 4.35.0 the module builds with `--wfail`, `#audit_axioms` reads 17
declarations with none outside the allow list, and `leanchecker` exits 0.
Over `ZMod 5` with `I = 2` the rank is 4 for `e_1 + 2 e_10` at level 4
and for `e_1 + 2 e_18` at level 5; the same file with 8 in place of 4
fails. The full gate `sh ci/check.sh` is `not run`.
