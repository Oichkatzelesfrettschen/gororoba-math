# The complex two-term law

Pull request 392 adds `GororobaMath.CayleyDickson.TwoTermComplexNullity`.
Tier T3, since it changes `lean/`. Both readers of the first pass read
6f0f5e025, and the three further readers read 7d76686c6.

## Readers

| Reader | Outcome |
|---|---|
| `agy`, gemini-4-neon-low | the three statements, their hypotheses and the proof confirmed; the law checked by elimination over F_5 on all 1,302 ordered pairs of levels 1 to 5; findings 1 to 3 |
| `opencode-go/subq-savant-1.4-free`, first pass | the law rederived from the determinant of each 2 x 2 block; its sandbox refused the shell; findings 1 and 2 |
| Further readers | owner, question tool: one free opencode reader, grok high and vibe on the free zai model through tmux |
| `grok`, grok-4.7 high | no defect; ranks over F_13 at level 6 on seven operands, and zero kernels at t = 2 |
| `vibe`, zai-glm-5-3-flash-vibe-free | the five claims confirmed; ranks over F_13 at level 6 on seven operands; findings 4 and 5 |
| `opencode-go/subq-savant-1.4-free`, later pass | takes the opencode seat, since the three Zen free rows refused with their free limit; findings 5 to 9 |
| Advisor, on 7abff964e | the statements and the proof confirmed; findings 10 to 12 |

## Findings

| # | Reader | Finding | Disposition |
|---|---|---|---|
| 1 | agy, Savant | the module docstring omits the product, index and sign convention that `docs/statements-and-proofs.md` asks for | Fixed in 7d76686c6 |
| 2 | agy, Savant | "none of its laws" is too wide: the operand `1 + I • e j` uses `alignedPairCount_zero_left` | Fixed in 7d76686c6: the sentence names the two theorems it covers |
| 3 | agy | for `t` with `1 - t^2` and `1 + t^2` regular the kernel of `e i + t • e j` is zero over any such ring, without the order hypotheses of `TwoTermScalar` | Boundary: a separate statement, derived by three readers and not proved here |
| 4 | vibe | the module docstring does not say that over a field the rank is the dimension | Fixed in d65cc74a7 |
| 5 | vibe, Savant | the docstrings of `twistSign` and `twistScale` leave out their value at a fixed point | Fixed in d65cc74a7 |
| 6 | Savant | the docstrings of the second rank and of the kernel in scaled coordinates omit `i ≠ j`, without which the law is false | Fixed in d65cc74a7; the statements carry the hypothesis |
| 7 | Savant | "add to half the dimension `2 ^ k`" can be read as a sum of `2 ^ k` | Fixed in d65cc74a7 |
| 8 | Savant | the validation names no head, command or digest, and the audit count 17 differs from the 10 named declarations | Fixed below: the count includes the auxiliary declarations that Lean generates |
| 9 | Savant | the third theorem holds without the hypothesis on `2`, by a law of the sign table | Boundary: the statement has the generality of its proof |
| 10 | Advisor | the module target alone leaves a name clash in the root import unseen | Fixed in the commit that adds this row: `lake build --wfail GororobaMath` runs with the new import |
| 11 | Advisor | the docstring calls the kernels free, and no declaration proves it for `e i + I • e j` | Fixed in the same commit: `Tower.free_ker_mulLeft_e_add_smul_e` |
| 12 | Advisor | the claims ledger leaves the complement law of A5-629 open | Fixed in the same commit; A5-342 reads partial by the same theorem |

## Validation

The bytes checked have sha256
ee068db7a48657361d04eeaf964c477daa8aed6640352d5a40470bf38214ad4a.
On Lean 4.35.0, from `lean/`:

- `lake build --wfail AxiomAudit GororobaMath.CayleyDickson.TwoTermComplexNullity GororobaMath`
  exits 0.
- `#audit_axioms GororobaMath.CayleyDickson.TwoTermComplexNullity` reads 24
  declarations, 0 outside the allow list.
- `lake env leanchecker GororobaMath.CayleyDickson.TwoTermComplexNullity`
  exits 0.
- Over `ZMod 5` with `I = 2` the theorem gives a kernel of dimension 4 for
  `e_1 + 2 e_10` at level 4 and for `e_1 + 2 e_18` at level 5. A copy that
  states dimension 8 for the first operand fails to compile.

The full gate `sh ci/check.sh` is `not run`.
