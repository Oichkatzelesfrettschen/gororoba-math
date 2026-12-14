# Brief: typed arithmetic and its Python correspondence

Read the workspace `AGENTS.md`, the review and proof sections of
`workspace/reference.md`, this repository's `AGENTS.md`, and
`docs/statements-and-proofs.md`. Work read-only. Change no source, create no
provider job or cloud resource, and make no commit, push or review request.
Any optional local check is deterministic, uses the pinned toolchain,
keeps generated input outside the repository and has a two-minute cap.

Material: base `8837c0d943265362a607b5b7bce6608918b5da29` to published code head
`9652eeed4850a5ebc3f3a6f7451274f2ea977b85`. Its tree equals the locally
checked head `60fca866e58e238a8227b640124c6e6ace1edfac`. Inspect
`lean/GororobaMath/Algebra/ConditionalArithmetic.lean`, its root import, and
`ci/compare_conditional_arithmetic.py`. Companion material is
gororoba-quantum at `4cc31dd6cbb22c949590526c55fc85b30bf6713e`.

## Claims under review

| Claim and status | Support | Falsifier |
|---|---|---|
| Proved: ordinary addition rejects the equation with cancellation and a nonzero unit | `cancellative_one_add_one_ne_three` | A needed hypothesis is missing or the theorem concerns a different operation |
| Proved: the saturated model is a nontrivial commutative semiring | `SaturatedCount.instCommSemiring`, its natural cast and `fromNat_eq_iff` | Any law fails, the unit collapses, or numeral interpretation is disconnected from the quotient |
| Proved: the separate composition preserves the product associator | `combine_associator`, `combine_assoc_iff` | Associative multiplication is silently assumed |
| Computed: exact Python values agree with Lean | The 126 comparisons in the checker | A wrong carrier representative or altered supplied vector passes |
| Computed: reference corruption is detected semantically | Four reference mutants and their kernel-checked negations | A mutant passes or rejection depends only on a syntax, import or process error |
| Measured: allowed axioms and independent replay | `record.md`, `validation.json` | The source hash differs, a forbidden axiom enters, or the replay covers another module |

## Questions

Check the boundary between general proofs and finite comparisons, the
nonassociative expansion, exact rational normalization, and reference
mutation coverage. Name any additional structural conjecture separately
from proved results, with a counterexample criterion and the smallest
deterministic check. Report defects by consequence, citing the theorem,
file and line or reproducing command. Do not infer a result for a new
carrier merely from the displayed symbols.
