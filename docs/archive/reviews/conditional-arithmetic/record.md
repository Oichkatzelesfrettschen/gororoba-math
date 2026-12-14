# Conditional arithmetic: validation and review record

Date: 2026-12-14. Tier: T3, because the change adds proofs, a cross-repository
checker and more than 300 lines. Status: local validation complete; draft
review remains open.

The implementation base is `8837c0d943265362a607b5b7bce6608918b5da29`.
The locally checked code head is `60fca866e58e238a8227b640124c6e6ace1edfac`.
The published code head is `9652eeed4850a5ebc3f3a6f7451274f2ea977b85`.
Both have the identical Git tree `fc78f713935b164f6530ade87324c3cecc2756d2`;
publication through the GitHub API changes commit metadata, not source.
The companion published quantum code head is
`4cc31dd6cbb22c949590526c55fc85b30bf6713e`, on the existing Gram-recovery
head `8075e68c108ddc5f7b542d8302cef95702c1c36d`.

The Lean module's SHA256 is
`13ce0131374336972c092b42638f939a4513649ffc4dad2928f58782eb399c48`.
The later evidence commit changes no definition, proof or checker.

## Mechanism and boundary

`ConditionalArithmetic.SaturatedCount` is a nontrivial commutative
semiring with the canonical natural-number map `fromNat`. Its quotient
identifies precisely counts of at least two. The typed equality
`(1 + 1 : SaturatedCount) = 3` follows by reduction. The same module proves
that the equation is false in every nontrivial additively cancellative
semiring, including nonassociative rings.

The separate `combine x y = x+y+x*y` preserves its multiplication's
commutator and associator. The formal operation uses coupling one;
the companion runtime also checks zero and negative integer couplings.
The rational squared-norm example concerns an unnormalized sum.

## Measured validation

Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`,
on x86-64 Linux:

| Check | Result |
|---|---|
| `lake build --wfail GororobaMath.Algebra.ConditionalArithmetic AxiomAudit` from `lean/` | Pass, 4.25 s |
| `#audit_axioms GororobaMath.Algebra.ConditionalArithmetic` | 100 declarations; zero outside the allow list |
| `lake env leanchecker GororobaMath.Algebra.ConditionalArithmetic` from `lean/` | Pass, 3.21 s |
| `sh ci/check.sh --quick` | Pass at locally checked code head, 58.96 s |
| Cross-repository comparison | 126 exact equalities pass; four reference mutants refuted |
| Three source mutations | All rejected at the original proof-source hash |

The quick gate uses Python 3.12.16, Ruff 0.14.11, ShellCheck 0.12.0 and
actionlint 1.7.12. The companion runtime uses Python 3.14.7. Machine-readable
measurements are in [validation.json](validation.json).

Run the cross-repository comparison from this repository with
`GOROROBA_QUANTUM` naming the companion checkout and the pinned `lake` on
`PATH`:

```sh
"$PYTHON" -B ci/compare_conditional_arithmetic.py
```

The audit source imports the module and `AxiomAudit`, then runs the audit
command shown above. Selected theorem reports use only the repository's
allowed Lean axioms: `propext`, `Classical.choice` and `Quot.sound`.
No claim of an axiom-free development is made. The separate module replay
uses the pinned imported dependencies; a fresh replay of every import is
not run in this change.

## Review reconciliation

The acting review precedes the supplemental independent review. The first
independent read examines `5eb41d3071414e48ac7c174371eb4736ce44b9ba`.
Its three medium-severity findings concern the comparator, not a false
Lean theorem.

| Finding | Disposition at `60fca866e58e238a8227b640124c6e6ace1edfac` |
|---|---|
| Applying the lossy quotient again hides a noncanonical Python result | Fixed: decode the Lean value to a natural representative and compare directly |
| A hardcoded sum vector can ignore the supplied vector coordinates | Fixed: construct the sum, overlap and normalized probabilities from the supplied coordinates |
| A standalone false Lean goal does not exercise the reference path | Fixed: four mutated Python references traverse the same renderer; each selected false comparison has a separately kernel-checked negation |

The follow-up independent static read of the fixed code head identifies
no new actionable finding. The four reference controls change a count,
the interaction result, the second Gram vector, and the lawful but
incorrect addition table. A compiler diagnostic alone does not count as
semantic refutation: the selected negation must also compile.

The [review brief](brief.md) retains the claims and falsifiers. The required
external review stack is **not run**: the `agy`, `vibe`, `opencode` and
`grok` executables are unavailable in this environment. Supplemental
in-session review does not replace that stack. Hosted review and a merge
are not requested; the pull request remains a draft.

## Remaining scope

The general Lean theorems do not constitute an all-input refinement proof
for Python. The runtime-to-Lean comparisons are finite conformance checks.
The Gram inverse's general precision theorem, integer image, positive
semidefiniteness and physical realizability are outside this proof change.
The full repository-wide Lean and Rocq gates are not run locally; no Rocq
source changes.
