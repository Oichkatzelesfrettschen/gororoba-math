# Tower identities and literature boundaries

The T3 review covers adadf54db8ebb568fb5cb4294c0370d0fe3fadb0 against cbde60c58.
The proof changes affect the trace, idempotent and mixed annihilator statements.

## Brief

Read the changed declarations against the conventions in the library.
Check the trace factor and conjugation, preservation of hypotheses, ordered
and split idempotents, and the kernel sum and intersection. Test the dependency
direction against circular reasoning. Separate dimension equality from the
graph theorem and conditional restriction from the full derivation theorem.
Report the locator, severity, mechanism, falsifier and repair for each issue.

## Findings

- Acting review checks the sign at a pure unit paired with itself. The plus
  norm is four and the minus norm vanishes. Removing the conjugation exchanges
  these values. The parallelogram identity alone cannot distinguish them.
- Neon medium identifies ambiguous indexing in the restriction step.
  The corrected description names both algebras. The input has level four
  and the restriction has level three. The conditional equivalence retains
  its converse hypothesis.
- Muse Ember and Neon medium identify the missing module index entries.
  The index lists both hypotheses and the split example separately.
- The acting and external readings agree on the direction of the dimension
  argument. Equal basis products place the input in the associator kernel.
  Opposite products place it in the sum kernel. In the intersection, cancellation
  of two forces both products to vanish. Invertibility of basis multiplication
  then kills the input. The resulting dimensions add to the ambient dimension.
  The last mixed equality uses the existing count. The geometric graph
  description of BDI Proposition 11.1 remains open.

## Checks

The hosted build and quick checks pass on the reviewed commit. The full
`sh ci/check.sh` run builds 189 tracked modules and audits 7,592 declarations
with zero outside the allow list. Kernel replay accepts the 189 modules and
rejects the bad fixture. The README keeps the Lean-only results outside
the paired headline table. The citation census records the corrections
to the historical Brown attributions without changing the Rocq sources.

## Split parameter check

The free DeepSeek and SubQ attempts produce no verdict within their
budgets. GLM Flash supplies the additional reading and proposes exchanging
the two quadratic parameters. Mathlib 4.35
`Algebra/QuadraticAlgebra/Defs.lean`, lines 206 and 209, places the first
parameter in the real coordinate and the second in the imaginary coordinate.
Thus j squared equals a + b j. The split generator uses (1,0).
Exchanging the parameters in a scratch copy makes both multiplication
coordinates and the norm goal reduce to false. The proof keeps (1,0).
The warning-fatal Lean check accepts both edited module summaries.
