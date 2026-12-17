# Gaussian window and numerical error review

The T3 review covers the centered Gaussian response estimate, the passage
from scaled counts to a window, and finite input error propagation. The
acting read and Neon low examine cdcf1f709 against 356825cce. Neon low
also supplies implementation drafts, so its reads share that provenance.

## Findings and disposition

- The rank assumption applies to every block vector. Linearity gives
  P(z) − P(w) = P(z − w). The primitive therefore lies in an interval of
  length C ending at its supremum. Subtracting the midpoint bounds its
  absolute value by C/2 even for C = 0. The derivative stays unchanged.
- The two results meet at a finite mean estimate. GramResponse supplies a
  majorant on the Gaussian array. Its count inequality gives nonnegativity
  almost everywhere by summing nonnegative indicators. Keeping that
  consequence separate preserves the tuple shape for existing consumers.
  A physical instantiation still needs the linear block identities, rank
  and energy estimates, the joint coupling and the scaled count comparison.
  GramWindowRate imports GramShift. It assumes the scaled comparison and
  mean in CoupledCompression. Matching coefficients alone supplies neither.
- The strict window of radius 201r/200 contains the closed window of radius
  r. A radius strictly between 201r/200 and 101r/100 absorbs the radial
  error eventually for each sample. The Gram interval estimate covers
  negative arguments by the zero value of the real square root there.
- The propagated allowance uses absolute input errors. The standalone
  definition therefore stays nonnegative even outside the hypothesis
  on moment accuracy. The suggested cancellation between even and odd
  weight indices cannot occur. GramApproximation.pairWeight vanishes at
  every odd index. Cancellation across different Taylor orders remains
  possible, so the estimate claims an upper bound.
- The layer integral costs 21 times 4⁻ⁿ. The other terms cost at most
  1/2 times 8⁻ⁿ and 4⁻ⁿ. The resulting coefficient 45/2 fits the integer
  bound 23. The estimate concerns the uncontracted readout. A decimal
  certificate needs finite moment and rounding bounds in addition to
  the window. The unconditional contracted series has a separate proof.

## Evidence

Run 49952903760 on cdcf1f709 passes the quick checks, warning-fatal Lean
build and axiom audit. The first run rejects a whitespace warning. The
second exposes a missing justification of the intermediate radius. Order
density gives both strict inequalities directly. The Rocq tree stays
unchanged. The hosted changed-source check skips the Rocq compiler.
