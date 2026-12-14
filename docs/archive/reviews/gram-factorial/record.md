# Factorial moments and compressed coordinates

The T3 review covers Lean proofs at 397686acd and 2d3a76011. The owner
selects Neon medium and free Muse. The acting review checks each claim
against the declaration and reconciles the independent findings.

## Brief

Check slot completeness, empty order, relabeling, the terminal character,
trace normalization and transfer to the actual law. Attack the projection
inequality by removing perpendicularity, purity or parity. On the second
head check the excluded low labels, phases, scale and empty high group.
Compare the stated boundaries with the types and identify a falsifier
and remedy for each discrepancy.

## Acting checks

The empty code counts once. Assignments repeat freely. Division by the
starting dimension and one factor per label gives the stated normalized
trace. The permutation count controls eligibility only. The second
projection loses one dimension because its image is pure. A retained
output c excludes b = c to remove the zero operand. For c ≠ 0 the two
low arguments differ. The phase identity therefore applies before a
single division by the square root. At h = 0 that divisor equals one.

Lean 4.35.0 builds each target M with
`lake build --wfail GororobaMath.CayleyDickson.M` and replays each with
`lake env leanchecker GororobaMath.CayleyDickson.M` from lean.
The targets are GramFactorial, GramSecondProjection and GramWalshCompression.
Replay assumes imported modules. Direct axiom inspection covers
coefficient, survivor_iff, survivor_count, counts, expansion, sum_values,
vanishes, factorial_bound, factorial_law, projection_rank, equal_kernels,
involution and block_action. Only propext, Classical.choice and Quot.sound
occur. Full local library replay does not run.

## Independent findings

At 397686acd Neon identifies the need for perpendicularity. In child
dimension two the pair (0,i) violates the rank inequality if that
hypothesis drops. The hypothesis stays explicit. Neon requests separate
arithmetic controls. For even r and even intersection dimension s < r,
2(r−s) ≤ 3 is impossible. Both Z3 and cvc5 return unsat. Dropping parity
of s admits (r,s) = (4,3). Allowing 4 in place of 3 admits (4,2).
Both tools return sat on each weakened control. These checks test the
integer implication alone.

At 2d3a76011 the prose drops the unsupported assertion of a vanishing
eligible contribution and cites mean_upper for the finite estimate, as
Neon requests. The direct audit includes the two intermediate bounds.
Counting all insertion codes again is unnecessary for the finite estimate.
Muse returns HTTP 503 on the initial head and supplies no verdict there.

At 2d3a76011 Neon flags the omitted high-only terms. The operand
projection is intentional. A high-only operand can contribute at k = 1
without that projection. The formula concerns slice, and connecting
slice to projected tower multiplication remains open. The second finding
distinguishes the input and output phases. The change at b845de199
proves adjoint, parseval and gram_form. The last result cancels the
output phase in the product of two images at each retained row. It
makes no eigenvalue claim for the multiplication matrix.

Neon also flags the amplitude scale. For constant f the phase can cause
cancellation, so the proposed constant example does not generally give
2^h. Taking f equal to the inverse phase realizes that value at frequency
zero. Theorem amplitude_scale handles arbitrary f. The documentation now
includes the empty low output and the two exclusions at k = 1. Separate
build and replay logs cover each module. The Walsh audit includes all
theorem signatures and the four additional axiom checks. The two solver
controls above give the exact reduced inequalities for reproduction.

Muse again returns HTTP 503 at 2d3a76011. Both Muse reviews are
not run. The owner limits independent readers to Neon and Muse.
The final proof correction goes to hosted review.
