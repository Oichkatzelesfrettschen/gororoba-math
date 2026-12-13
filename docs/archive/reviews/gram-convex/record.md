# Convex Gram trace comparison

The T3 review covers the Lean changes at 369b02aef. The acting review,
Neon Medium, Muse and a mathematical reader check the subset inequality,
multiplicities, endpoint assumptions and the scope of attainment.
The additional SubQ run reaches its deadline without a report.

The mathematical reader identifies the finite slope at zero required
by the auxiliary supporting-line theorem. The final theorem uses chords
and requires only convexity on the closed interval. Neon and Muse flag
ambiguity about rank and attainment. The clarification in c1445eeaa
names distinct indices and separates the upper bound from the witness.
The conjecture that every strictly convex comparison is unattainable
fails for the square by GramExtremum.maximum at parameter two.
The auxiliary theorem documents the quartet convention of GramPrefix.target.

Lean 4.35.0 builds the module with warnings fatal. The audit accepts
eight declarations, and the kernel replay passes. A copy with coefficient
15 instead of 16 fails at the last inequality. The constant function
would require 32 at most 31. The quick checks pass on c1445eeaa.
