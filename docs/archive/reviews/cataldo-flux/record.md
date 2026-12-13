# Complex carrier and running width review

The T3 review uses the public packet at 4ccd4d3e9. Local verification
uses Lean 4.35.0. The independent readers inspect the declarations
against the written radial argument.

Neon Medium and Muse Ember 1.1 Free identify a distinction between
derivative data at one point and identification of the derivative
function. Take w constant one, v(t) = t − y and W = 1. At y the
values of v and w′ agree, but v′ = 1 and w″ = 0. The pointwise
calculation still holds. The revised docstring states W = v′/w at
that point. The new theorem `flux_derivative` uses first-order data
throughout a neighborhood to differentiate w²f′ by local equality.

The physical ray excludes the carrier zeros, the Coulomb pole and
the poles of the static potential. Total division in Lean lets the
algebraic implication hold at additional points. The application
retains the regularity restrictions. The curvature proof differentiates
the specified expression for w′. Its interpretation as w″ requires
local equality.

The in-session check follows the two factors of 1/κ and the cancellation
of mixed derivatives. In the width theorem the continuity of g at zero
gives the phase limit at positive k. The recurrence and normalized
errors remain hypotheses. A continuous g here is an exponent correction,
independent of the symbol for the Whittaker ratio in the written proof.

Kernel replay passes separately for Wigner, Width and Flux. The four
new reports use propext, Classical.choice and Quot.sound. Lean rejects
copies with the static rescaling removed, the curvature sign reversed,
the final divisor negated and the neighborhood condition on w weakened
to pointwise data. Each failure concerns the existing proof.

SubQ Savant 1.4 Free also identifies the missing slope simplification.
The theorem `rotation_slope` cancels the tangent against the phase
ratio given the amplitude components and rotation. Its proof requires
nonzero cosine and imaginary component. The Whittaker identification
remains an application input. The fifth axiom report uses the same
three standard axioms. Reversing the rotation sign breaks the proof.
