# Bounds on radial matching and motion

The T3 brief at f9d1a1998 asks each reader to test signs, endpoint
regularity, normalization, the load ceiling, shared calibration, coupling
scaling and sampling coverage in RadialBounds. The source supplies the
full input. A zero of the second lapse combination tests the comparison.

The acting review checks the negative minimum against both zero endpoints.
On the later interval the positive speed sum bounds the ratio by compactness.
The second combination can vanish there. Before b its strict negative sign
is a premise. The common minimum needs only equality of initial speeds.
The physical specialization uses zero speeds there and positive radius.
StressLimits.compareArms supplies the derivative for squared profiles
under its own equations. Additional matter or unequal charge terms can
invalidate these inputs. The result excludes a pair under those premises.

Go Muse flags the scope of the applications. The comparison assumes
regular continuation to test its consistency. The motion estimate needs
an independent load bound and a path energy budget. Feedback that depends
on the displacement needs a separate closure. Pressure matching tests
one radius at a time. An asymptotic conclusion needs uniform tail constants.
Calibration propagates absolute errors and can enlarge them. Scalar scaling
changes the coefficient by s² and requires corresponding initial and
boundary data. A potential floor enters a speed bound only with a total
energy estimate. Sampling needs coverage and an independent error bound.
These restrictions agree with the theorem types.

The warning gate catches spacing and one long line. The corrected module
passes lake build --wfail, ten standard axiom checks, Lean kernel replay
and sh ci/check.sh --quick. Lean rejects changing the segment threshold
from 2 to 3, reversing the sign in orderedFlux and reversing pressureBudget.
These mutations check proof sensitivity. The first threshold is sufficient
and carries no optimality claim.

Zen DeepSeek and HY4 check the endpoint hypotheses. The early flux
condition could be weakened, but the reduced application supplies an
initial interval of opposite signs. The later argument uses the magnitude
bound on the second combination and allows either sign. In particular
the flux can vanish there. DeepSeek flags two tactic risks. The kernel
replay verifies endpoint elimination and polynomial absorption. The
linear Jacobi load and the cubic scalar evolution are separate models.
Calibration contracts indices in a linear expression. It carries no
fixed-point claim.

Neon high flags the bridges to the physical inputs. In particular the two
imports supply prior results to callers. The proofs here take the slope
and curvature bound as inputs. To specialize, set the profiles in
compareArms to the squares of the two outward speeds, and set the two
lapse combinations to its h + r*v and g + r*u. The derivative proof
divides by neither combination. It assumes positive speeds and r² < 1.
A stalled or singular critical endpoint falls outside excludePair.
For a supplied radial frame take E from CataldoTidal's envelope, using
the radial and transverse bounds with boostBudget. Proper time uses
length units throughout. The local curvature estimate needs the frame
normalization and a path outside or at the throat.

For the scalar application use r > 0. The identity for a scaled linear
term needs linearity and homogeneous boundary conditions to apply to a
field. The potential floor is per site. On a fixed grid subtract the
weighted sum of the floors from the total energy ceiling and divide
twice that difference by the individual positive mass weight before
taking the square root. The result controls speed only with nonnegative
remaining gradient and kinetic terms. Apply sampleMargin separately
at every site and time, supplying a nearby sample and its error each
time. A finite-energy continuum field needs a different pointwise bound.

The energy and load ceilings stay explicit even where the inequalities
imply their nonnegativity. The differentiability assumption includes
both endpoints, so the sampling application needs a local extension.
Any calibration residual belongs in the input errors. The tail test
excludes a uniform match at large radius only when |b+a²| exceeds D.
The lapse in boostBudget is specific to the adopted exterior.
