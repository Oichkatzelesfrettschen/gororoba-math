# Field-line stress and a common magnetic flux

The T3 review covers `FermionLift.lean` and the root import at
`14098d583`. Each reader receives the same fixed source and tests the
trace signs, the zero-pin reduction, freedom in the tilt kernel, the
curvature inputs and the center transfer. A counterexample must preserve
the stated flux, the cylinder energy floor and the sphere normalization.
A separate cost calculation in the brief has its own record.

## Source checks

Sadhukhan's [polar metric calculation](https://arxiv.org/abs/2609.33511v2)
uses a flux magnitude q/(2a²) in equation 2.2. Equation 3.4 then gives
the Maxwell density q²/(8g²a⁴). In the conformal chart of equations
4.10–4.12, U = −log cos x, the flat cylinder contributes −4 to both
diagonal entries in units of q/(24π). At x = 0 the anomaly contributes
+2 to the energy and zero to the pressure. Conversion to an orthonormal
frame contributes 1/a² and the lift in equations 4.21–4.23 contributes
1/(4πa²). The resulting entries are (−2A, −4A, A) with
A = q/(96π²a⁴). The two-dimensional anomaly survives in the transverse
pressure while the lifted four-dimensional trace vanishes.

The [opposite parity calculation](https://arxiv.org/abs/2610.09847v2)
leaves one matrix free in equation 5.17. The theorem `closure` handles a
single coefficient, with s the radius squared. The choice of mixed
stress minus transverse pressure times the identity gives the drift
split. Both that choice and a zero kernel satisfy pure-gauge covariance.
The angular force in equation 5.7 of the polar calculation is an input
to `hall`. The theorem solves for the current away from the poles.
The dynamical response, off-diagonal kernel and global boundary
conditions remain independent physical questions.

## Reconciliation

The acting check uses the imported `exterior_split` and `response`
definitions. At positive a and r the sector a²/r⁴ times r/(3r+a) is
positive. The exterior equivalence fixes the vacuum magnitude to that
sector and leaves one longitudinal degree of freedom. A variable vacuum
density requires a compensating exchange. Algebra alone supplies neither
a conserved isolated vacuum nor a positive Maxwell density.

Neon and Vibe confirm the conditional signs. Their compile and import
questions resolve through the module build and kernel replay. The zero
pin gives the same stress type, independently of the physical field.
The curvature bound accepts x = −1/4, y = 13/12. Its two integral
hypotheses and the inverse response slopes enter as external inputs.

Muse identifies the cylinder floor as essential. In target units P = 1,
A = 7/48, e = −25/48, m = 7/16 and b = 1/4 satisfy the fit at α = 1
but violate e ≥ −2A. A total-energy lower bound alone does not give
a local constraint on an inhomogeneous state. At the ground floor,
A = 2P/9 and m = 13P/36 attain α = 24/13. That value leaves the regime
of small backreaction of the leading approximation. The bound concerns
a transplant to the Cataldo target and leaves the source in its original
geometry open.

Savant verifies the equality witness and flags that the cylinder state
and anomaly are external inputs. The theorem takes a density bound and
a specified longitudinal pressure. The citation check above supplies
their motivation and leaves their applicability to other states open.
The two free readers return reports on the fixed source after the
shorter attempts time out.

The checks in `lean` use Lean 4.35.0 and
`lake build --wfail GororobaMath.Relativity.FermionLift`,
`#print axioms` on all 14 theorems and
`lake env leanchecker GororobaMath.Relativity.FermionLift`.
The module builds and replays. Each report lists only standard axioms.
The root check `sh ci/check.sh --quick` passes. The local full library
gate and the Rocq build remain unrun for this change.
