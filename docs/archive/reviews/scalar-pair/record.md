# Scalar stress and the fourth derivatives of a moving profile

The T3 review covers ScalarPair and its root import at 94971041b.
The acting review checks the Schur complement 5/8, kinetic determinant
15 and Hessian eigenvalues 191/768 and 193/768. The mass floor is tight
on u + w = 0. The constant kinetic matrix maps a direction (u,w) to
the quadratic form 5u²/8 + 24(u + w)². The physical potential is the
negative of vacuum. With a constant kinetic matrix K and potential
magnitude b, K □f = −∇b implies (□f)ᵀ K ∂ᵢf + ∂ᵢb = 0.
The theorem exchange assumes the two wave projections and proves the
directional cancellation. The geometric divergence identity enters
as an external premise.

## Derivative inputs

Use the metric exp(2v)(−dt² + dx²) + r²dΩ², a = r(t,0) and f = (u,w).
At the symmetric initial origin take r = 1, v = 0, f = 0,
rₓₓ = 2/3, vₓₓ = 1/6, rₜₜ = vₜₜ = 0 and zero first derivatives.
In canonical coordinates p = fₓₓ, c = fₜₜ and g = ∇b obey c = p + g.
Matching b to a²/[r³(3r+a)] through degree two gives g·p = −5/8
and g·c = 0. Hence p·c = c·c = z and p·p = z + 5/8.
Use the basis (p,c) for z positive. P,Q,Z denote the entries of the
physical Hessian in that basis. R denotes the fourth spatial derivative
of r. The single-direction reduction sets z,Q,Z to zero directly in
the matching conditions since the basis degenerates there.

The external symbolic check uses the fixed cylinder term −4,
anomaly amplitude 4/27 with conformal variable v − log r and radial
Maxwell coefficient 71/108. It expands the temporal, radial, angular,
mixed and two scalar equations through degree two. Initial matching
removes the pure spatial term. The remaining degree-four coefficients
of b − a²/[r³(3r+a)] are

    x²t²    (1536P − 768Q − 96z + 1921)/1536
    t⁴      (192P − 21R − 192Z + 227)/1152.

The theorem joint checks both numerators at P = Z = 1/4, Q = 1/768,
z = 24 and R = 227/21. In fourth, Q instead names uₓₓₜₜ and U names
uₜₜₜₜ. Its hypotheses supply the reduced derivatives. Lean checks their
consequences. The transverse fourth derivative remains free. The symbolic
calculation tests the general positive-z reduction separately. Matching
through degree four leaves higher orders and exterior evolution open.

## Independent checks

Neon high confirms the algebra and flags the energy current sign.
For positive x and t, the leading scalar component Tₜₓ = 24tx gives
inward flow because the outward flux is −exp(−2v) Tₜₓ. The anomaly
contributes −14309tx/420. Their sum −4229tx/420 agrees with −2rₓₓₜₜ tx.
The symbolic check verifies these coefficients and reflection parity.
The nullBudget hypothesis fixes a target at a point. The exterior
requires its own target.

Neon also identifies the missing spherical and metric perturbations.
The frozen scalar pencil gives squared masses near 0.005201 and 0.801049.
The variable r δf adds (rₓₓ − rₜₜ)/r = 2/3 at the initial center.
The nonzero potential gradient couples metric fluctuations to the scalar
equation. The theorem mode bounds a real scalar quotient. Stability of
the constrained gravity, gauge and quantum system remains open.

OpenCode Go Muse Ember free starts a step and reaches the 360 second
timeout without a report. The Vibe GLM launcher lacks a keyring backend.
Both attempts supply no verdict.

Go Savant free confirms both positivity checks and questions the
meaning of P and Q. The symbolic Taylor variables P and Q denote
uₓₓₓₓ and uₓₓₜₜ. They differ from the Hessian entries in joint.
Identifying them gives a spurious contradiction. The general
elimination uses h11, h12 and h22 for those entries and reproduces
both coefficients above. Matching selects R as initial data. The
dynamics alone leave R free. The function mass evaluates the Hessian
quadratic form. Savant's conservation caveat applies as stated above.
The minus sign of the scalar term in the mixed equation arises from
forming the residual G − T. The physical flux sign follows from the
observer contraction, independently of the residual convention.

The warning-fatal Lean 4.35.0 module build, leanchecker replay and
quick gate pass at the reviewed commit. Each of the ten axiom reports
lists only propext, Classical.choice and Quot.sound.
