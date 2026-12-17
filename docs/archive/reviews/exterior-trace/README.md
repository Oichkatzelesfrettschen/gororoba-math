# Two-ended trace matching with fixed source coefficients

The original area radius fixes the leading mismatch between the two ends.
Allowing three independent corrections gives a family that satisfies both
exterior trace equations through inverse sixth power. The field equations
in the interior remain an independent test.

Write u = sqrt(1+s²), v = s/u and use proper radial distance s.

    r = u + D s³/u⁴ + E s³/u⁶ + F s²/u⁵
    log N = (A+Bv)/u²
    R = K/r⁴ + C box(R) + O(r⁻⁸)

K and C denote common effective trace coefficients. The expansion assumes
the same leading magnetic trace on both ends and excludes additional
terms through order seven. It permits curvature squares at order eight.
The symbol C represents the net scalar Laplacian response in this equation.
It does not identify the two independent gravitational couplings.

## Reconciliation

The initial implementation sets F = 0 and solves the odd parts. After the leading equations set K = −2−4A and D = −B, the choice
E = (16A−34)B/36 leaves the same second-order residual at both ends,
8A−8A²+6B²−12CK. The sample A = 1, B = 1/2, K = −6, C = 0 leaves 3/2
on each end. An equality check alone accepts this mismatch.

The added even term shifts both residuals by −36F. The revised solver
matches each end to the source separately. It keeps B free and obtains

    A = −(K+2)/4
    D = −B
    E = −B(2K+21)/18
    F = (12B²−24CK−K²−8K−12)/72

At K = 0 the formula stays regular and C drops out through this order.
These coefficients cannot identify C in that case. The example gives D = −1/2,
E = −1/4 and F = 1/24. These inputs exercise the equations. They
carry no measurement claim.

## Global shape check

With z = v², direct differentiation gives

    r'/v = 1 + D v(1−z)(3−4z) + E v(1−z)²(3−6z) + F(1−z)²(2−5z).

For 0 ≤ z ≤ 1 the maximum of sqrt(z)(1−z) is 2/(3 sqrt(3)).
The first two linear factors have absolute value at most three.
The full last factor (1−z)²(2−5z) has derivative (1−z)(15z−9).
Its absolute value at 0, 3/5 and 1 stays at most two. The Lean bound
uses the shorter factor (1−z)(2−5z), stationary at 7/10, and |1−z| ≤ 1. Thus r'/v ≥ 1−2(|D|+|E|)/sqrt(3)−2|F|.
For the sample the bound is 11/12−sqrt(3)/2 > 0. The radius has
one minimum, r(0) = 1 and r''(0) = 13/12. The lapse stays positive.
A nonpositive bound leaves the shape undecided.

## Replay

Run in this directory with uv and Python 3.

    uv run --no-project --with sympy==1.14.0 python -B -W error review.py
    uv run --no-project --with sympy==1.14.0 python -B -W error exterior.py > reproduced.json
    cmp result.json reproduced.json

The solver uses x = 1/u. The check uses y = 1/abs(s) and expands r and
log N directly in proper distance. Since x = y + O(y³), the two even
coefficients agree. Removing each correction, changing either source
coefficient or losing one end exercises the rejection paths. The checks
use exact symbolic arithmetic. The global inequality uses the analytic
bounds above. The earlier finite stress tables apply to a different
radius. A new determinant evaluation must use this profile before any
stress, stability or transit inference.
