# One turn on the refined Cataldo bracket

At C = 105/32 and outer radius 2000 the Robin matching values give one
positive turn on both nested grids of one boundary in the s² plane. The finite result
has two inputs. Python identifies an ordered list of quadrants from the
binary64 samples. Lean proves the phase sum for **every** closed sequence
off the axes with that compressed list.

## Earlier calculations

All quantum paths refer to gororoba-quantum at
`55fe968c0138e04b78a6566fed5a5433259cb132`. The evidence directory is
`docs/evidence/cataldo-stability-continuation/`.

- The last bracket in `continuation.json` has maximum steps 1.562 and
  1.583 radians, rounded. Both exceed the one-radian sampling limit.
  The estimated root lies about 5.6 × 10⁻¹⁰ above the bottom edge.
  Near a simple zero the factor z − z₀ changes direction rapidly there.
  `scripts/cataldo_continuation_windings.py` halves intervals around
  the projection and then bisects every interval. The maxima in
  `refined-bracket.json` fall to 0.5244 and 0.4661 radians.
- `even-root-count.md` studies W(s²) on a different rectangle in the
  right half of the **s** plane. Its conjugate pair contributes two
  zeros there. The local bracket tracks one member in **s²**.
- `impedance.md` develops Newton disks for the impedance through 105/32.
  A location above the real axis alone leaves the distance to the
  positive bottom of this particular rectangle undecided.

Wenda Li and Lawrence C. Paulson,
[Evaluating Winding Numbers and Counting Complex Roots through Cauchy
Indices in Isabelle/HOL](https://arxiv.org/abs/1804.03922), formalize
a Cauchy-index method. They combine it with the argument principle and
remainder sequences to count polynomial roots in regions including a
rectangle. Here the input is a sampled shooting function. Its quadrant
changes provide signed crossings for shorter turns. A polynomial root
counter would require a separate reduction of the shooting problem.

## Why the sign calculation works

In [CataldoWinding.lean](../lean/GororobaMath/Analysis/CataldoWinding.lean)
A, B, C, D run counterclockwise from the first quadrant. Within one
quadrant or two adjacent quadrants the endpoint directions determine a
unique shorter turn. The principal argument drops across the negative
real axis from B to C, so `edge` adds 2π there and subtracts 2π from C
to B. The scanner rejects opposite sectors. Repeats have zero correction.
The individual angle differences telescope, including within repeated
sectors. Closure cancels the endpoint term in `phase_eq`.

Both grids give 57 visits after compression, including the initial B.
Eight B to C crossings and seven C to B crossings give +1.
`count` checks the word by reduction and `reverse_count` checks −1.
`phase_one` gives exactly 2π for the sum of principal increments.
The computation bypasses floating-point unwrapping and rounding of the
turn count. Both grids share the same shooting calculation.

## From samples to a loop

Mathlib v4.35.0, `Mathlib/Topology/Covering/FundamentalGroupCircle.lean`
(Ruize Chen), identifies winding with lift displacement divided by the
period. `winding_one` obtains a continuous real lift and applies the
intermediate value theorem on each interval. If the lift moves by π in
either direction it reaches the initial antipode. Excluding that event
makes the sampled increment equal the actual lift displacement.
`aliasing` uses Mathlib's integer-turn loop to show the gap. At times
k/n a loop making n turns returns to its starting direction every time.

The maximum relative chord |Wᵢ₊₁ − Wᵢ| / |Wᵢ| measures the endpoint
distance in units of the starting modulus. It reaches 1.2927 on the
coarse grid and 0.7388 on the fine grid. The coarse value already rules
out the disk test below for those samples. The fine value leaves it open.
The smallest absolute real and imaginary components on the fine grid
are about 6.79 × 10⁻¹² and 4.28 × 10⁻¹¹. These measure the sensitivity
of the recorded signs. They supply no bound on the shooting error.

The replay checks neither exact shooting errors nor arc interiors.
One sufficient next check is a rigorous disk around each starting value
of radius strictly smaller than its modulus containing the whole image
of that subinterval, with numerical error included. Such a disk excludes
zero and the opposite ray. Also bind the exact sample sectors and closure.
A zero count additionally needs the argument principle with analyticity
and any poles accounted for. The theorems leave these obligations open.

## Replay

Use the quantum Python environment and set GOROROBA_QUANTUM to the
checkout above. The script checks the retained summary and a SHA-256 of
6461 little-endian complex128 values, including the repeated endpoint.
A platform-dependent change in any bit requires investigation.
The script submits each compressed word and its reversal to Lean on
standard input. Lean compares them with the compiled itinerary, checks
both signed counts and an opposite-sector control, and prints the axioms.

```sh
PYTHON=${PYTHON:-python3}
cd lean
lake build --wfail GororobaMath.Analysis.CataldoWinding
lake env lean --run ../ci/replay_modules.lean GororobaMath.Analysis.CataldoWinding
cd ..
PYTHONPATH="$GOROROBA_QUANTUM/scripts" "$PYTHON" ci/cataldo_winding.py
```

## Continuity from a mixed Wronskian

[CataldoShooting.lean](../lean/GororobaMath/Analysis/CataldoShooting.lean)
treats the finite radial interval [a,b]. In the quantum solver
`scripts/cataldo_wormhole_stability.py`, `_Shooting._table` supplies
α, β, γ in proper distance x. Write z for s². Each exact column solves

    X′ = V,    V′ = (zα − β)X − γV.

The model assumes solutions on the full interval, including the extension
of each column past the numerical match. The spectral path c is continuous. Only
the winding conclusion requires closure. The starting data vary continuously along it.
`continuous_throat` treats the truncated even series and
`continuous_robin` treats the minus square root in the outer slope.
For real coefficients with α > 0 and Im z > 0 the discriminant has
imaginary part 4α Im z > 0. The proof uses that branch domain. It leaves
the solver's floating-point branch selection and coefficient signs to
the application. `continuous_robin_slit` also admits a positive real
discriminant. At a real crossing and α > 0 this requires
Re z > (4β − γ²)/(4α), as used by `disc_slit_of_re`. The application
must supply the throat coefficients, cutoff and distance conversion.
`fromStarts` links the two endpoint identities and the
real outer coefficients to the family on that domain. Selecting the
minus root alone does not establish physical decay.

Pair the outward column O at z with the inward column J at w. Let
ρ′ = γρ and normalize ρ to one at the chosen match. The weighted
determinant and its derivative are

    F(z,w,x) = ρ(x) (O(z,x) J′(w,x) − O′(z,x) J(w,x)),
    ∂ₓF      = (w − z) ρ(x) α(x) O(z,x) J(w,x).

The two β terms cancel because both columns see the same potential.
Differentiating ρ cancels the γ term. This is the weighted Lagrange
identity. The equal-parameter case recovers Abel's identity.
The earlier `complex_wronskian_derivative` in `CataldoPotential.lean`
uses a common potential without a first derivative. Here unequal
parameters retain the overlap, which controls the spectral variation.

For z = c(t), w = c(s), `invariant` identifies W(t) with F(z,z,x)
at any x. `Family.at_match` recovers the solver's determinant at
a point where ρ = 1. Split W(t) − W(s) into three differences.

1. At the left endpoint a, change the outward start from w to z, keeping the inward w.
2. Carry F(z,w) from a to b using the derivative above.
3. At the right endpoint b, change the inward start from w to z, keeping the outward z.

The endpoint estimate multiplies the sum of absolute changes in starting
value and slope by the larger weighted component of the opposite column.
The middle term costs at most |w − z| M (b − a), where M bounds the
absolute weighted overlap across the contour and radial interval.
B bounds both weighted outward components at b. Given these envelopes,
all three terms tend to zero as t approaches s. `Family.continuous_W`
requires continuity in the spectral parameter only at the starts.
`calibration_exact` checks the orientation and bound on X″ = 0 with
O = 1 and J = 1 + z(x − 1). W recovers z and the radius equals |z − w|.

The second check `weighted_test` uses ρ = 1 + x, γ = 1/ρ and
α = β = 1/ρ² on [0,1]. The constant column at z = 1 and the column
1 + x at w = 2 give F = 1 + x and ∂ₓF = 1. Swapping the columns gives derivative −1 in
`weighted_reverse`. Both checks concern exact solutions.

### Where the envelopes come from

`continuous_determinant` derives continuity at a normalized match from
continuous α, β, γ and continuous starting data along the path,
given exact columns. `continuous_matching` first treats the weighted
determinant. On the compact product of the contour parameter and [a,b],
choose K above both 1 and |zα − β| + |γ|. For the state Y = (X,V)
with the maximum norm, the homogeneous equation gives ‖Y′‖ ≤ K‖Y‖.
Grönwall's inequality bounds each column by its starting norm times
E = exp(K(b − a)). Replacing x by a + b − x reverses the inward
derivative and preserves its norm.

If P and Q bound the outward and inward starting norms and L bounds
|ρα|, take B = |ρ(b)|PE and M = L(PE)(QE). Compactness supplies all
three constants. These estimates prove finiteness. For a long interval
their exponential dependence can make them impractical for winding.

### What suffices for winding

`Family.winding` constructs the direction loop. On every sampling interval
the three-term radius must stay strictly below the modulus of W at the
left endpoint. The relative value then has positive real part, excluding
both zero and the antipode. This sufficient condition keeps each turn
inside an open half-plane, stricter than antipode avoidance. With the exact quadrant trace this gives +1.

For one interval of length Δt, let A and D bound the local rates of
the two starting data in the sum norm and C the contour speed. Let S
be the larger absolute weighted inward component at a for the left sample.
`Family.enclosed_of_rates` reduces the disk condition to

    (A S + C M (b − a) + D B) Δt < |W(left)|.

The rate bounds must hold throughout the interval. Endpoint differences
alone cannot supply them. Boundary winding alone gives no analytic
multiplicity count without further hypotheses for the argument principle.

The numerical replay above supplies neither the radial envelopes nor the
exact sample signs. A global supremum can erase cancellations and make
the radius too large even for a nonvanishing curve. Failure of the disk
test alone leaves the winding undecided. The singular throat limit and
infinite exterior also lie outside this finite-interval theorem.
