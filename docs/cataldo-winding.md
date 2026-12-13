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
lake env leanchecker GororobaMath.Analysis.CataldoWinding
cd ..
PYTHONPATH="$GOROROBA_QUANTUM/scripts" "$PYTHON" ci/cataldo_winding.py
```
