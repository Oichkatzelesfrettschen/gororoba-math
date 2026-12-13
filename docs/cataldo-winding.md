# One turn on the refined Cataldo bracket

At C = 105/32 and outer radius 2000 the Robin matching values give one
positive turn on each sampled boundary in the s² plane. The finite result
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

```sh
PYTHON=${PYTHON:-python3}
PYTHONPATH="$GOROROBA_QUANTUM/scripts" "$PYTHON" ci/cataldo_winding.py
cd lean
lake build --wfail GororobaMath.Analysis.CataldoWinding
lake env leanchecker GororobaMath.Analysis.CataldoWinding
```
