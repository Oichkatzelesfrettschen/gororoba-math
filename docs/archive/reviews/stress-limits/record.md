# Static stress limits and arm comparison

The T3 review covers the public module and its physical assumptions.
The acting review separates the leading tensor from the total source,
substitutes the common charge term, and checks the equal-radius
derivative. Neon high, Go Muse Free, Zen DeepSeek Free and Zen HY4
Free inspect the same public inputs. Treat the reports as correlated
static evidence.

The first round at 39430cf28 identifies three gaps in applying the
algebra. An exact cylinder relation at leading order leaves an unknown
remainder. A decreasing pressure component does not bound the total.
The two radial relations need a derivation and a common charge.

At eb07743c8 the remainder estimate bounds the cylinder error by δ.
Only a strict margin 2e > rδ determines the sign of the other sectors.
The far-field test assumes a bound on the complete pressure in Einstein
units. At the threshold the bound allows equality. In the convention
of equation 5.25 the static Ellis leading coefficient vanishes, and the
Cataldo coefficient for positive throat radius is positive. The spinor
projection proves the arithmetic conditional on the mixed components.
It supplies neither a state nor a bound on later orders.

At 4c9a9b22c armChain uses differentiable profiles, armEquation cancels
positive speed, and compareArms composes the product rule with the
weight derivative. Writing y = v² and j = v(h + rv) reduces 2ry − 2j
to −2vh. The common term in weightedDifference equals
2(1−r²)Q/r + 2r(−1+2Q). It differs from the charge itself. The
physical application requires equal Q on both sides. Turning points
and the critical sphere require separate limits. A local derivative
alone leaves matching, stability and transit unresolved.

The module cites the two preprints by public identifier and equation.
Public metadata alone establishes neither redistribution rights nor
storage. The build uses warnings as errors. All ten axiom queries at
4c9a9b22c report only propext, Classical.choice and Quot.sound.
Module kernel replay and the quick gate pass. The PR description
reflects the revised count.

The final review challenges the pressure identification. The left
side of the strict inequality in tailMismatch is definitionally
`kappaPrW3 a r` in CataldoWormhole.lean. Strict inequality excludes
equality without adding a contradictory premise. The bound forces
M ≥ 0 because r is positive. Neither the theorem nor the asymptotic
coefficient supplies that bound for an interacting state. In
cylinderLimit the squared zero is the derivative of areal radius at
a static extremum, irrespective of electric charge. Exact cancellation
refers to the chosen component. The remaining terms enter u and v.
The independent error bound in remainderBound remains an input.

The positive radius guards exclude the singular origin. The static
field equations assume regular lapse at the extremum. The strict
margin excludes equality, where zero remaining null sum is possible.
In compareArms the argument u is the second positive speed. The sign
comes from the difference of speed times shifted slope. Equal shifted
slopes alone do not fix it. The profile derivative is an assumption,
and continuation to an endpoint needs an additional interval argument.
