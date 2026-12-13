# Basis-pair spectrum review

The T3 round reads 84e7306c3bb815d98d6c0ac28421f78d2ebc4e6c.
The in-session review checks the endpoint d = 2ⁿ − 4, where N + 4
reaches 2ⁿ⁻¹. A shift of four in the bound would lose that endpoint.
Neon medium, free Muse Ember and free Nemotron Lightning accept
the two residues, the lift identities and the basis restriction.
The graph equivalence uses imaginary indices and allows equality.
The joint spectrum uses distinct indices. The lift formulas give
dimensions and leave general subspace decompositions open.

The module passes Lean with warnings fatal and individual kernel replay.

Hosted review observes that the lift arithmetic uses only the field
hypotheses of the joint spectrum. The four identities and the separate
existence statements now use those same hypotheses. The revised source
passes Lean with warnings fatal. The graph equivalence uses the real
graph theorem and retains its real domain.
