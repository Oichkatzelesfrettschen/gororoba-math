# Real sedenion derivations

`rocq/quantum/CdTowerIntegralDerivations.v` proves
`real_sedenion_derivation_basis`. Its three clauses give 14 linear
Leibniz maps, independence and spanning over the real numbers at level
four. The general theorem `IntegralDerivations.basis_of_regular`
requires injectivity of multiplication by six.

## Why the imaginary coefficients disappear

The Gaussian input tables in `CdTowerG2Derivations.v` use real entries
in columns 2, 6, 8, 9, 10 and 12, with numbering starting at one.
Each other column uses purely imaginary entries. The column operation
sends a + bi to a + b. The corresponding row of the left inverse
uses a − b. The coefficients i and −i therefore both become 1.
These additive operations need no multiplicative property. Rocq
checks the resulting identities again over the integers.

Write V for the 256 by 14 matrix of vectorized maps, C for its left
inverse, M for the 242 selected Leibniz equations, and B for the back
matrix from `CdTowerG2DerivationSpan.v`. The row of the vectorized
map at input m and output q has index 16m + q. The checks give

    C V = I₁₄
    B M + 6 V C = 6 I₂₅₆.

For a derivation with entries x, the selected equations give Mx = 0.
The second identity gives 6x = 6VCx. Cancellation recovers x with
coefficients Cx. The first identity gives uniqueness. A separate
test of all 256 basis products for each column supplies Leibniz
on arbitrary inputs by bilinearity. The selected rows suffice for
spanning even though the full product table supplies many more.

Replacing subtraction by addition in the dual transformation breaks
the second identity. The proof uses the standard doubling sign and
the real instance of the ordered domain. Spanning at every higher
level and classification of the Lie algebra require separate proofs.

## The regular scalar bridge

`Tower.derivationBasis_of_regular` in
`lean/GororobaMath/CayleyDickson/RegularDerivationBasis.lean`
cancels d coordinate by coordinate. The hypothesis on the expansion
places d inside every coefficient. Over the integers, 2 times the
identity belongs to the span of twice the identity, yet the identity
itself lies outside that span. This explains why scaled membership
alone would require a stronger hypothesis on d.

`rocq/quantum/CdTowerIntegralBridge.v` supplies the expansion as
`IntegralBridge.scaled_split`. The coefficients before scaling are
the entries of Cx. Its `derivation_basis` specializes the Lean
conclusion to the 14 tables at level four and d = 6. The real
specialization uses injectivity of multiplication by six.

## Independent derivations at every level from four

In `rocq/quantum/CdTowerIntegralDerivations.v`, `table_star` tests
conjugation on all 16 basis vectors for each of the 14 integer maps.
Base change and linearity extend the identities to the coefficient
ring. Conjugation enters twice in the doubled product, on the right
operand's upper half in the first component and its lower half in
the second component. Commutation with conjugation lets the product
rule pass through both terms. The theorem `column_laws` iterates
the resulting step. The theorem `extend_commutator` preserves the
order of composition and the minus sign.

A relation between lifted maps vanishes on every embedded sedenion.
The sum there equals the embedding of the original relation by
`column_lift`, `TB.lift_scale` and `lift_sum`. The embedding reflects
zero. Applying `derivations_independent` at level four recovers all
14 zero coefficients in `independent` over any commutative
ring. The module `RealLifts` specializes the result to the reals.
The [real spanning proof](derivation-coefficients.md#spanning-from-level-four-onward)
uses both shift equations to show that a derivation of the double
is determined by its first coordinate on the embedded lower algebra.
Induction then recovers all fourteen coefficients for every real
level from four onward.

The Lean theorem `Tower.independent_liftEnd` in
`lean/GororobaMath/CayleyDickson/DerivationLifts.lean` takes an
independent family of endomorphisms at any level. Evaluation at
(x,0) followed by projection recovers the original action on x.
Iteration therefore gives an injective linear map on endomorphisms.
The specialization `independent_sedenion_lifts` sets the level to
four and the index type to `Fin 14`. The Rocq theorem `independent`
supplies the integer table family and its base independence proof.

The Lean corollary `independent_sedenion_columns` converts pointwise
sums to equality of endomorphisms and recovers each coefficient
a(t) for t < 14. Both proofs quantify over functions from the natural
numbers. Lean sums over `Fin 14` and Rocq sums the first 14 entries.
Rocq pairs the function with `target_map_linear` and uses the identity
involution on coefficients. The level indices 4 + n and n + 4 agree
by commutativity of addition. This correspondence compares two
independently checked propositions. Neither prover imports the other's
proof term. The Rocq theorem `column_laws` checks the additional
product and conjugation laws of the actual columns.

The Lean theorem `liftFunction_commutator` applies to arbitrary
functions. At each doubling the two coordinates evaluate independently,
so both compositions retain their order. The Rocq `extend_commutator`
sets the initial level to four and adds the reverse composite scaled
by −1. The theorem `liftEnd_apply` identifies this componentwise action
on linear inputs with the linear embedding. Theorems `liftEnd_laws`,
`liftEnd_lift` and `lift_finset_sum` give the symbolic steps used for
the product rule and conjugation, evaluation on embedded inputs and
transport of the finite sum.
