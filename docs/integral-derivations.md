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
the real instance of the ordered domain. Transport to every higher
level and classification of the Lie algebra require separate proofs.
