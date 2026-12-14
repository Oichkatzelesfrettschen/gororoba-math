# Derivations of the standard double

Write e_i e_j = s(i,j) e_(i XOR j). For a linear map D set
d_p(i) equal to the coordinate of D(e_i) at i XOR p. In the output
coordinate i XOR j XOR p the three terms of Leibniz give

    s(i,j) d_p(i XOR j) = s(i XOR p,j) d_p(i) + s(i,j XOR p) d_p(j).

The first sign comes from multiplying the inputs. The next two come
from multiplying after applying D to the first or second input.
Every matrix entry belongs to just one p. The equation includes repeated
indices, so it also tests squares and products with the unit.
`Tower.leibnizEquivShifts` reconstructs the linear map from these
systems and proves both inverse laws. It uses bilinearity to pass from
basis pairs to arbitrary inputs.

[The Rocq coefficient proof](../rocq/quantum/CdTowerShiftEquation.v)
uses the same three signs over a commutative ring. `leibniz_iff` reads
each output coordinate. `assemble_leibniz_iff` builds a linear map from
any table satisfying the equations. `entry_assemble` recovers the table
on bounded indices, and `assemble_entry` recovers each linear map
pointwise. The unit equation and propagation of zeros use only ring
laws. The hypothesis `A.NB.two_regular` cancels two to give zero diagonal
and scalar entries.
The [Lean coefficient laws](../lean/GororobaMath/CayleyDickson/LeibnizShift.lean)
use the same cancellation hypothesis, written as injectivity of
multiplication by two. Both inverse laws hold even with zero divisors.
The dimension calculation specializes to a field.
[The Rocq restriction equations](../rocq/quantum/CdTowerCrossRows.v)
eliminate every cross-half shift at real levels four and higher.
For a shift preserving halves, zero on the lower inputs forces zero
on the upper inputs.

## Spanning from level four onward

For a real double at level four or higher, take a derivation F and
set D(x) = fst(F(x,0)). The first
coordinate in Leibniz on (x,0) and (y,0) gives D(xy) = D(x)y + xD(y).
Each discarded term contains a zero factor. This argument works
before proving that F preserves the two halves. If D vanishes, the
two shift laws kill every coefficient of F. Applying this result to
the difference of two derivations proves that D determines F.

[RealSpan.basis_fourteen](../rocq/quantum/CdTowerRealSpan.v)
starts with the integral certificate at level four. Each of the
fourteen columns lifts diagonally and projects to its original column.
Expand D at the lower level and reuse the coefficients upstairs.
The projected sums agree, so injectivity gives the full expansion.
The independent column theorem gives uniqueness on the fourteen indices.

[The Lean proof](../lean/GororobaMath/CayleyDickson/RealDerivationSpan.lean)
transports any level-four basis by the iterated extension equivalence.
Both proofs give a basis at every level from four onward. The Rocq
proof also specifies the initial columns.

## Restriction to octonions

[RealRestriction.star](../rocq/quantum/CdTowerRealRestriction.v)
uses the unit column and the scalar row. Cancellation by two in the
real numbers gives the scalar equation. For each imaginary basis
vector e, the scalar coordinate of F(e) vanishes. Conjugation
therefore negates both e and F(e). Linearity extends the identity
to all inputs, including the unit because F(1) vanishes.

The componentwise map (x,y) ↦ (F(x),F(y)) now satisfies Leibniz.
Projection recovers F. Conversely, injectivity of projection from
each level at least four recovers the entire upper map. Iteration
gives the two inverse laws `down_up` and `up_down` between real
derivations at levels 3 and n+3.

For the commutator FG − GF, both expansions on xy contain the terms
F(x)G(y) and G(x)F(y). Subtraction cancels both. The four remaining
terms give the product rule. Componentwise extension preserves
linear combinations and this bracket by `up_linear` and `up_bracket`.
The inverse preserves both operations by `down_linear` and
`down_bracket`. The latter requires both maps to be derivations.
The theorem `jacobi` proves the bracket identity directly on maps.
At level four, `swap_obstruction` shows that exchanging the halves
loses information under projection.

Project the fourteen certified columns from level four to level three.
A zero combination below lifts to a zero combination above, so every
coefficient vanishes. Conversely, extend any octonion derivation,
expand it at level four and project the sum. The theorem
`basis_octonions` proves independence and spanning. The companion
`expansion3_sum` expresses the projection as a sum over indices
0 through 13. Coefficients outside that range remain unconstrained.
Central simplicity and the complex root system remain separate Rocq
obligations.

## Quaternion restriction and the bracket

[QuaternionRotations](../lean/GororobaMath/CayleyDickson/QuaternionRotations.lean)
applies a derivation D to x times the conjugate of y. Since D commutes
with conjugation and its output has zero real part, the product rule gives

    ⟨Dx,y⟩ + ⟨x,Dy⟩ = 0.

This skewness holds at every level. At level two, D kills the unit,
so the imaginary three by three block determines the whole map. In a
composition the scalar intermediate term vanishes for the same reason.
Restricting the commutator therefore gives the matrix commutator.
The entries (0,1), (0,2) and (1,2) determine a skew matrix. Reading
these entries after restriction gives an injection between spaces of
dimension three. Surjectivity recovers every skew matrix. The theorem
`QuaternionRotations.real_equiv` gives the real Lie equivalence in C-301.

## Dimension at level three

The coefficient field has trivial star and two is nonzero. Applying
Leibniz to the unit kills its image. In shift zero the equal-input
equation gives twice a sign times each diagonal entry equal to zero.
The same equation at i = p kills d_p(p) for any shift.

For nonzero p, choose two indices a and b completing p to a binary
basis of the three-bit indices. If d_p(a) and d_p(b) vanish, the
equation propagates vanishing from any two indices to their XOR.
The eight indices generated by p, a and b then give a zero column of
shift coefficients. This bounds its dimension by two.

The reverse bound uses a signed rotation on a and p XOR a and the
opposite rotation on a XOR b and p XOR a XOR b. The sign at i is
s(p,i). Interchanging a and b gives the other generator. The integer
identities in `OctonionShift.rotation_rule` check the product rule for
both choices. Casting them to the coefficient field transports the same
solutions. Scaling each generator by its sign at the chosen axis gives
the readings (1,0) and (0,1). Seven independent shifts each supply
two parameters. `Tower.finrank_real_octonion_derivations` specializes
the result to the real octonions.

## Extension

At any level d_p(p) is the scalar coordinate of D(e_p). Its vanishing
gives zero real part on every output. Since star x = 2 re(x) 1 - x,
both D(star x) and star(D x) equal -D x. Componentwise application
therefore preserves Leibniz on the double. Reading the first component
on (x,0) recovers D and proves injectivity. Iteration gives
`Tower.fourteen_le_finrank_derivations`.

## Restriction and the commutator

At a doubling step with lower level k ≥ 3, write L i and H i for the
indices with low and high leading bit. Work over a field of characteristic other than two and three
with trivial star. The coefficient equations alone use only the field
structure and characteristic bounds. The argument uses two positions of the
free variable in the associator. The distinction matters beyond level three.

[The Lean witness](../lean/GororobaMath/CayleyDickson/AssociatorWitness.lean)
and [the Rocq witness](../rocq/quantum/CdTowerAssociatorWitness.v)
supply both positions at once. For distinct imaginary basis indices
x and y at level k ≥ 3, split their leading bits from their lower
indices a and b. When a and b are distinct and nonzero, the new
doubling unit z reverses the product sign under reassociation of
both (x,z,y) and (x,y,z). Otherwise one lower index survives.
Choose z in the lower half, with index 1 or 2 distinct from that
index. Most cases reduce by the sign recursion alone. Equal lower
indices also use the square law, anticommutation and the sign change
under XOR with the first factor. Theorem `common_witness` tests the
signs. Theorem `Products.common_failure` proves both inequalities of
products when 1 and −1 differ. Theorem `quaternion_boundary` checks
that every ordered basis triple at level two associates.

For a shift H p put f(i) = d(L i). The equation on two lower inputs,
with j nonzero, reads

    s(i,j) f(i XOR j) = -s(i XOR p,j) f(i) + s(j XOR p,i) f(j).

For nonzero j, `negSign_cons` encodes conjugation of the second input
as the minus sign in `odd_row`. Compare the row
at i with the row at i XOR j. Right multiplication twice by e_j negates
each unit. Eliminating f(i) and f(i XOR j) leaves twice a signed f(j)
when the associator of e_(j XOR p), e_i and e_j is nonzero.
For p nonzero and j distinct from zero and p, the outer indices
are distinct and imaginary. If all middle indices associated, their
count would be 2^k. The aligned-pair bound and the associator count
give at most 2^k - 4. This supplies the witness in
`exists_middle_phase`. The row at p and any other imaginary index
then kills f(p).

For p zero the same rows give f(i XOR j) = -f(i) - f(j) on distinct
imaginary indices. Choose x outside the binary span of i and j.
Expanding f(i XOR x XOR j) in both groupings gives 2(f(i)-f(j)) = 0.
Thus the common value satisfies 3f(i) = 0. The unit and the shift
itself have zero coefficient. Multiplying the shift unit by lower
units reaches every upper input. This proves `odd_shift_zero`.

For a shift L p with zero restriction, put t = d(H 0). The mixed row
gives d(H i) = s(p,i)t. A second mixed row requires

    s(j,i) s(p,j XOR i) t = s(j XOR p,i) s(p,j) t.

For nonzero p choose j distinct from zero and p. The phase with
variable last input i has algebraic degree at least one by
`anfDegree_assocPhase`. It therefore takes the value true somewhere,
forcing t = 0. The zero shift already vanishes. Restriction on
each low shift is injective by `even_shift_injective`.

Summing these bounds gives the reverse dimension inequality to
componentwise extension. Equal finite dimensions give bijectivity.
The commutator of linear derivations satisfies Leibniz because the
two cross terms cancel in each order. Extension commutes with both
composition and subtraction, hence with the bracket.
`derivationLieEquiv` iterates the inverse extension down to level
three. `finrank_real_derivations` gives dimension 14 for every real
level k ≥ 3. The ideal and root arguments below use this equivalence.

## The characteristic-three obstruction

At level four, take the shift H 0. Set the coefficients on L 0 and H 0
to zero. For every imaginary lower index i, set the coefficients on
L i and H i to 1 and -1 respectively. The line equation becomes
1 = -2 in characteristic three. The theorem `exceptional_shift`
checks all 256 ordered basis pairs by integer divisibility and
transports the solution to every field of characteristic three.
Its nonzero value on L 1 precludes componentwise extension.
The theorem `extendDerivation_not_surjective_of_char_three` places
this solution in one shift and sets every other shift to zero.
Reconstruction gives a derivation whose value on L 1 has coefficient
one at H 1. Every componentwise extension has coefficient zero there.

## Rotation planes and the complex tensor product

[OctonionRootPlanes](../lean/GororobaMath/CayleyDickson/OctonionRootPlanes.lean)
uses integer columns before extending scalars. A column of shift p
and coefficient a sends eᵢ to a(i)eᵢ₊ₚ, with binary addition. The
commutator with a second column of shift q and coefficient b has
shift p XOR q and coefficient

    b(i) a(i XOR q) − a(i) b(i XOR p).

The two shift-one rotations H₀ and H₁ commute. In each plane write P
and Q for its first and second generator. The checked equations are
[Hⱼ,P] = −wⱼ Q, [Hⱼ,Q] = wⱼ P and [P,Q] = −2(d₀ H₀ + d₁ H₁).
The dot product of w and d is two in each row.

| Plane | Weight w | Dual d | w₀ + 6w₁ |
|---|---|---|---:|
| 0 | (1, 0) | (2, −1) | 1 |
| 1 | (0, 1) | (−1, 2) | 6 |
| 2 | (1, 1) | (1, 1) | 7 |
| 3 | (1, 2) | (0, 1) | 13 |
| 4 | (2, 1) | (1, 0) | 8 |
| 5 | (−1, 1) | (−1, 1) | 5 |

In ℂ ⊗ℝ Der(𝕆), P ± iQ has eigenvalue ±i(w₀ + 6w₁) for the
adjoint action of H₀ + 6H₁. The twelve eigenvalues are distinct and
nonzero. Projection onto the real part detects P. The theorem
`RootPlane.independent` proves linear independence of the twelve vectors.
Row zero and negative row four give off-diagonal pairings −3 and −1.
Every signed row lies in their positive or negative integral cone.

The two axes act independently on rows zero and one. Rank-nullity
leaves exactly two dimensions in the kernel of the separating action.
The theorem `RootPlane.centralizer` identifies this kernel with the span
of the axes. Each weight vector lies in the image of its own line
under the action. The action therefore preserves the dimension of
their span. Theorems `RootPlane.disjoint` and `RootPlane.exhaust`
give the direct sum of that span with the two axes.

## Central simplicity

[OctonionIdeals](../lean/GororobaMath/CayleyDickson/OctonionIdeals.lean)
takes an arbitrary ideal J in the complexification. If a weight vector
lies in J, the bracket [Q, P ± iQ] gives twice the dual combination
of the axes since [P,Q] carries the factor −2. This combination
acts on any other weight by its pairing times ±i. Every two rows have
an intermediate row with both pairings nonzero. Thus J contains all
twelve vectors. Rows four and three recover the two axes individually,
so J is the whole algebra.

Otherwise every weight vector survives in the quotient. Their twelve
distinct eigenvalues preserve independence. The quotient map is
therefore injective on their span. For x in J the separating bracket
lies in both J and that span, so it vanishes. This places x in the
two-axis centralizer. Bracketing with rows zero and one tests its two
coefficients separately. Both vanish, so J is zero.

Faithful flatness of the complex numbers over the reals reflects
equality of ideals. For the centroid, a complex linear map commuting
with every adjoint action has an eigenvalue. Its eigenspace is a
nonzero ideal, hence the whole algebra. Extend a real map to the
complexification and project the scalar equation back to the real
part. Theorems `tower_simple` and `tower_centroid` transport simplicity
and the scalar centroid through the Lie equivalence for every level
at least three.

## Type G₂ in simple coordinates

[OctonionCartan](../lean/GororobaMath/CayleyDickson/OctonionCartan.lean)
uses the two axes as a complex Lie subalgebra. They commute. A
normalizing element brackets with the separating operator into both
the axis span and the weight span. Their intersection is zero, so
the element centralizes the separating operator and lies in the
axis span. This proves the Cartan condition.

The theorem `roots_exact` uses Mathlib's generalized root spaces.
Their independence and the full direct sum rule out additional roots.
Theorem `root_line` identifies each nonzero space with its single
complex line. The opposite bracket equals −4 times the normalized
dual, which evaluates to two on its own root. Rows zero and negative
four give independent simple roots α and β. On the axes scaled by −i
their coordinates are (1,0) and (−2,−1). Thus (u,v) has simple
coordinates (u−2v,−v). The theorem `g2_roots` gives exactly the
following positive roots and their negatives.

    α, β, α + β, 2α + β, 3α + β, 3α + 2β

Theorem `cartan_entries` evaluates the roots on the simple duals.
With duals indexing rows, the two rows are (2,−3) and (−1,2).
The long root has the second column. These are the type G₂ data.
The Lie equivalence `towerComplexEquiv` extends restriction to the
complex tensor product at every level from three. This classification
uses the actual root spaces of the complexification. The real form
continues to use the standard tower with positive norm.
