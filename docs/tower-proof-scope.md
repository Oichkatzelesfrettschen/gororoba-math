# Real tower proofs and remaining tests

Level n means dimension 2ⁿ. The standard tower uses the identity
involution on real coefficients. A split doubling changes the norm
and invalidates arguments that use positivity. The
[literature crosswalk](literature-crosswalk.md) locates the individual
Lean statements. The claims ledger records source coverage. The headline
registry adds a Rocq partner and a statement challenge. Each test below
names the missing evidence separately from the available proof.

## Derivation coefficients and a second operator distinction

For the XOR shift p, the coefficient d(i) goes from input i to output
i XOR p. The (0,0) product gives d(0) = 2d(0). The (p,p) product then
gives 2d(p) = 0. At levels zero and one the zero shift vanishes and
these equations exhaust every other shift. At level two the two
remaining imaginary indices form one pair per nonzero shift. One axis
determines the other by the product rule. The signed rotation on the
pair realizes a nonzero axis reading. Three shifts give dimension three.

At level three each of seven shifts has two free readings. The
[restriction argument](derivation-coefficients.md) propagates those
fourteen degrees of freedom. The level-four
[integral certificate](integral-derivations.md) checks a separate
real basis in Rocq. The theorem `finrank_real_derivation_profile`
assembles the dimensions for all levels. A dimension count alone
leaves the Lie type undecided.

Write A for the associator. On levels through three, alternation gives

    A(a,b,x) − A(b,a,x) + A(x,a,b) = 3 A(a,b,x).
    A(a,b,x) − A(b,a,x)            = 2 A(a,b,x).
    [L_a,L_b]x − L_[a,b]x          = −2 A(a,b,x).

Thus C-178, C-224 and C-1800 measure scalar multiples on octonions.
Their common 21-dimensional span contains maps that fail Leibniz.
C-337 uses the sum of left, mixed and right commutators and has
dimension 14. The three-halves factor in C-178 uses alternation.
The level-four and level-five samples require the original operator.
At every level from four, `three_term_diagonal_separates` chooses a
repeated input a. The alternating map vanishes, while the three-term
map reduces to A(x,a,a), a nonzero right alternative defect for some x.
The theorem `Tower.commutator_product` states C-200 directly.

### Ordered pairs and transposition

Write F(a,b)x = A(a,b,x). Flexibility gives A(x,a,b) = −A(b,a,x).
Moving left multiplication across the trace form conjugates its
multiplier. The scalar parts vanish inside the associator, so the two
conjugations give two minus signs. Hence F(a,b)ᵀ = F(b,a).

    D(a,b) = F(a,b) − 2 F(b,a)
    D(a,b) − D(b,a) = 3 (F(a,b) − F(b,a))
    D(a,b) + D(b,a) = −F(a,b) − F(b,a)

The sum also equals D(a+b,a+b) − D(a,a) − D(b,b). The difference
is skew-adjoint and the sum is self-adjoint. Their spans intersect
only at zero. Half their sum recovers the ordered generator.
[AssociatorSplit](../lean/GororobaMath/CayleyDickson/AssociatorSplit.lean)
proves the rank addition at every level over the reals.

Run `PYTHON=${PYTHON:-python3}` and
`"$PYTHON" -B -W error ci/claims/ordered_ranks.py` from the repository
root. Recursive pair products give sparse matrices. Rational elimination
on the flattened coordinates gives the real ranks because all entries
are integers. Each column below counts independent operators. The first column of
ranks keeps one orientation in binary index order. The last uses both.

| Dimension | i < j | Self-adjoint sums | Skew differences | Ordered |
|---|---:|---:|---:|---:|
| 4 | 0 | 0 | 0 | 0 |
| 8 | 21 | 0 | 21 | 21 |
| 16 | 91 | 21 | 77 | 98 |
| 32 | 361 | 126 | 257 | 383 |
| 64 | 1415 | 591 | 877 | 1468 |

The ordered ranks reproduce the two larger C-178 counts. Each single
basis diagonal vanishes in the samples, yet at dimension sixteen
D(e₁ + e₁₀,e₁ + e₁₀)e₄ = −2e₁₅. The individual higher ranks remain
finite computations. A formal rank certificate must supply independent
columns and spanning relations for both parts.

## Verification order and distinguishing cases

1. **Lie classification (Lean proved, Rocq partial).** Restriction to the
   imaginary axes identifies quaternion derivations with the
   real skew matrices in dimension three. For levels three and above
   [the ideal proof](derivation-coefficients.md#central-simplicity) gives
   simplicity and the scalar centroid. The [root calculation](derivation-coefficients.md#type-g₂-in-simple-coordinates)
   gives the Cartan subalgebra, the twelve lines, the simple pair
   and the type G₂ coordinates. Replay the all-level argument in Rocq.
   Keep the characteristic-three restriction failure as a field control.
2. **Annihilator dimensions (Lean proved, Rocq open).** The real spectrum concerns nonzero
   inputs. The zero input gives the whole kernel. Test the first
   upper-interval transition at level five with nullity sixteen.
   Replay both signs, the direct sum and the spectrum in Rocq.
3. **Associator geometry (Lean subspaces proved).** Separate signed basis counts from general
   quaternionic pairs. [QuaternionPlane](../lean/GororobaMath/CayleyDickson/QuaternionPlane.lean)
   embeds level two on the axes 1, a, b, ab. Orthogonal imaginary units
   need only satisfy a(ab) = −b and (ab)b = −a. The dot products
   recover the four coordinates. The complementary submodule stays
   invariant under left and right multiplication by the image because
   both adjoints multiply by conjugates in the image.
   [AssociatorPlane](literature-crosswalk.md#quaternionic-pairs) gives the
   real kernel splittings and the four doubled subspaces of BDI
   8.4–8.10. The Rocq counterpart of the graph and dimension bridge remains open.
4. **Complex coefficients (Lean proved, Rocq open).** The norm balances in ComplexPairKernel
   use two different adjoined units. Preserve their levels in the Rocq
   bridge. Test scalars (1,i) against the isotropic replacement and
   scalars (1,0) against the doubled ordinary kernel.
5. **Koebisu determinant (Lean proved, Rocq open).**
   [Koebisu](../lean/GororobaMath/CayleyDickson/Koebisu.lean) groups the 32
   Gram eigenvalues into eight blocks of four and removes one block
   of the squared norm N. Newton recursion on the remaining seven
   values gives D₁₄. [KoebisuPolynomial](../lean/GororobaMath/CayleyDickson/KoebisuPolynomial.lean)
   proves det L = N² D₁₄² in 32 polynomial variables. The total degree
   of D₁₄ is fourteen, D₁₄(1) = 1 and a nonzero operand of nullity
   sixteen lies on its zero locus. The Rocq proof needs both the
   multiplicity argument and the coordinate polynomial identity.
6. **Moreno and BCDI (partial).** [GramPlane](../lean/GororobaMath/CayleyDickson/GramPlane.lean)
   splits the fixed space of the unnormalized operator LₐᵀLₐ for a
   quaternion pair (a,b). Associativity on its image H gives the identity
   there. Every other eigenspace lies in H⊥ by self-adjointness. At
   eigenvalue one, subtracting dim H = 4 preserves divisibility by four
   on H⊥ at levels k + 1 with k ≥ 1. The ambient multiplicity comes
   from `four_dvd_finrank_eigenspace_gramEnd` in GramEigenspaceQuaternion
   in the tower namespace. A unit with imaginary halves pairs with
   the adjoined unit ι = (0,1). For `cs r s` = r + sι the operator
   equals (r² + s²)I.

   [GramDecomposition](../lean/GororobaMath/CayleyDickson/GramDecomposition.lean)
   uses the spectral theorem on the Euclidean coordinate space.
   For Moreno 1.13, use `adjoined` with `embed_mul` and `injective`
   to identify H with level two. For 1.15, `moreno_span`,
   `moreno_independent` and `moreno_orthogonal` give the orthogonal
   direct sum decomposition of H⊥ in terms
   of the spaces V(t) with t ≥ 0. Here a(ax) = −t²x. At zero the
   summand is ker Lₐ. At one it consists of the vectors in H⊥ with
   (aa)x = a(ax). For 1.16, `moreno_multiplicity` gives divisibility
   by four for each summand at level k + 1 with k ≥ 1, including t = 0.
   [GeneratedGram](../lean/GororobaMath/CayleyDickson/GeneratedGram.lean)
   proves BCDI 3.13 on the unital algebra generated by the operand
   and the adjoined unit. The raw Gram eigenvalue equals the squared
   norm. Normalizing gives eigenvalue one for every nonzero operand.
   At zero the raw inclusion holds and the normalized fixed space vanishes.
7. **Automorphisms (partial).** Normalize the order-three operator, prove the
   reflection relations, identify commuting lifts, then prove
   existence and uniqueness of normal forms. The direct product
   requires a group equivalence including surjectivity.
8. **Extremal spectra (partial).** [EigenvalueInterval](../lean/GororobaMath/CayleyDickson/EigenvalueInterval.lean)
   proves BCDI 8.3 in both directions for unit operands. At level n + 4,
   the eigenvalues range over [0, 2^(n+1)]. The endpoints come from
   quartic equality. A pure unit a and a scalar yield a new unit
   √t a + √(1−t) 1. The two cross terms cancel and an eigenvalue v
   becomes tv + 1−t. Use t = 1−μ at v = 0 or t = (μ−1)/(v−1) at
   the upper endpoint to reach μ. The product bound gives the converse.
   Theorem 8.2 requires the multiplicities for every maximal annihilator.
   Prove quartic equality from maximal nullity or derive the multiplicities
   independently. Replay both results in Rocq.
9. **Topology (open).** Construct both continuous maps for the maximal unit
   locus and its disjoint union of Stiefel manifolds. Check the
   component count at levels four and five. The normalized space of
   zero-product pairs has two coordinates and requires a separate
   identification with the automorphism group. Check inverse continuity
   and the normalization in Moreno 2.14.
10. **Composition and vector fields (partial).** Classify unital real composition
    algebras with nondegenerate norm by dimension and signature. Include
    the split idempotent test. Construct extremal Clifford families,
    prove the matrix-family upper bound, and turn the families into
    continuous independent tangent fields. Adams's converse concerns
    arbitrary continuous fields. It requires a topological obstruction
    beyond matrix relations. Check dimensions 1, 2, 4, 8 and 16 against
    the arithmetic function before the general periodic argument.

## Release checks

For each headline compare the Lean and Rocq propositions after
substitution of their actual products, scalars and normalizations.
Run the statement challenge, independent kernel replay and the negative
controls for changed signs or dropped hypotheses. Reconcile source
digests before promoting a registry entry. The full release requires
all ten tracks. Each isolated proof retains its narrower scope.
