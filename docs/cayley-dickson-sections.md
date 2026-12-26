# Cayley-Dickson incidence, sections and spectra

Two calculations connect the proposed names. The keys of products containing
each basis index recover the sedenion participation graph. On the unit
sphere of a four-coordinate pathion section the two defining polynomials
give a torus and four great spheres. Each component through a point
contributes four dimensions to the kernel.

The names below label constructions. They carry no priority claim. The
real tower uses the recursive product
`(a,b)(c,d) = (ac - conj(d)b, da + b conj(c))` with outermost high bit.
Level n has dimension 2ⁿ. Nullity means the real dimension of the kernel
of left multiplication.

## Gororoba Star

At dimension m the lattice consists of the integer points of taxicab norm
at most two and the points ±eᵢ(1 + 2eⱼ) with j nonzero. The
[star census](https://github.com/Oichkatzelesfrettschen/gororoba-quantum/blob/65a1e4212546704ac0be19cff538062d1ee6607b/docs/notes/topics/cd-star-lattice-tower.md)
gives 4m² + 1 vertices and 8m² − 4m edges. In dimensions 2, 4, 8 and 16
the boundary stabilizers among signed permutations have orders 4, 24,
336 and 672, with positive determinant throughout. The census establishes
handedness for the embedded sets in those dimensions. An abstract edge list
alone cannot distinguish the mirror image.

[Tower.negSign_xor_left_right](../lean/GororobaMath/CayleyDickson/SignLaws.lean)
explains the one-per-edge rule even beyond the associative levels.
For two distinct axes i and k the only possible multiplier index is
j = i XOR k. Right multiplication by eⱼ takes eᵢ to ±eₖ and takes eₖ
back with the opposite sign. For prescribed signs on both axes exactly
one orientation gives their signed edge. The labels of these axes are
basis indices, whereas the axes in the next construction are pairs of indices.

## Dual Fano Mandala and Heptacross

[De Marrais](https://arxiv.org/abs/math/0403113) describes seven box-kites.
[Saniga, Holweck and Pracna](https://www.mdpi.com/2227-7390/3/4/1192)
study the finite geometry of Cayley-Dickson multiplication. The following
incidence uses ordered products of signed blades eᵢ ± eⱼ, i < j.
[The index-plane census](../rocq/open/verified/C582_IndexPlaneIncidence.v)
places each of the 336 vanishing products in one plane with normal 8 + u.
Both blades have one XOR key 8 + v. Here u and v range from 1 to 7.
The theorem `key_plane_incidence` counts 12 products per occupied cell.

The four-bit dot product of the normal and key vanishes modulo two exactly
when the low three bits have dot product one. Thus the binary incidence B
is the complement of point-line incidence of the Fano plane. The same
binary labels identify rows and columns, making B symmetric. One linear
equation has four solutions and two different nonzero normals give two
independent equations with two solutions. The zero vector never qualifies.
Consequently B² = 2I + 2J with J the all-ones matrix. The constant vector
has eigenvalue 4. On its orthogonal complement B² = 2I. The trace counts
the four odd-weight labels, so the eigenvalues √2 and −√2 each occur
three times. Symmetry and these eigenvalues use the chosen identification
of plane normals with keys. Independent row and column permutations
preserve the singular values. The bipartite graph with off-diagonal
blocks B and Bᵀ has ±4 once each and ±√2 six times each.
Weighting cells by product counts
multiplies the eigenvalues by 12.

[The participation graph](../rocq/open/verified/C946_ZDParticipationGraph.v)
joins indices occurring together in one of the 336 products. Let K(x)
collect the keys of products containing index x. The census gives
K(0) = K(8) = ∅ and K(i) = K(i + 8) = {9,…,15} ∖ {8 + i} for 1 ≤ i ≤ 7.
Two indices are adjacent exactly when both sets are nonempty and unequal.
The empty sets identify the isolates. Equal nonempty sets pair opposite
vertices. The graph discards multiplicity. Each edge within one half of
the basis occurs in 16 ordered products and each crossing edge in 32.

A plane row of B contains four keys, whereas each active index has six.
Assign the seven plane rows bijectively to the seven pairs of opposite
vertices. Every assignment gives the same identity for adjacency A
because B Bᵀ has constant off-diagonal entries

    2 A(i±, j±) + (B Bᵀ)ᵢⱼ = 4.

[PlaneKeyParticipation](../lean/GororobaMath/CayleyDickson/PlaneKeyParticipation.lean)
checks the identity for the binary labeling and proves the criterion
on closed key lists in `participation_from_keys`. The bridge to
the product enumeration uses the Rocq results above and the independent
integer check below. The active graph is the one-skeleton of the
seven-dimensional cross-polytope, with 14 vertices and 84 edges.
Its spectrum differs from the incidence spectrum. Antisymmetric values
on the seven opposite pairs give seven zero modes. Constant values on
each pair reduce adjacency to 2(J − I), giving 12 once and −2 six times.
The isolated indices add two more zero modes.

## Quadric–Quartic Vesica and Annihilator Lotus

For a nonzero doubly pure level-five operand y, combine its halves as
zⱼ = yⱼ + i y₁₆₊ⱼ for j from 1 to 15. Write z = (u, μ, v) in blocks
of size 7, 1, 7. Use the complex bilinear dot product. Set

    Q = u·u + μ² + v·v
    Δ = (u·u)(v·v) − (u·v)²
    G = Q² − 4Δ.

[The determinant criterion](../lean/GororobaMath/CayleyDickson/DoublyPureDeterminant.lean)
gives the union QG = 0. Over the complex numbers the Vesica denotes
the intersection Q = G = 0, equivalently Q = Δ = 0.
The [rank strata](https://github.com/Oichkatzelesfrettschen/gororoba-quantum/blob/65a1e4212546704ac0be19cff538062d1ee6607b/docs/evidence/a5-zero-divisor-strata/README.md)
use additional rank equations. Vanishing of both factors alone does
not assign a single nullity.

One explicit Lotus section is y = a e₁ + c e₁₀ + b e₁₈ + d e₂₅.
Here u starts with (a, ib), v with (id, c), and all remaining entries vanish.
Write N = a² + c² + b² + d². Then Q = a² + c² − b² − d² and
Δ = (ac + bd)². Write the four forms in paired order

    h₁ = a+c+b−d     h₂ = a+c−b+d
    h₃ = a−c+b+d     h₄ = a−c−b−d.

[FourCoordinateSection](../lean/GororobaMath/CayleyDickson/FourCoordinateSection.lean)
proves G = h₁h₂h₃h₄, 2Q = h₁h₂ + h₃h₄ and Σhᵢ² = 4N.
On N = 1 the quadric gives the Clifford torus of radii 1/√2.
Each hᵢ = 0 gives a great two-sphere. The normals are mutually orthogonal.
On the unit sphere the intersection of Q = 0 and G = 0 consists of
four great circles, one equation from each pair.
The theorem `intersection` proves the factor condition over
fields under Q = 0. The theorem `vesica` replaces G = 0 by Δ = 0 under
the additional hypothesis 4 ≠ 0. In characteristic two, (1,1,0,0)
has Q = G = 0 and Δ = 1. The geometry uses the real unit sphere.

### Kernel dimensions on the section

Let H = {0, 11, 19, 24} under XOR. The support is 1 XOR H, so multiplication
maps the four columns r XOR H into the four rows r XOR 1 XOR H, for
r = 0,…,7. For the Gram matrix of each block the characteristic polynomial is

    r < 4      (t − N)² ((t − N)² − N² + Q²)
    r ≥ 4      ∏ᵢ (t − hᵢ²).

The [integer checker](check_cayley_dickson_sections.py) verifies these
polynomial identities using recursive multiplication. Each determinant has
degree at most four in t and total degree at most eight in the four
coordinates. Five distinct t values and all 495 nonnegative integer tuples
of sum at most eight suffice. In the basis of products of binomial
polynomials indexed by these tuples, evaluation in increasing total degree
is triangular with diagonal one. Thus 19,800 exact comparisons determine
all eight polynomials. Lean checks the scalar identities separately.
The interpolation and the passage from these blocks to real kernel
dimensions are mathematical arguments outside those Lean declarations.

For N > 0 each of the first four blocks contributes one zero eigenvalue
exactly on Q = 0. Each remaining block contributes one per vanishing form.
The real Gram matrix is symmetric and has the kernel of left multiplication.
Thus nullity equals four times the number of components through the point.
At the origin the zero operator has nullity 32.

| (a,c,b,d), before normalization | Components | Nullity |
|---|---|---:|
| (1,0,0,0) | outside the locus | 0 |
| (3,4,5,0) | torus alone | 4 |
| (2,1,1,0) | one sphere alone | 4 |
| (1,1,0,0) | two spheres | 8 |
| (1,0,1,0) | torus and two spheres | 12 |
| (1,1,1,−1) | torus and three spheres | 16 |

## Recursive Fiber Cathedral

The map x ↦ (x,0) preserves products and reflects zero. On a fixed
embedded support it therefore preserves every product incidence.
For pure x, the doubled kernel consists of (u,v) with xu = 0 and vx = 0.
Conjugation identifies the second condition with x conj(v) = 0.
[Pure doubling](../rocq/open/theories/CDPureDoublingKernel.v) proves the
kernel and nullity relations. After j such embeddings each section
nullity above is multiplied by 2ʲ. The unit sphere in a positive-dimensional
kernel of dimension r becomes a sphere of dimension 2ʲr − 1. Allowing new
support changes the problem. [Biss, Dugger and Isaksen](https://arxiv.org/abs/math/0511691)
give the ambient upper bound 2ⁿ − 4n + 4 for nonzero elements.

## Exceptional Root Mandala

[OctonionRootPlanes](../lean/GororobaMath/CayleyDickson/OctonionRootPlanes.lean)
exhibits six rotation planes. Their weights are (1,0), (0,1), (1,1),
(1,2), (2,1), (−1,1) and their negatives give the other six roots.
The Cartan pairings in `simple_pair` have off-diagonal entries −3 and −1,
identifying type G₂. Theorems `centralizer` and `exhaust` give the two
commuting directions and the decomposition with the twelve weight vectors.
These statements concern the complexified octonion derivation algebra.

## Spectral Cathedral

[Eigentheory of Cayley-Dickson algebras](https://arxiv.org/abs/0905.2987)
uses the normalized Gram operator. The
[quaternion module proof](../lean/GororobaMath/CayleyDickson/GramEigenspaceQuaternion.lean)
gives multiplicities divisible by four for the real unnormalized Gram
operator from level two. On unit inputs the operators agree. The four
copies of each block polynomial above exhibit the multiplicity directly
on the restricted family. For uniform random unit inputs the
[seventh-moment record](gram-limit.md) gives the almost sure limit
5019681961/9035415 of the normalized seventh Gram trace. Almost surely
the mass strictly above 4.3933 is eventually at least 10⁻¹⁵⁴.
The limit certificates sit outside the default Lake library.
Those statements alone leave the full limiting measure undetermined.

## Reproduction

Run from the repository root with the pinned Lean toolchain and the
external Lake tree of the [build guide](../AGENTS.md).

```sh
PYTHON=${PYTHON:-python3}
"$PYTHON" -I -B -W error docs/check_cayley_dickson_sections.py
cd lean
lake build --wfail GororobaMath.CayleyDickson.PlaneKeyParticipation GororobaMath.CayleyDickson.FourCoordinateSection
lake env lean --run ../ci/replay_modules.lean GororobaMath.CayleyDickson.PlaneKeyParticipation
lake env lean --run ../ci/replay_modules.lean GororobaMath.CayleyDickson.FourCoordinateSection
```

The checker uses the recursive product in the [index-plane census](archive/reviews/sedenion-index-plane-incidence/census.py).
The checker compares every basis product in dimensions 16 and 32 with the
census sign recursion. Gram spectra alone cannot detect a sign reversal
of an entire output coordinate. Controls substitute the opposite product
at (1,2), flip a table sign at (1,4), flip an incidence entry, exchange
two plane rows and shift the key columns.
