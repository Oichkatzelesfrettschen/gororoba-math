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
   and the type G₂ coordinates. [RealSpan](derivation-coefficients.md#spanning-from-level-four-onward)
   proves the fourteen-column basis in Rocq from level four onward.
   [RealRestriction](derivation-coefficients.md#restriction-to-octonions)
   gives the octonion basis and the bracket-preserving linear bijection.
   Complete central simplicity and the complex root calculation in Rocq.
   Keep the characteristic-three restriction failure as a field control.
2. **Annihilator dimensions (Lean proved, Rocq partial).** The real spectrum concerns nonzero
   inputs. The zero input gives the whole kernel. Test the first
   upper-interval transition at level five with nullity sixteen.
   Rocq proves both signed dimensions, the common-kernel classification
   and the maximal locus. Replay the general spectrum and the explicit
   direct sum decomposition in Rocq.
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
   sixteen lies on its zero locus.
   [KoebisuDoublyPure](../lean/GororobaMath/CayleyDickson/KoebisuDoublyPure.lean)
   evaluates it on doubly pure elements: D₁₄ = N |Q G|² with z = p + i q.
   The Rocq proof needs both the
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
7. **Automorphisms (Lean proved, Rocq open).** The order-three rotation
   and reflection commute with diagonal lifts. From level four on, their
   direct product with the lower automorphism group is the whole group
   (`productEquiv`), and iteration from the octonions gives
   `towerPermEquiv`.
8. **Extremal spectra (Lean proved, Rocq open).** [EigenvalueInterval](../lean/GororobaMath/CayleyDickson/EigenvalueInterval.lean)
   proves BCDI 8.3 in both directions for all nonzero operands.
   Theorem `normalizedGram_scale` cancels the two scalar factors
   against the squared norm. At level n + 4,
   the eigenvalues range over [0, 2^(n+1)]. The endpoints come from
   quartic equality. A pure unit a and a scalar yield a new unit
   √t a + √(1−t) 1. The two cross terms cancel and an eigenvalue v
   becomes tv + 1−t. Use t = 1−μ at v = 0 or t = (μ−1)/(v−1) at
   the upper endpoint to reach μ. The product bound
   `dot_mul_self_le` gives ‖bx‖² ≤ 2^(n+1) ‖b‖² ‖x‖² at this level.
   Theorem `quartic_profile` includes zero with multiplicity
   2^(n+4) − 8 − 4(n+1) for the unit extremizers.
   [MaximalSpectrum](../lean/GororobaMath/CayleyDickson/MaximalSpectrum.lean)
   proves Theorem 8.2 for every nonzero operand of maximal nullity.
   Rescaling leaves the kernel unchanged. The unit operand attains
   quartic equality by `GramExtremum.nullity_iff_maximum`. Distinct
   positive exponents give distinct powers greater than one. At level
   three the exponent range is empty and the zero multiplicity is zero.
   The formula counts each eigenspace
   independently. Replay both results in Rocq.
9. **Topology (Lean and Rocq proved).** Lean proves BDI 15.7 by explicit continuous
   maps in both directions. Levels four and five give one and two
   copies respectively. Open the scope `CayleyDickson.Tower.ComplexAxis`
   for the real module topology on the tower. Rocq uses relative open balls
   and proves the same classification. Both provers count connected components
   and identify normalized zero-product pairs with real octonion
   automorphisms.
10. **Composition and vector fields (partial).** Lean proves the sharp
    Radon–Hurwitz matrix bound and constructs continuous orthonormal
    tangent fields. Both positive and indefinite composition laws force
    dimension 1, 2, 4 or 8. The [classification steps](#composition-and-vector-fields)
    require model isomorphisms, the continuous obstruction and Rocq proofs.

## Release checks

For each headline compare the Lean and Rocq propositions after
substitution of their actual products, scalars and normalizations.
Run the statement challenge, independent kernel replay and the negative
controls for changed signs or dropped hypotheses. Reconcile source
digests before promoting a registry entry. The full release requires
all ten tracks. Each isolated proof retains its narrower scope.

## Interfaces for the remaining proofs

Each row below names a mathematical implication to check independently.
A Lean proof uses the real product and the tower basis. A Rocq proof
must identify the same product, conjugation, level and scalar action
before its dimension claim can enter the headline registry.

### Restriction and classification

For Schafer (1954), Theorem 3, `ShiftEquation.leibniz_iff` indexes
the three product terms by the XOR of the input and output indices.
`CrossRows.cross_zero` uses the middle associator slot. Its zero
lower shift case uses both 2(f(i) − f(j)) = 0 and 3f(i) = 0.
`CrossRows.same_half_zero` uses the last slot. Together these prove
that projection determines the map from level four onward.

For Theorem 4, `RealRestriction.up_down` reconstructs the upper map
from its octonion restriction. The identity `down_up` holds even for
arbitrary maps. The reverse proof requires the derivation hypothesis.
Use `up_bracket` to reduce the remaining Rocq Lie calculations to
level three. Prove simplicity by generating the whole algebra from
a nonzero ideal and identify the centroid with the real scalars.
After complexification check the two-dimensional Cartan subalgebra,
twelve one-dimensional root spaces and Cartan integers. These checks
distinguish type G₂ from a dimension count.

### Annihilator and spectral data

* For [BDI v1](https://arxiv.org/abs/math/0511691v1) 10.1, expand the
  two coordinates of the product by (αa,βa). Use the nonvanishing
  complex parameter α² + β² to separate the two kernel conditions.
  Test (1,0) and the exceptional (1,i) before choosing an inverse.
* For 10.2 take a nonzero a in the real lower level Aₙ perpendicular
  to the complex line. Use (a,b)(c,d) = (ac − d̄b, da + bc̄) in Aₙ₊₁.
  Write J for left multiplication by the last unit at the lower level.
  For sign ε = ±1, recover x = (u − εJv)/2 and y = (u + εJv)/2
  from (u,v) = (x,εJx) + (y,−εJy). Check J² = −I before simplifying.
  The product equations must force x into the old kernel and y into
  the quaternion complement. This adds 2ⁿ − 4 to the old nullity.
  For 13.2 combine the resulting upper interval with the two-term
  construction. Retain the nonzero operand condition.
* For 11.1 separate the equality and negative equality of the two
  bracketings. The graph projection must have a two-sided inverse.
  For basis pairs, the signed product matrices partition the basis
  between the two kernels. For general quaternion pairs the subspace
  formulas in [the crosswalk](literature-crosswalk.md#quaternionic-pairs)
  use actual intersections and complements.
* For [BCDI v1](https://arxiv.org/abs/0905.2987v1) 8.2 the
  multiplicities at level n ≥ 3 are 2ⁿ − 4n + 4 at zero, eight at
  one and four at each 2ʲ for 1 ≤ j ≤ n − 3. They sum to 2ⁿ and
  their weighted sum is 2ⁿ. The additional second moment is
  (4ⁿ + 32)/12. That last equality is the hypothesis of
  `quartic_multiplicity` for unit operands. Theorem `maximal_spectrum`
  derives it after normalization from the dimension of the kernel.
  BCDI 8.3 needs just one witness per level and already follows from
  `GramExtremum.exists_witness` and the scalar interpolation above.

### Symmetries and topology

In `OrderThree` write T for the existing map and F for reflection.
The product factor 2 and cube factor 8 give the same normalization
S = T/2 over ℝ. The reflection equation 2FT = T²F gives FS = S²F.
[DihedralAction](../lean/GororobaMath/CayleyDickson/DihedralAction.lean)
proves that the six maps are distinct from level two onward. The trace
of twice left multiplication determines the real part, so every lower
automorphism preserves conjugation. Its diagonal lift therefore preserves
the product and commutes with S and F. The six-element group has trivial
center, so its intersection with the lifts is trivial. The theorem
`Symmetry.product_injective` gives a subgroup isomorphic to the direct
product. [DihedralDescent](../lean/GororobaMath/CayleyDickson/DihedralDescent.lean)
characterizes its image. For each of the six group elements g, compose
the candidate automorphism on the right with the inverse action of g.
Theorem `product_range` requires one such composite to preserve the lower
subalgebra and fix the new unit j. The first condition gives an injective
restriction, hence a bijection by finite dimension. The second determines
the action on (a,b) = (a,0) + (b,0)j by multiplicativity. From level two
onward, the rotation fixes j but mixes the halves.
Theorem `unit_insufficient` gives an algebra automorphism that
fixes j and lies outside the diagonal lifts.

[ZeroDivisorAxis](../lean/GororobaMath/CayleyDickson/ZeroDivisorAxis.lean)
proves the real axis statement of Eakin and Sathaye (1990), Lemma 2.1(i),
by two-term nullity. Let d be the lower dimension. Each nonzero lower
basis index pairs with the previous doubling unit. For that unit itself,
choose the unit from one level earlier. The lower aligned count vanishes
in either order. The mixed recursion gives nullity d − 4 for both signs.
This is positive from level four onward. Pulling each zero product back
through the automorphism gives orthogonality to j. Preservation of the
trace form then forces the image of j to have zero coordinate on both
axes in each pair. Its real part vanishes and its length is one.
Thus `unit_sign` gives exactly the alternatives j and −j.

Reflection fixes the lower algebra pointwise and reverses j.
Theorem `rotation_range` reduces membership in the product image to
preservation of the lower algebra after one of three rotations.
The unit sign determines whether to include reflection.

[QuaternionKernel](../lean/GororobaMath/CayleyDickson/QuaternionKernel.lean)
constructs a copy of level m inside level m + 1 for every m ≥ 2 over
a field with trivial star. At the octonions the derivation sends
(a,b) to (0,u b) with u = `mk 0 1`, the quaternion doubling unit.
The first coordinate
of the Leibniz sum vanishes by star u = −u and quaternion associativity.
The second coordinate gives the product rule. Since u² = −1, the kernel
consists exactly of pairs (a,0). Theorem `exists_tower_kernel` doubles
the embedding and the derivation together. The two kernel equations
then give independent preimages in the two halves. This copy omits
the octonion doubling. Theorem `quaternionInsertion_axis` sends the
newest unit at level m ≥ 3 to the newest unit at level m + 1. For
example, e₄ maps to e₈. The pair formula `quaternionInsertion_mk`
and `quaternionInsertion_units` carry this shift through later doublings.

[KernelTransport](../lean/GororobaMath/CayleyDickson/KernelTransport.lean)
works over a field K with trivial star. Let g be a multiplicative K-linear
equivalence of level m + 1 with itself, where m ≥ 2. Conjugating D gives
the derivation E = g ∘ D ∘ g⁻¹. The product rule uses multiplicativity of
g and its inverse and requires neither associativity nor a separate
assumption that g preserves star.

The identity E(g x) = g(D x) and injectivity give E(g x) = 0 exactly
when D x = 0. Applying the original kernel characterization at x = g⁻¹ z
identifies the kernel of E with the image under g of the explicit
quaternion insertion.

[QuaternionClassification](../lean/GororobaMath/CayleyDickson/QuaternionClassification.lean)
describes these images over ℝ. In a four-dimensional octonion derivation
kernel, the two linear conditions of purity and orthogonality to a chosen
vector leave a nonzero solution. Normalize twice to obtain orthogonal
pure units a and b in the kernel. Alternativity gives the quaternion
relations. The derivation kills 1, a, b and ab by the product rule.
Their quaternion embedding is injective, so its image fills the kernel
by equality of dimensions.

At level n + 3, a derivation with kernel dimension 4 · 2ⁿ restricts
to a derivation with half that kernel dimension at each step down
to the octonions. The two halves satisfy the same kernel equation.
Theorem `exists_quaternionPair_ker_eq_blocks` therefore uses a single
quaternion subalgebra H for all 2ⁿ octonion coordinates.

For a multiplicative real linear equivalence g, the proof uses
`exists_tower_kernel` for the injective insertion and
`exists_transported_tower_kernel` for its image under g.
Theorem `exists_quaternionPair_image_eq_blocks` derives the required
dimension from injectivity. The image consists exactly of the elements
whose octonion coordinates all belong to H. At level five, this gives
four copies of H inside the 32-dimensional algebra.

The image determines H uniquely. If two coordinate tests agree at one
level, evaluating both on (x,x) shows that they agree one level lower.
Iteration recovers equality of the original subspaces in the octonions
by `quaternionBlocks_range_eq_of_iff`. The generators may vary. The
theorem leaves open which pairs arise from a given class of maps.

Eakin and Sathaye, [On automorphisms and derivations of Cayley-Dickson
algebras](https://doi.org/10.1016/0021-8693%2890%2990221-9), *Journal of
Algebra* 129 (1990), 263–278, Corollary 2.5, give a one-step direct
product decomposition. In the standard real tower the extra factor
at each level from four onward is the symmetric group on three letters.

[OctonionCoordinates](../lean/GororobaMath/CayleyDickson/OctonionCoordinates.lean)
writes each element of level n + 3 through its 2ⁿ octonion coordinates.
The block tensor `tens n z c` places the octonion z with coefficient
c ∈ level n. For orthogonal pure octonions the product of two block
tensors is again a block tensor, with coefficient `coeffMul`
(`tens_mul_tens`).

[CompatibleRotation](../lean/GororobaMath/CayleyDickson/CompatibleRotation.lean)
proves the agreement across the embedded copies, in the form of Eakin and
Sathaye's Lemmas 2.3 and 2.4 that the induction uses. Two quaternion
copies through one pure unit x meet in the complex line of x, so an
automorphism maps the blocks over each complex line onto the blocks over
another (`map_line`) and the real blocks onto themselves
(`map_blocks_one`). Orthogonality to the real blocks writes the image of
x as a block tensor, and dual vectors on two image lines force the
coefficients of orthogonal units to agree up to sign (`coeff_sign`).
Theorem `compatible_rotation` collects one octonion automorphism g and one
unit coefficient θ with `coeffMul n θ θ = θ` and σ(ι z) = lift g (tens z θ)
for every pure octonion z. The pure map V is an isometry that sends
products of orthogonal pure octonions to a common multiple μ = ±1 of the
image products. When μ = −1, replacing V and θ by −V and −θ keeps every
block tensor and makes θ idempotent. `pure_mul` carries the product
rule from orthogonal pairs to all pairs of pure octonions, and the
extension of V that fixes 1 is then multiplicative on all octonions.

[EakinSathaye](../lean/GororobaMath/CayleyDickson/EakinSathaye.lean)
inducts from the sedenions. At level four the idempotent unit
coefficients are the three cube roots of unity (`base_theta`), each
reached from 1 by the rotation, so one rotation and the diagonal lift of
g fix the octonion copy. Above level four the corrected map preserves the
inserted quaternion copy (`map_blocks_standard`), restricts to an
automorphism one level down (`exists_restrict`), and inherits that
level's rotation through the insertion (`ins_rotation_pow`). The
corrected coefficient then has zero second half, and the octonion copy
with the real blocks generates the lower algebra (`preservesLower_of`).
Theorem `product_surjective` makes `product k` surjective for k ≥ 2,
`exists_rotation_preservesLower` gives the rotation that
`rotation_range` asks for, `productEquiv` is the resulting group
isomorphism, and `towerEquiv` the iterated form: the automorphisms of
level n + 3 are the octonion automorphisms times n dihedral factors of
order six. The action of `r i` by translation and of `sr i` by
x ↦ −x − i on ZMod 3 is faithful, and equal orders make it the
isomorphism `symmetricEquiv` with the permutations of three letters, so
`towerPermEquiv` states the decomposition with symmetric groups. At the
sedenions, `sedenion_automorphisms` gives Aut(S) ≅ Aut(O) × S₃; the claims
ledger links it to gororoba-open C-028 and to the gororoba-quantum
statement Aut(sedenions) = G2 × S3. Both rows stay partial: the
identification of Aut(O) with the Lie group G2, the S₃ action on the three
octonion subalgebras and the map from cd_core's sign convention to the
tower stay open.

[MaximalHalves](../lean/GororobaMath/CayleyDickson/MaximalHalves.lean)
proves the first two steps of the descent. A pair supported on one
axis has twice the lower nullity, strictly below the upper maximum.
Lemma 9.9 places the common kernel within two dimensions of the lower
maximum. Each half has nullity divisible by four, so both attain that
maximum. Evenness leaves codimension zero or two for the intersection.

For opposite signs reflection exchanges the two graph parameters.
Uniqueness puts one parameter in each lower kernel. Their dimensions
bound the common kernel from above. Lemma 9.9 then gives the constant
22 in the bound 2ⁿ − 8n + 22. Divisibility by four reduces it to 20.
At level five this gives 12 against the maximum 16. At level four both
bounds give four.

For equal signs, [ComplexAxis](../lean/GororobaMath/CayleyDickson/ComplexAxis.lean)
recovers b = (r + si)a from inclusion of quaternion complements.
The coefficients r and s are the projections of b onto a and ia,
each divided by the squared norm of a. Subtract both components.
The remainder is perpendicular to the four generators for a and
therefore to b, so its squared length vanishes.

[IsotropicIntersection](../lean/GororobaMath/CayleyDickson/IsotropicIntersection.lean)
splits the dimension loss into the lower annihilator and the
quaternion complement. The first loss is even. If it is positive
it consumes the whole budget of two, so the complement suffers
zero loss. Otherwise the lower annihilator is included in the other.
Inclusion alone suffices. Equality would require a dimension check.

[MaximalDescent](../lean/GororobaMath/CayleyDickson/MaximalDescent.lean)
advances two statements together. At index j, Classified j describes
the two branches at level j + 2. Rigid j says that inclusion of
annihilators of maximizers at level j + 1 forces one complex line.
Classification implies rigidity at its own level by excluding
opposite signs. The other induction step uses both hypotheses.
At j = 3 the two inputs concern levels four and five.

[SedenionRigidity](../lean/GororobaMath/CayleyDickson/SedenionRigidity.lean)
proves the level-four input. Write a maximizer as (a,b) and a second
one as (u,v). Let p and q be the dot products of u and v with ab.
When p vanishes, subtract the complex multiple of (a,b) whose first
half projects u onto a and b. The remaining first half lies in the
associator range, perpendicular to 1, a, b and ab. If the residual
were nonzero, it would still annihilate the original kernel. This
kernel contains a vector with first half proportional to that residual
coordinate by a nonzero factor, contradicting orthogonality in the
residual kernel. For general p, rotate by q − pi. The two coefficients
become zero and q² + p². The first case forces both to vanish.

[LevelFive](../lean/GororobaMath/CayleyDickson/LevelFive.lean)
supplies the level-five input to `descent`. For a nonzero sedenion
zero divisor (p,q), set K = (pq)/⟨p,p⟩. The kernel graph sends x to
−Kx. For a nonzero kernel vector (x,y), alternativity gives
xy = −⟨x,x⟩K. Thus a zero product reverses the normalized direction.

Let (a,b) have nullity sixteen. Both halves have nullity four.
Take a nonzero w in the common kernel, which has dimension at least
two. For z in Ann(a), the products wb, wa and az vanish. The two
kernel graphs for w and a have opposite directions. Multiplication
by their unit direction preserves the octonion inner product, so
the two terms in ⟨b,z⟩ cancel. This also covers z = 0.

Write s for the common nullity. The split gives s ≥ 2, enough to
choose w. The proof of [equal_kernels](../lean/GororobaMath/CayleyDickson/GramSecondProjection.lean)
applies the [second projection bound](gram-limit.md), which
now gives 4 + 16 + 1 ≤ 16 + 2s. Hence s ≥ 3. Evenness forces s = 4
and equality of the kernels. Level-four rigidity and the proportional
case give b = ±Ja. This proves the maximal case of BDI Theorem 14.6.

[LevelFiveNullity](../lean/GororobaMath/CayleyDickson/LevelFiveNullity.lean)
completes BDI Theorem 14.6 under its common-kernel hypothesis. Let
w ≠ 0 satisfy aw = bw = 0 and assume (a,b) ≠ 0. Check b = ±Ja first.
Otherwise both p = a − Jb and q = a + Jb are nonzero and kill w.
Each kernel has dimension four. Chain orthogonality gives the
eight-dimensional subspace of the parent kernel parametrized by
(x+y,J(x−y)) for x in Ann(p) and y in Ann(q).

Multiplying (a,b) by (Ja,Jb) gives the pair

    ((N(a) − N(b))J, 2⟨Ja,b⟩ − 2⟨a,b⟩J).

Write D = N(a) − N(b) and E = −2⟨a,b⟩. Skew adjointness gives a
linear equation with coefficients D,E on the two J coordinates
of a kernel vector. Rotating the vector gives the second equation.
If D² + E² is positive, both coordinates vanish. Two differences
of inner products then suffice to split the kernel into the two
rotated kernels, giving nullity at most 4 + 4 + 2. Divisibility
by four leaves eight.

If D = E = 0, subtract a multiple of the last unit times (a,b)
from (Ja,Jb) to cancel the remaining scalar term. The resulting
kernel vector lies outside the graph. Membership would give
Ja = cb and equal lengths would imply c = ±1, a signed case.
Nullity exceeds eight and falls short of sixteen, so it equals twelve.

`classified_three` closes the induction. `maximal_iff_branch` combines
BDI 15.6 and 10.2 for every level at least five, with arbitrary
nonzero scale. The existing `GramExtremum.maximal_turn` proves the
forward sign constraint directly by six linear conditions.

[MaximalTopology](../lean/GororobaMath/CayleyDickson/MaximalTopology.lean)
uses the finite-dimensional real module topology. At level four,
remove the scalar coordinate of each octonion and multiply both
vectors by √2. The sedenion criterion makes the two seven-coordinate
vectors orthonormal. Inserting zero scalar coordinates and dividing
by √2 inverts this map. At every subsequent level the inverse doubles
a lower unit maximizer a to (a,±Ja)/√2. The forward map recovers a
from the first projection. The inner product of the second projection
with J times the first takes precisely the signed values ±1/2. Its
positive and negative sets are open, so the discrete sign varies
continuously. The homeomorphism at level m + 4 has a finite discrete
factor of size 2^m and the real Stiefel manifold V₂(ℝ⁷).
[FrameComponents](../lean/GororobaMath/CayleyDickson/FrameComponents.lean)
constructs a common perpendicular frame. Four input vectors impose at
most four linear constraints in seven dimensions. A fifth constraint
keeps the second auxiliary vector perpendicular to the first. The path
from either input frame to the auxiliary frame uses coefficients
√(1 − t) and √t on both vectors. The cross terms vanish, and the squares
sum to one. A continuous map to a discrete set is constant on each
connected component. Every label occurs at the coordinate frame, so
there are exactly 2^m connected components.

[MorenoTopology](../lean/GororobaMath/CayleyDickson/MorenoTopology.lean)
interprets Moreno 2.14 using ordered pairs (a,b), (c,d) whose product
vanishes and whose four octonion entries have norm one. The kernel
formula places c perpendicular to the quaternion subalgebra generated by a
and b and gives d = −((bc)a). Write E for the quaternion embedding.
The map (u,v) ↦ E(u) + E(v)c preserves multiplication by alternativity
and the middle Moufang identity. Evaluating the resulting automorphism
on a fixed zero product recovers all four entries. Both directions are
continuous for the pointwise topology. Forgetting the partner loses c
and leaves the two-frame problem after rescaling. The theorem
`forget_partner` exhibits a partner and its negative over the same first
factor. They give distinct automorphisms. The full set of partners is
parametrized by the unit vectors perpendicular to the four-dimensional
quaternion subalgebra span{1, a, b, ab}.

### The Rocq dimension and topology proofs

[NearbyClassification](../rocq/quantum/NearbyClassification.v) proves
`level_five_nullity` and `maximal_topology` for the real pair tower.
The level index S(m+3) equals m+4. The frame uses the imaginary
subspace of the octonions. Each vector has seven free real coordinates.

[KernelTests](../rocq/quantum/KernelTests.v) measures dimension by
the minimum number of dot products that distinguish zero in a subspace.
The coordinate axes give the lower bound on the full space. For a
nontrivial linear equation, choose a vector u with nonzero evaluation.
Some separating test a detects u. Subtract a multiple of a from each
remaining test to make it vanish on u. These tests separate the slice,
and adjoining the equation recovers a separating family for the
original space. Thus the dimension drops by one. The same elimination
gives the lower bound for a product of two subspaces.
[KernelBasis](../rocq/quantum/KernelBasis.v) proves the equivalence
with an orthogonal basis of the stated size. Subtracting each projection
leaves the perpendicular slice. Adding the projections back reconstructs
every kernel vector.

[NearbyAxis](../rocq/quantum/NearbyAxis.v) assigns a nonzero pair
(a,b) the octonion direction (ab − ba)/(N(a) + N(b)). Its squared
length is at most one. For two nonzero pairs whose product vanishes,
polarizing the octonion norm forces their directions to have inner
product at most −1. The squared length of their sum forces equality
and opposite directions. A kernel vector with second half y has first
half Dy, where D is the direction of the multiplier. Opposite
directions therefore cancel the two inner products at the ends of
a chain of three zero products.
[FrameKernel](../rocq/quantum/FrameKernel.v) identifies the four
conditions on y for a frame. It is perpendicular to 1, a, b and ab.

[KernelParity](../rocq/quantum/KernelParity.v) eliminates two alternating
planes at a time. For an operand A with imaginary halves, the skew
form B(x,y) = ⟨x,Ay⟩ satisfies B(Jx,y) = B(x,Jy). Given B(u,v) ≠ 0,
replace v by v + B(Ju,v)Jv/B(u,v). The new plane and its J rotation
are perpendicular for B. Removing both preserves the radical and
decreases dimension by four. This gives nullity eight from the two
tests in [NearbyRotation](../rocq/quantum/NearbyRotation.v) and the
two four-dimensional kernels. In the balanced nonsigned case the
extra vector raises the lower bound above eight. The six tests in
GramTurn bound the dimension by fourteen, so
[TowerNullity](../rocq/quantum/TowerNullity.v) gives twelve.

[MaximalRank](../rocq/quantum/MaximalRank.v) uses the imaginary second
projection and the lower kernel to bound the parent dimension by
2^k − 1 plus the child dimension at level k. Divisibility lowers the
bound to 2^k − 4 plus the child dimension. Both signed doubles attain
it. The maximum at level m+4 is 2^(m+4) − 12 − 4m.

[NearbyFrames](../rocq/quantum/NearbyFrames.v) computes squared distances
on normalized doubles. Distinct sign words give squared distance two.
Equal words halve the squared frame distance. Each open set on a
single copy therefore has a neighborhood in the image with squared
radius at most two. The converse rescales the radius. The theorem
`maximal_image` identifies the image with the unit maximal locus
by the dimension recurrence. The theorem `signs_count` enumerates
all 2^m words without repetition. [FrameComponents.v](../rocq/quantum/FrameComponents.v)
proves that these sheets are exactly the nonempty maximal connected
subsets. The equivalence `frame_open_iff` uses the distance bound to
restrict a neighborhood to one sign. Thus `sheet_clopen` tests two
frames with the same sign, where membership is constant.
Rational circle coordinates (1 − t², 2t) / (1 + t²) give a
squared distance at most 8(t − u)² on the frame path. Completeness of
the reals rules out a relatively clopen separation along this path.

[MorenoTopology.v](../rocq/quantum/MorenoTopology.v) uses the fourth
entry d as the third generator and recovers c = (ab)d. Each doubling
preserves multiplication and the dot product. The inverse evaluates
the automorphism at four fixed octonions. A basic pointwise neighborhood
uses a finite list of arguments and a common positive squared radius.
The Rocq endpoint is `moreno_homeomorphism`. Lean packages the maps
as `morenoHomeo` and separately proves `forget_partner`.
The on-demand check `sh ci/compare_moreno.sh` compares all eight
images over arbitrary normalized pairs. Lean takes the third generator
C to c. Rocq takes D to d, so (AB)D maps to (ab)d = c. Thus the common
ordered inputs are 1, A, B, AB, C, AC, BC and (AB)C with C interpreted
as (AB)D in Rocq. Replacing the fifth input alone with D breaks the check.
Both proofs use unit octonion entries. Each sedenion factor then has
norm √2. Scaling each factor by 1/√2 gives unit sedenions. Conversely,
`unit_entries` in both provers shows that unit sedenion factors with
zero product have four entries of squared norm 1/2. Multiplication by
√2 therefore recovers the normalization used in the homeomorphisms.

### Composition and vector fields

For n = odd · 2^(4d+c), 0 ≤ c < 4, write ρ(n) = 8d + 2ᶜ.
The two directions use the same eight-generator period.

* [SphereFields](../lean/GororobaMath/Clifford/SphereFields.lean)
  starts with the imaginary axes in dimensions 1, 2, 4 and 8. The
  grading Q exchanges the two octonion halves and conjugates both.
  Q is symmetric, Q² = I and GᵢQ = −QGᵢ for the eight signed matrices
  of ZeroEight. Tensor products Gᵢ ⊗ I and Q ⊗ Aⱼ give eight new
  generators and preserve all the old ones. Tensoring with an identity
  handles the odd factor. Theorem `tangent_fields` evaluates the real
  matrices on the Euclidean unit sphere. Skewness gives tangency,
  AᵢᵀAᵢ = I gives unit length and skewness of AᵢᵀAⱼ gives orthogonality
  for distinct indices. Each map is the restriction of a linear map.
* [RadonBound](../lean/GororobaMath/Clifford/RadonBound.lean)
  starts with arbitrary anticommuting real endomorphisms of square −I.
  In a block A,B,C,D the involution ABCD anticommutes with A. Thus A
  exchanges the two eigenspaces bijectively. The positive eigenspace
  keeps AB, AC and all unused generators. A second block gives another
  quaternion pair. For commuting pairs (I,J) and (K,L), the involutions
  IK and JL commute. J exchanges the IK spaces, then I exchanges the
  JL spaces inside the positive IK space. Four halvings remove eight
  generators and divide dimension by sixteen. The residual thresholds
  1, 2, 4 and 8 force factors 2, 4, 8 and 16 by determinant parity,
  quaternion dimension, one block and two blocks respectively.
  Thus ρ(n) generators require an extra factor of two in n.
  Theorem `sharp` gives the attained greatest size ρ(n) − 1 for n > 0.
  In dimensions 1, 2, 4, 8, 16 and 32 the sizes are 0, 1, 3, 7, 8 and 9.
* [CompositionDimension](../lean/GororobaMath/Clifford/CompositionDimension.lean)
  polarizes the positive norm law twice. For a symmetric form B, the
  mixed coefficient is B(ax,by) + B(bx,ay) = 2B(a,b)B(x,y).
  Setting a equal to the unit makes imaginary multiplication skew
  relative to B. An orthonormal basis perpendicular to the unit
  therefore gives n − 1 generators. The matrix bound forces n ≤ ρ(n).
* [CompositionUnit](../lean/GororobaMath/Clifford/CompositionUnit.lean)
  separates the left identity in the dimension argument from the
  two-sided identity of a Hurwitz algebra. For a product L with left
  identity e, put T(x) = L(x,e). Composition and polarization make T
  an isometry. Nondegeneracy gives injectivity even in split signature,
  and finite dimension gives surjectivity. The product
  U(x,y) = L(T⁻¹x,y) has two-sided identity e and the same norm law.
  The original product is L(x,y) = U(Tx,y). An isomorphism to a unital
  model requires a right identity in the original product as well.
  Theorem `left_only` verifies the obstruction on the real plane.
  The law x ∘ y = conjugate(x)y has left identity 1, while a right
  identity would equal 1 and would send i to −i.
  Theorem `no_unital_model` excludes even a multiplicative bijection
  to a product with a right identity. For the split norm Q(x,y) = xy,
  `split_normalization` recovers coordinatewise multiplication from
  the product (a,b) ∘ (x,y) = (bx,ay). The isometry exchanges coordinates.

* [SignedComposition](../lean/GororobaMath/Clifford/SignedComposition.lean)
  starts with a symmetric nondegenerate real form B, B(e,e) = 1,
  a bilinear product with left identity e and B(ax,ax) = B(a,a)B(x,x).
  The perpendicular of e has an orthogonal basis with nonzero diagonal.
  Normalizing by √|B(a,a)| gives signs ±1. For B(a,a) = −1, multiplication
  L squares to I. Use (x,y) ↦ (−Ly,Lx) on two copies. Positive directions
  act diagonally. These operators all square to −I and anticommute.
  Hence n ≤ ρ(2n). For b the exponent of two in n, ρ(2n) ≤ 2b + 4
  excludes b ≥ 4. For b < 4 only n = 1, 2, 4, 8 survive the divisibility
  and size conditions. Both dimension theorems assume finite dimension.
* [Inertia](../lean/GororobaMath/Clifford/Inertia.lean) proves the signature
  restriction. A negative vector rescales to a vector u with Q(u) = −1.
  Then Q(ux) = −Q(x). If ux = 0, applying the identity to x+y shows
  Q(x+y) = Q(y) for every y. Thus x lies in the zero radical and Lᵤ
  is injective and hence bijective. The isometry to −Q exchanges the
  two inertia indices. If every square is nonnegative and Q(x) = 0,
  then Q(tx+y) is affine in t and nonnegative for every real t. Its
  slope vanishes for each y. Thus x belongs to the radical and equals
  zero. Theorem `dimensions` uses `SignedComposition.dimension` and only
  permits positive definite forms in the four
  dimensions above and indefinite signatures (1,1), (2,2) and (4,4).

* [AdamsArithmetic](../lean/GororobaMath/Clifford/AdamsArithmetic.lean)
  proves the integer contradiction in Adams §8 and the index identity
  in §9. Write m/2 = (2a+1)2^(f+1), so the exponent of two in m is
  f+2. Lemma 8.1 gives 3^(m/2) − 1 as 2^(f+3) times an odd integer.
  Squaring raises the exponent by one because the other factor
  3^(m/2) + 1 is twice an odd integer. Thus multiplying by 2N − 1
  cannot give a multiple of 2^(f+4), the condition obtained after
  clearing the denominator in the operation identity. The evenness
  of m/2 matters. At exponent one, 3 − 1 is indivisible by four.
  The base f = 0 has m ≡ 4 modulo 8. Adams uses f ≥ 1. For every odd
  exponent n, 3^n − 1 is congruent to two modulo four.

  Theorem `operation_obstruction` rules out the identity
  c(u + Nv) = cu + ((c − 1)/2)v + Nv in an additive commutative group
  when c = 3^(m/2) and v has order 2^(f+3). Subtract cu and collect
  the coefficients of v. The order divides cN − (c−1)/2 − N. Doubling
  gives the impossible divisibility above. The topological argument
  must still supply the group, the order and the operation identity.
  The smaller dimensions need a separate obstruction.

* [RadonValuation](../rocq/open/theories/RadonValuation.v) extends
  `rho_pow2` to every positive natural dimension. Binary trailing zeros
  give the unique exponent b in n = 2^b (2a+1). The odd factor leaves
  ρ unchanged. Multiplication by sixteen raises ρ by eight.
  Theorem `radon_dimensions` proves the arithmetic criterion n ≤ ρ(n)
  exactly for 1, 2, 4 and 8. The legacy finite table remains separate.
  The definition assigns ρ(0) = 1 by convention. The dimension and
  periodicity results require positivity.

  For any positive period r, `adams_indices` takes p = 2(ρ(n)+1)+1,
  b = pn+ρ(n)+3 and q = 2nb. Then qr ≥ b and 2n divides qr.
  Consequently m = qr − pn is a positive odd multiple of n.
  Theorem `Adams.coefficient` excludes divisibility of ck − h − k by
  2^(f+3) for any integers k,h with 2h = c − 1. Here
  c = 3^((2a+1)2^(f+1)). Doubling the coefficient gives
  (2k − 1)(c − 1), divisible by 2^(f+3) and indivisible by 2^(f+4).
  At a = f = k = 0 the doubled coefficient is −8. Divisibility by
  eight holds and divisibility by sixteen fails. The undoubled
  coefficient −4 is divisible by four and indivisible by eight.
  For n with exactly f+2 trailing binary zeros, `Adams.at_index`
  derives the obstruction with c = 3^(m/2) for the constructed m.
  The case of fewer than two trailing zeros needs separate treatment.

#### Remaining acceptance checks

1. **Model isomorphisms.** Elduque, *Composition algebras*, Theorem 2.11
   and Corollary 2.12, give four definite models and three split models.
   Assume a two-sided identity for the model isomorphisms.
   Construct orthogonal doubling generators, prove the table and exhibit
   multiplicative linear equivalences to the seven models. Test `splitComplex_idempotent`
   in SquareZero against accidental use of positivity.
2. **Continuous tangent fields.** Adams, *Vector fields on spheres*, Annals of
   Mathematics 75 (1962), Theorems 1.1 and 1.2, Zbl 0112.38102.
   Assume for contradiction that ρ(n) pointwise independent continuous tangent fields exist.
   In §9, choose p odd with pn ≥ 2(ρ(n)+1). For the duality period r,
   choose q with 2n dividing qr and qr ≥ pn + ρ(n) + 3. Then
   m = qr − pn is a positive odd multiple of n. Theorem `adams_index`
   gives ρ(m) = ρ(n).
   Formalize the reduction to a map from the stunted projective space
   RP^(m+ρ(m))/RP^(m−1) to Sᵐ with bottom-cell composite of
   degree one. Prove the obstruction to this map. The input must allow
   nonlinear fields. At n = 16 it must rule out nine fields even though
   the tangent space has dimension fifteen.
3. **Rocq.** Build on the existing matrix certificates for Cl(0,8).
   Derive the dimension divisibility from the anticommuting action
   and apply the general valuation argument. The arithmetic controls
   cover n = 48, n = 256 and n = 1.
   Compare the signed operators on basis columns before transporting the upper and lower bounds.
4. **Release dependencies.** For the Rocq counterpart of BCDI 8.2, transport Gram
   eigenspaces through nonzero scaling and derive the full multiplicity
   recursion from the signed maximal descent. For 8.3, combine its top
   eigenvector with scalar interpolation and a universal norm bound.
   Test level four at 0, 1, 2 and 3 for multiplicities 4, 8, 4 and 0.
   For Eakin–Sathaye, replay `compatible_rotation`, `product_surjective`,
   `towerEquiv` and `towerPermEquiv` in Rocq.
