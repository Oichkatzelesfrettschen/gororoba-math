# Literature and theorem scope

The module names below resolve under `lean/GororobaMath/`. The theorem
statements determine the coefficient field, level and excluded inputs.

## Annihilators and Gram matrices

Moreno, *The zero divisors of the Cayley-Dickson algebras over the real
numbers* (1997 preprint), page 18, labels the kernel bound and
divisibility together as Corollary 1.17. The label has no part (i).

| CayleyDickson module | Lean declaration | Scope |
|---|---|---|
| MorenoKernel | four_dvd_finrank_ker_mulLeft | A real norm-one input orthogonal to 1 and the adjoined unit has nullity divisible by four. |
| AnnihilatorBound | four_dvd_finrank_ker_mulLeft_of_ne_zero | The same divisibility holds for every nonzero real input from level two. |
| AnnihilatorBound | finrank_ker_mulLeft_add_le | Biss, Dugger and Isaksen, [Proposition 9.10](https://arxiv.org/abs/math/0511691v1), bounds nullity plus 4n by 2ⁿ + 4 for those inputs. |
| MulNormBound | dot_mul_self_le | A doubling estimate bounds the squared norm of a product from level three. |
| MomentSpectrumBound | sum_sq_le_of_spectrum | A finite spectral inequality supplies the second moment bound. |
| GramSpectrumBound | trace_gram_mul_gram_le | A conditional trace bound uses the multiplicity hypothesis. |
| GramEigenspaceQuaternion | four_dvd_finrank_eigenspace_gramEnd | Every real Gram eigenspace has dimension divisible by four from level two. |
| HalfSupportBoundary | finrank_ker_mulLeft_low_unit_of_eq | For pure p of any level m and real t ≠ 0 with \|p\|² = t², the nullity N((p, 0), (0, t)) at level m + 2 plus 4 is twice the dimension of the Gram eigenspace of p at t². For m at least 2 that nullity is 4 modulo 8, so the condition on the norm in HalfSupportNullity is needed. |
| HalfSupportNullity | eight_dvd_finrank_ker_mulLeft_low_e | For pure p of any level m with squared norm other than 1 and any basis unit e_i of level m + 1, eight divides the nullity N((p, 0), e_i), the real dimension of the kernel of left multiplication, at level m + 2. For pure p and r it is 2 N(p, r) at ((p, 0), (r, 0)) when \|p\| ≠ \|r\| or ⟨p, r⟩ ≠ 0, and 2 (N(p + r) + N(p − r)) at ((p, 0), (0, r)) when \|p\| ≠ \|r\|; for real t ≠ 0 with \|p\|² ≠ t² it is twice the dimension of the Gram eigenspace of p at t² at ((p, 0), (0, t)). |
| KernelCompression | exists_charpoly_compression | From level two, for every y and pure w, the compression of left multiplication by w to the kernel of y has characteristic polynomial s(X²)² with s monic; s is a product of linear factors over ℝ whose roots are at most −w_h², w_h the coordinate of w at the doubling unit; and s has its coefficients in every subfield that holds those of the polynomial. |

For n ≥ 2, the inequality 4n ≥ 8 turns the BDI bound into Moreno's
nullity bound 2ⁿ − 4. Alternatively, left multiplication sends 1 to the nonzero input.
Its nullity is strictly below 2ⁿ. Both dimensions are multiples of
four, so the gap is at least four.
For a unit at level n ≥ 3 and d = 2ⁿ, the library derives
tr(Gram²) ≤ d²/8 − d + 8 in `trace_gram_mul_gram_le_of_unit`.
The trace estimate combines the preceding ingredients. Attribute the
estimate to the library and the cited spectral ingredients to their
respective papers.

## Equation references for pinned sources

[Cataldo, Casimir-like wormholes](https://arxiv.org/abs/2611.20168v1)
uses distinct equation numbers for the shape and its derivative.
The table corrects the references in the retained sources under
`Relativity/`. Downstream records cite those source bytes by digest.

| Module | Quantity | Equation |
|---|---|---|
| CataldoWormholeMass | shapeOmega | 40 |
| CataldoWormholeMass | exponential of twice phiOmega | 41 |
| CataldoWormhole | kappaRhoOmega | 42 |
| CataldoWormhole | kappaPrOmega | 43 and 45 |
| CataldoWormhole | kappaPtOmega | 44 |
| CataldoWormholeMass | shapeDerivOmega | 46 |
| CataldoWormhole | shapeDerivW3 | 46 at ω = 3 |

Dividing the derivative in (46) by r² gives κρ in (42).
Equation (47) evaluates the derivative at r = r₀ for general ω.
Fixing ω = 3 in (46) still leaves r free. The estimates
in `Analysis/CataldoImpedance` depend on their stated analytic inputs.

## Two-qubit convention

[Hotta, section 2](https://arxiv.org/abs/1002.0200v2) supplies the
minimal model in `QuantumEnergy/TwoQubitTeleportation`. Conjugating
both qubits by X sends each Z to −Z and preserves X ⊗ X. This accounts
for the local field sign in the Lean definition `hamiltonian`. The library also
models a reported bit that flips with probability q. That noise
parameter belongs to the extension.

## Arithmetic scope

`CayleyDickson/Hurwitz.hurwitzRadon_lt` establishes ρ(2ᵏ) < 2ᵏ
for k ≥ 4. `Clifford/RadonBound.sharp` proves the matrix optimum.
For n > 0, `Clifford/SphereFields.tangent_fields` supplies the continuous lower
bound. `Clifford/SignedComposition.dimension` restricts dimensions for real
finite-dimensional composition laws with a nondegenerate symmetric form B,
a left unit e and B(e,e) = 1. The form may be positive definite or indefinite.
The [scope guide](tower-proof-scope.md#composition-and-vector-fields)
separates model classification and the continuous upper bound.
`Surreal/Dyadic` models dyadic arithmetic.

## Real tower results outside the headline registry

These Lean declarations have individual kernel checks. Matching Rocq
proofs and challenge modules remain necessary for headline registration.
The references to Biss, Dugger and Isaksen use arXiv:math/0511691v1.
At level n, i denotes the last adjoined unit (0,1). Complex coefficients
belong to the real span of 1 and i at the level of a.

| CayleyDickson module | Lean declaration | Scope |
|---|---|---|
| AntiAssociatorGraph | mk_mul_eq_zero_iff_anti_graph | Proposition 11.1 gives the graph x ↦ (ax)b over the anti-associator kernel. The proof uses imaginary a and b with left multiplication by a and right multiplication by b squaring to minus the identity. |
| ComplexPairKernel | mk_cs_mul_eq_zero_iff, finrank_ker_mk_cs | Theorem 10.1 gives Ann(a) × Ann(a) for (αa, βa) when a is perpendicular to 1 and i and α² + β² ≠ 0. Two squared length balances force equality. |
| AnnihilatorBound | isotropic_kernel_iff, isotropic_kernel_neg_iff, isotropic_sum_unique | Theorem 10.2 gives the two graphs with unique parameters for nonzero a perpendicular to 1 and i at n ≥ 2. Reflection exchanges the signs. |
| AnnihilatorBound | finrank_ker_isotropic, finrank_ker_isotropic_neg | The projection bound and divisibility by four force nullity 2ⁿ − 4 + dim Ann(a) for (a, ±ia) under the same hypotheses. |
| AnnihilatorMaximum | exists_maximal_annihilator, zero_annihilator_gap | Doubling preserves maximum attainment from the octonions onward. For a = 0 at n ≥ 2 the full kernel exceeds the formula by four. |
| AnnihilatorSpectrum | exists_annihilator_finrank_iff | Theorems 1.2 and 13.2 give precisely the multiples d of four with d + 4n ≤ 2ⁿ + 4 for nonzero elements at n ≥ 1. Two basis terms cover the lower interval in the induction. The upper interval uses Theorem 10.2. |
| MaximalHalves | maximal_annihilator_halves, opposite_graph_bound, opposite_annihilator_bounds, opposite_annihilator_strict | BDI v1 Lemmas 15.1 and 15.2. Maximality descends to both nonzero halves. Their common kernel has codimension zero or two in each. Opposite signs exclude maximality from level five onward. |
| ComplexAxis | plane_eq_iff, perp_eq_iff, isotropic_le_iff, negative_eq_iff | BDI 15.3 and 15.4. The quaternion plane is the span of 1, i, a and ia. Both signed kernels detect the complex line. |
| IsotropicIntersection | graph_inter, small_loss_signed, nested, maximal_proportional | BDI 15.5 and the last step of 15.6. Inclusion suffices in the lower annihilator case. Complex proportionality and maximality force one of two signs. |
| MaximalDescent | rigid_of_classified, classify_step, classify_from_five | Conditional BDI 15.6. The induction takes level-five classification and level-four rigidity as explicit hypotheses. |
| SedenionRigidity | rigid_four, descent | At level four annihilator inclusion forces complex proportionality. The induction now requires only level-five classification. |
| LevelFive | chain_orthogonal, common_four, classified_three, maximal_descent, maximal_iff_branch | BDI v1 Theorem 14.6 (maximal case), Proposition 15.6 and the converse by 10.2. From level five the nonzero maximizers are exactly the signed doubles of lower maximizers. |
| LevelFiveNullity | turn_product, unbalanced_rank, smaller_nullity, level_five_nullity | BDI v1 Theorem 14.6. Given a nonzero pair with a nonzero common annihilator, the signed cases give 16, the remaining orthogonal equal-length pairs give 12 and all others give 8. |
| MaximalTopology | frameHomeo, splitHomeo, maximalHomeo | BDI v1 Corollary 14.7 and Theorem 15.7. The unit maximal locus at level m + 4 is homeomorphic to a discrete set of size 2^m times the ordered orthonormal two-frames in seven real coordinates. |
| FrameComponents | frames_joined, maximal_component, maximal_component_count | The sign label classifies connected components. Each of the 2^m sheets is path connected. |
| MorenoTopology | morenoHomeo | Interpretation of Moreno (1997), Corollary 2.14 with both factors retained. Ordered sedenion zero products with all four octonions of norm one correspond homeomorphically to real octonion automorphisms in the pointwise topology. |
| PureUnitPartner | exists_partner, exists_partner_zero_divisor | Moreno, arXiv:math/0512517, Corollary 4.5: some partner for each unit it treats. Existence holds for every pure unit from level three, by another construction. The assertion for every pure alternative unit v orthogonal to a, that a v is a partner, stays open. |
| MorenoTopology | forget_partner, unit_entries | The first-factor projection fails injectivity. Unit sedenion factors with zero product have entry squared norms 1/2. |
| SignTableQuadratic | mul_self, mul_self_eq_zero_of_lpow_eq_zero, mul_self_eq_zero_of_rpow_eq_zero | Flaut and Baias, arXiv 2403.18645v2, eq. (1.) and Remark 3(iv). The quadratic law over every commutative ring, and x x = 0 from a vanishing left or right power over every field, for every table on (ℤ/2)ⁿ with a unit, squares −1 and anticommuting imaginary units; the source takes algebras with a scalar involution, and for the nilpotents the parameters −1 over ℤ_p. |
| SignTableCounts | mul_self_eq_mul_self, mul_self_eq_zero_iff, mul_self_eq_self_iff | Two such tables of one size have the same squares. Aristidou, Brown and Chailos (2024, doi 10.24193/subbmath.2024.1.01), Theorems 3.1 and 3.9, state the two characterizations for the octonions over ℤ_p; the wording of 3.1 leaves out the idempotents 0 and 1. |
| PotentCounts | leftPow_eq_self_iff_dvd, card_re_norm, card_nonscalar_tripotents | Flaut and Baias, arXiv 2412.02652, Theorem 14: 2p² + 2p + 1 quaternions over ℤ_p with least exponent 3, the tripotents that are no idempotents. `card_nonscalar_tripotents` counts another set, the tripotents outside the scalars, idempotents included: 3(p² + p) there, of which 2(p² + p) are no idempotents, and −1 makes up the difference. The Lean statement covers every level n ≥ 2 over every finite field with 2 ≠ 0; the general exponent enters through the divisibility criterion. |
| PotentGrading | pow_three_eq_zero, sq_eq_zero_of_even, exists_root_pair, exists_sq_ne_zero | Elementary; no source found in the searched literature. Peirce gradings are the case of an idempotent, where the eigenvalues of the commutator are 0, 1 and −1. In a complex associative algebra `X ^ k = X` and `X N − N X = κ N` with κ ≠ 0 give `N ^ 3 = 0`, and `N ^ 2 = 0` for even k; diag(1, 0, −1) attains the bound 3 at every odd k, and a nonzero N makes κ a difference of two solutions of `z ^ k = z`. |
| DerivationRestriction | derivationLieEquiv, finrank_real_derivations | Schafer (1954), Theorems 3 and 4. Componentwise extension identifies the real Lie algebra at every level from three with the 14-dimensional octonion derivation algebra. The [coefficient proof](derivation-coefficients.md) also treats failure of surjectivity in characteristic three. |
| OctonionRootPlanes, OctonionIdeals, OctonionCartan | exhaust, tower_simple, tower_centroid, root_line, g2_roots, cartan_entries, tower_g2 | Schafer (1954), Theorem 4 over the standard real tower. The complexification has twelve one-dimensional root spaces of type G₂. The ideal argument proves simplicity and a scalar centroid over the reals. |

## Basis-pair spectrum and doubling

`CayleyDickson/AssociatorSpectrum.lean` treats BDI Proposition 8.11
and the dimension clauses of Lemmas 8.7 through 8.10. For distinct
imaginary basis units at level n ≥ 3, write A and B for the dimensions
of the associator and anti-associator kernels. The joint spectrum is

    A + B = 2ⁿ,    A ≡ B ≡ 4 (mod 8).

The aligned-pair count N gives A = 2N + 4. It runs through the multiples
of four from zero to 2ⁿ⁻¹ − 4. The complementary dimension B therefore
runs through the same values as A in reverse order. The theorem
`exists_joint_assoc_finrank_iff` works over fields with trivial star and
characteristic different from two. The corollary
`exists_both_assoc_finrank` realizes either dimension up to 2ⁿ − 4.
At level five the ordered pairs are (4,28), (12,20), (20,12), (28,4).

Over the same fields, `assoc_finrank_lifts` sends (A,B) to (2A − 4,2B + 4)
for the low-low lift and (2B + 4,2A − 4) for the low-high lift. These
equalities use the bit recursion. The subspace descriptions for general
quaternionic pairs remain separate obligations.

The graph argument gives an independent check on the mixed nullity.
An imaginary basis unit acts by a skew isometry on each side. Pairing
twice with every basis element gives the square −I. The resulting
`basisAntiGraph` equivalence gives `finrank_ker_mixed_of_graph` without
the mixed recurrence, even for equal imaginary indices. The joint
spectrum itself requires distinct indices.

## Quaternionic pairs

[AssociatorPlane](../lean/GororobaMath/CayleyDickson/AssociatorPlane.lean)
treats real quaternionic pairs in Biss, Dugger and Isaksen,
arXiv math/0511691v1, Lemmas 8.4–8.10. The local pair laws come from
[QuaternionPlane](../lean/GororobaMath/CayleyDickson/QuaternionPlane.lean).
Write H for the quaternion image, P for its perpendicular space,
S for the span of 1 and a, and T for the span of b and ab.
Write A and B for the associator and anti-associator kernels and
A₀ for A ∩ P.

The four generators preserve both H and P. Induction under addition,
composition and scalar multiplication yields the kernel decomposition
in `kernel_split` and `kernel_disjoint` (8.4). At level three
`octonion_assoc` and `octonion_anti` identify A with H and B with P
(8.5). The four expansions in `doubled_bracketings` need only
an imaginary second input b (8.6).

| Lemma | Theorem | First coordinate | Second coordinate | Dimension |
|---|---|---|---|---|
| 8.7 | `doubled_iff` | A | A₀ | 2 dim A − 4 |
| 8.8 | `mixed_iff` | B ⊕ S | B ⊕ T | 2 dim B + 4 |
| 8.9 | `anti_doubled_iff` | B | B ⊕ H | 2 dim B + 4 |
| 8.10 | `anti_mixed_iff` | A₀ ⊕ T | A₀ ⊕ S | 2 dim A − 4 |

For 8.7, pairing the right commutator equation with each z in H
gives twice the pairing with z(ab). Right multiplication by ab
squares to minus the identity on H. This forces the second coordinate
into P. For the mixed equations, multiplication by a commutes on S
and anticommutes on T. The rejected component contributes twice a
product by two units in H. The surviving component in P satisfies
the opposite choice of bracketing sign. These arguments use real
scalars. The basis-pair counting argument has separate field hypotheses.

## From the generated algebra to a determinant

[BCDI v1](https://arxiv.org/abs/0905.2987v1), Definition 2.15 and
Proposition 3.13, use the unital algebra generated by a and the last
adjoined unit ι. For a tower of level k + 1 write a = u + r + sι.
The two real coordinates r and s are the real parts of the two halves.
Both halves of u are imaginary.

* The intersection in `pairAlgebra` includes every parenthesization.
  For u ≠ 0, set d = √⟨u,u⟩. The quaternion image generated by u/d
  and ι contains a, its conjugate and every vector x of that intersection.
  Associativity inside the image changes ā(ax) to (āa)x, where the
  bar denotes conjugation. Thus the Gram operator B acts by N = ⟨a,a⟩.
* For u = 0, `complex_gram` acts by r² + s² on every vector. Evaluation
  at one identifies the scalar with N. This branch also handles a = 0.
* For a ≠ 0, `generated_le_fixed` divides by N and `normalized_has_one`
  chooses a itself as the witness. Lean assigns inverse zero the value
  zero. The corresponding fixed space is bottom by `normalized_zero`.

[Koebisu v1](https://arxiv.org/abs/2608.08232v1), Definitions 3.1 and
3.3, Proposition 3.4 and Theorem 5.3, use B = LᵀL on the real level-five
tower. BCDI 3.20 supplies multiplicities divisible by four.
The following computations take place in the Lean kernel.

1. `Koebisu.multiplicity` identifies each eigenvalue count with the
   dimension of its eigenspace. `reduce` divides every count by four.
   The unit vector lies in the N-eigenspace even at a = 0. Remove one
   occurrence of N, retaining seven values with repetitions.
2. `identify` gives q(k) = tr(Bᵏ)/4 − Nᵏ. Each original block contributes
   four copies to the trace. Subtracting Nᵏ removes exactly one block.
   At k = 0 this gives 32/4 − 1 = 7. At a = 1 all seven values equal one.
3. Set E(0) = 1. In m E(m) the term indexed by i + j = m, j > 0,
   has coefficient (−1)^(m+1+i) = (−1)^(j−1) multiplying E(i) q(j).
   `newton_eval` uses Mathlib's Newton identity. `newton_top` evaluates
   E(7) as the product of the remaining seven values, D₁₄.
4. det(B) = det(L)² = (N D₁₄)⁴. The real sign theorem
   `det_mulLeft_nonneg` gives det(L) = N² D₁₄². The product argument
   uses every zero eigenvalue, so singular inputs need no limit.
5. `left_eval` evaluates the linear matrix entries in the tower basis.
   The entries of B have degree two. The product E(i) q(j) has degree
   2i + 2j = 2m. `polynomial_identity` applies extensionality over the
   infinite field of reals. `normalized_at_one` fixes the sign and
   `degree_fourteen` proves the exact degree. `singular_witness` gives
   a nonzero root with nullity sixteen. The coefficient ring is ℝ.

The [tower roadmap](tower-proof-scope.md) separates the Rocq counterpart
from the Lean result. A replay of the trace formula alone would miss
the polynomial and sign obligations.

## Matrix operations and transfer

The [OpenAI math snapshot](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2)
uses Lean 4.34.1. These upstream statements have a separate toolchain.
The local proof imports the Gororoba sphere construction.

* The December 14 Beal development, in
  `lean/OAI/NumberTheory/Beal/ProbeCalculus/TapMatrix.lean`,
  carries a modular condition through each row by scalar closure and
  finite addition. An invertible square matrix supplies the reverse implication.
  [IntegralCoordinates](../lean/GororobaMath/Clifford/IntegralCoordinates.lean)
  proves a related ideal-membership theorem over a commutative ring.
  For a rectangular matrix M with NM = I, the same closure argument
  applied to N recovers every input coordinate. For each signed
  generator G, take N = −G. Thus every common integer divisor survives
  in both directions, including composite moduli. The zero matrix at
  input 1 and modulus 2 refutes reversal without a recovery hypothesis.
  The proof concerns ideals. Beal's number-field predicates stay upstream.
* For the November 24 exponent result, `lean/docs/107.md` and
  [ExactExponent](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/ExactExponent.lean) use
  division-free arithmetic programs and formal polynomial equality.
  First replace each weight by its nonnegative part and sort x ≥ y ≥ z.
  For z = 0 the exponent is x + y. For z > 0 the correction to x + y is
  max(0,(x+y)z−xy)²/(4xyz). At x = y = 1 the correction vanishes
  through z = 1/2. At z = 1 it adds 1/4, giving 9/4. These exponents
  concern unrestricted dense products. In SphereFields the grading
  has one entry per column, so `times_grade` selects one column and
  multiplies by its sign. The dense exponent supplies no timing claim.
* [Anthropic's word RAM](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/3sum-apsp/EndStatement.lean)
  defines `Theorem_22_MinPlus` for bounded integer inputs. Its product
  takes the minimum over k of Aᵢₖ + Bₖⱼ. The stated exponent 2.99942
  counts word operations. The [proof of Theorem 22](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/3sum-apsp/ThreeSumApsp/Statements/EndStatement.lean#L49-L50)
  gives an upper bound. The signed inverses used above rely on ring
  addition, so the transfer proof does not apply to this operation.

## Prior formal work outside this workspace

Read on 2026-12-21. Each link opens the declaration at the commit read;
each source is Lean 4 under Apache-2.0, on a toolchain other than the one
pinned here. "Ported" names a module of this library; the other rows are
citations, and their proofs were not replayed here.

| Subject | Upstream declaration | Relation to this library |
|---|---|---|
| Leech lattice | [formal-math](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/P01/Claims/Lattices/Leech.lean) `normSq_leechInt`, `ndMin_lam_leech` | Ported in part: LinearAlgebra/LeechMinimum proves that the lattice is even and integral with minimum 2, and the distance 1 of every unit vector. LatticesAndCodes/Leech/MinimumBridge constructs an explicit S₂₄ permutation `Leech.golayPerm` and lattice isometry `Leech.leechIntLatticeIsometry` identifying `Leech.leechInt` (with form `(x ⬝ᵥ y) / 8`) with `Leech.lattice`, transporting unimodularity, evenness and root-freeness onto the `LeechMinimum` carrier. |
| Leech lattice, theta series | [TauCeti minimum_leechLattice](https://github.com/TauCetiProject/TauCeti/blob/98f1a4b6f14194fa5087ba2ed66ce3289eb99fd0/TauCeti/LinearAlgebra/IntegralLattice/Rank24/Leech/Minimum.lean#L215), [theta series](https://github.com/TauCetiProject/TauCeti/blob/98f1a4b6f14194fa5087ba2ed66ce3289eb99fd0/TauCeti/NumberTheory/ModularForms/ThetaSeries/Leech.lean#L80) | An independent proof of the minimum. LatticesAndCodes/Theta/ModularForm proves the modularity for every positive definite even unimodular lattice, and LatticesAndCodes/Leech counts the vectors of squared length 4, 6 and 8 ([upstream-ports](upstream-ports.md)). |
| Quadratic forms over ℚ | [LeanPool hasseMinkowski](https://github.com/LeanPool/lean-pool/blob/eb14c088408ccc816028d03f09ef67172fa51b8a/LeanPool/HasseMinkowski/Main.lean#L197), [meyer](https://github.com/LeanPool/lean-pool/blob/eb14c088408ccc816028d03f09ef67172fa51b8a/LeanPool/HasseMinkowski/Main.lean#L202), [TauCeti local-global](https://github.com/TauCetiProject/TauCeti/blob/98f1a4b6f14194fa5087ba2ed66ce3289eb99fd0/TauCeti/NumberTheory/QuadraticForm/Global/Rat.lean#L77) | Ported: HasseMinkowski/Main proves `hasseMinkowski` and `meyer` ([upstream-ports](upstream-ports.md)). The TauCeti form over number fields stays upstream. |
| Quadratic forms over local fields | [TauCeti rank five](https://github.com/TauCetiProject/TauCeti/blob/98f1a4b6f14194fa5087ba2ed66ce3289eb99fd0/TauCeti/NumberTheory/LocalField/QuadraticForm/Isotropy.lean#L213), [LeanPool Hilbert symbol over ℚ₂](https://github.com/LeanPool/lean-pool/blob/eb14c088408ccc816028d03f09ef67172fa51b8a/LeanPool/HasseMinkowski/HilbertSymbol/Two.lean#L1306) | HasseMinkowski/HilbertSymbol ports the Hilbert symbol over every ℚ_p, p = 2 included; the classification over local fields stays upstream. A sum of squares is the form with every coefficient 1, so its isotropy over ℚ_p from five variables on is a special case. |
| Composition algebras | [LeanPool ranks over rings](https://github.com/LeanPool/lean-pool/blob/eb14c088408ccc816028d03f09ef67172fa51b8a/LeanPool/CompositionAlgebrasOverRings/Composition/RankOneTwoFourEight.lean#L319), [real classification](https://github.com/LeanPool/lean-pool/blob/eb14c088408ccc816028d03f09ef67172fa51b8a/LeanPool/CompositionAlgebras/Composition/Classification.lean#L341) | CayleyDickson/Hurwitz and Clifford/CompositionDimension treat real dimensions; the classification up to isomorphism is upstream. |
| Octonions, Albert algebra | [TauCeti finrank_g₂](https://github.com/TauCetiProject/TauCeti/blob/98f1a4b6f14194fa5087ba2ed66ce3289eb99fd0/TauCeti/Algebra/Octonion/G2.lean#L121), [finrank_eq_twentySeven](https://github.com/TauCetiProject/TauCeti/blob/98f1a4b6f14194fa5087ba2ed66ce3289eb99fd0/TauCeti/Algebra/AlbertAlgebra/Basic.lean#L227), [Jordan identity](https://github.com/TauCetiProject/TauCeti/blob/98f1a4b6f14194fa5087ba2ed66ce3289eb99fd0/TauCeti/Algebra/AlbertAlgebra/Jordan.lean#L72) | AlbertAlgebra ports the split and compact Albert algebras with their rank, determinant and Jordan identity ([upstream-ports](upstream-ports.md)); the derivation algebra stays upstream. |
| Structurable algebras | [formal-papers isStructurable_tensorProduct_of_isCompositionAlgebra](https://github.com/google-deepmind/formal-papers/blob/1ca1e239307f2d2978b05c00ad3006539ebf7748/PaperLib/Algebra/NonAssociative/Structurable/CompositionTensor.lean#L1063) | CayleyDickson/StructurableTensor proves Allison's structurable identity for `ParamTower γ₁ i ⊗[R] ParamTower γ₂ j` (`i, j ≤ 3`) over every commutative ring `R` without requiring `2` invertible, proves that the sedenions and the canonical `(n + 5)`-dimensional subspaces `W_n` (`n ≥ 4`) break it, and proves the Jordan identity of the `2 × 2` Hermitian matrices with scalar diagonal over `ParamTower γ n` at every level `n ≥ 0`. The 5-graded Kantor Lie algebra remains in Rust (`gororoba-open/crates/gororoba_structurable`) and has no Lean proof here. |
| Clifford periodicity | [TauCeti realCliffordBottEquiv](https://github.com/TauCetiProject/TauCeti/blob/98f1a4b6f14194fa5087ba2ed66ce3289eb99fd0/TauCeti/LinearAlgebra/CliffordAlgebra/BottPeriodicity.lean#L337) | Cliff(p+1, q+1) ≅ Cliff(p, q) ⊗ M₂(ℝ) for every signature. |
| Moonshine module | [Lean_VOA moonshine](https://github.com/Fedor-Popov/Lean_VOA/blob/b38cd3d8adb991088a070cd1621d0fb2a6f0eee3/VOA/Moonshine/TopPairs.lean#L51), [graded dimension](https://github.com/Fedor-Popov/Lean_VOA/blob/b38cd3d8adb991088a070cd1621d0fb2a6f0eee3/VOA/Moonshine/VnatCarrier.lean#L183) | No counterpart here. Neither source states the congruences of the coefficients of j. |
| Conformal nets | [OpenAI math family 280](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/280.md), [preprint](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Strongly-rational-unitary-vertex-operator-algebras-and-conformal-nets-September-25-2026/paper.pdf) | The Lean part builds an irreducible conformal net from a simple unitary strongly rational vertex operator algebra; its scope note excludes complete rationality and the braided equivalence. Adjacent to LatticesAndCodes/Theta and the Leech lattice VOA inputs. |
| Even spin saturation | [OpenAI math family 204](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Tensor-Saturation-for-Even-Spin-Groups-September-24-2026/Tensor-Saturation-for-Even-Spin-Groups-September-24-2026.pdf) | Preprint only (no Lean module in `openai/math` at `25d68c071`): proves saturation factor 1 for Spin(2n), n >= 2. Adjacent to `Clifford/` and the 64-dimensional spin-like halving `CayleyDickson/ChainVolumeHalving`. |
| Lattice optimality | [OpenAI math family 090](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Universal-optimality-of-the-triangular-lattice-September-23-2026/paper.pdf) | Preprint only: universal energy minimality of the hexagonal/triangular lattice in ℝ². Adjacent to the 24-dimensional Leech lattice modules `LatticesAndCodes/Leech/` and `LinearAlgebra/LeechMinimum`. |
| Arithmetic and p-adic preprints | [OpenAI math p-adic section](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-section-conjecture-October-6-2026/main.pdf), [p-adic Schanuel](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/paper.pdf) (plus families 014 and 016 in `CONTENTS.md`) | Preprints only (arithmetic geometry and transcendence over ℚ_p); separate in subject from the local quadratic-form splitting of `CayleyDickson/PadicSplitting`, `CayleyDickson/ValuatedTower` and `HasseMinkowski/`. |

The search covered the Mathlib tree and open pull requests, the repositories
above, the Archive of Formal Proofs and GitHub code search. The Lean
Reservoir index was not searched.

## Extensions past a Cauchy horizon

[OpenAI math family 390](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/390.md)
claims smooth asymptotically flat vacuum data whose maximal Cauchy
development has a continuum of smooth vacuum extensions. Its Lean source
uses Lean 4.34.1, the repository's formalization.yaml reads
`review: status: unchecked`, and no replay of the family has run here. Every
upstream result below is a claim of its source. The reading covers the
comparator statements and Sections 1 and 7 of
[Paper I](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Vacuum-gravitational-collapse-I-Failure-of-weak-and-strong-cosmic-censorship-in-vacuum-December-30-2026/paper.pdf).

| Question | Source | Reading |
|---|---|---|
| Where the branching comes from | Paper I, Hypothesis 7.1 and Theorem 7.2, p. 42; Example 7.3, p. 43; Theorem A, p. 2 | Theorem 7.2 states a Hilbert cube of extensions for every smooth piece of a future Cauchy horizon that one strongly causal smooth vacuum extension crosses. Its proof uses no estimate of the collapse, and Example 7.3 applies it to the past of a point in Minkowski space. Theorem A claims such a crossing for an open set of asymptotically flat data. |
| Earlier nonuniqueness | [Chruściel and Isenberg 1993](https://doi.org/10.1103/PhysRevD.48.1616), Section III, p. 1618; Theorem 3.1, p. 1619; Lemma 5.3, p. 1623; Section V, p. 1626 | Taub and polarized Gowdy spacetimes have nonisometric maximal vacuum extensions, in the Gowdy family arbitrarily many. Paper I does not cite this article. The Taub extensions have analytic metrics (equations 2 and 8c) glued by the identity or an analytic map (equations 11 and 14), so analyticity alone does not select one global extension. In the Gowdy construction the datum ω is analytic, and the datum π is smooth and vanishes on N disjoint intervals alone. Across each interval the metric continues analytically in two ways, and the choices give 2^(N−1) nonisometric extensions, which differ in the null curves that they continue. The lemma below admits this: where one observer crosses in two extensions with analytic records, the records agree near the crossing. Family 390 claims records that separate arbitrarily soon after one crossing, so at most one of them is real analytic there for each typical observer and launch axis. |
| Topology of the open set | `wideSq` of [CauchyHorizonBranching](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/ComparatorChallenges/CauchyHorizonBranching.lean); Theorem A, p. 2 | The squared norm gives the annulus of radius R the weight R for h − δ and R³ for k, the spaces H^j_{1/2} × H^{j−1}_{3/2}. A field whose derivatives of order i ≤ j have size r^(−a−i) contributes R^(1−2a) or R^(3−2a), so the norm is finite for a > 1/2 and a > 3/2. |
| Generic inextendibility | [Kerr, C¹](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Generic-C1-Future-Inextendibility-Near-Rotating-Subextremal-Kerr-Spacetimes-September-23-2026/paper.pdf), abstract; preprint only | A dense G_δ set of two-ended data near a fixed rotating subextremal Kerr solution has no future C¹ extension. The data of family 390 live on ℝ³. The two results concern disjoint sets of data, so extendibility can be open in one region and nongeneric in another. |

[HorizonRecords](../lean/GororobaMath/Relativity/HorizonRecords.lean) isolates
the part of the observer statement that is calculus of one variable.
`iteratedDeriv_eq_of_eventuallyEq_left` derives the equality of the
nth derivatives at the crossing from n continuous derivatives and the common
past, so that equality holds along matching axes for every pair of smooth
extensions. `subsingleton_of_determined` takes a class of records in which the
derivatives at the crossing determine the record near it. Of a family whose
members have equal derivatives at the crossing and differ at times arbitrarily
soon after it, such a class holds at most one member.
`subsingleton_analyticAt` is the case of real analytic records, by the
identity theorem. A quasianalytic class closed under subtraction satisfies the
hypothesis by its definition; the module treats the analytic case alone.
`exists_branches` shows that smoothness alone leaves a family of
continuations as large as the value space. Paper I, Section 7, does not state
the analytic consequence. The lemma is elementary. It treats each launch axis
separately, and it selects no extension, since every record of the family may
fail to be analytic.

The flat Example 7.3 shows that failure. This deduction is by hand from the
construction of Paper I, Section 7.3, and no Lean source states it. The
development M is flat, so every derivative of every record F_c vanishes at the
crossing, and an analytic record would vanish near it. Condition (7.4), p. 52,
concerns D(t) = F_c(t) − λ²F_d(λt) for distinct labels c and d, and the
paper lets the second observer start in M. There F_d is zero and D is F_c, so
at each time soon after the crossing some derivative of F_c is nonzero, and
the zeros of F_c are isolated. So for the observers of Theorem 7.2 no member
of the Hilbert cube has an analytic record there, and the Minkowski extension,
whose record is zero, lies outside it. The argument covers every class fixed by
derivatives that contains the zero record.

[Regularity of the records past a Cauchy horizon](horizon-record-regularity.md)
extends both readings by hand. The family of Theorem 7.2, and so that of
Theorem A, can be chosen with no reading analytic at the crossing, or at any
small positive time, for any label, common observer or axis. The branching
persists in each Gevrey class s > 1 where the reference extension and the
horizon are of that class, as in Example 7.3. The estimates of the paper do
not give that class for its collapse data.

The consequence holds for the definitions of the comparator statement. The
fragment compiles on Lean 4.38.0-rc2 when it follows a copy of
CauchyHorizonBranching.lean (sha256
`2a2e11b845ce191c97c69842c44f38e2eb28c5b76951855e847eebd1fb42170a`) whose
`module`, `public import` and `@[expose] public section` read as the plain
forms and which also imports HorizonRecords. Both theorems report
`propext`, `Classical.choice` and `Quot.sound`. The fragment assumes
`BranchObservation` or `ObservableBranches`, which the upstream theorem
`fullyVisibleBranching` claims within `VisibleBranching`, and it does not prove
that theorem. The second upstream theorem, `branchingThroughCreases`, states no
equality of derivatives, and the fragment leaves it aside.

```lean
namespace OAI.MathematicalPhysics.VacuumCollapse.CosmicCensorship
open SmoothBranching SmoothBranching.Future Set Filter Topology

/-- For a typical observer and a launch axis, at most one branch of the continuum
has a tidal record that is real analytic when the observer leaves `M`. -/
theorem BranchObservation.subsingleton_analyticAt {N : Mfd 4} {g : Lor N} {M : Set N}
    {σ : V 3 → N} {S J : Set N} {γ : Bool → ℝ → Tangent N} {E : Set N} {b : ℝ → Branch N}
    {l : Initial} (h : BranchObservation g M σ S J γ E b l) :
    ∀ v, Rest g (g.launch σ l) v →
      {i | AnalyticAt ℝ ((b i).record (g.launch σ l) v) (g.endTime M σ l)}.Subsingleton := by
  obtain ⟨T, δ, hδ, -, hT, -, -, -, ride, sep⟩ := h
  intro v hv
  rw [hT]
  refine Relativity.HorizonRecords.subsingleton_analyticAt
    (F := fun i => (b i).record (g.launch σ l) v) (fun i j hij => (sep i j hij).1 v hv)
    (fun i j hij => ?_)
  have key := (sep i j hij).2 _ _ ((ride i).carriage.rest ((ride i).rest v hv))
    ((ride j).carriage.rest ((ride j).rest v hv))
  refine Filter.frequently_iff.2 fun {U} hU => ?_
  obtain ⟨u, hu, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hU
  have hu' : T < u := hu
  have hm : T < min u (T + δ) := lt_min hu' (by linarith)
  obtain ⟨t, ht1, ht2⟩ := exists_between hm
  have near : ∀ᶠ s in 𝓝[≠] t, s ∈ Ioo T u := nhdsWithin_le_nhds
    (isOpen_Ioo.mem_nhds ⟨ht1, ht2.trans_le (min_le_left _ _)⟩)
  obtain ⟨s, hs1, hs2⟩ := ((key t ⟨ht1, ht2.trans_le (min_le_right _ _)⟩).and near).exists
  exact ⟨s, hs hs2, hs1⟩

/-- The same for `ObservableBranches`, one clause of the upstream `VisibleBranching`. -/
theorem ObservableBranches.exists_typical_subsingleton {N : Mfd 4} {g : Lor N} {M : Set N}
    {σ : V 3 → N} {S J : Set N} {γ : Bool → ℝ → Tangent N}
    (h : ObservableBranches g M σ S J γ) :
    ∃ (b : ℝ → Branch N) (L : Set Initial), Typical L ∧ ∀ l ∈ L, ∀ v,
      Rest g (g.launch σ l) v →
        {i | AnalyticAt ℝ ((b i).record (g.launch σ l) v) (g.endTime M σ l)}.Subsingleton := by
  obtain ⟨E, b, L, -, -, -, -, hL, obs⟩ := h
  exact ⟨b, L, hL, fun l hl => (obs l hl).subsingleton_analyticAt⟩

end OAI.MathematicalPhysics.VacuumCollapse.CosmicCensorship

#print axioms OAI.MathematicalPhysics.VacuumCollapse.CosmicCensorship.BranchObservation.subsingleton_analyticAt
#print axioms OAI.MathematicalPhysics.VacuumCollapse.CosmicCensorship.ObservableBranches.exists_typical_subsingleton
```

## A partner for a pure unit

[Moreno, Theorem 3.5 and Corollary 3.6](https://arxiv.org/pdf/math/0512517)
fail at level five. For a = e₁ + e₂ + e₁₂ + e₂₅ and u = e₁₆,
ker(L_a² + 4I) is the span of 1, a, au and u. The kernel equals that
span, so the perpendicular eigenvector of Theorem 3.5 does not exist.
The kernel dimension is four, below eight. See [UnitEigenspace](../lean/GororobaMath/CayleyDickson/UnitEigenspace.lean),
`mul_mul_eq_iff_mem_unitPlane` for the span,
`exists_doublyPure_without_perp_eigenvector` and `finrank_unit_eigenspace`.

Existence predates this certificate. [Pixton, Lemmas 2.7 and 4.3,
pp. 862-863 for the latter proof](https://doi.org/10.1515/FORUM.2009.042)
gives minimum alternator dimension four at every level from five and
allows removal of the component in the span of 1 and u.
[Biss, Christensen, Dugger and Isaksen, Question 9.2](https://arxiv.org/pdf/0905.2987#page=17)
report a computer calculation for another level-five example.

### Corollary 4.5

The proof on pp. 22-23 uses the failed theorem. For example, the pair
(3a + 8u, 4a − 6u) divided by 10 is left regular by
`injective_mulLeft_rotated_pair` at r = 3/5 and s = 4/5, scaled by 1/2. The assertion allows a different
partner, and one exists for every pure unit. The Lean theorem `exists_partner` of
[PureUnitPartner](../lean/GororobaMath/CayleyDickson/PureUnitPartner.lean)
states it at every level from three, with two annihilated vectors
(c,d) and (−d,c), and `exists_partner_zero_divisor` gives the zero divisor.
The Lean proof stays over the reals: `mk_mul_eq_zero_of_isotropic` is the
direct check below, and no step uses the rank formula. The rest of this
section gives the complex form of the same construction.

Use (p,q)(c,d) = (pc − d* q, dp + q c*). Write a pure unit of A_n,
n ≥ 3, as α = (x,s+y) with x,y pure in A_(n−1) and s real.
Choose a unit b in the imaginary part of the embedded quaternions
perpendicular to x and y. Two linear constraints leave at least one
dimension. Both left and right multiplication by b square to −I.
Indeed this holds in the quaternions, and the lift gives
(b,0)(c,d) = (bc, db) and (c,d)(b,0) = (cb, −db), so the squares stay
−I at each level by induction.
Then β = (−y+s b,x) is pure, perpendicular to α and of norm one.

Extend scalars to the complex numbers, extending star and the dot
product linearly and bilinearly, respectively. Write i for the scalar
imaginary unit, u = (0,1), F(p) = (p,ip), G(p) = (p,−ip).
Put X = x−iy. Then z = α+iβ = F(X)+s(u+i(b,0)).
Take R = X if X ≠ 0, and otherwise take any nonzero real pure R
perpendicular to b, which exists since A_(n−1) has at least three pure
coordinates. Put T = bR and w = F(R)+G(T).

The vectors R and T are pure and perpendicular to each other and
to b, by skew symmetry of multiplication by a pure element.
Also bT = −R, so T ≠ 0. Doubling gives

    F(X)F(R) = 0,       F(X)G(T) = 0,
    u w = i F(R) − i G(T),
    (b,0) w = G(bR) + F(bT) = G(T) − F(R).

The first line uses X = 0 or X = R, with F(R)² = 0 and
RT + TR = −2 R·T = 0. Thus zw = 0. If s ≠ 0, only z has a nonzero u
coordinate. If s = 0, z lies in the image of F while w has a
nonzero G component. In either case z and w are independent.

Also z² = 0, since z is pure and z·z = 0 by the equal norms of α and β
and their orthogonality. Taking pure parts of products gives
C_z z = C_z w = 0, where C_z is the matrix `czComplexPlus α β`.
The matrix has size 2ⁿ−1, so its rank is at most 2ⁿ−3.
By [CzComplexKernel](../lean/GororobaMath/CayleyDickson/CzComplexKernel.lean),
`rank_czComplexPlus` and `nullity_mk_add_two_rank_add_four`,
the real left nullity of (α,β) is at least two. This supplies the
zero divisor required by Corollary 4.5.

For an integer check take α = a+u and β = au+e₃, omitting their
common divisor √5. Left multiplication has rank 60 of 64, which the
check below computes. Changing the
sign of G(T) in w gives a nonzero product when s ≠ 0, since the
two contributions of u and i(b,0) then add.

### Direct real check of the partner

The complex argument also gives an explicit nonzero real annihilator
without a rank formula. Use the bilinear dot above and write a bar for
scalar complex conjugation. Set

    W = (bar z · z) w − (bar z · w) z = c + i d.

Here bar z · z is positive, so independence makes W nonzero even if X
is isotropic. Since z² = 0 and zw = 0, also zW = 0. Its pure part
gives α × c = β × d and α × d = −β × c, where × is the pure
projection of multiplication. The equality bar z · W = 0 gives
α · c = −β · d and α · d = β · c. For pure p and q the scalar part of
pq is −p · q, and pq + qp = −2 p · q has pure part zero. Hence

    (α,β)(c,d) = (αc + dβ, dα − βc) = (0,0).

All four inputs are pure. This step needs the conjugated dot constraint
even though zW vanishes. The vector iW meets the same constraints, so
(−d,c) is a second annihilator. It is orthogonal to (c,d) and as long,
so the two are independent over the reals.
The real left nullity is at least two without the rank formula. The choice of b uses only two real equations
in three quaternion coordinates, including when x and y are dependent.
The construction supplies one partner and leaves the stronger assertion
for every pure alternative unit orthogonal to a open.

The following check uses the doubling routine in
`local/a5-tower/research/w13-a6-index-group`, which PYTHONPATH must
name. It takes b of norm three, and with it three times the w above, to
keep integers. It passes 70 cases,
including X = 0, a nonzero isotropic X, s = 0 and a nonzero newest
coordinate. Reversing
the G term fails exactly when s is nonzero. Using w in place of W
fails exactly when bar z · w is nonzero. The final real products
use integers. The intermediate complex coordinates are small Gaussian
integers exactly representable in binary64.

```python
from z6_line_sections import cd_mul
def add(x,y):return [a+b for a,b in zip(x,y,strict=True)]
def scale(c,x):return [c*a for a in x]
for n in range(3,8):
    d=2**(n-1)
    b=[0,1,2,2]+[0]*(d-4)
    for s in (0,3,-6):
        for j in range(5):
            x,y=([0,2*k,-k,0]+[(l*l+k*l)%7-3 for l in range(4,d)] for k in (j,j+1))
            if j==0:x=y=[0]*d
            if j==4:x,y=([0,6,-3,0]+[0]*(d-4),[0,2,4,-5]+[0]*(d-4))
            if not s and not any(x+y):continue
            assert not sum(map(int.__mul__,x,b)) and not sum(map(int.__mul__,y,b))
            X=add(x,scale(-1j,y))
            assert (sum(a*a for a in X)==0)==(j in (0,4))
            R=X if any(X) else [0,2,-1,0]+[0]*(d-4)
            U=cd_mul(b,R)
            T=U
            alpha=x+[s]+y[1:]
            beta=add(scale(-1,y),scale(s//3,b))+x
            z=add(alpha,scale(1j,beta))
            assert sum(a*a for a in z)==0
            w=add(scale(3,R+scale(1j,R)),T+scale(-1j,T))
            assert not any(cd_mul(z,w)) and not any(cd_mul(z,z))
            bad=add(scale(3,R+scale(1j,R)),scale(-1,T+scale(-1j,T)))
            assert bool(any(cd_mul(z,bad)))==bool(s)
            norm=sum(int(a.real)**2+int(a.imag)**2 for a in z)
            h=sum(a.conjugate()*b for a,b in zip(z,w))
            W=add(scale(norm,w),scale(-h,z))
            y0=[int(a.real) for a in W]+[int(a.imag) for a in W]
            assert any(y0) and not any(cd_mul(alpha+beta,y0))
            y1=[-int(a.imag) for a in W]+[int(a.real) for a in W]
            assert not any(cd_mul(alpha+beta,y1))
            assert sum(map(int.__mul__,y1,y1))==sum(map(int.__mul__,y0,y0)) and not sum(map(int.__mul__,y0,y1))
            raw=[int(a.real) for a in w]+[int(a.imag) for a in w]
            assert bool(any(cd_mul(alpha+beta,raw)))==bool(h)
    print(n,'ok')
from flint import fmpz_mat
def unit(*places):return [int(i in places) for i in range(32)]
a,u=unit(1,2,12,25),unit(16)
pair=add(a,u)+add(cd_mul(a,u),unit(3))
rows=[cd_mul(pair,[int(i==j) for i in range(64)]) for j in range(64)]
assert fmpz_mat([[int(v) for v in row] for row in rows]).rank()==60
print('rank 60 of 64')
```
