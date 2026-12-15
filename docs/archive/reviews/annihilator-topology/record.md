# Common kernels and the unit maximal locus in Rocq

The T3 review covers the real tower, its warning inventory and the
translation of BDI v1 Theorems 14.6 and 15.7. The acting review
checks the two graph signs, zero halves, the common vector, the
alternating form, both projection inequalities and the topology on
the actual kernel locus. The review compares the Lean and Rocq
statements in the same real pair convention.

## Signed frames and rotation tests at cdd031020

Neon medium, free Go Muse and free Go Savant confirm the frame
distance, relative topology and the two-test reduction. Free Vibe
GLM questions whether classical logic extends the axiom ledger.
The existing quantum ledger includes Stdlib.Logic.Classical_Prop.classic.
The sign comparison now uses decidable equality by induction.
All four readers request or motivate checks of warning provenance.
Rocq 9.3.0 prints deprecated-transitive-library-file-since-Stdlib-9.0
and disj-pattern-notation at the Stdlib import in each new source.

## Commutator direction at 029a10ef2

Neon and Muse confirm the product order and the chain argument.
Muse flags the scope of the unit-frame implication and suggests
weakening the orthogonality inputs. The implication concerns unit
sedenions. The graph proof keeps all four dot products supplied by
chain orthogonality. GLM challenges a missing shifted-product premise.
The last premise of graph_product requires the shifted product to
vanish. The proposed pure quaternion example has a nonzero shifted
product and therefore fails the premise. Savant times out after
850 seconds without a verdict.

## Dimension tests at 76e2a0e64

Neon, Muse and GLM confirm the elimination and change of variables.
Neon and GLM flag the stronger balanced_outside conclusion. The
only caller, balanced_lower, reads the two additional conjuncts.
The original declaration belongs to the same change. The previous
digest has no reference in the two consuming repositories.
The explicit nonzero assumptions keep the same signature across
the cases. The lower bound alone gives more than eight tests.
The exact result also uses paired alternating planes and the
six-test upper bound. The proof cleanup at 82c26fa86 uses
rank_positive twice and shares unbalanced_shift. Savant times
out after 850 seconds without a verdict.

## Classification and topology at 368f08c58

Neon confirms the pivot sign in the second alternating plane,
anticommutation with left multiplication by the adjoined unit,
the signed lower bound, normalization and relative openness.
Free GLM times out after 780 seconds. Muse and Savant each time
out after 850 seconds on the endpoint package.
DeepSeek reports its free usage limit. Free HY4 confirms the
plane argument, recurrence, sign recovery and preimage criterion.
It points out the role of minimum test length in the statements.
KernelBasis gives an explicit equivalence with orthogonal basis size.
Free Flint challenges the binding of x in perp. The declaration
at 368f08c58 binds both a and x in the same parameter group.
Compilation and kernel replay accept the declaration.

## Basis equivalence and reuse

Muse confirms the rank_positive and shift refactors and flags
linearity of the standalone basis predicate. The first Neon pass
at 94adbc0d3 flags the empty predicate. The wrapper observes an
unrelated branch tracking deletion. The rerun at 3ac883883
accepts the zero-membership correction and also requests linearity
for the standalone definition. At b9d7b4463 the predicate carries
both hypotheses. The empty predicate fails zero membership. A set
consisting of zero and two independent vectors fails linearity.
FrameKernel supplies nullity and kernel_linear. The direct Classical
import leaves KernelBasis.

GLM confirms both directions and asks about section variables,
the warning inventory, rank_positive and the level-five consumer.
The declared-axiom scanner accepts the two local sections in
KernelBasis and KernelParity. The two applications of rank_positive
retain their full rank premises. The level-five callers are
unbalanced_eight and balanced_twelve. Compilation verifies the
applications and warning rows. An external Rocq check rejects
the empty predicate and the two-point set {0,1} on the real line.
Savant times out after 850 seconds on the basis review.

## Validation

The proof and documentation head b9d7b4463 passes
`sh ci/check.sh --quick`. Rocq 9.3.0 compiles the ten modules
and their three local dependencies with `-w all,+default`.
The incremental warning checker accepts all 26 pairs. The new
files account for 20 of them. The command
`rocq check -silent -o -bytecode-compiler yes -Q . "" NearbyClassification KernelBasis`
reports only the four existing assumptions for classical logic,
functional extensionality and Dedekind reals. The kernel reports
neither unsafe fixpoints nor assumed positivity.

An external import derives the level-five alternatives and checks
level six with top nullity 44 and four sign words. Temporary copies
break frame_distance when squared distance two becomes four,
difference_eq when the test changes sign, level_five_nullity when
eight and twelve exchange places, and maximal_topology when the
word count becomes 3^m. Each check fails at the corresponding proof.
