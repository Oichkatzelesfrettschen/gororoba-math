# Fixed cuts and arithmetic tensor geometry

[OpenAI math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1)
at that revision supplies the source under
`preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex`.
The sibling PDF has SHA-256
`532b755b3da3966c6bcca40d8fc0ecbace19c87170c0ee0eb41456185f763a68`.
Line numbers below refer to that revision. The independent Lean modules import Mathlib alone.

## The fixed-cut argument

[RobustCut](../lean/GororobaMath/LinearAlgebra/RobustCut.lean) formalizes
the real matrix inequality of Theorem 2.1 (435-539). For a product of shared
labels, choose the crossing assignments as the type iota. Its cardinality r
is the product of their sizes. Assignments wholly on each side index copies
of the identity. Inconsistent label tuples give zero rows or columns.
`padded_cut` requires embeddings of those copies and equality of target
energies. Supply these witnesses for each concrete flattening. Restriction
only decreases squared Frobenius error and approximation rank.
`shared_rank` identifies r on the retained support and `fixed_cut` picks
one block by averaging.

Write I = Z + G + E on that block. Put s = rank(I-E), R = rank Z.
In a right singular basis every kernel vector contributes one to the
squared error. Hence s >= (1-epsilon^2)r. In a nonzero minor of order s,
a term selecting j rows from Z vanishes for j > R. Otherwise multiplying
by 2^((b+q)R) leaves the factor 2^(qs) times 2^((b+q)(R-j))
and an integer determinant. Here b controls entries of Z and q controls
divisibility of G. The same multiplier works for R > s.
The minor of I has squared norm at most s. AM-GM on Gram eigenvalues
bounds the absolute determinant by (1+x)^s for
x = epsilon / sqrt(1-epsilon^2). Comparing logarithms gives

    R >= (1-epsilon^2) r (q - log2(1+x)) / (q+b).

When the numerator is negative use R >= 0 directly. The examples test
zero error, a one-row minor with ambient rank bound two and both scalar
comparison branches, including R > s.
The conclusion controls one cut. It supplies no joint spectral estimate.

[CodeCut](../lean/GororobaMath/LinearAlgebra/CodeCut.lean) uses additive
subgroups of a pair of finite abelian groups. Intersecting nonempty rows
are equal cosets of the vertical kernel. Factoring through row classes
bounds rank above. Selecting one neighbor per class realizes an identity
minor, even when a block size is zero in the coefficient field.
Counting the common fiber in C and the right projection gives
`rank_quotient` over any field. `prefix_ranks` computes 2,4,2 for
(a,b,a,a+b) on binary labels. Appendix A (6991 onward) adds a Gaussian
integral and spectral identification to obtain line cost 4. The rank
proof establishes only the inputs to that identification.

## Dependency audit

The following source comparisons distinguish ordinary prices, modular
systems and the stated estimates. Paths to declarations start under
`lean/OAI/NumberTheory/Transcendence/`. The upstream catalogue
`lean/formalization.yaml:307-310` names the article.
**The upstream scope note explicitly excludes general tensor bounds
from its Comparator statements** (`lean/docs/382.md:24`).

* Ordinary spectrum (625-634). The manuscript invokes OGeometry Lemmas
  2.2 and 2.3 and Strassen for extension. The formal interface
  `Schanuel/TensorPrice/Basic.lean` supplies `Laws.lift`, compactness
  and `Laws.plane`. `Schanuel/Proof.lean:191-196` assembles
  `TensorPrice.Laws.holds` from transfer, robust price and wire geometry.
  The last interface uses ordinary prices. A metric equality alone
  gives no modular preorder.
* Modular induction (1279-1293, 2528-2552). Start at the line. Assume
  k+1 first fails. Use the available k-flat for the coordinate barrier
  and the failure at k+1 for uniform cube exclusion. In
  `TensorRate/Copy/Basic.lean:75-76`, `AdmitsRationalPrice` asks for
  a rational price inducing the metric. `Copy/Bounds.lean:104-131`
  in that directory specifies lifting and high precision as class fields.
  The latter takes the flat as input. Treating this input as the
  induction step would assume the required existence.
* Compression (2866), exact calls (3857), local tests (4089), shorter
  routing (4363), iteration (4778) and controller return (5102) must
  preserve the same rail labels and track both errors. At 5520-5532,
  divisibility 20E and absolute precision 18E exceed 4E. The denominator
  exponent B <= E times a polynomial in h gives log2(1+B/E) = O(log h).
  The k-dimensional lower bound 2E-O(log h) contradicts a fixed linear
  saving. Only then does the manuscript specialize to dimension two
  and extend evaluations by compactness (5534-5555).
* The inspected Lean path goes through
  `PadicLogarithms/Theorems.lean:115-161`, from patch compression and
  the two phases to `NoCrossing.assembled`, `BlockObstruction.assembled`
  and `RobustPrice.assembled`. Read the resulting type at
  `Tensor/Robust/Spec.lean:55-67`. Its targets are products of planar wires
  and triples up to reindexing (26-44). It requires an exponential absolute
  l1 error, prices on both Z and D and a strict gap u h < v g.
  `Schanuel/TensorPrice/Square.lean:305-352` obtains a non-tree metric,
  invokes `Cube.Geodesic.plane` and extends the field. These statements
  do not identify the all-dimensional modular induction or Theorem 1.1
  with its relative Frobenius error and finite constants. Both matches
  remain unestablished. Keep geometric claims conditional.
* Section 16 (5560 onward) requires field and height control for the
  trace multiplier and finite-place precision. Independently, 5694-5705
  bounds polynomial degree and log coefficient l1 size uniformly.
  Parameter size concerns the chosen assignment. Spectral cost must
  hold for every complex assignment. An evaluated certificate cannot
  establish the universal bound.
* Appendix B (7462-7485) uses natural logs and a single rotationally
  invariant vector with logistic projections. The claimed bound
  0 <= nF-M_n <= s Delta ln(n+1) requires the finite-length argument
  starting at 7537. Two coincident column vectors at sites a unit apart
  give M_1=0 and F=ln 2. Greedy maximization alone misses the gap.

## Replay boundary

Run from `lean/` with the project toolchain.

```sh
lake build --wfail GororobaMath.LinearAlgebra.CodeCut GororobaMath.LinearAlgebra.RobustCut
lake env leanchecker GororobaMath.LinearAlgebra.CodeCut
lake env leanchecker GororobaMath.LinearAlgebra.RobustCut
```

Import both modules and run `#print axioms` on `CodeCut.rank_quotient`,
`CodeCut.prefix_ranks`, `RobustCut.fixed_cut` and `RobustCut.padded_cut`.
All four report only propext, Classical.choice and Quot.sound on Lean
4.35.0.

### Upstream replay

A separate build uses Lean 4.34.1, autoImplicit=false and Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`. In a scratch Lake library
named OAI, copy the upstream OAI sources, use the upstream lean-toolchain
and require just that Mathlib revision. The three roots below reach 311
OAI files in the scoped copy. Each root passes lake build and lake env
leanchecker. Run the following probe with lake env lean in that library.

```lean
import OAI.NumberTheory.Transcendence.PadicLogarithms.Theorems
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square
import OAI.NumberTheory.Transcendence.TensorRate.Copy.Bounds
namespace OAI.NumberTheory.Transcendence.Schanuel
theorem auditedLaws : TensorPrice.Laws :=
  @TensorPrice.of_estimates
    (@OAI.NumberTheory.Transcendence.Arith.TransferLaws.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.RobustPrice.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.assembled)
#print axioms OAI.NumberTheory.Transcendence.Arith.TransferLaws.assembled
#print axioms OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.assembled
#print axioms OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.assembled
#print axioms OAI.NumberTheory.Transcendence.Tensor.BlockObstruction.assembled
#print axioms OAI.NumberTheory.Transcendence.Tensor.RobustPrice.assembled
#print axioms auditedLaws
#check auditedLaws.plane
end OAI.NumberTheory.Transcendence.Schanuel
```

All six reports contain only propext, Classical.choice and Quot.sound.
The probe reconstructs the application at Schanuel/Proof.lean:191-196
from its dependencies. It avoids importing unrelated results in that
aggregator. The plane projection quantifies over number fields and
produces a price inducing distance. This scope leaves the precise
headline theorem unverified. A promotion requires a declaration with
the same hypotheses and constants and a replay of its assembled proof.
Printing axioms of a class projection alone leaves the class as a
hypothesis.
