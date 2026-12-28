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
lake env lean --run ../ci/replay_modules.lean GororobaMath.LinearAlgebra.CodeCut
lake env lean --run ../ci/replay_modules.lean GororobaMath.LinearAlgebra.RobustCut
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

## The December 14 family: first-order lifts and the Bose law

[OpenAI math](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2)
holds family 385, added at d8a83e95 on December 14 with four manuscripts that the upstream Lean
guide `lean/docs/385.md` scopes. Its Lean proof of Beal's conjecture differs
from the manuscript proof, and it does not formalize the main results of the
other three manuscripts. The machinery below is therefore unchecked upstream.
Paths start under `preprints/`; line numbers are of each `build/main.tex`.

| Manuscript | PDF SHA-256 |
|---|---|
| `Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026` | `d400b721522aebdc2983d95606d46dbabc8948c830ad9e5718b8d01ff70caa02` |
| `The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026` | `e761086241d8bdd6d9fd0009a4fec6be7eae86393e5eb5a9598257ac16d8d6ce` |

### First-order lifts

EMW 461-506 works in `D = A_inf[1/p] / (xi^2)` with `xi = p - [p^flat]`, the
difference of the scalar and Teichmueller lifts of `p` (Concept `def:ring`,
880-888). Two lifts of one element differ by `xi` times a first-order
coefficient. [FirstOrderLift](../lean/GororobaMath/RingTheory/FirstOrderLift.lean)
proves the ring identities over any commutative ring with `xi^2 = 0`:

* `jet_mul`, `jet_mul_of_sq_eq_zero`: the product of jets `z + xi y` (5505),
  whose first-order part obeys the Leibniz rule.
* `sub_pow_of_sq_eq_zero`, `pow_eq_teichmuller_add`: the display
  `p^m = [p^flat]^m + xi m p^(m-1)` (487).
* `square_first_order`: the squaring display (496-500), up to the factor
  `xi`. The manuscript cancels `xi` by injectivity on `C_p` (472-474); that
  step is not formalized.
* `dvd_first_order_iff`: in every commutative ring, for `p` not dividing `c`
  and `r >= 1`, `p` divides
  `r p^(r-1) c + p^r u` exactly when `r != 1`. The manuscript takes `p > 3`
  prime; the divisibility needs neither.

The coefficient is the arithmetic derivative localized at one prime:
`D(p^m) = m p^(m-1)` with `D(p) = 1`. A simple factor leaves a coefficient
prime to `p`; dividing by `2 eta` with `val(eta) = r/2` then leaves valuation
`-1/2` at `r = 1` (504-506), which these modules do not state.

### The Bose and Fermi tails

SIM 5232-5241 sends `((ux)^i)_(i >= 0)` across distance `d` at cost
`d log sum_i e^(-is/d)`; SIM 5773-5790 seeks a rotationally invariant measure
with tail `1/(e^z - 1)` and points to the exterior-power tail `1/(e^z + 1)`
of its reference `Geometry`, Theorem B.1.
[BoseFermiTail](../lean/GororobaMath/Analysis/BoseFermiTail.lean) proves:

* `capacity_eq_logPartition`: the cost is `d` times the logarithm of the
  single-mode Bose partition function `1/(1 - e^(-s/d))`.
* `hasDerivAt_bose_logPartition`, `hasDerivAt_fermi_logPartition`: minus the
  derivative of `log(1/(1 - e^(-z)))` is `1/(e^z - 1)`, and of
  `log(1 + e^(-z))` is `1/(e^z + 1)`. Unlimited occupation (powers) and
  occupation at most one (exterior powers) give the two statistics.
* `bose_tsum`, `fermi_tsum`: both tails as geometric sums.
* `projection_tail_integral`, `projection_tail_limit`: the antiderivative
  behind `P(TU > y) = e^(-y)/2` for the vector of Definition `def:bose`
  (5796-5803), and the limit of the integral on `[y, Y]` as `Y` grows.

Not formalized: the sector theorem `thm:F6` (5808-5815), the uniqueness
lemma `lem:Fangular`, and the measure. A Monte Carlo check (4,000,000 seeded
samples, `m < 400`) of `nu{xi.w > z}` against `1/(e^z - 1)` agreed within
0.007 at `z` in {0.1, 0.5, 1, 2}; quadrature matched `-log(1 - e^(-s))` and
`log(1 + e^(-s))` to ten digits at `s` in {0.2, 1, 3} (claude-science run
`run_ysv3j5k2wq8aehcnrxhp3m2xk4`, 2026-12-17). This is evidence, not proof.

### The logarithmic circle

SIM 7160-7176 reads windows of `F_q` on an interval `[L, qL)` of logarithmic
length `log q`; Frobenius `x -> x^q`, which fixes `F_q`, shifts a reading by
`log q` (Corollary `cor:Hfrobenius`). The fixed-point law is Mathlib's
`FiniteField.pow_card`; no module here restates it.

### Citations in the December 11 manuscript

ATG 1274-1293 proves Theorem `modular:thm:flat`, a modular spectral `d`-flat
for every `d`, by contradiction at the first missing dimension. Its controller
(5102 onward) checks its own initialization by self-application, citing
Kleene's recursion theorem at 5484. Theorem `spatial:thm:cat0-midpoint`
(714-721) states that every complete geodesic spectral space is CAT(0); 723-727
derive it from a shifted crossing estimate that draws on the bosonic
construction in Appendix B, (53)-(56), of bibliography entry `Crossing`:
Claude (Anthropic), "A 2^o(n) time algorithm for 3-SAT", Hexagon
2610.00577v1 (7990-7992). Neither step is formalized here or upstream.

### Replay boundary

```sh
cd lean
lake build --wfail GororobaMath.RingTheory.FirstOrderLift GororobaMath.Analysis.BoseFermiTail
lake env lean --run ../ci/replay_modules.lean GororobaMath.RingTheory.FirstOrderLift
lake env lean --run ../ci/replay_modules.lean GororobaMath.Analysis.BoseFermiTail
```

On Lean 4.35.0 both pass, and `#print axioms` reports at most propext,
Classical.choice and Quot.sound for the fourteen theorems of the two modules.
