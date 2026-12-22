# Rocq measure route for the limiting Gram law

The Rocq half of the limiting-law work derives four facts about the limiting
Gram law from the tower and the sampling law: existence, uniqueness, the
window bound (mass at most 16 delta^(2/3) within delta of singular value two,
for 0 < delta <= 1/2) and zero mass at four. Lean holds all four on `main`:
`AllOrders.unique_law`, `AllOrders.limitingLaw` and
`AllOrders.empirical_limit` (`GramAllOrders.lean`, namespace
`CayleyDickson.Tower.Projection`), and `GramLimit.gauss_window_law` and
`GramLimit.gauss_tail` (`GramSphereCoupling.lean`). The Rocq trees state
scalar and finite facts only (`StrictTail.atom`, `DyadicWindow.window`,
`GramPassage`, `GramIntegrated`, `GramSine`, `GramTaper`), over Stdlib
`R`. The measure layer uses rocq-mathcomp-analysis 1.20.0 on MathComp
2.6.0; Coquelicot was set aside because it has no measure theory. Sources
that import it live in `rocq/analysis` (logical root `GororobaAnalysis`),
which `ci/check_rocq_analysis.sh` compiles and kernel-checks on demand.

## Library survey

A grep of the installed sources of rocq-mathcomp-analysis 1.20.0 and MathComp
2.6.0 (2026-12-20) finds:

- present: measures valued in `\bar R` and `le_measure`; the Borel
  structure of a `realType` (`MeasurableR`) with `measurable_set1` and
  `measurable_itv`; the Lebesgue integral, `fatou`, monotone and dominated
  convergence, Fubini (`product_measure1`); probability measures, random
  variables, `variance`, `chebyshev` and `cantelli` (the one-sided
  Chebyshev bound); `normal_prob` (the one-dimensional normal law);
  `urysohn_ext_itv`; `powR`; `cvg_geometric`; the first Borel-Cantelli
  lemma as `lim_sup_set_cvg0` (summable `mu (F n)` gives
  `mu (lim_sup_set F) = 0`); and the Hermitian spectral
  theorem of MathComp `algebra/spectral.v` over a `numClosedFieldType`.
- absent: weak convergence of measures and the Portmanteau theorem (no match
  for `portmanteau`, `weak_conv` or `vague`); Prokhorov and tightness;
  characteristic functions and the Fourier transform of a measure; the
  uniform law on a sphere.
- not installed: rocq-mathcomp-reals-stdlib 1.20.0, which makes Stdlib `R`
  a `realType`. The opam index lists it; the `rocq-9.3` switch lacks it.

## Steps

Difficulty: S (a few lemmas over library facts), M (a new argument of a few
hundred lines), L (a new theory), XL (a development comparable to the Lean
modules it mirrors).

| Step | Statement | Lean counterpart | Library facts | Difficulty | Needs |
|---|---|---|---|---|---|
| M1 zero mass at four | `GramAtom.window_no_atom : window mu -> mu [set 4] = 0` and `atom_four` from bounds on the shrinking intervals, for any measure on a `realType` | `Window.noAtom` (`GramApproximation.lean`), `atomFour` (`GramStrict.lean`) | `le_measure`, `measurable_set1`, `measurable_itv`, `cvg_geometric`, `cvgr_lt`, `powRrM`, `powR_mulrn` | S, proved | - |
| M2 scalar bridge | the dyadic scale of `DyadicWindow` over a `realType`, in `rocq/analysis/GramWindow.v`: `scale_exists`, `scale_bound` and `window_of_intervals`, which gives `window mu` for any measure of total mass at most one from the interval bounds on `edge r`; `no_atom_of_intervals` adds `mu [set 4] = 0`. `StrictTail.atom` is `GramAtom.real_atom`; the compression and series lemmas of `StrictTail` stay over Stdlib `R` | `dyadicScale` and the single-measure part of `windowOfCompression` (`GramWindow.lean`) | `powR`, `powRrM`, `powR_mulrn`, `archi_boundP`, `lra` and `nra` of MathComp `algebra/arithmetic_tactic.v` | S, proved | - |
| M3 open-set bound | weak convergence of probability measures on the reals, and `liminf mu_n G >= mu G` for open `G` | `AllOrders.open_bound` (`GramMeanWindow.lean`), which applies Mathlib `ProbabilityMeasure.le_liminf_measure_open_of_tendsto` | bounded continuous cutoffs from below (`urysohn_ext_itv` or piecewise-linear maps), monotone convergence | L | - |
| M4 window passage | the window bound of a weak limit from open-interval bounds on the approximating laws | `windowOfCompression` (`GramWindow.lean`) | M3 to carry the bounds to the closed intervals of the limit, then `window_of_intervals` | S | M2, M3 |
| M5 strict tail passage | weak convergence and mass zero at four give convergence of the mass above four | `Window.strictTailLimit` (`GramWindow.lean`) | M3 and its closed-set form by complement | M | M1, M3 |
| M6 moment representation | `Represents m mu` (every moment integrable, the k-th equal to `m k`) and the factorial law | `Represents` (`GramPassage.lean`), `FactorialLaw` (`GramDeterminacy.lean`) | integrals of `x ^+ k`, `integrable` | M | - |
| M7 uniqueness | two laws with the same factorially bounded moments agree | `FactorialLaw.determinate`, `Represents.unique` | the real Taylor route below, through linearity and monotonicity of the integral, then uniqueness of a law from its cosine and sine transforms; the library has no such transform | L (hypothesis) | M6 |
| M8 existence | a probability law with moments `moments k` | `AllOrders.unique_law` (existence through the product coupling and `AllOrders.empirical_limit`) | tightness and a selection theorem, or a solution of the moment problem; the library has neither | XL | M3, M6, M9 |
| M9 tower and sampling law | the empirical eigenvalue law of the unit-operand Gram operator, the uniform sphere law and the trace-moment limits | `gramLimit`, `TraceLimits`, `limitMoments` (`GramPassage.lean`), `AllOrders.walk_limit`, `AllOrders.target_limit` (`GramAllOrders.lean`), `gaussDir_law` | eigenvalues through `algebra/spectral.v` over the complex closure; the sphere law as the normalized Gaussian vector, a product of `normal_prob` | XL | M6 |
| M10 limiting window | `window limitingLaw` | `gauss_window_law` through `gauss_coupled` and the dilation, frequency-block, count-bridge, interlacing and mean-window modules | M4 and finite-dimensional compression estimates | XL | M4, M8, M9 |
| M11 assembly | the limiting law exists, is unique, satisfies the window bound and has mass zero at four | `AllOrders.unique_law`, `gauss_window_law`, `gauss_tail` | M1 applied to M10 | S | M1, M7, M8, M10 |

M1 needs monotonicity alone: the window around four holds the point four for
every radius, so no continuity from above enters, and the measure may be
infinite. Its hypothesis `window mu` is stated with `\bar R` values and
`powR`, the Rocq reading of Lean `Window` (`Measure.real` and
`Real.rpow`); for a finite measure the two agree.

### M7 without complex analysis

The Lean proof extends the characteristic function to a strip. Real integrals
suffice. Let `mu` have mass one on the nonnegative reals and moments at most
`n!` (`FactorialLaw`), and for each `k` put
`c_k(t) = int x^k cos(t x) d mu` and `s_k(t) = int x^k sin(t x) d mu`.

1. At `t = 0` the family is the moment sequence: `c_k(0) = m_k` and
   `s_k(0) = 0`.
2. The Taylor polynomials of `cos(t x + h x)` and `sin(t x + h x)` of degree
   below `m` in `h x` write `c_k(t + h)` and `s_k(t + h)` as sums over `j < m`
   of `h^j / j!` times plus or minus `c_(k+j)(t)` or `s_(k+j)(t)`. The error is at
   most `|h|^m m_(k+m) / m! <= |h|^m (k + m)! / m!`, which tends to 0 with
   `m` for `|h| < 1` and fixed `k`.
3. Two laws whose whole families agree at `t` therefore agree at every
   `t + h` with `|h| < 1`. From `t = 0`, steps of 1/2 reach every real `t`.
4. The case `k = 0` gives equal cosine and sine transforms, and the uniqueness
   theorem of Lévy gives equal laws.

Steps 1 to 3 need no derivative of an integral and no complex integral. Status:
an argument on paper; no Rocq source states it. Falsifier: a step that needs a
bound the moments do not give. Step 4 is the open library gap.

The Isabelle proof of the central limit theorem sizes the missing theory: about
170 lines for the Lévy inversion theorem, 74 for uniqueness, and 127 for the
Helly selection theorem that M8 needs, with two corollaries of 102 and 18
lines (Avigad, Hölzl and Serafin, arXiv:1405.7012v4, page 37). Those counts are
Isabelle lines over a library with characteristic functions, so they bound the
Rocq effort from below.

The next cheapest steps are M3, M5 and M4, which give the Rocq passage from
weak convergence to the strict tail and the window, conditional on the bounds
Lean proves. M7 to M10 need library
theory that mathcomp-analysis lacks; M11 closes the Rocq half only after all
of them.

## Compilation and the hosted gate

`rocq/analysis` stays outside the hosted Rocq set. The switch that
`ci/install_rocq.sh` builds lacks mathcomp-analysis; adding it changes the
opam export under `rocq/open/opam`, which keys the switch cache of both Rocq
workflows, so the next hosted run rebuilds the switch (about 21 minutes
measured before the library, plus the library: 23 minutes at 8 jobs for
1.19.0 in the write-rocq-proofs library notes) and compiles every source. The
tree moves into the hosted set when a claim or headline result cites one of
its theorems: the export gains `rocq-mathcomp-analysis` as a root, the tree
gains a `_RocqProject` with the warning options and a ledger comparison in
`ci/check_rocq.sh`, and the warnings below keep the import attribute or
gain `causes.tsv` rows, as the owner decides.

Each import of mathcomp-analysis prints warnings of the library's own
notations, coercion paths and internal files: `notation-overridden`,
`ambiguous-paths` and `notation-incompatible-prefix` (default set), and
`deprecated-transitive-library-file` and `warn-transitive-library-file`
(printed under `-w all`). A `#[warnings=...]` attribute disables those
five for the import command alone, so every proof compiles under
`-w all,+default` with no printed warning. Admitting the five names to
`ci/rocq-warnings/causes.tsv` in place of the attribute is the owner's
decision.

The kernel check of `GramAtom` and `GramWindow` reports 96 axioms
(`rocq/analysis/kernel-assumptions.txt`): the primitive integer, float and
string axioms of Corelib, and three of mathcomp-classical `boolp`.
`functional_extensionality_dep` and `constructive_indefinite_description`
restate Stdlib axioms that the `rocq/open` ledger already lists;
`propositional_extensionality` is new to the repository.
