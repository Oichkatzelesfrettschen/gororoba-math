# Quartet spectra and the strict Gram tail

The T3 review examines the [proof changes](https://github.com/Oichkatzelesfrettschen/gororoba-math/commit/9b7d201071d22ad1ea2a8c8fe447a3fc95d2c524)
in Lean and Rocq. The independent readers receive a static copy of the
diff. The acting review precedes reconciliation. Sonnet high covers
the unavailable Neon seat. Go Muse and Vibe GLM Flash return reports.
Grok high reaches six minutes with an opening sentence and gives
no verdict. The Go catalog lists no free GLM route.

## Scope and findings

- **Ordered spectra.** The acting review, Sonnet and Muse identify the
  missing link to an actual family. Both languages now state the base
  case, ordering, nonnegativity, compulsory one, trace and compression
  inputs. At level one, (2,1.5,0.5,0) satisfies the first prefix and
  trace but violates the second prefix in the absence of a compulsory
  one. The Lean singleton family checks simultaneous satisfiability.
  Operator realization and the classification by annihilator remain open.
- **Deficit.** Vibe proposes using the gap at k. Its proposed
  counterexample takes the prefix of x to be 10 and that of b to be
  zero, violating majorization. Expanding the next deficit gives the
  previous slack plus twice the decrease of x times the gap at k+1.
  Both kernels accept that step. The Rocq proof drops a redundant
  positivity input here and retains it in the final inequality.
- **Compilation.** Sonnet questions the real import. The pinned Mathlib
  exports Basic.Real.Basic and deprecates Data.Real.Basic. Vibe questions
  polynomial normalization of the square sum and the scalar compression
  inequality. The builds and kernel checks pass both steps. Rocq lists
  the row tables before the strict tail. Its warning inventory records
  two existing library import warnings on each new file.
- **Character decomposition.** Muse and Sonnet identify the generic
  character and projection hypotheses. Zero labels and equal labels
  fall outside the high-bit rule. The independent Rocq check of the
  imported sign recursion reports the generic sign theorem closed under
  the global context. The scalar compression estimate concerns dilation
  probabilities. The prefix compression premise concerns nested subspaces.
- **Limit.** The Lean factorial-law result proves uniqueness for any
  measure satisfying its inputs. It does not construct a limit or verify
  those inputs for the tower. Gaussian integration by parts uses an
  unnormalized density against Lebesgue measure. A second Gaussian
  weight would change the identity. The matrix derivative remains open.
- **Cutoff and series.** Sonnet and Muse flag the missing interval
  bridge. The revised Lean theorem uses r = 2⁻ⁿ, singular radius r³/2
  and Gram radius r³. It derives zero atom from the scalar dilation and
  interval transfer estimates. The latter remain hypotheses. Both
  systems now prove absolute convergence from two error bounds. The
  approximation has the normalization 1−Aₙ/π. Deriving those bounds
  from the sine integral and the rational moment recurrence remains open.

## Reconciliation checks

Commit 78fca7ba7 adds the model, scalar atom implication, absolute
convergence and explicit hypotheses. It also supplies two matrix
lemmas and a binary character instance in response to the bridge
findings. The projected trace has weights between zero and one and
total weight at most the size of the selected set. Subtracting the
cutoff on both sides proves the Ky Fan inequality, including ties.
The block trace lemma uses a covering projection and bounds the two
diagonal contributions without assuming the off-diagonal blocks vanish.
Constructing the covering projection from the coordinate images and
bounding their dimensions remain separate steps. Binary characters
multiply under addition. A single differing bit gives the translation
that cancels the cross term.

Lean 4.35 builds each changed module with `lake build --wfail` and
replays each separately with `lake env leanchecker`. The original
headline axiom queries report propext, Classical.choice and Quot.sound.
Rocq 9.3 runs `rocq compile -w all,+default` on the changed sources and
`rocq check -silent -o GramPrefix GramStrict GramPhase` on the revised
objects. The latter reports functional extensionality, two Dedekind
real decisions and classical logic. The full local gates run separately.

## Shared brief

Review gororoba-math 9b7d201071d22ad1ea2a8c8fe447a3fc95d2c524, the complete change.diff in this directory. Static read only. Read this one file. Do not edit, use network, execute code or delegate. Return a report directly in under 50 lines. Name file, definition, severity, evidence, falsifier and repair for each defect. State untested conditions.
The kernel builds support the following claims. Test every statement against its type. Attack weak controls, missing hypotheses, proof gaps and accidental axioms. Quartet lists start at dimension 8 times 2^n. Given the displayed compression and trace inputs the prefix induction yields majorization and the exact square bound with equality on the target prefix. Check all indices and normalization. Test the generic sign recursion, character cancellation, projection identity, factorial-law determinacy, Gaussian scalar integration by parts, compression arithmetic and convergence implications. Try endpoint, unsorted and degenerate examples. The full operator family, Gaussian matrix limit and kernel approximation estimates remain outside the claim. Separate a missing bridge from a defect in a claimed implication. Check Lean and Rocq agreement and inventory changes.
