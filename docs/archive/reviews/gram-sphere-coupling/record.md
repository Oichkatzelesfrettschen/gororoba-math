# Gaussian coupling witness review

The T3 review covers the Gaussian coupling witness of `CoupledCompression`
on branch `algebra/gram-coupled-compression` (pull request 358): the
modules GramPolar, GramFrequencyBlocks, GramCountBridge, GramRadius and
GramSphereCoupling. `codex` on gpt-6.2-sol at high effort and `agy` on
`gemini-4-neon-high` read one brief against cc50c4fa0 (base 0c9764268).
Both runs were read-only; `git status` was clean after them. Commit
995f45047 then applied the surviving findings: it moved `cellEquiv`, added
`row_map_law` to GramNormal and used it in GramResponse, and added
`gauss_window_law` and `sphere_tail_limit`. No local reader saw that
commit; the hosted Codex round is its first outside read.

## Claims

Both readers grade claims 1 to 5 of the brief proved against the source:
the sphere law of the Gaussian direction, the frequency-block window with
N = 2^(h+2) (2^k - 1), the deterministic level bridge with defect
2 / 2^k, the radius limit, and the witness with its two corollaries. Both
check the witness for vacuity: `gaussDir` and the radius sit outside the
quantifier over n, rho and delta; N j = 2 * 2^j is the full dilation
dimension; the zero majorant below level n + 2 fills a finite prefix that
the eventual bounds ignore. `codex` adds a nonvacuity control at
n = 1, rho = 1/128, delta = 1/64.

## Findings and disposition

| Reader | Finding | Disposition |
|---|---|---|
| codex | `gauss_window` docstring names a half-width around the edge, while the set lies in the square-root coordinate | survives; fixed in 995f45047 |
| codex | the pull-request body credits the `build` job with the kernel replay, which `ci/check.sh --build` skips | survives; the body now names the `lean` push run for the replay |
| codex, agy | the bodies of ca3f8c761 and cc50c4fa0 carry no evidence sentence, and three body lines of 87899d444 run to 73 and 74 columns | boundary: the commits are pushed, and a rewrite needs a force push, which the guides forbid; 995f45047 carries the evidence sentence, and the pull-request body holds the build, audit and replay results |
| codex | `mixingEquiv` docstring calls the forward map its inverse | survives; fixed in 995f45047 |
| codex | the count-bridge introduction omits sigma != 0; the `level_bridge` docstring omits the normalization by 2 * 2^j | survives; both fixed in 995f45047 |
| codex, agy | the `drawOf` docstring holds a section sign in place of backticks | survives; fixed in 995f45047 |
| codex | `drawOf` repeats the relabeling of `cellEquiv`; `draw_law` composes through `.symm.symm` | survives; `drawOf` is now defined through `cellEquiv` in GramCountBridge, and `draw_law` types the curry map directly |
| codex, agy | the row-rotation measure preservation repeats the proof inside `pair_law` | survives; `row_map_law` in GramNormal now serves `pair_law` and `rowDraw_law` |
| agy | the five files declare in `GramLimit` under `CayleyDickson/`, where the layout rule asks for the subject's namespace | boundary: the rule holds, and the existing `Gram*` modules of that directory already declare in `GramLimit` or `GramLimit.High` (GramDilation.lean, GramResponse.lean, GramNormal.lean); the new modules follow them, and a move of the family is its own change |
| agy | the module docstring of GramSphereCoupling omits `gauss_window`; `gauss_tail` uses the phrase "no atom" | survives; both fixed in 995f45047 |
| agy | docs/gram-limit.md still states that the finite Gaussian compression estimate is open in Lean | survives; the paragraph now names the coupled form and keeps `MeanCompression` open |
| agy | unused bindings `hpow` and `h1` in `frequency_window`, a redundant `.trans rfl` in GramPolar, a double blank line, and `noncomputable section` left open in GramPolar and GramRadius | survives; all fixed in 995f45047 |
| agy | `sum_elim_ofLp'` repeats `sum_elim_ofLp` of GramDilation | boundary: the GramDilation lemma is private, so reuse needs a change of its visibility in a merged module |
| codex, agy | `dil`, `liftLin` and `finrank_gram_le_dil` repeat the eigenspace correspondence that GramDilation proves for the retained dilation; a general form would serve both | boundary: a generalization of the merged `eigenspaceDilationEquiv`, kept as follow-up work |
| agy | `empirical_tail` of GramPairTail needs only a `Window` bound, which `gauss_window` gives | survives; `gauss_window_law` and `sphere_tail_limit` in 995f45047 state the window and the almost sure strict tail limit for every coupling of uniform unit vectors |
| agy | `radius_tendsto` uses only the marginals of `gaussLaw`; `hρ : 0 < ρ` of `level_bridge` relaxes to `0 ≤ ρ` | boundary: the witness needs neither generality |
| codex | a sign conjugation by diag(I, -I) pairs the two sign intervals and halves the interlacing work | boundary: an alternative proof route with the same constant |
| codex, agy | Mathlib routes for `count_le_of_eigenspace` (`Multiset.le_iff_count`), `hermitian_count`, `draw_law` and the Gaussian density of GramPolar (`stdGaussian_map`), each marked hypothesis by its reader | boundary: no reader verified a Mathlib v4.35.0 statement that replaces a lemma, and the local proofs build, audit and replay |

## Further readers

The offer of further readers (the pair alone, `opencode`, `grok` at
high) went through the question tool and received no answer; further
readers are `not run`, and the choice stays open with the owner.

## Conjectures recorded as hypotheses

- Finite-level window (both readers): `level_bridge_eq`, `frequency_window`
  and Chebyshev on `radius_sq_error` give an expected window mass of
  O(r^(2/3) + 2^(-j/4)) at fixed level j; a sub-Gaussian chi-square bound
  would sharpen the second term. Falsifier: a level and radius where the
  expectation exceeds the bound. Cheapest test: the Chebyshev version from
  the three named results.
- Radial fluctuations (codex): the radius deviation reaches
  sqrt(log j / 2^j) infinitely often and no faster. Falsifier: reversed
  summability of the chi-square moderate deviations.
- Exponent at the edge (agy): positive limiting mass above 4.3933
  (`tail_of_six_limits`) puts four inside the support, so a bounded
  density there would give window mass of order r, and 2/3 would come from
  the proof's balance alone. Falsifier: eigenvalue histograms at levels 7
  to 10 with a singularity at four.

## Evidence

- `lake build --wfail` of GramSphereCoupling, GramRemainder and
  GramResponse at 995f45047: exit 0, 9190 jobs, Lean 4.35.0, Mathlib
  v4.35.0; it rebuilds the eight changed or dependent modules.
- `#audit_axioms` at 995f45047: GramPolar 14, GramFrequencyBlocks 101,
  GramCountBridge 53, GramSphereCoupling 21, GramRadius 12, GramNormal 39,
  GramResponse 30 declarations, 0 outside the allow list.
- `lake env lean --run ../ci/replay_modules.lean M`, one module per call
  at 995f45047: PASS for each of the seven modules.
- `sh ci/check.sh --quick` at cc50c4fa0: exit 0; hosted `quick` run
  50118512894 at cc50c4fa0: success.
