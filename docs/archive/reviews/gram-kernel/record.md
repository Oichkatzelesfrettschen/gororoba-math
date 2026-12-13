# Tapered sine, empirical tightness and singular windows

The T3 review covers a2cb902ecbfb1f828b06338766f8bfd0b12780ec.
The acting review reconciles the static reports. Sonnet high replaces
the unavailable Neon route. Sonnet additionally reports using file size
and directory listing commands to inspect the input.

## Brief

Read only change.diff for gororoba-math a2cb902ecbfb1f828b06338766f8bfd0b12780ec. Static inspection only. Do not execute, use network, delegate or edit. Return locator, severity, evidence, falsifier and repair per defect within 25 lines. Name untested conditions. Attack each claim against the theorem type and inspect the normalization, integrability and swap, derivative endpoints, signed threshold convention, dyadic choice, Portmanteau direction, operator normalization, weak extraction and Rocq arithmetic. Lean removes the scalar estimate from the series given a factorial law and window, proves tightness and subsequences for deterministic unit operands, and derives a window assuming finite open-window bounds and weak convergence. Rocq proves dyadic optimization for cubic radii and the final scalar inequality. The actual finite Gaussian bound, limiting moments, convergence of all operands and complete Rocq parity stay outside the claims.

## Findings

| Reader | Finding | Disposition |
|---|---|---|
| Acting review | The exchange of integrals requires absolute integrability. | The mixture is nonnegative on the quadrant. The row integral of its norm is integrable with value pi/2 after integration over the outer variable. The half-angle formula handles continuity at zero. |
| Acting review | A closed interval cannot use the open-set direction of weak convergence directly. | Enlarge its radius by 17/16. The dyadic estimate costs at most 15.25 times the two-thirds power of the original radius. |
| Sonnet 1, 2 and Muse 5 | The definitions of the window and threshold lie outside the patch. | GramApproximation defines Window by closed intervals and proves Window.noAtom. Its halfSign chooses positive one half at zero. The complementary indicator excludes four. |
| Sonnet 3, 4, 6 | Imports, rewrites, projection normalization and warning classes require replay. | The Lean builds and kernel replays pass. The Rocq import emits the two listed diagnostics with all warnings enabled. |
| Sonnet 5 and Muse 4 | The two window theorems operate at different levels. | Rocq uses the radius cubed and assumes the comparison between closed and enlarged windows. The scalar remainder assumes bounds on the residual integral. Lean proves the integral bounds and the passage through weak convergence. |
| Muse 1, 2, 3 | Subsequence existence leaves the law unidentified. | The claims stay separate. GramTight proves tightness for arbitrary deterministic unit operands. GramWindow assumes finite open-window estimates. GramKernel.momentTail requires a factorial law and window. Neither hypothesis follows from tightness alone. |
| Vibe GLM D1 | The oddness objection uses a taper depending on the sign of y. | GramApproximation.kernel uses 1 - u/t. Only sin (u*y) changes sign. The rescaling uses a positive y. |
| Vibe GLM D2, D3 | The half-angle and division rewrites might fail. | Real.cos_two_mul' gives cos (2*x) = cos x ^ 2 - sin x ^ 2. The pinned kernel accepts both rewrites and the estimate. |
| Vibe GLM D4 | The real decision split and associativity rewrite might fail. | Rocq compiles normalized_tail and checks the object. The division estimate still needs the stated integral hypotheses. |
| DeepSeek 1, 2, 5, 11 | The estimate uses external definitions and the earlier series theorem. | GramApproximation.strictTailSeries supplies the constants. kernelEstimate discharges its scalar premise, including zero. FactorialLaw.finite supplies integrability at every order. The reader attempted a shell call that the tool rejected. |
| DeepSeek 3, 4, 6, 7 | The mean, compression bound and continuity need separate evidence. | The trace identity gives mean one after division by the dimension for unit operands. The eventual bound is assumed for every dyadic choice. Window.strictTailLimit takes convergence explicitly and applies Window.noAtom. Tightness alone gives neither. |
| DeepSeek 8, 9, 10, 12 | Rocq abstracts the normalization and probability bound. The descent and warning entries need replay. | The parameters remain explicit. The successor step tests the previous scale against one, using the larger scale in the negative branch. Both listed warnings occur at the import on replay. |

## Replay

Run in lean/ with Lean 4.35.0.

```sh
for name in GramKernel GramWindow GramTight; do
  lake build --wfail GororobaMath.CayleyDickson.$name
  lake env leanchecker GororobaMath.CayleyDickson.$name
done
```

The axiom reports for kernelEstimate, momentTail, gramOutside, gramTight,
gramSubsequence, dyadicScale, windowOfCompression and Window.strictTailLimit
list only propositional extensionality, choice and quotient soundness.

Run in a clean directory holding the Rocq source with Rocq 9.3.

```sh
rocq compile -w all,+default GramWindow.v
rocq check -silent -o GramWindow
printf 'Require Import GramWindow.\nPrint Assumptions DyadicWindow.window.\nPrint Assumptions DyadicWindow.normalized_tail.\n' | rocq repl -quiet
```

The Rocq assumption reports list standard library real decisions and
functional extensionality. The Gaussian matrix estimate, identification
of the limiting law and full Rocq integral proofs remain open.
