# Gram tail approximation

The T3 round covers proof terms and exact arithmetic at
869cd39ddad2b34841c8b0efb26b418453d95885. Sonnet high replaces the
unavailable Neon route. Each external reader receives the same public diff.
The acting review reconciles the findings directly.

## Brief

Read change.diff only, gororoba-math 869cd39ddad2b34841c8b0efb26b418453d95885. Static read only. Do not edit, use network, execute code or delegate. In under 35 lines give locator, severity, evidence, falsifier and repair for each finding. State untested conditions. Attack each claim against its type, weak controls, missing hypotheses and logical gaps. Lean derives absence of an atom at four given Window on the Gram law, and an absolute series for the mass above four assuming a factorial law, Window and a scalar tapered sine estimate. Test the threshold, exponent, integrability, constants and factorial indices. Rocq evaluates the integrated finite paired polynomial from linearity on even polynomials and moment data. Check the expectation assumptions and the inclusive index. The two kernels compare with a pinned Python reference on point masses at singular values 0,2,3 at scale one. Test mutation detection and file boundaries. The full operator, limiting window, actual moments and scalar kernel estimate remain outside the claim.

## Findings

| Reader | Finding | Verdict and evidence |
|---|---|---|
| Codex | The threshold convention matters at equality. | The positive half at zero makes the two half signs sum to one at four. The complementary indicator excludes equality. Window.noAtom separately uses shrinking closed windows. |
| Codex | Integrated error needs finite expectations. | The kernel estimate bounds the smoothed function. The factorial law bounds the paired Taylor remainder. The layer integral gives 48 and the two residual errors fit the constant 50. |
| Sonnet F1, F6 and Muse 5 | The scalar calculation lacks the integral against a law. | Added pairExpansion, readout and partialMass_eq. Lean integrates the even powers using finite moments and almost sure nonnegativity. Rocq evaluate holds for every functional with the stated laws, including zero. A concrete probability interpretation in Rocq remains open. |
| Sonnet F2, F5 and Muse 8 | Scale one hides errors in the exponent. Three values underdetermine a degree-seven polynomial. | Check eight distinct squared inputs against the pinned source. Separately check two terms at scale two and singular value three by the direct integral 4 − 8(125 − 1)/72. The second scale tests the provers independently of the eight-term reference. |
| Sonnet F3 and Muse 3, 4 | The hypotheses need an instance. | The zero point mass satisfies FactorialLaw and Window. The law for the tower and the universal scalar estimate remain open. GramStrict.strictSeries supplies the summation theorem. |
| Sonnet F4 and Muse 9 | The mutation tests the expected fraction. | The same single case passes before mutation. A positive exit and the prover-specific arithmetic diagnostic must accompany rejection. The test covers one numerator change. Source mutations and arbitrary diagnostics remain untested. The project gates check the inventories separately. |
| Muse 1, 2 | The FTC arguments and the final inequality might fail elaboration. | Refuted by both kernel replays. The Rocq primitive takes endpoint proofs. Lean accepts the constant on the left of the addition. |
| Muse 6 | Taylor indices and constants agree. | Retain the lower bound eight and the relation between order and scale. |
| Muse 7 | The reference inherits Python builtins. | Restrict the namespace to required names and check containment and SHA-256 before parsing the single function. The digest identifies trusted code. |
| Vibe GLM 1, 4, 5, 8 | Positivity, measurability, imports and the temporary load path might fail. | The pinned builds, kernel replays and isolated comparison refute these compile failures. |
| Vibe GLM 2, 3 | Scalar input and convergence rule need checking. | KernelEstimate stays explicit. GramStrict.strictSeries combines the two inequalities by the triangle inequality and sums geometric differences. |
| Vibe GLM 6, 7 | Diagnostic strings depend on tool versions. Missing checkout raises a key error. | Keep the diagnostic checks to reject unrelated errors. Added a missing or empty checkout guard and expanded the finite comparison. |

## Replay

Run in lean/ with Lean 4.35.0.

```sh
lake build --wfail GororobaMath.CayleyDickson.GramApproximation
lake env leanchecker GororobaMath.CayleyDickson.GramApproximation
```

Run with Rocq 9.3 in a directory containing the tracked GramTaper.v.

```sh
rocq compile -w all,+default GramTaper.v
rocq check -silent -o GramTaper
```

The two import warnings match the warning inventory. The real proofs use
classical logic, the two Dedekind real decisions and functional extensionality.
Lean uses propositional extensionality, choice and quotient soundness.

Run `python3 -B ci/compare_gram_taper.py` at the repository root with
GOROROBA_QUANTUM pointing to the reference checkout. The finite checks leave
general cross-prover correspondence open.
