# Localization of Gaussian ideal membership (PR 187): local review

The owner chose the reviewers on 2026-12-04: codex daybreak-blue high, agy Neon medium and grok, on one brief and
one fixed head. The Advisor read last.

| Report | Head read | Mode |
|---|---|---|
| [codex](codex.md) | 83b94cdc | review; loaded the sources under Rocq 9.3.0 without writing objects |
| [grok](grok.md) | 83b94cdc | review; compiled copies and ran `rocq check` on them |
| [agy Neon medium](agy-gemini-4-neon-medium.md) | 83b94cdc | review; compiled a scratch copy |

| Finding | Reviewer | Disposition |
|---|---|---|
| The `deprecated-transitive-library-file-since-Stdlib-9.0` row of the warning list is removable by importing `ZArith.BinInt PeanoNat` | codex | refuted: with that import the compile of `QiLocalization.v` still prints the warning beside the other two (Rocq 9.3.0, compute workstation, measured side by side); Neon measured the same |
| The header paragraph on `iso_lift_column_1` no longer says which part is prose | Neon, grok | fixed in 0325ab340: the generator states that Rocq proves the membership and the evaluation identity, and that the local ring, the division by the cleared factor and the membership there are prose |
| No instance shows that the hypothesis v u0 = 1 holds in a ring with 1 <> 0 | codex, grok, Neon | fixed in 0325ab340: `iso_lift_column_1_mod5` instantiates the theorem over F_5 with i = 2, s = 0, v = 1; closed under the global context |
| No lemma evaluates `gscale`, which the target uses | Neon, grok | fixed in 0325ab340: `geval_gscale` |
| Hosted Codex (8fcb0a276), P1: a statement quantified over commutative rings is proved in Lean, and a claim with a Rocq certificate carries both artifacts joined by an instance bridge | hosted Codex | fixed in e950c05e7: `Ideal.map_mem_span_image_of_mem_span_insert` in `lean/GororobaMath/RingTheory/UnitSpecialization.lean` is the general theorem, and the comment of `localize` names it and the values substituted for its parameters |
| Leibniz equality on R excludes setoid rings such as fraction pairs | Neon | boundary: stated as residual risk; an instance over the local ring needs canonical forms or a setoid version |
| That `iso_U0` and the local generators do not involve v is checked by the generator, not proved in Rocq | Neon | boundary: the F_5 instance shows the hypothesis is satisfiable; a Rocq lemma on the support of the data is not added |
| `gvar n k` with k >= n is the constant 1 | grok | boundary: `geval_gvar` and `localize` require k < n |
| The `Lia` import of the column serves one goal | Neon | boundary: no warning depends on it |
| `localize` fits columns 2 to 17 and the span identities; independence is a quotient-rank statement and needs its own theorem | all three | recorded: the plan of the remaining work |

Validation at 0325ab340 on the compute workstation, Rocq 9.3.0, a clean worktree: `sh ci/check_rocq.sh --changed
--base origin/main` exits 0 (mode=full, open=383 quantum=91 delegation=4, 513 s, every warning pair allowed);
`sh ci/check_quantum_sources.sh` exits 0 (10 generators checked, 11 perturbed copies rejected). The regenerated
column compiles in 21.5 s and 1.38 GB with three `Print Assumptions` reports closed under the global context.
