# Exact Q(i) cofactor checker and column 1 of the Iso lift certificate (PR 174): local review

The owner chose the reviewers on 2026-12-03: codex daybreak-blue high, grok and agy Hydrogen high as reviewers;
opencode glm and agy Neon medium (in place of the absent agy Flash) as red teams. All read 18de2b3d8, on one brief
that listed the scaling measurements of that commit. The Advisor read last.

Reports: [codex](codex.md), [grok](grok.md), [agy Hydrogen high](agy-gemini-4-hydrogen-high.md),
[opencode glm](opencode-glm-5.3.md), [agy Neon medium](agy-gemini-4-neon-medium.md).

No reviewer found a defect in `qcheck`, its soundness lemma, the column-1 literals or the mutant. All five agree
that the ideal of the theorem is proper (evaluate at s = 0, v = -1/64) and that the statement is the cleared global
membership, with the localization left as prose.

| Finding | Reviewer | Disposition |
|---|---|---|
| The render path copied u0 and J_g from unit.txt without the retained checker's `frame_problems` and `unit_problems`, so the header's "rebuilds u0 and J_g" overstated the binding | all five | fixed in b6dc4fbf7: both run before a render and refuse it; a scratch copy with a changed u0 and an updated pin is refused with "the exported u0 differs from the recomputed one" |
| `--out` could truncate a tracked file through a hard link placed outside the checkout | codex, grok, Hydrogen, Neon | fixed in b6dc4fbf7: exclusive creation; an existing path exits 2 |
| AJ and AP indices of an unpinned column were used unchecked (an index 0 wraps) | Neon | fixed in b6dc4fbf7: `check_indices` through `require_keys` |
| Nothing excluded a zero target polynomial | opencode | fixed in b6dc4fbf7: a zero target is refused |
| "Every input is pinned": check_column.py imports the unpinned gororoba_quantum/parallel.py | codex, grok, Hydrogen, Neon | fixed in the docstring and the rendered header (887159c08, b4b2f0186): the five certificate data files are pinned; the render path calls no function of parallel.py |
| `iso_JG` "is J0 in another order" against the four polynomials of map-im-qi.sing | grok, Hydrogen | fixed in the header: `iso_JG` is the generating set that unit.txt exports, and its ideal equals that of the script's four polynomials by the CW and CJ check now on the render path. Hydrogen's "strictly contains over Z[i]" concerns integrality of CW, which the Q(i) statement does not use |
| The span estimate of 303 to 310 s applies the column rate; the measured large-identity rate gives 389 to 466 s, more with the small-identity overhead | all five | fixed in the pull-request text: the figure is a lower model; no file changes |
| `in_ideal_qi` carries no well-formedness condition on the cofactors | Hydrogen, Neon | boundary: `qcheck_in_ideal` is sound without it; a localization theorem that needs it adds it there |
| The mutant refutes the rendered cofactors for the negated target, not membership of that target | Hydrogen, Neon, opencode | boundary: stated as a checker control; non-membership is not claimed |
| The frames C, F, FH are bound through the pinned script bytes and the exact identity, not by their own digests | opencode | boundary: the frames are assignments inside the pinned map-im-qi.sing |
| `vm_compute` puts the bytecode machine on the compile path | codex, grok, Hydrogen | boundary: the nightly `rocq check` without the bytecode compiler re-reduces in the kernel |
| The localization bridge, the ledger row of the certificate (still owed) and the AGENTS.md list of generated sources | all | boundary: outside this change; the guide is an instruction file and waits for the owner |
| Columns 2 to 17: one file per column over a shared data module (codex) or one file with seventeen lemmas (grok) | codex, grok | recorded for the scaling change; not decided here |

Validation at cbf6e4f57 on the compute workstation (Rocq 9.3.0): `ci/check_quantum_sources.sh` exits 0 (10
generators checked, 11 perturbed copies rejected); the re-rendered module compiles with `-w all,+default` and is
closed under the global context; its diff against 18de2b3d8 is header comment lines only.
