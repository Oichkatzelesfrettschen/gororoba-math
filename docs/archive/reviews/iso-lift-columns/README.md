# Iso lift columns 2 to 17 in their own tree (PR 189): local review

The owner chose the reviewers on 2026-12-05: codex daybreak-blue high, then agy Neon medium as red team, on one
brief and one fixed head (99741b215). The Advisor read last. Neither reviewer compiled: the brief kept every Rocq run
off the review host, so the measured values of the pull request were read as claims.

| Report | Head read | Mode |
|---|---|---|
| [codex](codex.md) | 99741b215 | review; read the hosted rocq-changed log; byte accounting of the column files |
| [agy Neon medium](agy-gemini-4-neon-medium.md) | 99741b215 | red team; pin check against gororoba-quantum 4cb6ab02f; term statistics of the certificate |

| Finding | Reviewer | Disposition |
|---|---|---|
| `statements_closed` counts the closed lines of all modules together, so a 4 + 2 skew passes | codex, Neon | fixed in b3b7ae1f1: the count runs per output block of each module (its `ROCQ compile` line under `--output-sync=target`), a closed line outside every listed block fails, and two calibrations run (3 in every block passes; 4 then 2 fails) |
| `--write` truncates a tracked module that has a second hard link outside the checkout | codex | fixed in b3b7ae1f1: `tracked_tree` refuses a file with `st_nlink > 1`, as `k2_cofactor_certificate.py` does; the drift step calibrates the refusal with a link to the first module |
| `context_is_closed` has no calibration; `sed '1d'` in the empty-log calibration has no effect | Neon | fixed in b3b7ae1f1: the reader accepts the planted module's full summary and rejects the summary without its type-in-type line and an empty log; `sed '1d'` is removed |
| The two kernel modes have separate concurrency groups, so two red runs can each create an issue; the lookup reads the first 200 open issues | codex | fixed in b3b7ae1f1 and c107c7135: the report jobs share one group per ref, and the lookup lists up to 1000 open issues directly (a search-index query, tried in b3b7ae1f1, can miss an issue the other job created seconds before; Advisor) |
| The hosted install leaves the transitive mpmath unpinned | Neon | fixed in c107c7135: `mpmath==1.3.0`; sympy 1.14.0 declares `mpmath<1.4,>=1.1.0`, and the pin 1.4.1 of c7fdfafd1 failed a pip dry run with ResolutionImpossible (Advisor) |
| The docstring of `check_indices` still names an unpinned column file | Neon | fixed in b3b7ae1f1 |
| The pull-request body says the 150 s compile prediction held within a 410 s gate run, which does not isolate the compile phase | codex | fixed in the body: the prediction is reported as unresolved by the retained measurements, with the per-module times (19.5 to 40.5 s) beside it |
| The 48 closed lines cover three of the five declarations a module; `iso_lift_column_N_mutant_rejected` and `iso_scalars_N` have no `Print Assumptions` | Neon | boundary: the claim names the three reported statements; `rocq check -norec` kernel-checks every declaration of each object against the 26-line ledger |
| `iso_u0_origin` and `iso_gens_length` moved to `IsoLiftData.v`, imported and not exported by `IsoLiftColumn1.v` | Neon | boundary: no source, record or claims row of gororoba-math, gororoba-quantum or gororoba-open names either lemma outside the generator and the two review records that read them |
| Commit 99741b215 carries no evidence sentence (AGENTS.md, "Give the body of a commit that changes a proof one sentence of evidence") | Neon | boundary: history is not rewritten; the evidence is in the body and `rocq/iso-lift-columns/README.md`; the later commits of this pull request change no proof |
| The claims row of A5-731 names column 1 only | Neon | boundary: the tree sits outside the project-listed trees, as `rocq/k2-instances` does |
| Conjectures: `s4 = s7 = s8 = 0` pre-reduction would drop about 49 percent of the cofactor bytes; every cofactor term is purely real or purely imaginary (0 of 206,616 mixed); 53 of 1,139 generators occur; a shared monomial dictionary (35,601 distinct of 206,616) saves about 19 percent; exact shared cofactors save under 1 KB | Neon, codex | recorded, not run; the counts are the reviewers' own computations |

Validation at b3b7ae1f1 on the compute workstation, a clean detached worktree, gororoba-quantum at 4cb6ab02f, Rocq
9.3.0: `ROCQ_JOBS=4 ROCQ_CHECK_VM=1 sh ci/check_iso_lift_columns.sh` exits 0 in 443 s with a largest process of
2.02 GB, and every calibration of the readers fires; `sh ci/check_quantum_sources.sh` exits 0.
