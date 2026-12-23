# PR 382 review record: GramGap coupled doubling, orientation tables and collision

Readers: agy Neon low (neon-report.md, exit 0); opencode/subq-savant-1.4-free (savant/, exit 0).

| Finding | Disposition | Evidence |
|---|---|---|
| Neon 1: 128-mask check untied to the spectral theorems | boundary, disclosed in-file | The theorems claim no such link; the Local module doc now says the tables are a model that no theorem ties to the tower signs or the block operators. The native tie is checked finitely by gororoba-quantum scripts/gram_clifford.py (check_partition against cd_sign through D = 64). |
| Neon 2: Mode docstring says "real" over a generic ordered ring R | survives, fixed | Docstring reads "over R". |
| Savant 1: localCheck never reads line 167 | survives as a coverage fact, documented; no theorem changes | A Python port of line/old/dbl/channels/row/localCheck reads lines {0,1,3,4,5,6} only. Each channel term is s(i,w) s(i xor u,w) with i, i xor u different from u = 1, so s(u, i xor j) (line 167) never enters. The lemma does not need that line; the 128 masks give 64 distinct tables. Collision values at mask 64 equal those at mask 68 (-48, 1680); mask 4 changes them (zeroSum 1 false, cubeTrace 1 = 144), so line 356 carries the collision. Both docstrings say so. |
| Savant 2: Lean line 1 7 = 2 vs Rocq default 6 | refuted as a defect | Unreachable: old passes the smallest and middle labels of a Fano line, and with smallest 1 the middle is 2, 4 or 6. |
| Savant 3: decide +kernel without size and cost; unmeasured maxHeartbeats | survives, fixed | Scratch replay on Lean 4.35.0 (workstation): orientationCases about 4 thousand heartbeats, collision about 17 thousand, both passing without maxRecDepth and at default maxHeartbeats; a planted cubeTrace 8 = 1681 is rejected. The options are removed and the docstrings state size and cost. |

Rocq change of that round is comment-only.

## NVIDIA reader (nemotron-3.5-super-vl, no file access) on 1dac45f06

| Point | Disposition | Evidence |
|---|---|---|
| (a) the tie to the native operator lives in an external script | refuted | The PR body's "Boundary for reviewers" states the local check and operator theorem are separate and no end-to-end native claim is made; no theorem claims the tie. |
| (b) 128 masks give 64 distinct tables | survives as wording, fixed | PR body now states the 64 distinct tables and the unread line. |
| (c) Rocq change comment-only means Rocq proves nothing | refuted | "Comment-only" describes the round's diff; GramGap.v holds the full proofs (orientation_cases by vm_compute, Qed). |
| (d) mask 68 values equal mask 64 values | survives as wording, fixed | PR body names line 356 as the carrier. |

Module build at 1dac45f06 on the workstation: lake build --wfail passes (4.5 s), #print axioms of both tables: propext, Classical.choice, Quot.sound.

## grok read of the resolved head (1dac45f06)

| Finding | Disposition | Evidence |
|---|---|---|
| grok 1: spectralBounds mixed branch drops hd, so the D-2 bound is not established in Lean | refuted | `cases ... with | mixed _ hb ...` names explicit fields only; `_` binds hd, which stays in the local context as an inaccessible hypothesis, and grind reads local hypotheses. The module builds with --wfail (workstation, 4.5 s) and has no sorry; the counterexample d = 4, m = 3 violates hd : d = 2m+2. |
| grok on Savant 1: the evidence sentence is wrong (localCheck calls channels with t = 8, 9 and 1, and first label 1) | survives, fixed | Traced port (50 terms): the signs read come from lines 123, 145, 246, 257, 347, 356 only; line 167 is never read. Docstring now states that. |
| grok: neither text states the mask-4 witness | survives, fixed | Port: masks 0 and 4 give zeroSum 1 false, cubeTrace 1 = 144; masks 64 and 68 give -48 and 1680. Lean docstring and Rocq comment carry it. A first draft said mask 4 reverses line 356; the check showed bit 2 is line 167, and the text was corrected before commit. |
| grok: Neon 1, Neon 2, Savant 2, Savant 3, claims 5 and 6 stand | agreed | - |

## Advisor (last reviewer)

| Item | Disposition | Evidence |
|---|---|---|
| Rest grok 1 refutation on the build | done | #print axioms at c380699c2: spectralBounds, energyBounds, universal, orientationCases, collision depend on propext, Classical.choice, Quot.sound only |
| Mask values are port-only | survives, fixed | PR body names the evidence class for the trace and the mask 0, 4, 64 values |
| Checks on c380699c2 | green | quick, build, main-gate, spelling success; rocq-changed reported no conclusion |

## Hosted Codex round (c380699c2)

| Finding | Disposition | Evidence |
|---|---|---|
| Codex 1 (P1): definitions held by both provers land without a comparison under ci/ | survives, fixed in 8f87b54e7 | ci/compare_gramgap.sh compares Local.dbl, Local.channels, Local.localCheck, Local.zeroSum and Local.cubeTrace with dbl, pair, local_check, zero_sum and trace_cube on all 128 masks: 32768 doubled signs, 98304 channel pairs, 128 local checks and 16 values of each sum, 131,232 values in all, agree; a Rocq dbl with an unnegated cross-copy branch is rejected; the agreed rows must carry the proved values. Erratum: the commit message of 8f87b54e7 states 131,616, a miscount of the same run. |

## Advisor on the post-Codex head

Sound. The reader offer is unaffected; the comparison runs on demand like the other cross-prover comparisons.
