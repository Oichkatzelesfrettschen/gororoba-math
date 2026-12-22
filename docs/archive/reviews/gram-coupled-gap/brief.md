# Adversarial read: gororoba-math PR 382 (GramGap: coupled doubling step and eigenvalue bounds)

Read the workspace guide first: the workspace AGENTS.md (if your sandbox refuses it, say so and continue). Change no file, start no job or build, spawn no subagent. Read only: rg, cat, git log, git diff. The host takes no proof builds; reason from the source and cite file:line.

Target: the diff at the pull-request diff (head fcca6081d on origin/main), checked out in a local worktree
lean/GororobaMath/CayleyDickson/GramGap.lean, rocq/quantum/GramGap.v, rocq/quantum/_RocqProject, lean/GororobaMath.lean, ci/rocq-warnings/allowed.tsv.

## Claims, each with its falsifier

1. For the recursive blocks of the coupled doubling step, every eigenvalue of the mixed block satisfies 1 <= |lambda| <= D-3, and of the complete diagonal block |lambda| <= D-2, in both Lean (homogeneous eigen-equations over an ordered commutative ring) and Rocq (real eigenvectors, division). Falsifier: a hypothesis that makes the statement vacuous (an unsatisfiable or trivially true premise), a case the proof skips (the singleton or central label), or a statement in Lean and Rocq that differ in content.
2. Both provers check all 128 quaternion-line orientation choices on normalized local labels. Falsifier: a label normalization that collapses distinct cases, a check that covers fewer than 128 tables, or a decision procedure whose result is not tied to the theorem used.
3. The summation hypothesis (orthogonal eigen-coordinates over finite lists) is a premise the proof needs, and it is stated, not assumed silently. Falsifier: a use of the hypothesis that is circular (it restates the conclusion), or a statement that relies on it but does not list it.
4. At orientation mask 68 the D=16 labels 1 and 8 have identical zero sum channels and cubed-difference traces -48 and 1680. Falsifier: a definition of the traces that differs between Lean and Rocq, or a hard-coded value with no computation behind it.
5. The trusted base is unchanged: no sorry, admit, axiom, native_decide, Admitted, or bypass flag; the two allowed.tsv rows register warnings caused elsewhere. Falsifier: any such construct, or an allowed.tsv row that hides a warning this change causes.
6. The PR claims no end-to-end native Frobenius result; nothing in the statements reaches the native signed XOR operator. Falsifier: a docstring, theorem name or statement that claims more than the block result.

## Attack order

Each theorem statement against claims 1-3; each decide or computation against claim 2 and 4; rg for the constructs of claim 5; docstrings against claim 6.

## Report

Findings only, each with file:line, the claim it breaks and the evidence. Under 700 words.


## Brief for the resolved head

First read ~/Projects/gororoba-workspace/AGENTS.md (the workspace guide), then gororoba-math's AGENTS.md ("Proof hygiene").

You are a later reader of gororoba-math PR 382 at the resolved head 1dac45f065a01c20f8c85316a5513396992da7f0. Two readers already read the earlier head fcca6081d; their findings and the dispositions are below, verbatim. Read the resolved head, check each disposition against the source, and look for what both readers missed. Change no file, start no job, spawn no subagent. Report findings as: file:line, claim broken, evidence; then the dispositions you dispute, with the evidence.

## Original brief

# Adversarial read: gororoba-math PR 382 (GramGap: coupled doubling step and eigenvalue bounds)

Read the workspace guide first: the workspace AGENTS.md (if your sandbox refuses it, say so and continue). Change no file, start no job or build, spawn no subagent. Read only: rg, cat, git log, git diff. The host takes no proof builds; reason from the source and cite file:line.

Target: the diff at the pull-request diff (head fcca6081d on origin/main), checked out in a local worktree
lean/GororobaMath/CayleyDickson/GramGap.lean, rocq/quantum/GramGap.v, rocq/quantum/_RocqProject, lean/GororobaMath.lean, ci/rocq-warnings/allowed.tsv.

## Claims, each with its falsifier

1. For the recursive blocks of the coupled doubling step, every eigenvalue of the mixed block satisfies 1 <= |lambda| <= D-3, and of the complete diagonal block |lambda| <= D-2, in both Lean (homogeneous eigen-equations over an ordered commutative ring) and Rocq (real eigenvectors, division). Falsifier: a hypothesis that makes the statement vacuous (an unsatisfiable or trivially true premise), a case the proof skips (the singleton or central label), or a statement in Lean and Rocq that differ in content.
2. Both provers check all 128 quaternion-line orientation choices on normalized local labels. Falsifier: a label normalization that collapses distinct cases, a check that covers fewer than 128 tables, or a decision procedure whose result is not tied to the theorem used.
3. The summation hypothesis (orthogonal eigen-coordinates over finite lists) is a premise the proof needs, and it is stated, not assumed silently. Falsifier: a use of the hypothesis that is circular (it restates the conclusion), or a statement that relies on it but does not list it.
4. At orientation mask 68 the D=16 labels 1 and 8 have identical zero sum channels and cubed-difference traces -48 and 1680. Falsifier: a definition of the traces that differs between Lean and Rocq, or a hard-coded value with no computation behind it.
5. The trusted base is unchanged: no sorry, admit, axiom, native_decide, Admitted, or bypass flag; the two allowed.tsv rows register warnings caused elsewhere. Falsifier: any such construct, or an allowed.tsv row that hides a warning this change causes.
6. The PR claims no end-to-end native Frobenius result; nothing in the statements reaches the native signed XOR operator. Falsifier: a docstring, theorem name or statement that claims more than the block result.

## Attack order

Each theorem statement against claims 1-3; each decide or computation against claim 2 and 4; rg for the constructs of claim 5; docstrings against claim 6.

## Report

Findings only, each with file:line, the claim it breaks and the evidence. Under 700 words.


## Dispositions after the pair read

# PR 382 pair reconciliation (head fcca6081d to 1dac45f06)

Readers: agy Neon low (neon-report.md, exit 0); opencode/subq-savant-1.4-free (savant/, exit 0).

| Finding | Disposition | Evidence |
|---|---|---|
| Neon 1: 128-mask check untied to the spectral theorems | boundary, disclosed in-file | The theorems claim no such link; the Local module doc now says the tables are a model that no theorem ties to the tower signs or the block operators. The native tie is checked finitely by gororoba-quantum scripts/gram_clifford.py (check_partition against cd_sign through D = 64). |
| Neon 2: Mode docstring says "real" over a generic ordered ring R | survives, fixed | Docstring reads "over R". |
| Savant 1: localCheck never reads line 167 | survives as a coverage fact, documented; no theorem changes | A Python port of line/old/dbl/channels/row/localCheck reads lines {0,1,3,4,5,6} only. Each channel term is s(i,w) s(i xor u,w) with i, i xor u different from u = 1, so s(u, i xor j) (line 167) never enters. The lemma does not need that line; the 128 masks give 64 distinct tables. Collision values at mask 64 equal those at mask 68 (-48, 1680); mask 4 changes them (zeroSum 1 false, cubeTrace 1 = 144), so line 356 carries the collision. Both docstrings say so. |
| Savant 2: Lean line 1 7 = 2 vs Rocq default 6 | refuted as a defect | Unreachable: old passes the smallest and middle labels of a Fano line, and with smallest 1 the middle is 2, 4 or 6. |
| Savant 3: decide +kernel without size and cost; unmeasured maxHeartbeats | survives, fixed | Scratch replay on Lean 4.35.0 (workstation): orientationCases about 4 thousand heartbeats, collision about 17 thousand, both passing without maxRecDepth and at default maxHeartbeats; a planted cubeTrace 8 = 1681 is rejected. The options are removed and the docstrings state size and cost. |

Module build of 1dac45f06 on the workstation: see gg-build.log (pending at the time of writing). Rocq change is comment-only.
