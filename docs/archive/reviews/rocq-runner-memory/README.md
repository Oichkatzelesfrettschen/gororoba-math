# Structural Rocq proofs that cut compile memory (PRs 190 and 191): local review

The owner chose the reviewers on 2026-12-05: codex daybreak-blue high, then agy Neon medium as red team, on one
brief covering both pull requests at fixed heads (190 at 7167b73c2, 191 at d3f3c3c13). The Advisor read last.
Neither reviewer compiled; codex could not read the pull-request bodies (the GitHub API was unreachable from its
sandbox), so the measured values were read from the commit bodies.

| Report | Heads read | Mode |
|---|---|---|
| [codex](codex.md) | 7167b73c2, d3f3c3c13 | review; integer probes of the sign bridge and of half-sedenion identities |
| [agy Neon medium](agy-gemini-4-neon-medium.md) | 7167b73c2, d3f3c3c13 | red team; source reading and random integer probes |

| Finding | Reviewer | Disposition |
|---|---|---|
| `sed_sign_fused` equates only `sign_to_R` of the recurrence sign with the table entry; `sign_to_R` sends every integer other than 1 to -1, so -2 in place of -1 passes | codex | fixed in 30bc6797c (PR 191): `sed_sign_fused_Z` proves the integer equality on the 256 cells and `sed_sign_unit` that every entry is 1 or -1; the real form follows from both. C010 proves the integer equality itself rather than importing `C1463_CliffordMatrixBasis.sed_sign_agrees_with_C1467`, since that module brings the Clifford matrix development into the import closure of C010 and the 256-cell check takes under 1.4 s (no sentence of the check appears among the ten slowest of the profile) |
| The header of C010 still says `sed_mul_basis` unfolds `sed_mul` to real coordinates | Neon | fixed in 30bc6797c |
| PR 190 exports helpers; `oct_mul_zero_left` repeats a name of `CDNegLemmas` and `C1542_MorHaStabilityArb`, and the two alternative laws repeat `oct_left_alt_gen` and `oct_right_alt_gen` | codex, Neon | fixed in c2666d23b: the six octonion identities and the two witness products are `Local`; the four doubling lemmas stay exported |
| PR 191 attributes the remaining time to two `forallb` evaluations without naming them; four such proofs exist | codex, Neon | measured with `TIMING=1` at 30bc6797c: `adj_idx_symmetric` 8.3 s in the tactic and 8.2 s at `Qed`, `adjacent_same_boxkite` 4.2 s and 4.2 s, together 25 of 51.7 s; no other sentence exceeds 3.2 s; the body names them |
| The three `vm_compute; reflexivity` proofs are rechecked at `Qed` without the virtual machine | Neon | refuted by the same profile: each `Qed` takes the time of its tactic (8.2 s against 8.3 s), as a replay of the virtual-machine cast does |
| `zd_graph_regular` and `boxkite_conn_check_true` recompute `zd_edges` inside the quantified function | Neon | boundary: those sentences take under 1.9 s each in the profile |
| PR 191 lacks the full gate with kernel check and the claims-ledger check | Neon | run on 30bc6797c before the merge (see the validation line) |
| The measured times have no retained logs in the repository | codex | boundary: the pull-request bodies carry the commands and values; the logs stay on the compute workstation |
| The proof commits carry no evidence sentence (AGENTS.md, "Give the body of a commit that changes a proof one sentence of evidence") | Advisor | boundary: c2666d23b and 30bc6797c repeat the omission; history is not rewritten, and the compile times and gate exits stand in the bodies and in the validation line below |
| Further reuse: `C910_octonion_right_alt_basis` by `oct_right_alt_gen`; `basis_product_table` of `SedenionSignConventionBridge`; `basis_units_alternate` of C582; `Brown1972ChapterVII` theorem 7.19 (iii) by `oct_mul_fused_basis_xor`; `C912_rotation_composition` by quaternion associativity and the conjugate antimorphism; `CDFusedBilinear.sed_mul_fused_basis_xor` by the pair lemmas; `brown1972_lemma_6_10_ii_octonion` | codex, Neon | recorded; C582, C912 and Brown1972ChapterVII are cited by sha256 in gororoba-open and keep their bytes |
| Conjectures: right alternativity, norm multiplicativity and the inverse properties for (a, 0) and (0, b) follow from the pair lemmas; the Moufang laws fail for both (integer counterexamples) | codex, Neon | recorded, not run in Rocq |

Validation on the compute workstation, Rocq 9.3.0: `SedenionNonAlternative.v` at c2666d23b compiles in 10.8 s at
0.78 GB; `C010_ZDGraphComponents.v` at 30bc6797c in 51.7 s at 0.79 GB. At 30bc6797c, on a clean detached worktree,
`ROCQ_JOBS=4 ROCQ_CHECK_VM=1 sh ci/check_rocq.sh` exits 0 in 1221 s (its largest process, 13.88 GB, is the unchanged
`SedenionNonAlternative.v` of that branch, which PR 190 replaces), and `python3 -I ci/check_claims_ledger.py` exits 0
with 1468 rows.
