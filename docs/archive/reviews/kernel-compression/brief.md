# Brief: gororoba-math PR 369, a Rocq certificate that kernel compression forgets the e16 twist

Read first: the workspace AGENTS.md, then gororoba-math/AGENTS.md ("Proof hygiene", "Statements and proofs") and gororoba-math/ci/claims/README.md. Work read-only: change no file except your report; never commit, push, stash or start a cloud resource; spawn no subagents. You may run git and read files. Rocq and the gororoba-quantum Python environment are not installed on this host, so judge by reading the source. Keep the review under 20 minutes.

Material: the current worktree, branch rocq/kernel-compression. Read it through `git diff origin/main...HEAD`. New files: ci/quantum-sources/kernel_compression_certificate.py (generator) and rocq/quantum/A5KernelCompression.v (its rendering). The generator reads a gororoba-quantum checkout: scripts/cd_lift_frames.py, scripts/a5_twist_invariants.py, docs/evidence/a5-kernel-bundles/kernel_frames.py, docs/evidence/cd-lift-frames/README.md and record.json; a copy of that repository sits beside this checkout for reading. The sign is TowerSign.sign of rocq/quantum/CdTowerBasisBridge.v.

## Claims under review (each is a claim, not a fact; justify or falsify it)

1. For each sign, the vm_compute theorems (projector symmetric, idempotent with factor 4, trace 64 for 4P, annihilated by left_mult x, rank witness of a 16 x 16 minor) imply that P is the orthogonal projector onto the kernel of y -> x y. Status: compiled with Rocq 9.3 on the compute workstation, make exit 0. Falsifier: a gap in that implication, for example a rank witness that bounds the wrong rank or a minor of the wrong matrix.
2. twisted_left q c i is c L^Q_(e_i) of a5_twist_invariants.left_operator: column j equals c ((e_i e_j + e_j e_i)/2 + Q (e_i e_j - e_j e_i)/2), with Q on the 31 pure units, and the four tw_ definitions are the twists of cd_lift_frames.twist_matrix scaled by c. Status: the generator compares its Python port with left_operator on all entries for all four twists, and its TowerSign port with cd_core.cd_sign on all 32 x 32 pairs (exit 0). Falsifier: a difference between the Rocq text and the Python port (index offset, the t = 0 branch, argument order of sgn), which the Python check would not catch.
3. SV, compressed_J, unit_full and full_J compute the S, V and J of docs/evidence/cd-lift-frames/README.md ("Compression on actual atlas frames") and of a5_twist_invariants.unit_invariants, with the scaling 16 c undone correctly. Falsifier: a power of the scale or a normalization constant that differs; a value that matches record.json by accident.
4. The theorems state finding A5-758 as the claims ledger words it, and the done criterion of the work row: three charts per sign, compressed operators of I and I + E16,16 equal with J = 9/2048, full values 0 and 10841/5000; the row's move to proved and its proof list are right. Falsifier: a statement weaker than the row or the header.
5. The generator's --check is not vacuous, and the drift calibration of ci/check_quantum_sources.sh covers the new source. Falsifier: a check that passes when a table is wrong.

## Questions to answer

- Does the header comment of A5KernelCompression.v overstate what the kernel checks (the chart pivots' identity with transition_atlas.py is checked outside the kernel)?
- Does any theorem hold for a reason other than the one its name gives?
- Conjecture where nothing is posited: a fiber or twist where compression does separate scalar from non-scalar twists, with its falsifier and cheapest test.
- Defects: code, claims and records, with file:line.

Report ranked by consequence, every claim tied to a file:line, a command with its output, or a theorem name, each marked proved, computed, measured or hypothesis. Print it as your answer, under 120 lines.
