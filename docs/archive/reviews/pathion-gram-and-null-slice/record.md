# Real Gram equality and integer slice certificates

The T3 review at `dcccec3f3` examines the quartic coefficient identity, the two equality components, the integer slice theorem and the two Rees pivots. Codex returned a signed-factor check, two comparison defects and an integer-lattice counterexample. Neon reached its seven-minute review deadline without a report. The later source revisions below carry targeted verification.

| Finding | Evidence and disposition |
|---|---|
| The quartic proof at the reviewed commit uses a signed-coordinate matrix. | `05a354984` identifies each entry with recursive real multiplication. The two theorems `RecursiveGram.recursive_unit_maximum` and `RecursiveGram.recursive_unit_frames` use the recursive inner product. Rocq 9.3 default recursive kernel replay accepts their dependency tree in 159.83 s. Their theorem-level assumption reports name `ClassicalDedekindReals.sig_forall_dec` and `FunctionalExtensionality.functional_extensionality_dep`; the tree-wide ledger `rocq/quantum/kernel-assumptions.txt` also lists `sig_not_dec` and `classic`, which those two reports omit. |
| The two frame signs need a convention check to use the published maximal-annihilator classification. | `7733d4054` proves the rotation by the adjoined unit and its opposite for pure pairs at every level. The default recursive kernel replay takes 55.09 s. Specializing to octonion halves gives the two signs in Biss, Dugger and Isaksen, Corollary 14.7. The identification of annihilator dimension invokes that published result. |
| The integer frame reconstruction contains a factor of t. | At x = 2e_1 and t = 2, the integer kernel contains e_2 + e_25. Every integer column combination has even coordinate at index 2. The compiled theorem `A5NullSliceLattice.integer_columns_do_not_span` gives the kernel condition and the obstruction together. The four columns span the rational kernel at each nonzero integral cone point. `kernel_frame_multiple` keeps the factor t over the integers. |
| The original null-slice comparison takes the number of axes from its input. | `c2afd0841` fixes the six axes, dimension and clock at the comparison boundary. The one-axis fixture fails. The complete reference matches thirteen 32 by 32 matrices and rejects the changed edge. |
| The original Rees comparison accepts an empty proof object with a recent timestamp. | `f4e11ec47` checks the six theorem names, rebuilds the seven source modules and imports a fresh comparison certificate against the supplied dependency digests. The complete comparison matches 1,350 entries. The calibration rejects an empty object and an object with the wrong library name and a valid same-name object compiled from different source. |
| The signed leading Pfaffians use the Gaussian coefficient relation. | The coefficient comparison matches the two matrices before imposing i^2 = -1. The Pfaffian factors use that quotient. The independent determinant and adjugate comparison for the Schur specialization stays open. |

The new Rees module passes the default nonrecursive kernel check. Both recursive Rees attempts ended at their time limits. `A5NullSliceLattice.v` compiles; its standalone checker reached a nonrecursive context summary, and the recursive attempt ended at its time limit without a verdict.

## Round at `81e7da926`

The T3 round reads the head `81e7da926` against `origin/main` after the merge of main and the claims binding. Codex (`gpt-6.2-sol`, high) and Neon (`gemini-4-neon-high`) read one brief; both pass claims 1 to 6 as proved in source and re-derive the witnesses, the lattice obstruction and the two signed Pfaffian factors by hand.

| Finding | Reader | Disposition |
|---|---|---|
| The claims row lists the identification of `sigma 5` with `cd_core.cd_sign` and the README witness as open, though `cd_sign_source_returns_sigma` proves the first for the pinned source and `unit_maximizers` covers the second. | both | Fixed: the row cites `PathionFrames.unit_maximizers`, `RecursiveGram.recursive_unit_maximum` and `cd_sign_source_returns_sigma`, shows by hand instantiation at u = e_1/2, v = e_2/2 that e_1 + e_10 + e_18 - e_25, halved, lies on the branch w = v, y = -u, and leaves open one composed theorem and the byte binding of `cd_core.py` at `d2b6905fb`, which the generator check performs outside the kernel. The row stays `partial`. |
| The README tally omits the move of A5-612, A5-613 and A5-614 from owed to partial. | Codex | Fixed: the tally reads 431 rocq owed and 14 rocq partial, the counts of the ledger. |
| The lattice theorem's checker mode stays implicit. | both | Fixed: the paragraph above records the compile and the missing recursive verdict. |
| The record predates the tower, operator, rotation and lattice modules and the claims commit. | Neon | Fixed: this section. |
| The digest `8e75b3f0...` of the source line stays unverified. | both | Refuted: line 18 of the four-block README at `d2b6905fb`, without its newline, hashes to the listed digest (`sha256sum`, measured 2026-12-11), the input `digest()` hashes. |
| Shell and Markdown carry subscript digits, a superscript two and a Unicode minus. | Neon | Fixed: `ci/compare_rees_matrices.sh` and this record are ASCII. |
| The assumption sentence names one decision principle. | Neon | Fixed: the sentence names both reported axioms and the two tree-wide entries the reports omit. |
| The comparators embed no self-test of their calibration fixtures and `compare_null_slice.py` prints no producer digest. | Neon | Boundary: the calibration runs are retained beside the comparators' first round above; an embedded self-test and a producer digest change scripts that run only on a proof host. |
| The recursive replays of `E8ReesPfaffian.v` and `A5NullSliceLattice.v` lack a verdict. | Neon | Boundary: recorded above; the full Rocq gate on `main` rechecks both modules. |
| The specialization of the rotation theorem to k = 3 stays in prose. | Neon | Boundary: the published classification enters through that sentence, as the second row of the first table states. |
| The warning allowance may hold a pair HEAD no longer needs. | Codex | Boundary: the ratchet compares sets of (source, warning name); the full build log decides it. |

Both readers propose that 344 |x|^4 - tr((L_x^T L_x)^2) has a sum-of-squares certificate at d = 64, blocked by index XOR under the sign characters. The quantum moment record already gives 344 as attained and 456 as a spectral bound; a nonzero integer vector above 344 refutes the bound, and exact infeasibility of the blocked coefficient system refutes this certificate form.
