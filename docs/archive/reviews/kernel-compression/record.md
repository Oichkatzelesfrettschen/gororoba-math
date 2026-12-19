# Review record: Rocq certificate that kernel compression at w = e1 + i e2 forgets the e16 twist

Pull request 369, branch `rocq/kernel-compression`. Tier T3 (`rocq/` and the claims ledger), read by `workspace/review_tier.py` of gororoba-infrastructure.

The readers follow the owner's ruling of 2026-12-18: codex is out of usage until 2026-12-21, so this round has no codex reader and no hosted `@Codex review` round. `agy` on gemini-4-neon-low and the free `opencode/subq-savant-1.4-free` reader read one brief (`brief.md` beside this file), and the Advisor reviews last. Both readers started on 345b30d15. The worktree moved under both reads, to de9ef2ffb (a final newline) and to 1a4aaf17a (the proof list and the source count), so their line numbers mix those heads. Neither reader could run Rocq or the gororoba-quantum Python environment. Savant had no shell and could not read gororoba-quantum. agy ran `python3 ci/check_claims_ledger.py` on its host, outside the read-only brief's intent; the run wrote nothing.

| Claim | agy | Savant | Disposition |
|---|---|---|---|
| 1. P is the orthogonal projector onto the kernel of left_mult x | holds by reading | holds; the implication is a paper argument | holds; the header states the argument (3cffb10da) |
| 2. twisted_left and the four twists equal the Python reference | holds | holds; the left_operator check covers e1 and e2 only | holds; the docstring names the e1 and e2 range (3cffb10da) |
| 3. SV, compressed_J and full_J undo the scaling | holds | holds; the full invariant is checked against record.json only | --check now compares full_J with `a5_twist_invariants.invariant` (3cffb10da) |
| 4. The theorems state A5-758 and its proof list is right | the proof list omits the projector, Gram-inverse and e16 checks | the row could be read as universal | proof list completed (1a4aaf17a) |
| 5. --check is not vacuous and the drift calibration covers the source | holds | holds | holds; `ci/check_quantum_sources.sh` rejects the perturbed copy |

## Findings and dispositions

1. agy 1, the incomplete proof list: fixed in 1a4aaf17a. The list now names 40 declarations, the projector characterization, the rank witness, the three chart checks per sign, the blind compression, both compressed J values and the two full values.
2. agy 2 and Savant 5, the generated-source count in `AGENTS.md`: fixed in 1a4aaf17a. The older count in `README.md` ("eight sources") predates this change and stays as found.
3. agy 3, the cd_core input calibration omits the new generator. Boundary: that calibration links `gororoba_quantum` and `docs/` into its scratch checkout, and the new generator imports `scripts/` as well, as six other generators outside `input_pairs` do. The output-side perturbation covers the rendering.
4. Savant 1, the full invariant against `a5_twist_invariants`: fixed in 3cffb10da.
5. Savant 2, the row reads universal. Refuted: the statement copies source row A5-758 of gororoba-quantum, and "fails to separate definite scalar from non-scalar twists" is witnessed by the pair I and I + E16,16. The 2I value 9/8 separates two scalar twists from each other, which the row does not claim.
6. Savant 3, the header ascribed the 4P checks to P without the rank argument: fixed in 3cffb10da.
7. Savant 4, the header said the generator checks the pivots against the atlas: fixed in 3cffb10da. The generator takes the pivots from `transition_atlas.py` through `cd_lift_frames.pivots_for`.
8. Savant 6, `rank_sixteen` proves rank at least 16: renamed `rank_at_least_sixteen` in 3cffb10da.
9. Savant 7, the docstring index range: fixed in 3cffb10da.
10. Savant 8, the compressed J of I is missing from the proof list: fixed in 1a4aaf17a.
11. Savant 9, the certificate states no cost: fixed in 3cffb10da and 7e2513f4d (measured below).
13. Hosted quick and build, a missing final newline (ruff W292) and a 171-column header line (E501): fixed in de9ef2ffb and 7e2513f4d.
12. Savant 10, plus and minus give equal values: kept as an open observation. Both rows of `record.json` agree, and no theorem relates the two fixtures.

## Conjectures

- agy: on the same fiber, compression separates I from I + E(k,k) wherever P e_k is nonzero. Measured as an exploratory run on the compute workstation after agy's report, with the generator's own functions on the plus projector: compression is blind exactly for k in {8, 16, 24} and separates every other k from 1 to 31. The blind set is the set of nonzero units with diagonal entry (4P)_kk = 0, so these are the units P sends to zero. A Rocq statement stays open.
- Savant: at a W8 fiber whose kernel projector does not kill e16, compression separates I from I + E16,16 (hypothesis). Falsifier: equal compressed operators there. Cheapest test: one comparison on that fiber's projector.

## Measured

On the compute workstation, with Rocq 9.3 and gororoba-quantum cc45aa6a1, on the final source (sha256 fb4299296a1c24db…, head 7e2513f4d):

- `kernel_compression_certificate.py --write` and `--check` both exit 0.
- Pinned ruff 0.14.11 `check` and `format --check` pass.
- `make A5KernelCompression.vo` exits 0 in 2.8 s, with the two allowed Require-line warnings.
- `rocq check -silent -o -bytecode-compiler yes` exits 0 in 17.8 s and reports no axioms.
- The lazy `rocq check -silent -o` exits 0 in 142 s. It ran on an earlier render whose proof text is the same; that render differs only in the header comment.
- No axioms, type-in-type, unsafe fixpoint or assumed positivity appear in either check.
- On head 9879b4202, `sh ci/check_quantum_sources.sh` exits 0, rejecting 13 perturbed copies, and `python3 ci/check_claims_ledger.py` reads 1542 rows.
- None of the edited tracked files is pinned by digest in gororoba-quantum or gororoba-open.
