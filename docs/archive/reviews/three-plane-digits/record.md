# Review record: three-plane INT8 digit arithmetic

Change: `lean/GororobaMath/Algebra/ThreePlaneDigits.lean` (the arithmetic of `DeviceArithmetic3.mm` of
gororoba-quantum `gororoba_quantum/modular_echelon_gpu.py` at 91cf42d42), `ci/compare_three_plane.{sh,py}` and its
listing in `docs/statements-and-proofs.md`. Tier T3 (a proof).

Readers on one brief (seven claims), head 4dc8af8ec:
- agy gemini-4-neon-low: claims 1, 2, 3, 6 and 7 held; 4 and 5 partially falsified; three findings.
- opencode nemotron-3.5-lightning-free (auto-free): every claim held; no defect.

Dispositions:
1. agy: `chunk_fold` models only mode 0 of `mm` (first chunk stores, later chunks add); modes 1 and 2 and an
   empty inner dimension were unstated, and the GPU batched echelon calls mode 1. Survives: `chunkStep`,
   `laterMode` and `mmEntry` model the loop of `mm` on one output entry (including k = 0 and the mode 0 to
   mode 2 switch), and `mmEntry_eq` proves that every mode stores, subtracts or adds the residue of the sum of the
   chunk products from any residue, through `fold_add` and `fold_sub`. The zero padding of `_mm_chunk` to
   multiples of 32, 16 and 16 stays unformalized and is named in the pull request's residual risk.
2. agy: `combineSteps` omitted the C intermediates `ss - hh` and `x * 128`, and `update_int32` covered only
   the outputs of the mode updates. Survives: both intermediates are in the list (17 entries) and
   `update_int32` also states the difference and the sum that each update branches on.
3. agy: a missing numpy exited 1 and an unset `GOROROBA_QUANTUM` exited 1 under bash, against the documented 2.
   Survives: the script checks both and exits 2; tested on the VM with an interpreter without site-packages and
   with the variable unset (both exit 2).
4. agy, conjecture: the accumulator bound leaves room to k = 66572 (127^2 · 66572 = 1,073,739,788 < 2^30 <
   127^2 · 66573). Boundary: true by arithmetic; the device's chunk size `KMAX3` stays 65536.
5. agy, conjecture: the largest combine intermediate is h · W14 ≤ 32512 · 16384, below the 32512^2 the proof
   uses. Boundary: true, since W14 = 16384 mod p ≤ 16384; the looser bound still proves INT32.
6. agy, conjecture: for radix B and digit bound B - 1, every residue fits exactly when p ≤ 2B(B - 1) + 1 (32513
   at B = 128). Open as a hypothesis; a radix-generic `int8_iff` would prove it.
7. agy: the INT32 hypotheses of `combine_int32` and `0 ≤ r` of `residue_int16` are unused. Boundary: the
   recombination reduces every accumulator first, so the statement holds without them; the hypotheses record
   the device's types.
8. opencode, conjecture: the largest combine intermediate is (p - 1)^2. Refuted: the largest product is h · W14
   with W14 ≤ 16384 (item 5). Its radix formula r^2 · 2^16 / 128 is refuted by item 6 at r = 128.

Further readers: the owner chose none (2026-12-21), on head 0ef575e8b.

Acceptance on a clean checkout at 30ba74501 (GCP c2d-standard-16 spot VM, Lean 4.35.0): `lake build --wfail
GororobaMath` exit 0; the axiom audit of the module, 169 declarations, 0 outside the allow list;
`leanchecker --fresh GororobaMath.Algebra.ThreePlaneDigits` exit 0 in 1607 s; `ci/compare_three_plane.sh` against
gororoba-quantum 91cf42d42 exit 0 (65,266 residues agree, the mutant differs on 255).

Advisor (last reader, head 3189021b9): the model and proofs hold; four record items.
- The repository rule asks a comparison for each definition that mirrors another repository's code, and only the
  digit split had one. Fixed: `ci/compare_three_plane_device.sh` compares `mmEntry` (and through it `combine`,
  `subUpdate`, `addUpdate`, `chunkStep` and `laterMode`) with `DeviceArithmetic3.mm` on a CUDA device. On the
  compute workstation (RTX 4090 Laptop) at 0f8133d48 it agreed on 1,440 entries of 240 cases against gororoba-quantum
  91cf42d42 and against its main at 6a1c8ebbf (exit 0 both, 40 s), the x * 129 mutant differed on 1,016 entries, and a
  Python without the packages exited 2.
- The acceptance ran at 30ba74501; `git diff --quiet 30ba74501 HEAD -- lean` exits 0 at the final head, so the
  accepted Lean bytes are those of the final head.
- `mmEntry_eq` and `update_int32` assume an initial entry in [0, p), which `mm` does not check; named in the pull
  request's residual risk.
- The brief stays in the ignored `local/` directory with its absolute paths; this record carries its seven claims'
  outcomes.

## Hosted Codex round

One round on e6af1076f (requested after a rerun of the quick-workflow build, whose first attempt hit the
75-minute job limit at 1 h 15 min and whose rerun passed in 66 minutes). One finding:

1. P2, `ci/compare_three_plane_device.sh`: the Lean side summed plain products into `mmEntry`, so
   `ThreePlane.combine` never ran and a wrong Lean recombination could not change the output. Survives.
   Fixed in 4d5f38368: each chunk also accumulates HH, LL and SS over the `split` digits and recombines them through
   `combine`; the comparison requires that path to equal the device and requires a x * 129 Lean recombination to
   differ. `docs/statements-and-proofs.md` no longer says `mmEntry` reaches `combine`. Measured on the workstation
   RTX 4090 Laptop at 4d5f38368: exit 0 against gororoba-quantum 91cf42d42 (162 s) and main 6a1c8ebbf, 1440 entries
   agree on both paths, the kernel mutant differs on 1016 entries and the Lean mutant on 1016.

## Changes after the hosted round

- `ci/claims/ledger.tsv` places the exactness claim of the gororoba-quantum
  evidence README (line 10, read at 7f4667d69) as `partial`: the product is
  proved, and the zero padding of a chunk and the elimination against FLINT
  stay measured.
- The `build` job of `quick.yml` stops at 100 minutes. Successful runs of
  2026-12-21 took 66 to 72 minutes, and the first run of this pull request
  stopped at 75 with five of 9506 jobs left.
- One agy pass (gemini-4-neon-low) read `e6af1076f..e98d93718` and reported
  four of five claims as holding and two findings, both fixed:
  - `mmEntry` reduces each chunk again, so a `combine` without its last
    reduction passed the device comparison. Each recombined value is now
    required to lie in [0, p), and a recombination without that reduction must
    leave the range on at least one entry.
  - The header of the script named one mutant of the two; it names all three
    controls now.
- The comparison with these controls ran on the workstation GPU against
  gororoba-quantum 91cf42d42 and 6a1c8ebbf, exit 0 on both: 1440 entries of
  240 cases agree on both Lean paths, each x * 129 mutant differs on 1016, and
  the unreduced recombination leaves [0, p) on 1012.
- The Advisor read the range check last and found that it closes the masking
  finding, that the 1012 rejections show the control can fail, and that
  `docs/statements-and-proofs.md` lacked the third control; the sentence now
  states it.
