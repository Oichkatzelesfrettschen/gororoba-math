I'll read the workspace guide, the repository guide, and the change under review.

The workspace guide lies outside my readable directories, so I proceed with the repository guide alone. Now I read the change.

Shell is denied here, so I work through the read tools alone. Let me locate the files.

The checker is read. Now the rendered certificate file: header and generator list first, then its last 40 lines.

Now I locate the generator-list and target definitions inside the rendered file.

The certificate file's structure is clear. Now the generator, the gate script, the warning list, and the project file.

The generator is read. Now the gate script, the shared checkout helper, the project file, and the warning list.

Now the warning list, the project file, and the trie/polynomial library the checker rests on.

The project file lists both new sources. Now the four new warning rows for the quantum tree.

The four rows are the two pre-existing transitive-library kinds. Now the trie library the checker inherits, and the polynomial encoding it reads.

The trie semantics are exact: `tget` defaults to 0, `tadd` sums, and `tall 0` forces every entry to be 0 through `Z.mod_0_r`. Now `tinsp` and `tcombo_get`, then `combo` and `const_coef`.

Now the axiom ledger, the registries, and an attempt to read the pinned certificate-side script.

The ledger already carries the certificate's claim as A5-731, status owed. Let me read that row exactly, and try the pinned certificate-side script.

The gororoba-quantum side is outside my readable directories, so `check_column.py` and the frames stay unverifiable here. Back to the rendered file: the constant-term structure of the data, and which generator indices carry cofactors.

Only `iso_U0` and some cofactors carry constant terms; the W and N_H data vanish at the origin, which settles the evaluation argument. Now: does the cofactor list cover the `v u0 - 1` generator?

The cofactor list covers indices 0 through 4, so the `v u0 - 1` generator genuinely participates. Final hygiene check on the two new sources.

# Red-team report: PR 174, rocq-iso-qi-cofactor-pilot at 18de2b3d8

Review conditions: read-only; shell and git denied in this harness, so I read the files directly rather than `git diff origin/main...HEAD`, and I cannot confirm that no other file changed. No Rocq compile, no Python, no network beyond this tree; the gororoba-quantum checkout (check_column.py, frames C/F/FH, column-1.txt) is outside my readable directories, so every value derived from it is not rerun.

## Findings, ranked by consequence

**F1 (highest). The kernel statement is not yet the one the certificate needs, and the gap is real, not stylistic.** A5-731 (`ci/claims/ledger.tsv:1290`) needs `H_1 - sum_k Lm[k,1] PF_(sel k)` in `J0 + m I_W` **in the local ring at the origin**. The theorem proved (`IsoLiftColumn1.v:13626`) is membership of `M den dW^2 dN^2 (H_1 - ...)` in `(J0, v u0 - 1, s_r PF_a)` in the **global** `Z[i][s,v]`. The bridge is argued in prose (`IsoLiftColumn1.v:34-37`) and is sound: every generator vanishes under the homomorphism `Z[i][s,v] -> Q(i)` with `s -> 0, v -> -1/64` (J_g words all nonzero at 3196-3202; `u0(0) = -64` at 3188, proved at 13617-13618; `s_r PF_a(0) = 0` since no W entry has a constant term - only four `(0%N,...)` terms exist in 13,636 lines and none is W or N_H data). So the ideal is proper and the statement is not vacuous. Marked hypothesis (my arithmetic, outside the kernel). The exact missing Rocq statement is in Q1 below.

**F2. Nothing in the PR or in the kernel excludes `iso_target_1 iso_lm_1 = 0`.** If the target were the zero polynomial, the theorem would say `0 in I` and column 1 would be verified of nothing. `iso_scalars_1` (13620-13621) proves only the scalars nonzero, not the target. The mutant does not close this: `qcheck T' cofs gens = false` (13632-13634) with `T' - T = 64 i PF_(1,3,6,9)` is consistent with `T = 0`, because the lemma refutes the rendered cofactor list as a witness for `T'`, not `T'` itself. Evidence against `T = 0` is external and strong: the retained column-1.txt exports 43 cofactors (indices 0-4, 16, 19, ..., 1136) that Singular would not need for a zero difference, and a zero difference would collapse H_1 to `(i/2^19) PF_(1,3,6,9)` exactly, degenerating the whole 17-column certificate. Cheapest test: one line in the generator, `if target(1).is_zero(): raise fail(...)` - it already computes `target(1)` at `iso_qi_column.py:300`.

**F3. Binding hole: the frames are unpinned.** PINS (`iso_qi_column.py:42-48`) covers column-1.txt, unit.txt, check_column.py, map-im-qi.sing, induced-im.json. But `cc.load_all()` rebuilds W, N_H, u0, J_g "from the retained frames C, F and FH" (`iso_qi_column.py:7-8`, and the rendered header 13-14 says so). The pins fix check_column.py's **bytes**, not the frames' bytes. A frame change fails loudly only if it breaks the exact identity against the pinned cofactors (`iso_qi_column.py:293-303`) - a change that preserves that identity would silently re-bind the rendered data. Marked hypothesis on what load_all reads; the mitigating check itself is verified in source. This is the weakest link (Q2).

**F4. The span cost estimate is falsified by its own measurements.** 303-310 s for 4,783,355 products is 63.3-64.8 us/product - exactly the column-1 rate (24.1-24.8 s / 385,404 = 62.5-64.4 us). The same sentence measures large span identities at **1.3 to 1.5 times** the column per-product rate, which gives 4,783,355 x 81.3-96.6 us = **389-463 s**, before the 5.6-22.9x small-identity overheads. The named term: the estimate silently uses the column rate, i.e. a 1.0x multiplier the measurements contradict. Computed from the brief's own numbers; not rerun. The 17-column estimate (542-555 s) is consistent: it implies a mean column of ~498-510k products, inside the measured 385k-688k band, with the observed mild superlinearity (time ratio 1.83 vs product ratio 1.79) inside its width.

**F5. The mutant is sound but narrower than the claim suggests.** The negation is of the first nonzero entry (`k0 = min(lm)`, `iso_qi_column.py:258`, rendered at 309-311), Python requires the mutant identity to fail (`iso_qi_column.py:301-303`), and the kernel lemma refuses it (13632-13634). The rejection reason is exactly the negated entry: `T' - gcombo = 64 i PF_(1,3,6,9) != 0`. Limits: it exercises one **imaginary** sign only (column 1's single entry is imaginary; no real-part mutant exists for this column), and it proves the fixed cofactor list fails, not `T' notin I`. Its real role - calibrating that qcheck's boolean discriminates, killing the "qcheck always true" and "vm_compute cheats" classes - it fulfills.

**F6. Trusted base: the vm_compute caveat.** Both sources are clean of `Admitted`, `admit`, `Axiom`, `Parameter`, `native_compute` (grep, both files). The four new rows (`allowed.tsv:827-828, 851-852`) are the two Require-line transitive kinds already in `causes.tsv:5-6` - the tolerated-name set did not grow, and neither kind can hide a defect in the new code. But all seven decision points discharge by `vm_compute` (`QiCofactorCertificate.v:151,157`; `IsoLiftColumn1.v:13618,13621,13624,13629,13634`): the kernel checks those conversions through the **bytecode VM** (kernel VM casts), and the push-run `rocq check` converts with the same machine under `ROCQ_CHECK_VM=1`; the pure-kernel re-check is nightly-only (repo precedent: 73 s VM against 1,902 s pure). "Checked in the Rocq kernel" is accurate, but the merge-gating verdict trusts the VM until the nightly run lands, within 24 h. Print Assumptions output: not rerun; the operative check is the gate's ledger comparison, and `rocq/quantum/kernel-assumptions.txt` is unchanged (4 axioms, all from Reals-importing modules unrelated to these proofs).

**F7. Checker soundness: proved from source, exact at modulus 0.** `qcheck_sound` (`QiCofactorCertificate.v:108-119`) rests on `tall_sound` (`K2CofactorCertificate.v:103-108`), `tcombo_get` (173-179), `tinsp_get` (`K2CofactorFactored.v:267-269`), and `Z.mod_0_r` (`QiCofactorCertificate.v:106`): `tall 0` forces `tget t k = 0` for **every** k, with `tget` defaulting to 0 on absent keys (`K2CofactorCertificate.v:77-81`) and `tadd` summing (`:83-88`). The trie signs match `gcombo_re`/`gcombo_im` (`QiCofactorCertificate.v:76-92`) term for term. The andb decomposition at 111 matches `&&`'s left associativity. No nonzero modulus reaches any statement (`qcheck`, `:102-103`, hardcodes 0). Marked proved from source; compile status not rerun.

**F8. Faithfulness of the rendering.** The header formula (`IsoLiftColumn1.v:30-32`) matches the code (3227-3231) by homogeneity of `gpf4` (degree 2 in the entries): `iso_target_1 = 2^24 H_1 - 32 i PF_(1,3,6,9)` (checked: `iso_selected_PF 6` resolves through `iso_selected` 3225 and `iso_quadruples[32] = (1,3,6,9)` against the rendered list at 47; the generator's Python uses the same index, `iso_qi_column.py:284`). The generator checks all 17 Lm entries against the retained map (`iso_qi_column.py:245-250`), refuses non-constant lift entries (251-252), requires no datum to involve v (289-291), and re-verifies the identity in exact Python before rendering (293-303). Proved from source.

## Questions

**Q1. The exact localization bridge statement.** Render the substitution `v = 1/u0` with denominators cleared, in 9 variables, and check it with the same `qcheck`:

``
Definition iso9_local_gens : list gpoly :=
  iso_JG9 ++ flat_map (fun r => map (fun q => gmul (gvar9 r) (iso_PF9 q)) iso_quadruples) (seq 0 9).
Definition iso9_diff_1 : gpoly :=   (* den * dN^2 * (H_1 - Lm[6,1] PF_(sel 6)) *)
  gsub (gscale_z 524288 (gpf4 (iso_entry9 iso_NH_data) (1,2,4,6)%nat)) (gscale (0,1) (iso_PF9 (1,3,6,9)%nat)).

Theorem iso_lift_local_1 : exists (cofs : list (nat * list (N * Z * Z))),
  qcheck (gscale iso_D iso9_diff_1) (qdense 9 130 cofs) iso9_local_gens = true.
Lemma iso_D_origin : (const_coef (fst iso_D), const_coef (snd iso_D)) <> (0, 0).
``

with `iso_D = u0^K` for `K = 1 + ` the max v-degree of the index-4 cofactor (the generator knows it), pushed through the substitution by exact Python. The two remaining outside-Rocq steps are one sentence each: `u0(0) = -64 != 0` makes `u0^K` a unit of `Q(i)[s]_(s)`, so `D f in J0 + m I_W` gives `f in J0 + m I_W` localized; and dividing by `2^24` is invertible over `Q(i)`. Cost: the index-4 cofactor (about 1,900 rendered lines) becomes an s-polynomial scaled by `u0^K` - measurable with `--count` before landing.

**Q2. Weakest link, ranked.** (1) The unpinned frames behind `cc.load_all()` (F3). (2) The Python-side identification `iso_PF q = dW^2 PF_q` and `gpf4 iso_NH q_1 = dN^2 H_1` - re-verified by the exact identity check, but through that same unpinned Python. (3) The prose localization step (F1). (4) The equality of the rendered column with the retained inverse transpose - checked against `cc.lift_column`, whose own inputs I could not verify from this tree. Rocq checks none of these; it checks the rendered bytes.

**Q3. Columns 2-17 packaging.** Sixteen more files, one per column, each with its PINS row and a `pairs` row in `check_quantum_sources.sh` (the gate binds only what `pairs` names - `check_quantum_sources.sh:70-80` - so a column tracked without its row is compiled by `check_rocq.sh` but never render-verified). Trusted base: unchanged either way, the checker is shared. One file with 17 columns: saves the ~3.2k-line shared data block sixteen times but serializes ~9 min into one compile job, couples a red column to all 17, and grows peak memory beyond the measured 1.87 GB. Compile-time data read: rejected - it adds a reader to the trusted base and breaks the byte-binding convention the repo's gates enforce. The measured cost structure (fixed per-file literal cost dominating small files, 5.6-22.9x per product at 206 products) argues for a middle option the generator already permits: one shared `IsoLiftData.v` (the `data_definitions` block, `iso_qi_column.py:188-226`) plus 17 thin column modules - shared literals elaborated once, per-column tries isolated, mutants per column, gate `--changed` compiles only the touched column.

**Q4. Defects.** Ranked above; with locations: span estimate (F4, no file - a record claim); no target-nonzero check (`iso_qi_column.py:300-303`, `IsoLiftColumn1.v:13620-13621`); unpinned frames (`iso_qi_column.py:42-48` vs 7-8); ledger row A5-731 left `owed` though column 1 has a kernel proof, against the repo's own `partial` convention (compare `ci/claims/ledger.tsv:998`, A5-448); `--out` confined only against this checkout, so a scratch write can dirt the gororoba-quantum tree (`iso_qi_column.py:401-410` checks `MATH` only); `iso_entry` returns `gnil` on a missing pair instead of failing (`IsoLiftColumn1.v:3204-3208`, generator always writes all 36, so latent only); `iso_selected_PF`'s `nth` default silently selects `(1,2,3,4)` for `k` out of 1..17 (`:3224-3225`, generator-bounded today).

**Conjectures.** (a) `iso_target_1 iso_lm_1 <> 0`; falsifier: the one-line zero test at `iso_qi_column.py:300`, or a rendered nonzero-coefficient lemma; cheapest test: the same line. (b) The ideal is proper; my homomorphism argument above; falsifier: any generator with nonzero image at `s = 0, v = -1/64`; no cheap kernel form. (c) The 1.3-1.5x span multiplier is load-free; falsifier: re-run the 8-identity block unloaded - if it returns ~64 us/product, F4 dissolves and 303-310 s stands. (d) The whole 17-column set compiles inside 555 s x (1 + 0.02); falsifier: the first column above 688,406 products.

## Steelman

The change does the hard part correctly. The checker's soundness is a plain structural induction over trie lemmas with default-zero reads, summing inserts, and an exact modulus-0 gate - no oracle, no admitted step, no weakened statement; the vm_compute only discharges a boolean, and a mutant plus a Python-side refusal calibrate exactly that discharge. The rendering is honest: it states the clearing scalar, names what the generator binds and the file does not recompute, marks the substitution as not a Rocq theorem, and marks unpinned columns in the rendered header itself. The binding follows the repo's strongest existing pattern (pins, byte-equality re-render, perturbed-copy rejection, write containment, `--write` pinned to column 1) and the vacuity channel that usually kills ideal-membership certificates - the unit ideal - is closed by the data design itself: every generator vanishes at `s = 0, v = -1/64`, so the ideal is proper and the membership constrains a real target. What remains is one missing theorem (the cleared-substitution bridge of Q1, whose data the generator already holds), one unguarded degenerate case (the zero target), and one honest number to redo (the span estimate). Column 1 is verified in the kernel; the certificate's remaining 16 columns, the span identities and the frame binding are, as claim 8 states, not established.
