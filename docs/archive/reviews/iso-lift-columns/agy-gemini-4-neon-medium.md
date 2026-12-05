### Verdict

PR 189 (`99741b215`) is structurally sound and introduces no trusted-base widening in the 17 column modules or `IsoLiftData.v`. One claim in the brief (`Claim 2`) overstates what the 48 `"Closed under the global context"` lines cover, `ci/check_iso_lift_columns.sh` has two minor calibration/aggregation weaknesses, and `commit 99741b215` omits its proof-evidence sentence.

---

### Findings (ranked by consequence)

1. **Claim 2 overstates the coverage of the 48 closed-context lines (`proved`).**
   Each of the 16 modules under `rocq/iso-lift-columns` proves five declarations (`iso_scalars_N`, `iso_lift_column_N`, `iso_lift_column_N_mutant_rejected`, `iso_lift_column_N_local`, `iso_lift_column_N_mod5`), but `ci/quantum-sources/iso_qi_column.py:533-535` emits `Print Assumptions` only for the three main statements (`16 × 3 = 48` lines). The 48 lines therefore do not measure `iso_lift_column_N_mutant_rejected` (nor `iso_scalars_N`), although step 3 (`rocq check -norec`) still kernel-checks all five proof terms in each `.vo` against the 26-line ledger.

2. **`statements_closed` aggregates across all 16 modules, `sed '1d'` is redundant, and `context_is_closed` is uncalibrated (`proved`).**
   - `ci/check_iso_lift_columns.sh:123-125` checks `grep -c -x -F "$closed_line" "$1" -eq 48` over the combined `iso-build.log`, not `3` per module, so a `4 + 2` skew across two modules passes.
   - `ci/check_iso_lift_columns.sh:223-226` pipes `sed '1d'` into `grep -v -x -F "$closed_line"`, stripping all 48 lines (testing `0` rather than `47`); `sed '1d'` has no effect on the count.
   - `context_is_closed` (`ci/check_iso_lift_columns.sh:133-140`) has no negative calibration, although inspection confirms it rejects an empty log because `grep -q '^\* Axioms:'` fails.

3. **Claim 1 qualification: `iso_u0_origin` and `iso_gens_length` moved out of `IsoLiftColumn1.v` (`computed`).**
   Every column-1 statement (`iso_scalars_1`, `iso_lift_column_1`, `iso_lift_column_1_mutant_rejected`, `iso_lift_column_1_local`, `iso_lift_column_1_mod5`) in `rocq/quantum/IsoLiftColumn1.v` is byte-for-byte identical to `origin/main`, and the old `IsoLiftColumn1.v` sha256 (`511b7837fe51`) is unreferenced in `gororoba-quantum`, `gororoba-open`, and `gororoba-math`. However, `iso_u0_origin` and `iso_gens_length` moved to `rocq/quantum/IsoLiftData.v:3219-3222`, and `IsoLiftColumn1.v` uses `Require Import IsoLiftData` (not `Export`), so a consumer importing only `IsoLiftColumn1` no longer sees them (`ci/claims/ledger.tsv:1290` cites only `IsoLiftColumn1.v:iso_lift_column_1`).

4. **Unpinned transitive Python packages in the hosted drift step (`proved`).**
   `.github/workflows/iso-lift-columns.yml:58` installs `python-flint==0.9.0 sympy==1.14.0` without `--require-hashes` (`.github/workflows/iso-lift-columns.yml:88`), leaving transitive PyPI dependencies (such as `mpmath`) unpinned on scheduled runs.

5. **Commit body and docstring hygiene (`proved`).**
   - Commit `99741b215` adds 16 proof files (`rocq/iso-lift-columns/IsoLiftColumn{2..17}.v`) without the one-sentence build/audit/replay evidence required by `AGENTS.md:417-418` (the evidence appears only in the PR body and `rocq/iso-lift-columns/README.md`).
   - `check_indices` in `ci/quantum-sources/iso_qi_column.py:156-157` still states `an unpinned column file is not otherwise checked` after `--allow-unpinned` was removed.
   - `ci/claims/ledger.tsv:1290` still describes `A5-731` as covering only column 1 (expected while `rocq/iso-lift-columns` stays outside the project-listed trees, but worth tracking).

---

### Claim-by-claim disposition

| Claim | Verdict | Basis |
|---|---|---|
| 1. Column 1 statements unchanged | **Confirmed with qualification** (`computed`) | All 5 column-1 statements match `origin/main` verbatim; `iso_u0_origin` and `iso_gens_length` moved to `IsoLiftData.v` (imported, not exported). |
| 2. 16 modules state 4 items, all closed | **Partially falsified** (`proved`, `computed`) | All 16 modules state all 4 items (+ `iso_scalars_N`) with `Qed.`, zero forbidden tokens; 48 closed lines cover only 3 per module, excluding `mutant_rejected`. |
| 3. Gate calibrations reach each arm | **Confirmed with gaps** (`proved`) | All 5 named calibrations reach their arms; `context_is_closed` is uncalibrated and `statements_closed` tests 0 (not 47) over the aggregate log. |
| 4. All 17 columns pinned, flag removed | **Confirmed** (`proved`, `computed`) | `PINS` (`ci/quantum-sources/iso_qi_column.py:53-75`) pins all 21 inputs (0 mismatches against local `gororoba-quantum` at `4cb6ab02f`); `--allow-unpinned` is gone; `check_column.py` reads no unpinned data file. |
| 5. Workflow schedule, pin, issue report | **Confirmed** (`proved`) | Nightly `37 12 * * *` (`ROCQ_CHECK_VM=1`), weekly `53 15 * * 0` (`ROCQ_CHECK_VM=0`, self-checked at line 69), `gororoba-quantum` pinned at `4cb6ab02f4c84141555f9384a9c64a0a15f7006f`, drift verdict enforced under `shell: bash` (`-eo pipefail`), single issue on red `main`. |
| 6. `order_sources_match` preserves K2 coverage | **Confirmed** (`proved`) | `ci/rocq_inventory.sh:50-54` is semantically identical to `k2_sources_match` for `rocq/k2-instances`, calibrated in both `ci/check_rocq.sh:127-143` and `ci/check_rocq_changed.sh:167-183`. |
| 7. `AGENTS.md` edits accurate & in scope | **Confirmed** (`proved`) | All four hunks (`:55-62`, `:99-106`, `:428-431`, `:648`) match the tree (12 `rocq/quantum` generated sources, 16 column modules, order file, nightly row). |

---

### Trusted base and kernel checking

No trusted-base widening occurs in the 17 column modules or `IsoLiftData.v` (`computed`: Python regex scan over all 16 new `.v` files returns zero matches for `Admitted`, `admit`, `Axiom`, `Parameter`, `Conjecture`, `vm_cast_no_check`, `native_cast_no_check`, `native_compute`, `bypass_check`, and `Unset`). Step 3 of `ci/check_iso_lift_columns.sh` runs `rocq check -silent -o -norec` on every module (bytecode nightly, pure weekly). The only boundary is the documented `-norec` split: imported modules (`IsoLiftData`, `QiCofactorCertificate`, `QiLocalization`) are admitted during the nightly gate and kernel-checked by `ci/check_rocq.sh` (`proved`).

---

### Structural conjectures to shrink the 17 column files

1. **Pre-reducing `s4 = s7 = s8 = 0` cuts source size by ~49% (`computed` + `hypothesis`).**
   Across all 17 columns, `j in {0, 1, 2}` (`s8, s7, s4`) account for **101,135 / 206,616** cofactor terms (**48.9%**) and **5.10 / 10.34 MB** (**49.3%**) of cofactor bytes, while **0 / 101,096** terms of `j >= 4` contain `s4, s7, s8` (`computed`). One generic lemma in `QiCofactorCertificate.v` (`f|_{s4=s7=s8=0} in I -> f in (s8, s7, s4) + I`) drops `j in {0, 1, 2}` from every column, halving the 9.95 MB (9.6M `du`) tree (`hypothesis`).
   - *Falsifier*: a column where `target|_{s4=s7=s8=0}` differs from `sum_{j>=3} c_j g_j|_{s4=s7=s8=0}`.
   - *Cheapest test*: check that polynomial difference in Python across `column-1.txt`..`17.txt` (< 5 s).

2. **Every cofactor term is purely real or purely imaginary (`computed` + `hypothesis`).**
   Across all 17 columns, `re_only = 103,180`, `im_only = 103,436`, and **`both = 0`** (`computed`). Splitting each cofactor into separate `(w%N, c)` real and imaginary lists removes 206,616 dead `, 0` literals (~0.6 MB) and eliminates per-term zero filtering in `qpart_re`/`qpart_im` (`hypothesis`).
   - *Falsifier*: a monomial in a certificate polynomial with both `re != 0` and `im != 0`.
   - *Cheapest test*: run the same `both == 0` check on `iso_W_data`, `iso_NH_data`, and `span.txt`.

3. **53-generator support and 5.8× monomial reuse (`computed` + `hypothesis`).**
   Only **53 / 1,139** generators (`4` `JG`, `1` `VU`, `48` `s_r PF_a` using `18 / 126` `PF_a` and `6 / 9` `s_r`) appear across all 17 columns, and all 206,616 terms use **35,601** distinct monomials with max per-variable exponents `[5, 30, 5, 4, 4, 5, 6, 6, 5, 9]` (each fits in 5 bits, not 8) (`computed`). A sparse generator-indexed checker avoids constructing ~1,095 `gnil` entries per column in `qdense`, and 5-bit packing shrinks every `w%N` literal (`hypothesis`).
   - *Falsifier*: `qcheck` time dominated by `gpf4` expansion rather than `qdense`/parsing (< 10% compile-time reduction).
   - *Cheapest test*: benchmark `IsoLiftColumn16.v` against a sparse `qcheck` prototype on the workstation.
