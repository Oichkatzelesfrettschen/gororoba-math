# Review of gororoba-math PR 174 (`18de2b3d8`)

Every proof-execution and Python-execution figure below is marked `not rerun` (read-only host constraint); source-checked implications are marked `proved` or `computed`, and unmeasured extrapolations `hypothesis`.

## 1. Verdict and Highest-Consequence Findings

PR 174 delivers a sound, axiom-free `Z[i][x]` cofactor checker (`rocq/quantum/QiCofactorCertificate.v`) and certifies column 1 in `Z[i][s1..s9, v]` (`rocq/quantum/IsoLiftColumn1.v`). Three gaps sit between the theorem and the retained Singular certificate:

1. **Generator skips `frame_problems` and `unit_problems` (`proved` defect, `ci/quantum-sources/iso_qi_column.py:232-233`)**: `render()` calls `cc.load_all()` (`docs/evidence/a5-exceptional-fibers/working/runs/iso-lift-column-certificate/check_column.py:484-488`), which recomputes `W` and `NH` from `C, F, FH` but never calls `frame_problems`, `unit_problems`, or `axis_unit(forms)`. Thus `iso_qi_column.py` copies `U0` and `JG` from pinned `docs/evidence/a5-exceptional-fibers/working/runs/iso-lift-column-certificate/unit.txt:1-27` without recomputing `u0` or checking `(J_g) = (J0)` via `CW, CJ`, falsifying the claim at `ci/quantum-sources/iso_qi_column.py:7-8`.
2. **Germ mismatch (`iso_JG` vs `J0`) and missing localization (`proved`, `IsoLiftColumn1.v`)**: `iso_JG` encodes `[s8; s7; s4; s5^2 + 4 s3 s6 + 4 s1 s9]`, whereas `docs/evidence/a5-exceptional-fibers/working/runs/iso-induced-slice-map/map-im-qi.sing:226` defines `J0` as `(-i*s4)` plus three combinations with `s2, s7, s8`. Over `Z[i][s]`, `(iso_JG)` strictly contains `(J0)` (`CW` in `docs/evidence/a5-exceptional-fibers/working/runs/iso-lift-column-certificate/unit.txt:8-17` has denominator `16`); over `Q(i)[s]` they match via `CW, CJ` (`not rerun` in Rocq). Neither `(iso_JG) = (J0)` nor `v = 1/u0` localization is proved in Rocq.
3. **Span runtime estimate `303 to 310 s` falsified (`computed`, `ci/quantum-sources/iso_qi_column.py`)**: Dividing `4,783,355` span products by `303..310 s` yields `63.4..64.9 us/product`, matching `24.1..24.8 s / 385,404 = 62.5..64.3 us/product` (col 1) and `44.7 s / 688,406 = 64.9 us/product` (col 16). That linear extrapolation ignores the measured `1.3–1.5x` per-product cost on large span identities (~394–465 s before load adjustment) and the `5.6–22.9x` fixed per-identity cost on `<= 206`-product identities.

## 2. Claim-by-Claim Verification

| Claim | Verdict | Evidence (`file:line` / calculation) |
|---|---|---|
| 1. Soundness | `proved` (`not rerun`) | `qcheck` uses `tall 0` (`v mod 0 = v`, `Z.mod_0_r`) in `rocq/quantum/QiCofactorCertificate.v:102-122`; `enc_inj` (`rocq/quantum/K2CofactorCertificate.v:62-69`), `tcombo_get` (`rocq/quantum/K2CofactorCertificate.v:173-179`), and `tinsp_get` (`rocq/quantum/K2CofactorFactored.v:267-270`) match `gcombo_re`/`gcombo_im` (`rocq/quantum/QiCofactorCertificate.v:76-92`). Minor gap: `in_ideal_qi` (`rocq/quantum/QiCofactorCertificate.v:68-69`) omits `wf_poly n` on `cofs` unlike `in_local_ideal` (`rocq/quantum/HilbertCellCertificate.v:1213-1215`). |
| 2. Statement | `proved` (`not rerun`) / partial falsifier | `iso_gens` has `4 + 1 + 9*126 = 1139` generators (`rocq/quantum/IsoLiftColumn1.v:3212-3214`); `iso_JG` vanishes at `s=0` and `s_r PF_q` has factor `s_{r+1}`, so only `v u0 - 1` is a unit at `(s=0, v=0)`. Scalars `M=32, den=524288, dW=1, dN=1` are nonzero (`iso_scalars_1`, `rocq/quantum/IsoLiftColumn1.v:13620-13621`). Target matches `docs/evidence/a5-exceptional-fibers/working/runs/iso-lift-column-certificate/column-1.txt:1-17` (`LM 6 = i/524288`) and `docs/evidence/a5-exceptional-fibers/working/runs/iso-induced-slice-map/induced-im.json:100`. **Gap**: `iso_JG` is `JG` of `unit.txt`, not `J0` of `map-im-qi.sing`. |
| 3. Design | `proved` | Evaluating `Z[i][s, v] -> Q(i)` at `(s=0, v=-1/64)` sends `iso_JG` (`L3196-L3202`), `s_r PF_q` (`L3214`), and `v u0 - 1` (`u0(0) = -64` at `rocq/quantum/IsoLiftColumn1.v:3188`) to `0` and `1` to `1`, so `(iso_gens)` is a proper ideal. |
| 4. Mutant | `proved` (`not rerun`) | `iso_lift_column_1_mutant_rejected` (`rocq/quantum/IsoLiftColumn1.v:13632-13634`) passes identical `qdense ... iso_cofs_1` and `iso_gens`, altering only `iso_lm_1` (`[(6, (0, 1))]` -> `[(6, (0, -1))]`, `rocq/quantum/IsoLiftColumn1.v:3221-3222`); generator uses `k0 = min(lm)` (`iso_qi_column.py`). Tests fixed-cofactor rejection, not ideal non-membership. |
| 5. Binding | Falsified in part (`proved`) | `PINS` (`ci/quantum-sources/iso_qi_column.py:42-48`) pins the 5 certificate files, and `--write` blocks `--column != 1`, `--allow-unpinned`, and extra flags via `ci/quantum-sources/quantum_checkout.py:58-65` + `ci/quantum-sources/iso_qi_column.py:427-428`. **Falsifiers found**: (a) `u0` and `J_g` are read from `unit.txt`, not recomputed; (b) `cd_core.py` (existence check) and `gororoba_quantum/parallel.py` (imported by `docs/evidence/a5-exceptional-fibers/working/runs/iso-lift-column-certificate/check_column.py:46-48`) are unpinned; (c) `confine_out` (`ci/quantum-sources/iso_qi_column.py:401-410`) lacks `st_nlink > 1` check, allowing overwrite through an outside hard link into the checkout. |
| 6. Trusted base | `proved` (`not rerun`) | `QiCofactorCertificate.v`, `IsoLiftColumn1.v`, `HilbertCellCertificate.v`, `K2CofactorCertificate.v`, `K2CofactorFactored.v` contain no `Axiom`/`Parameter`/`Conjecture`/`Admitted`/`admit`. `allowed.tsv` adds only `deprecated-transitive-library-file-since-Stdlib-9.0` and `disj-pattern-notation` (`ci/rocq-warnings/allowed.tsv:827-852`), both in `ci/rocq-warnings/causes.tsv:5-6`. Proofs use `vm_compute` (not `native_compute`): `rocq check` trusts the Rocq bytecode VM when `ROCQ_CHECK_VM=1` (push runs, `ci/check_rocq.sh:88-93`), and drops VM trust under default pure-kernel `rocq check` (nightly, `87 s` at `1.85 GB` per commit `57d8d9e62`, `not rerun`). |
| 7. Scaling | Span estimate falsified (`computed`, `not rerun`) | `688,406 / 385,404 = 1.786` vs `44.7 / 24.45 = 1.828` (`> 1.79` rules out dominance of fixed per-file cost, pointing to superlinear trie key depth/allocation or higher term density in col 16; `hypothesis`). Span `303..310 s` multiplies `4,783,355` products by the column rate (`63.4–64.9 us/product`), contradicted by `1.3–1.5x` on large span identities and `5.6–22.9x` fixed cost on small ones (confounded by host load 50). `542–555 s` for 17 columns reflects linear product scaling (~8.55M products) assuming col-1/col-16 per-file setup; pure-kernel `rocq check` (~4.4x compile on col 1) will dominate CI time. |
| 8. Scope | `proved` | `git diff origin/main...HEAD` adds only checker + col 1; cols 2–17, span, localization, and frame binding remain uncertified in Rocq. |

## 3. Localization Bridge Statement and Weakest Link

`iso_lift_column_1` proves the global `Z[i][s, v]` identity modulo `v u0 - 1`; the certificate needs membership in `(J0) + m I_W` over `Q(i)[s]_(s)` (cleared by a nonzero integer `D` and a unit `u in Z[i][s]` with `u(0) != 0`). With `no_v f := Forall (fun t => nth 9 (fst t) 0 = 0)%nat (fst f) /\ Forall (fun t => nth 9 (fst t) 0 = 0)%nat (snd f)`, `wf_gpoly n f := wf_poly n (fst f) /\ wf_poly n (snd f)`, and `gpow u k` iterating `gmul u` (`gone 10` at `0`), the exact Rocq localization + germ bridge is:
``coq
Theorem localize_v_in_ideal : forall (gens9 J0_9 : list gpoly) (u0 f : gpoly) (D : Z),
  D <> 0 -> (const_coef (fst u0), const_coef (snd u0)) <> (0, 0) ->
  no_v u0 -> no_v f -> Forall no_v gens9 ->
  wf_gpoly 10 u0 -> wf_gpoly 10 f -> Forall (wf_gpoly 10) gens9 ->
  in_ideal_qi (gens9 ++ [gsub (gmul (gvar 10 9) u0) (gone 10)]) (gscale_z D f) ->
  exists (k : nat) (D' : Z) (cofs : list gpoly),
    D' <> 0 /\ length cofs = length gens9 /\
    Forall no_v cofs /\ Forall (wf_gpoly 10) cofs /\
    gzero (gsub (gmul (gpow u0 k) (gscale_z D' f)) (gcombo cofs gens9)).
``
Adding the germ-equivalence hypothesis (`exists w CW CJ dW0, dW0 <> 0 /\ no_v w /\ (const_coef (fst w), const_coef (snd w)) <> (0, 0) /\ gmul w (nth i gens9 gnil) = sum CW J0_9 /\ ...`) yields the same cleared local membership in `J0_9 ++ m I_W` using `gaussian_regular` (`rocq/quantum/GaussianIntegerHom.v:55-67`).

**Weakest link**: `ci/quantum-sources/iso_qi_column.py:232-233` copies `u0` and `JG` from `unit.txt` without invoking `frame_problems`/`unit_problems` and leaves `W, NH, u0, (JG)=(J0), Lm` unverified in Rocq, while `ci/check_quantum_sources.sh:80` runs only on demand (`AGENTS.md:638`).

## 4. Architecture Trade-off for Columns 2 to 17

| Option | Trusted base | Memory & CI time | Review & repo cost |
|---|---|---|---|
| **16 more `.v` files** (sharing `IsoLiftHeader.v` recommended) | Unchanged (`rocq check` closed) | `<= ~1.9 GB`/file; parallelizes across workers (`~550 s` compile sum, `>2000 s` pure `rocq check`, `hypothesis`) | ~200k+ generated lines; factoring `W, NH, gens` into `IsoLiftHeader.v` removes 16x elaboration of ~3,170 lines |
| **One `.v` file** | Unchanged | OOM risk in 16 GB CI runners (single-process `rocq check` over 64 K2 files OOMed at 15 GB, `rocq/k2-instances/README.md:22-23`); zero parallelism | Single unreviewable file; full rebuild on any edit |
| **External data read at compile time** | Widens trusted base to unverified OCaml parser plugin (violates `admission-check` / `git archive HEAD` hermetism) | Still embeds term AST in `.vo` for `rocq check` unless plugin bypasses kernel checking | Breaks standard Rocq source review; use bit-packed Gallina data (like `K2CofactorCertificate`) instead if elaboration exceeds 50% |

**Recommendation**: Emit **one shared header (`IsoLiftHeader.v`) + per-column `.v` files** (grouped only for tiny columns, capped near 600k products/file as in `ci/quantum-sources/k2_cofactor_split.py:42`), placed in a nightly/dispatch tier like `rocq/k2-instances` if pure-kernel `rocq check` exceeds push budget.

## 5. Ranked Defects (`file:line`)

1. `ci/quantum-sources/iso_qi_column.py:7-8,232-233`: `render()` never calls `cc.frame_problems`, `cc.unit_problems`, or `cc.axis_unit`; docstring overstates recomputation of `u0` and `J_g`.
2. `rocq/quantum/IsoLiftColumn1.v:20` & `ci/quantum-sources/iso_qi_column.py:334`: calls `iso_JG` "the retained germ J0 in another order", whereas `J0` in `map-im-qi.sing:226` requires `CW`/`CJ` over `Z[1/2][i][s]` (`unit.txt:7-27`).
3. `ci/quantum-sources/iso_qi_column.py:401-410,432,439`: `confine_out` omits `st_nlink > 1` hard-link rejection (present in `k2_cofactor_certificate.py:59`) and runs after `render()`.
4. `ci/quantum-sources/iso_qi_column.py:37,80`: omits `sys.dont_write_bytecode = True` before importing `quantum_checkout` and `check_column` (writing `.pyc` into `$GOROROBA_QUANTUM` when invoked without `-B`).
5. `ci/quantum-sources/check_column.py:46-48` & `iso_qi_column.py:37`: `cd_core.py` existence check and `parallel.ordered_map` import lie outside `PINS`.
6. `ci/quantum-sources/iso_qi_column.py:188-226`: `data_definitions` duplicates ~3,170 lines of `W, NH, U0, JG, iso_gens` into every column file; `iso_lift_column_1_mutant_rejected` (`IsoLiftColumn1.v:13632-13634`) checks fixed-cofactor failure only; `ci/check_quantum_sources.sh:191-250` lacks `--out` / `--column` containment self-tests for `iso_qi_column`.

## 6. Conjectures (`hypothesis`)

1. **Shared header drives small-identity overhead**: Repeating `iso_W_data`, `iso_NH_data`, `iso_gens` (3,169 lines) accounts for most of the `5.6–22.9x` per-product cost on `<= 206`-product span identities. *Falsifier*: Compiling a file importing prebuilt `IsoLiftHeader.vo` takes within 10% of the standalone file. *Cheapest test*: Time `rocq compile` on `IsoLiftColumn1.v` truncated before `iso_cofs_1`.
2. **Column-16 superlinear ratio (`1.83 > 1.79`) comes from unary `enc` depth or term density**: Higher degree monomials lengthen `enc m` unary bit-strings in `tadd` or `iso_cofs_16` has `>1.79x` literal terms. *Falsifier*: `iso_qi_column.py --count` shows `cofactor_terms(col 16)/cofactor_terms(col 1) <= 1.79` AND `rocq check -bytecode-compiler yes` ratio `<= 1.79`. *Cheapest test*: Run `iso_qi_column.py --count` on columns 1 and 16.
3. **`(J_g) = (J0)` holds in `Z[1/2][i][s]` without `u0`**: `unit.txt:7-27` gives `W = 1`, `CW` denominators dividing `16`, and integer `CJ`, avoiding `u0` entirely for germ equivalence. *Falsifier*: Any `CW`/`CJ` term has a non-power-of-two denominator or nonconstant `w`. *Cheapest test*: Check `w * J_g = CW * J0` and `J0 = CJ * J_g` in `Z[1/2][i][s]` (inspecting `unit.txt:7-27` already shows powers of `2`).
