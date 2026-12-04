### Red-Team Report: gororoba-math PR 174 (`18de2b3d8`)

No Rocq compiler or Python interpreter ran on this host; all compiled verdicts and workstation timings below are marked `not rerun`. Claims are ranked by consequence, with the steelman last.

---

#### 1. Critical & High-Impact Findings (Ranked by Consequence)

1. **Generator skips `unit_problems` and `frame_problems`, falsifying Claim 5 (`computed` from source).**
   - `ci/quantum-sources/iso_qi_column.py:7-9` and `rocq/quantum/IsoLiftColumn1.v:13-20` state that the generator rebuilds `W`, `N_H`, `u0`, and `J_g` from the retained frames and germ.
   - In `ci/quantum-sources/iso_qi_column.py:233-288`, `cc.load_all()` recomputes `W` and `N_H`, but reads `unit["U0"]` and `unit["JG"]` verbatim from `unit.txt` (`docs/evidence/a5-exceptional-fibers/working/runs/iso-lift-column-certificate/check_column.py:484-488`). The generator never calls `cc.unit_problems(data, forms, unit)` or `cc.frame_problems(data, forms)`: it never verifies `unit["U0"] == cc.axis_unit(forms)`, `w J_g = CW J0`, `J0 = CJ J_g`, `w(0) <> 0`, `F`/`FH` invertibility, or `B_H A_H = Pf(B_H) I`. For column 1, sha256 pins cover `unit.txt`, but the generator itself does not recompute or check `u0` and `J_g`.
2. **Unpinned executable import in `check_column.py` (`computed` from source).**
   - `ci/quantum-sources/iso_qi_column.py:42-48` pins five files, then executes `import check_column` (`ci/quantum-sources/iso_qi_column.py:80`).
   - `docs/evidence/a5-exceptional-fibers/working/runs/iso-lift-column-certificate/check_column.py:46-48` imports `gororoba_quantum/parallel.py` at module load time, which `PINS` omits.
3. **Scaling estimates in Claim 7 are unsupported by the measurements (`computed` from brief numbers; timings `not rerun`).**
   - **Span underestimate (303–310 s for 109 identities, 4,783,355 products):** Dividing `303..310` by `4,783,355` gives `63.3–64.8 us/product` — the column-1 rate (`24.1..24.8 s / 385,404 = 62.5–64.3 us/product`). This contradicts the brief's own span measurements: 1.3–1.5x the column rate on five large identities (implying ~394–465 s before small-identity or per-file overhead) and 5.6–22.9x on three identities of `<= 206` products (driven by per-identity `vm_compute` rebuilding all 1,139 entries of `iso_gens`, including 126 `gpf4` calls).
   - **Superlinear / unmodeled column scaling (542–555 s for 17 columns):** Fitting `T = a + b P` to column 1 (`385,404`, `24.45 s`) and column 16 (`688,406`, `44.7 s`) yields `b = 66.8 us/product` and a **negative** intercept `a = -1.31 s`, even though fixed per-file startup and 3,232-line data elaboration must make `a > 0`. Single-run variance (`20 s` in commit `57d8d9e62` vs `24.1–24.8 s` here; load 50 on the span block), literal elaboration (`53%` of column 1, scaling with `nterms` rather than `products`), and superlinear trie/GC overhead (`1.37 -> 1.87 GB`) are confounded.
   - **Omitted nightly `rocq check` cost:** Commit `57d8d9e62` measured `87 s` for pure `rocq check` on column 1 (`4.35x` compile time). Scaling 17 columns to `~25–40 min` (plus `~22–34 min` for span) would saturate `rocq.yml` if added to `rocq/quantum`.
4. **`in_ideal_qi` omits `wf_poly n` on cofactors (`proved` by inspection of `rocq/quantum/QiCofactorCertificate.v:68-69`).**
   - Unlike `rocq/quantum/K2CofactorCertificate.v:240-242` (`in_local_ideal`), `in_ideal_qi` does not require `Forall (gwf n) cofs`. `qcheck_in_ideal` remains sound for `in_ideal_qi` because `madd` (`rocq/quantum/HilbertCellCertificate.v:534-539`) pads shorter lists with zeros and `enc` (`rocq/quantum/K2CofactorCertificate.v:49-69`) is injective on `list nat`; however, an arbitrary `in_ideal_qi` witness is not constrained to `n`-variable monomials, complicating downstream localization theorems.
5. **Unchecked `AJ`/`AP` index bounds in `iso_qi_column.py` (`computed` from source).**
   - `ci/quantum-sources/iso_qi_column.py:133-136` and `ci/quantum-sources/iso_qi_column.py:294-299` omit `check_column.require_keys` (`1 <= idx <= 4`, `1 <= r <= 9`, `1 <= a <= 126`). On an unpinned column (`--allow-unpinned`), index `0` wraps via Python negative indexing (`JG[-1]`, `QUADRUPLES[-1]`) and collides `5 + 126*(r-1) + (a-1)` with the prior block.
6. **`v`-freeness and origin-vanishing of `iso_JG` stay outside Rocq (`proved` by inspection of `rocq/quantum/IsoLiftColumn1.v:13617-13635`).**
   - Rocq proves `iso_u0_origin` (`u0(0) <> 0`), `iso_scalars_1`, and `iso_gens_length`, but does not prove that `iso_W_data`, `iso_NH_data`, `iso_U0`, `iso_JG` omit `v` (checked only in Python at `ci/quantum-sources/iso_qi_column.py:289-291`) or that `iso_JG` vanishes at `0`.

---

#### 2. Verdict on Claims 1–8

| # | Claim | Verdict & Basis |
|---|---|---|
| 1 | Soundness (`qcheck_in_ideal`) | **Confirmed with caveat** (`proved` by inspection; `not rerun`). `rocq/quantum/QiCofactorCertificate.v:96-122` uses `tall 0` (`Z.mod_0_r`) and exact Gaussian signs; no nonzero modulus enters. Caveat: `in_ideal_qi` lacks `wf_poly n`. |
| 2 | Statement of `iso_lift_column_1` | **Confirmed** (`proved` by inspection of `rocq/quantum/IsoLiftColumn1.v:3187-3231`; `not rerun`). `iso_JG = [s8, s7, s4, s5^2 + 4 s3 s6 + 4 s1 s9]` vanishes at `0`; `s_r PF_q` vanishes at `s = 0`; `iso_U0(0) = -64`; scalars `32, 524288, 1, 1` are nonzero; `iso_lm_1 = [(6, (0, 1))]`. |
| 3 | Non-vacuity & localization | **Non-vacuous, localization unproved** (`proved` algebraically). Evaluating at `(s=0, v=-1/64)` in `Q(i)` kills every generator of `iso_gens` and preserves `1`, so `iso_gens` is proper (not the unit ideal). Localization `v = 1/u0` is prose only. |
| 4 | Mutant (`iso_lift_column_1_mutant_rejected`) | **Confirmed as checker control, not non-membership** (`proved` by inspection of `rocq/quantum/IsoLiftColumn1.v:3221-3222`, `rocq/quantum/IsoLiftColumn1.v:13632-13634`; `not rerun`). Only `iso_lm_1` changes (`+i` to `-i`), so failure comes strictly from the negated entry, but it rejects only the *fixed* cofactor `iso_cofs_1`, not existence of other cofactors. |
| 5 | Binding & write guards | **Partially falsified** (`computed` from source). `parallel.py` is unpinned; `u0`/`J_g`/frames are not rechecked by `iso_qi_column.py`. `--write` cannot write an unpinned column because `ci/quantum-sources/quantum_checkout.py:58-65` rejects any extra `-` flag (making `ci/quantum-sources/iso_qi_column.py:427-428` dead code). `--out` (`ci/quantum-sources/iso_qi_column.py:401-410`) checks symlinks and `is_relative_to(MATH)`, but runs after `render()`, overwrites hard links in place, and is untested by `ci/check_quantum_sources.sh:225-258`. |
| 6 | Trusted base & warnings | **Confirmed** (`proved` by inspection; `not rerun`). Proofs use `vm_compute` (never `native_compute`), which adds Rocq's bytecode compiler/VM under `rocq c` and `ROCQ_CHECK_VM=1` (`ci/check_rocq.sh:88-97`), removed by nightly pure `rocq check`. The 4 `ci/rocq-warnings/allowed.tsv:827-852` rows match `ci/rocq-warnings/causes.tsv:5-6` transitive Stdlib 9.2.0 warnings and hide no defect. |
| 7 | Scaling estimates | **Falsified** (see Finding 3 above; `computed` from brief numbers, `not rerun`). |
| 8 | Scope | **Confirmed** (`proved` from `git diff --stat origin/main...HEAD`). Column 1 only. |

---

#### 3. Answers to Brief Questions

- **Is the kernel-checked statement what the certificate needs, and what is the exact localization bridge?**
  It is the right computational core, but stops one lemma short of local-ring membership. Avoiding fraction fields, define `gwf n f` (every monomial in `fst f, snd f` has length `n`), `gfree_var k f` (exponent `k` is `0` on every monomial), `gdrop_var k` (drop coordinate `k`), `gconst f := (const_coef (fst f), const_coef (snd f))`, and `in_local_ideal_qi n gens f := exists u cofs, gwf n u /\ Forall (gwf n) cofs /\ gconst u <> (0, 0) /\ length cofs = length gens /\ gzero (gsub (gmul u f) (gcombo cofs gens))`. The exact bridge theorem is:
  ``coq
  Theorem localization_bridge_qi (n : nat) (u0 f : gpoly) (gens : list gpoly) (c : Z) :
    c <> 0 -> gconst u0 <> (0, 0) ->
    gwf (S n) u0 -> gwf (S n) f -> Forall (gwf (S n)) gens ->
    gfree_var n u0 -> gfree_var n f -> Forall (gfree_var n) gens ->
    in_ideal_qi_wf (S n) (gsub (gmul (gvar (S n) n) u0) (gone (S n)) :: gens) (gscale_z c f) ->
    in_local_ideal_qi n (map (gdrop_var n) gens) (gdrop_var n f).
  ``
  (Proof: clear `v = 1/u0` by substituting `v^k -> u0^(D - k)` for `D` the max `v`-degree of the cofactors; `u := gscale_z c (gpow u0 D)` has `gconst u <> (0, 0)` since `Z[i]` is a domain. Symbolic proof: zero `vm_compute` cost.)

- **Weakest link between the retained Singular certificate and the Rocq theorem:**
  Operationally, `iso_qi_column.py` never runs `cc.unit_problems` or `cc.frame_problems` and leaves `parallel.py` unpinned. Structurally, Rocq treats `iso_W_data`, `iso_NH_data`, `iso_U0`, `iso_JG`, and `iso_lm_1` as opaque Python-rendered literals; the Schur-form algebra, `Lm = (G^T)^{-1}`, and `J_g <-> J0` equivalence rest solely on `check_column.py` and the on-demand `check_quantum_sources.sh` (outside CI).

- **Architecture for columns 2–17 (16 more files vs one file vs compile-time data read):**
  - **One shared `IsoLiftData.v` + 17 per-column files in a nightly tree (like `rocq/k2-instances`) — recommended.** Same trusted base; bounded per-process RSS (~1.4–1.9 GB) and parallelizable across `ROCQ_JOBS`; factoring `IsoLiftData.v` removes 16x duplication of the 3,232-line preamble; keeping it out of `rocq/quantum` protects push-gate latency; low review cost via pinned generator.
  - **One monolithic file:** Same trusted base, but spikes single-process RSS (high OOM risk; `ci/check_rocq.sh:67` already hit a 12 GB OOM cap), loses parallelism, and degrades review/iteration.
  - **Compile-time external data read (plugin/Elpi):** Widens trusted base with OCaml I/O/parsing, breaks pure-Gallina `rocq check` replay unless witnesses still land in `.vo` terms (negating memory savings), and raises review/maintenance cost.

---

#### 4. Additional Defects (with `file:line`)

- `AGENTS.md:107-115`: still lists "ten `rocq/quantum` sources" (now eleven with `IsoLiftColumn1.v`; `computed`).
- `ci/check_quantum_sources.sh:225-258`: write-containment and input-perturbation tests omit `iso_qi_column.py` (`computed`).

---

#### 5. Conjectures (Each with Falsifier and Cheapest Test)

1. **Sparse-generator checking eliminates the 5.6–22.9x small-identity span penalty (`hypothesis`).**
   - *Mechanism:* `qcheck` evaluates all 1,139 `iso_gens` (126 uncollected `gpf4` calls) on every identity even when `<= 206` products are active. Checking only active generators `j in map fst sp` and lifting via `in_ideal_qi sub -> incl sub gens -> in_ideal_qi gens` skips unused `gpf4` expansions.
   - *Falsifier:* Sparse `qcheck` on the three `<= 206`-product span identities still exceeds `2x` the column-1 per-product rate.
   - *Cheapest test:* Time `vm_compute` of `iso_gens` alone vs `qcheck` on one `<= 206`-product span identity.
2. **Chunk-packed term literals (`K2CofactorCertificate.dec_chunk` style) cut column-1 compile time by `>= 30%` (`hypothesis`).**
   - *Mechanism:* Literal elaboration is `53%` of column 1 because `iso_cofs_1` emits ~10,380 separate 3-tuple AST nodes. Packing 8 terms per `N` cuts parser/typechecker nodes by ~8x.
   - *Falsifier:* Packing 8 terms per chunk cuts column-1 `rocq c` wall time by `< 20%`.
   - *Cheapest test:* Prototype `dec_gchunk` on a scratch copy of `IsoLiftColumn1.v` and compare `rocq c` time and peak RSS.
3. **All 17 columns lift to `in_local_ideal_qi` at zero extra `vm_compute` cost (`hypothesis`).**
   - *Mechanism:* `localization_bridge_qi` is purely symbolic; only `gwf` and `gfree_var` on the shared `IsoLiftData.v` definitions require one `vm_compute` check.
   - *Falsifier:* Any entry of `iso_W_data`, `iso_NH_data`, `iso_U0`, or `iso_JG` fails `gfree_var 9` or `gwf 10`, or `gfree_var` evaluation exceeds `2 s`.
   - *Cheapest test:* Add `gwf 10` and `gfree_var 9` checks on `IsoLiftColumn1.v` data and prove `localization_bridge_qi` in `QiCofactorCertificate.v`.

---

#### 6. Steelman

PR 174 builds the smallest clean exact `Z[i][x]` cofactor checker possible (`160` lines in `rocq/quantum/QiCofactorCertificate.v:1-160`) by reusing the proved `K2CofactorCertificate` trie at modulus `0`, deliberately keeping `i` in the coefficients to avoid the local-ideal unit trap of `w^2 + 1`. It establishes column 1 with zero axioms, a calibrated fixed-cofactor mutant, explicit `u0(0) <> 0` and nonzero-scalar lemmas, and candid header boundaries, while piloting and measuring scaling before committing 16 more columns or 109 span identities to the gate.
