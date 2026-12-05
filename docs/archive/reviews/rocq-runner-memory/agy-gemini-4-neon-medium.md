### Adversarial Review: `gororoba-math` PRs 190 (`7167b73c2`) and 191 (`d3f3c3c13`)

Zero files modified; no compiler or gate executed on this host.

---

#### 1. Findings and defects (ranked by consequence)

1. **PR 191 omits full kernel replay and claims-ledger validation before merge** (`computed`).
   - `ci/check_rocq.sh:4-6` runs `check_rocq_changed.sh` under `--changed`, which skips `rocq check -silent -o` and the `kernel-assumptions.txt` diff. PR 191 marks `sh ci/check_rocq.sh` as `not run` on `d3f3c3c13` and omits `python3 -I ci/check_claims_ledger.py`, while `ci/claims/ledger.tsv:4` cites `C010_ZDGraphComponents.v`.
   - Workspace landing rule (`workspace/AGENTS.md:23`) requires `sh ci/check_rocq.sh` green before merge. Run full `sh ci/check_rocq.sh` and `ci/check_claims_ledger.py` on `d3f3c3c13` before marking PR 191 ready.

2. **PR 191 Claim 6 misidentifies the remaining 55 s cost in `C010_ZDGraphComponents.v`** (`computed` / `hypothesis`).
   - The PR body attributes the remaining 55 s to "two `forallb` evaluations, each run once by the tactic and once at `Qed`", without `coqc -time` output or theorem names.
   - `rocq/open/verified/C010_ZDGraphComponents.v` holds **four** expensive `forallb` proofs over `adj_idx`/`zd_edges`: `adj_idx_symmetric` (`rocq/open/verified/C010_ZDGraphComponents.v:409-411`, 3,528 `adj_idx`), `zd_graph_regular` (`rocq/open/verified/C010_ZDGraphComponents.v:468-469`), `adjacent_same_boxkite` (`rocq/open/verified/C010_ZDGraphComponents.v:531-533`, 1,764 `adj_idx`), and `boxkite_conn_check_true` (`rocq/open/verified/C010_ZDGraphComponents.v:605-613`).
   - Two structural defects dominate: (a) the first three use `by (vm_compute; reflexivity)`, which runs VM in the tactic and **non-VM kernel reduction** at `Qed` (only `boxkite_conn_check_true` uses `<:` for VM at `Qed`); (b) `zd_graph_regular` and `boxkite_conn_check_true` reference global `zd_edges` inside `fun u => ...` without hoisting `let es := zd_edges in ...`, recomputing 861 `adj_idx` pairs 42 times (36,162) and 252 times (216,972) respectively.

3. **PR 190 exports `oct_mul_zero_left`, colliding with two existing modules** (`computed`).
   - `rocq/open/theories/SedenionNonAlternative.v:97` exports `oct_mul_zero_left`, duplicating the exact identifier of `rocq/open/theories/CDNegLemmas.v:142` and `rocq/open/theories/C1542_MorHaStabilityArb.v:68`. No tracked file imports `SedenionNonAlternative` (`rg` hits only `_RocqProject:226`), so nothing breaks today, yet any future file importing both `CDNegLemmas` and `SedenionNonAlternative` shadows it.
   - Ten of the twelve new lemmas in PR 190 (and `sed_sign_fused` at `rocq/open/verified/C010_ZDGraphComponents.v:201`) are internal helpers; marking them `Local Lemma` eliminates export pollution.

4. **PR 191 leaves a stale header docstring** (`computed`).
   - `rocq/open/verified/C010_ZDGraphComponents.v:15-17` still states that `[sed_mul_basis]` proves the 256 pairs "by unfolding `[sed_mul]` to real coordinates"; it now rewrites via `CDFusedBilinear.sed_mul_fused_basis_xor` and `sed_sign_fused`.

---

#### 2. Verdict on claims 1–7

| Claim | Verdict & evidence |
|---|---|
| 1. PR 190 statements & imports unchanged | **Confirmed (`computed`).** `git diff origin/main...HEAD` leaves lines 31–62, `sed_basis_unit_left_alternative` (L156–159), and all later theorem types byte-identical. Old sha256 `d8ad9170...` has zero pins in `gororoba-open`/`gororoba-quantum`. |
| 2. PR 190 doubling reduction sound | **Confirmed (`proved` on workstation; algebra checked `computed`).** `sed_mul_lo_pair`/`sed_mul_hi_pair` match `rocq/open/theories/Sedenion.v:50-63`; all four cubic octonion lemmas quantify universally over `CDOct` with no hidden hypothesis; `sed_e 0..7` and `8..15` (`rocq/open/theories/Sedenion.v:97-116`) match `(a,0)` and `(0,b)`. |
| 3. PR 190 memory 13.88 GB -> 0.78 GB, 10.9 s | **Mechanism confirmed (`computed`); numbers workstation-`measured`.** Old proof ran `all: vm_compute` across 16 symbolic `sed_mul` triple-products (each duplicating `oct_mul` in `Sedenion.v:57-63`) plus 256 `ring` proofs under one `Qed`; new proof isolates 6 quadratic/cubic octonion/sedenion `Qed`s and closes `sed_basis_unit_left_alternative` by `exact`. |
| 4. PR 190 exports 12 new lemma names | **Count confirmed (`computed`, 12 `Lemma`s, 2 `Local Ltac`); collision risk found** (`oct_mul_zero_left`, Finding 3 above). |
| 5. PR 191 `sed_sign_fused` & `sed_mul_basis` | **Confirmed (`proved` on workstation; `computed` here).** Both files import `OpenGororoba.Sedenion` (`sed_mul`, `sed_e`) and `OctonionNorm` (`sed_scale`); `Require` without `Import` on L70 keeps `sed_sign` bound to `C1467_XORSignCocycle.sed_sign`. Old sha256 `dd3ffa57...` has zero external pins. Stale header at L15–17. |
| 6. PR 191 105 s / 5.46 GB -> 55 s / 0.79 GB, two `forallb`s | **Peak-drop mechanism confirmed (`computed`); remaining-time attribution falsified/underspecified** (Finding 2 above). |
| 7. No trusted-base widening | **Confirmed (`computed`).** `rg` across both touched files and newly imported `CDFusedBilinear.v`, `CDSignBridge.v`, `SedenionSignBridge.v`, `CDLinearLemmas.v` returns zero matches for `Admitted`, `Axiom`, `Parameter`, `vm_cast_no_check`, `native_compute`, `bypass_check`, `Unset Guard Checking`, `Type_in_Type`. Existing `<:` at `C010:610` is kernel-checked VM conversion, unchanged by PR 191. |

---

#### 3. Same structural move elsewhere in `rocq/open` (`computed`)

1. **`rocq/open/theories/Brown1972ChapterVII.v:382-402`, `brown1972_chapter_vii_theorem_7_19_iii_xor_eq_core`** (one of the 5–6 GB files named in PR 190): runs 3 nested 8-way `destruct`s (512 branches, 42 surviving `lxor i j = k` cases) with full `cbv` + `ring` under one `Qed`. **Reuse**: `CDFusedBilinear.oct_mul_fused_basis_xor` + `Brown1972ChapterVI.brown1972_lemma_6_15_octonion` (already used at L252–262 of the same file) to reduce the entire proof to a scalar `sign_to_R` identity over `Z`.
2. **`rocq/open/theories/CDFusedBilinear.v:204-225`, `sed_mul_fused_basis_xor`**: proves all 256 pairs with `all: close_sed_fused_case` (`vm_compute` + 16 `ring`s) under one `Qed`. **Reuse**: `sed_mul_lo_pair`, `sed_mul_hi_pair`, `CDSignBridge.oct_basis_mul_xor`, and `oct_conj` on `oct_e k` to reduce 256 16-coordinate `ring` proofs to 4 quadrant cases plus a `Z` sign check.
3. **`rocq/open/verified/C912_RotationComposition.v:11-21`, `C912_rotation_composition`** (5–6 GB file named in PR 190): expands a degree-6 11-variable polynomial into one `ring`. **Reuse**: prove `Quaternion.quat_mul_assoc` and `Quaternion.quat_conj_antimorphism` (quadratic/cubic, mirroring `rocq/open/theories/CayleyDicksonAlgebra.v:150-160`) plus `embed_vec (extract_vec q) = q` for pure `q` (`qw q = 0`), closing rotation composition by 3 rewrites and zero degree-6 `ring`.
4. **`rocq/open/verified/C910_OctonionAlternative.v:40-51`, `C910_octonion_right_alt_basis`** (and `C910_Right_e0..e7.v`): case-splits `i < 8` with `cbv` + `abstract ring`. **Reuse**: `C1542_MorHaStabilityArb.oct_right_alt_gen` (`rocq/open/theories/C1542_MorHaStabilityArb.v:160`) or `Brown1972ChapterV.brown1972_oct_right_alternative_eq` (`rocq/open/theories/Brown1972ChapterV.v:704`) in one `exact`.
5. **`rocq/open/theories/Brown1972ChapterVI.v:125-134`, `brown1972_lemma_6_10_ii_octonion`**: 64-case `oct_mul` `ring`. **Reuse**: `CDSignBridge.oct_basis_mul_xor` + `Nat.lxor_comm` + a `Z` sign-antisymmetry check.

---

#### 4. Conjectures from the doubling reduction (`hypothesis`, pre-screened on 20 random integer triples in `python3 -I`)

For half-sedenions `x = (a, 0)` and `x = (0, b)` (`a, b : CDOct`) and arbitrary `y : CDSed`:
1. **Half-sedenion right alternativity**: `(y x) x = y (x x)` (hence every `sed_e i` is right alternative). Proved by right-side pair lemmas `(c, d)(a, 0) = (c a, d conj(a))` and `(c, d)(0, b) = (-conj(b) d, b c)` plus four cubic octonion identities (`oct_right_alternative`, `conj(a a) = conj(a) conj(a)`, `conj(b)(b c) = c(conj(b) b)`, `b(conj(b) d) = d(conj(b) b)`). *Falsifier*: any `(a, c, d)` or `(b, c, d)` in `CDOct` where `(y x) x <> y (x x)`.
2. **Half-sedenion norm multiplicativity (zero-divisor exclusion)**: `sed_norm_sq (sed_mul x y) = sed_norm_sq x * sed_norm_sq y`, so no nonzero `(a, 0)` or `(0, b)` is a zero divisor. Proved directly from `sed_mul_lo_pair`/`sed_mul_hi_pair` + `OctonionNorm.oct_norm_mul` + `oct_norm_conj` with zero new 16-variable `ring` calls. *Falsifier*: any `(a, 0)` or `(0, b)` and `y` with `|x y|^2 <> |x|^2 |y|^2`.
3. **Half-sedenion inverse properties**: `conj(x)(x y) = |x|^2 y` and `(y x) conj(x) = |x|^2 y` by the same pair reduction. *Falsifier*: any `(a, c, d)` or `(b, c, d)` violating either identity.
4. **Boundary (refuted `computed`)**: left, right, and middle **Moufang** identities all **fail** for both `x = (a, 0)` and `x = (0, b)` against arbitrary `y, z : CDSed` (counterexamples found on random integer triples in `[-2, 2]`), so the pair reduction does not extend to Moufang laws.
