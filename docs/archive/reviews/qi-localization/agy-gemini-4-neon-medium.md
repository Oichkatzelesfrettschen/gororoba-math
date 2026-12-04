### Review of gororoba-math PR 187 (`rocq: localization of Gaussian ideal membership`, commit `83b94cdc`)

**Verdict:** No blocking defects found. All seven claims hold under source inspection and Rocq 9.3.0 compilation in a scratch copy (`opam exec --switch=rocq-9.3 -- rocq compile -Q . "" -w all,+default`).

---

### Defects (must fix before merge)

None identified.

---

### Observations (ranked by consequence)

1. **Leibniz equality (`@eq R`) blocks setoid rings such as `QArith.Q` and fraction-pair localizations (`hypothesis` / design limit).**
   `rocq/quantum/QiLocalization.v:20` requires `ring_theory rO rI radd rmul rsub ropp (@eq R)`. Standard Rocq constructions of `Q(i)` over `QArith.Q` (`Qeq`) and of `Q(i)[s]_(s)` as fraction pairs `(f, u)` modulo `u2 * f1 = u1 * f2` use setoid equality, not `@eq`. Instantiating `localize` on `Q(i)[s]_(s)` later will require either canonical normal forms or generalizing `QiLocalization.v` to a setoid `req` with `ring_eq_ext` (which `InitialRing.gen_phiZ_morph` at `rocq/quantum/QiLocalization.v:32` already supports).

2. **`v`-independence of `iso_U0`, `iso_target_1`, and `iso_local_gens` is checked in Python, not proved in Rocq (`computed` / `proved`).**
   `ci/quantum-sources/iso_qi_column.py:311-313` rejects any datum involving variable 9 (`v`), and decoding all 7 terms of `iso_U0` at `rocq/quantum/IsoLiftColumn1.v:3197-3204` (`w in {0, 256, 512, 768, 1024, 1280, 1536}`) confirms `iso_U0` depends only on `s2` (variable 1), with constant term `-64` (`computed`). In Rocq alone, however, a reader of `iso_lift_column_1_local` must inspect `iso_U0` or trust the generator to verify that `rho 9 * geval iso_U0 = 1` is non-circular.

3. **No `geval_gscale` lemma for unpacking `iso_target_1` (`proved`).**
   `rocq/quantum/QiLocalization.v:195` proves `geval_gscale_z` but omits `geval_gscale` (`geval (gscale (a, b) f) = (zr a + iR * zr b) * geval f`), although `rocq/quantum/IsoLiftColumn1.v:3240` uses `gscale` inside `iso_target_1`. Adding `geval_gscale` (3 lines) lets downstream proofs expand `geval (iso_target_1 iso_lm_1)` directly.

4. **Header prose in `IsoLiftColumn1.v` drops the explicit disclaimer on the `iso_lift_column_1` paragraph (`proved`).**
   `rocq/quantum/IsoLiftColumn1.v:38-40` (rendered from `ci/quantum-sources/iso_qi_column.py:376-378`) removed `; the substitution is argued here and is not a Rocq theorem`. Lines 45-46 (`this file constructs no ring, and the factor M den dW^2 dN^2 of the target is a unit there because the ring contains Q`) and `rocq/quantum/QiLocalization.v:9-10` accurately disclaim constructing `Q(i)[s]_(s)`, so no false claim is made, but tightening lines 38-40 to note that scalar cancellation and ring construction remain outside Rocq would avoid any misreading.

5. **Minor proof-engineering notes (`proved`).**
   - `rocq/quantum/IsoLiftColumn1.v:50` (`ci/quantum-sources/iso_qi_column.py:215`) imports `Lia` solely for `unfold iso_n; lia` at `rocq/quantum/IsoLiftColumn1.v:13660`; `apply Nat.lt_succ_diag_r` removes the `Lia` import (without changing warnings, since `ZArith` already emits both).
   - Passing 11 section variables positionally to `geval`/`dot`/`localize` at `rocq/quantum/IsoLiftColumn1.v:13653-13661` is verbose but harmless; `QiLocalization.v` defines no `Inductive` or `Record`, avoiding template-polymorphism fragility.

---

### Claims Audit

1. **`geval` ring morphism and `geval_gzero` — confirmed (`proved`, `computed`).**
   `gzero` (`rocq/quantum/QiCofactorCertificate.v:66`) requires `pcoef` to vanish at every exact `list nat` via `mono_eq_dec` (`rocq/quantum/HilbertCellCertificate.v:714-716`), which is stronger than trailing-zero equivalence, so `peval_zero` (`rocq/quantum/QiLocalization.v:150-167`) holds for polynomials of mixed monomial lengths. `mev_madd` (`rocq/quantum/QiLocalization.v:69-75`) matches `madd` padding for arbitrary lengths; `geval_gvar` (`rocq/quantum/QiLocalization.v:221`) guards `(k < n)%nat`.

2. **`in_ideal_qi_eval` — confirmed (`proved`, `computed`).**
   `rocq/quantum/QiLocalization.v:242-250` returns `cs := map geval cofs` with `length cs = length gens`, preventing `dot` truncation, and holds for every commutative ring with `iR^2 = -1`.

3. **`localize` and its `IsoLiftColumn1.v` instantiation — confirmed (`proved`, `computed`).**
   `rocq/quantum/QiLocalization.v:282-295` matches `iso_gens` (`rocq/quantum/IsoLiftColumn1.v:3222-3224`) definitionally with `iso_n = 10`, `k = 9`, `u = iso_U0`. Since `iso_U0` has exponent 0 in slot 9 and constant term `-64`, `rho 9 * geval iso_U0 = 1` is satisfiable (e.g. `rho = 0` on `0..8`, `rho 9 = -1/64` in `Q(i)`).

4. **`iso_lift_column_1_local` statement — confirmed (`proved`, `computed`).**
   `iso_local_gens` (`rocq/quantum/IsoLiftColumn1.v:13646-13647`) is definitionally `gens1 ++ gens2` (4 `J_g` + 1134 `s_r PF'_a`, order and count exact). Cleared factors `iso_M_1 = 32`, `iso_den_1 = 524288`, `iso_dW = 1`, `iso_dN = 1` are explicit in `iso_target_1` and proved nonzero in `iso_scalars_1` (`rocq/quantum/IsoLiftColumn1.v:13630-13631`).

5. **`Print Assumptions` and axiom/cast hygiene — confirmed (`computed`).**
   Compiling `HilbertCellCertificate.v`, `K2CofactorCertificate.v`, `K2CofactorFactored.v`, `QiCofactorCertificate.v`, `QiLocalization.v`, and `IsoLiftColumn1.v` in a scratch directory under `opam exec --switch=rocq-9.3 -- rocq compile -Q . "" -w all,+default` exited 0 (29 s) and printed `Closed under the global context` for `localize`, `iso_lift_column_1`, and `iso_lift_column_1_local`. Zero `Admitted`, axioms, `native_compute`, or new `vm_compute`. Full `ci/check_rocq.sh` and `rocq check` kernel replay: `not rerun`.

6. **Generator fidelity and header prose — confirmed (`computed` / `not rerun`).**
   `GOROROBA_QUANTUM=gororoba-quantum python3 -B -W error ci/quantum-sources/iso_qi_column.py --check` exited 0: `iso_qi_column: IsoLiftColumn1.v fresh; 43 cofactors, 10339 cofactor terms, M = 32` (`computed`). Full `ci/check_quantum_sources.sh` and GitHub PR body text: `not rerun` (offline). Header prose disclaims ring construction (see Observation 4).

7. **Three new rows in `ci/rocq-warnings/allowed.tsv` — confirmed (`computed`).**
   Rows `ci/rocq-warnings/allowed.tsv:853-855` (`deprecated-transitive-library-file-since-Stdlib-9.0`, `disj-pattern-notation`, `using-fallback-loc`) match `ci/rocq-warnings/causes.tsv:5-7`. Tested in scratch copy under Rocq 9.3.0: replacing `ZArith` with `BinInt` at `rocq/quantum/QiLocalization.v:12` still emits `disj-pattern-notation` (from `BinInt`) and `deprecated-transitive-library-file-since-Stdlib-9.0` (transitively from line 13's `Require Import`), while `using-fallback-loc` comes from `Add Ring Rring : Rth.` at line 21 (used by 31 `ring` calls). `IsoLiftColumn1.v` emits no new warnings.

---

### Answers to Questions

- **Scope of `localize` for columns 2-17, span identities, and independence:**
  - *Columns 2-17 & 126 span identities:* Yes (`proved` from `ci/quantum-sources/iso_qi_column.py:242-244` and `iso-lift-column-certificate/README.md` lines 17-34, 80-82). All 17 columns and all 126 span identities share the exact same 1139-element generator list `iso_gens` with the single unit generator `v u0 - 1` at index 4 (`w = 1` in `unit.txt`).
  - *Independence statement:* No (`proved` from `iso-lift-column-certificate/independence.py` lines 1-22). Independence is a non-membership / rank-17 statement proved by mapping into the finite-dimensional graded quotient `A_K = Q(i)[s] / (J0 + (s2^K))` at `K = 3` (`in_ideal_qi_eval` applies in the contrapositive direction, whereas `localize` removes `v u0 - 1`, which does not appear in independence).
- **Cheap smoke-test instance:**
  - Constructing `Q(i)[s]_(s)` in Rocq is nontrivial and blocked by `@eq R` (Observation 1).
  - A smoke test in `Qc * Qc` (canonical rationals `Qcanon`, which have `@eq Qc`) or `Z/5Z` (`2^2 = -1`, `-64 = 1`, `v = 1`) is ~25-40 lines and zero axioms (`hypothesis`). Evaluating at `s = 0` proves `rho 9 * geval iso_U0 = 1` is non-vacuous; evaluating at a non-origin point with `u0(s) <> 0` and `iso_target_1(s) <> 0` also witnesses non-triviality of the RHS.
- **Proof-engineering defects & `file:line` list:** No fragile tactics or universe workarounds found; minor items are listed in Observations 1-5 above.
