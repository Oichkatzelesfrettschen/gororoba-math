**Defects — Must Fix**
1. **Low consequence: one new warning allowance is unnecessary.** `[computed]`
- `rocq/quantum/QiLocalization.v:12` imports the umbrella module `ZArith`, producing `deprecated-transitive-library-file-since-Stdlib-9.0`; the change adds its allowance at `ci/rocq-warnings/allowed.tsv:853`.
- A write-free Rocq run replaced that import with `ZArith.BinInt PeanoNat` and loaded the complete source unchanged otherwise. Output ended with `Closed under the global context`; the deprecated warning disappeared, while `disj-pattern-notation` and `using-fallback-loc` remained.
- The current import probe prints both the deprecated and disjunction warnings. The refined import prints only the disjunction warning.
- Fix `rocq/quantum/QiLocalization.v:12` and remove `ci/rocq-warnings/allowed.tsv:853`. The theorem is unaffected; the defect only widens the warning ratchet contrary to its stated removal policy.

**Claim Verdicts**
1. **`geval` preserves every operation named in the brief.** `[proved]`
- Addition, negation, subtraction, multiplication, integer scaling, one, and bounded variables are proved at `rocq/quantum/QiLocalization.v:176`, `:179`, `:182`, `:185`, `:195`, `:218`, and `:221`.
- `gzero` means exact coefficient zero for every list-valued monomial at `rocq/quantum/QiCofactorCertificate.v:66`; `pcoef` uses exact list equality at `rocq/quantum/HilbertCellCertificate.v:714`.
- Trailing-zero monomials may evaluate equally while remaining distinct to `pcoef`. This makes `gzero` stronger than semantic zero, not weaker. `peval_zero` therefore remains sound at `rocq/quantum/QiLocalization.v:150`.
- `gvar n k` outside the range can denote the wrong semantic variable, but `geval_gvar` and `localize` both require `k < n`; see `rocq/quantum/QiLocalization.v:221` and `:282`.

2. **`in_ideal_qi_eval` is non-vacuous and retains coefficient alignment.** `[proved]`
- The witness is explicitly `map geval cofs`, and its length is transported from the certificate at `rocq/quantum/QiLocalization.v:242`.
- The exact length equation prevents `dot` from silently accepting a truncated coefficient list. `dot` itself truncates at `rocq/quantum/QiLocalization.v:229`, but the theorem proves equal lengths before using it.
- The proof applies `geval_gzero` to the exact residual and rearranges the ring equation at `rocq/quantum/QiLocalization.v:246`.
- The `Zmod 5` smoke instance below supplies a nonzero model, so the result does not hold only through the zero ring.

3. **`localize` removes the intended generator, and its inverse hypothesis is satisfiable.** `[computed]`
- Its distinguished generator is exactly `gsub (gmul (gvar n k) u) (gone n)` at `rocq/quantum/QiLocalization.v:282`.
- The generated instance has `iso_n = 10`, `k = 9`, and generator `v*u0-1` at `rocq/quantum/IsoLiftColumn1.v:55` and `:3222`.
- `iso_U0` contains no `v`; the generator rejects such a datum at `ci/quantum-sources/iso_qi_column.py:309`.
- A write-free Rocq theorem instantiated the result over `Zmod 5` with `i = 2`, all `s` variables zero, and `rho(v) = 1`. Rocq reduced `i² = -1` to `4 = 4`, reduced `u0` to `1`, and produced the full existential conclusion. This defeats the vacuous-hypothesis falsifier in a nonzero ring.
- The intended characteristic-zero local-ring instance remains unconstructed.

4. **`iso_lift_column_1_local` has the claimed cleared-target statement and exact local-generator list.** `[proved]`
- `iso_gens` is `iso_JG ++ [v*u0-1] ++ products` at `rocq/quantum/IsoLiftColumn1.v:3222`.
- `iso_local_gens` is the same first and final lists with only the middle generator removed at `rocq/quantum/IsoLiftColumn1.v:13646`.
- Counts are four germ generators plus `9 * 126 = 1134` products: 1138 local generators versus 1139 original generators.
- The target retains the clearing factor through `iso_target_1` at `rocq/quantum/IsoLiftColumn1.v:3237`; the header exposes `M`, `den`, `dW`, and `dN` at `rocq/quantum/IsoLiftColumn1.v:34`.
- The theorem statement at `rocq/quantum/IsoLiftColumn1.v:13649` exactly concludes an evaluated combination of that cleared target.

5. **Both requested assumptions reports are closed, with no new trust bypass.** `[computed]`
- A write-free Rocq 9.3.0 load printed `Closed under the global context` for `localize`.
- The same load printed `Closed under the global context` separately for `iso_lift_column_1` and `iso_lift_column_1_local`.
- A source search found no `Admitted`, `admit`, `Axiom`, `Parameter`, `Conjecture`, `native_compute`, unchecked cast, or bypass attribute in either changed Rocq source.
- `QiLocalization.v` uses no `vm_compute`. The regenerated file adds no new `vm_compute`; its existing certificate and mutant computations remain unchanged.

6. **The generator renders the tracked source byte for byte, and the header bounds its scope.** `[computed]`
- Command: `GOROROBA_QUANTUM=... python3 -B ci/quantum-sources/iso_qi_column.py --check`
- Output: `IsoLiftColumn1.v fresh; 43 cofactors, 10339 cofactor terms, M = 32`; status 0.
- `ci/check_quantum_sources.sh:80` registers this generator/source pair.
- The header states that the file constructs no local ring at `rocq/quantum/IsoLiftColumn1.v:42`.
- The full unscaled conclusion in `Q(i)[s]_(s)` remains mathematical prose: the file supplies the generic bridge, while the local-ring construction and cancellation of the clearing unit remain outside Rocq.

7. **The warning-cause ledger is complete, but the claim that all three rows are irreducible is false.** `[computed]`
- All three categories have causes at `ci/rocq-warnings/causes.tsv:5`, `:6`, and `:7`.
- The deprecated import warning is removed by the one-line import refinement described under the defect.
- `disj-pattern-notation` remains emitted by `ZArith.BinInt`.
- `using-fallback-loc` remains emitted twice by `Add Ring Rring : Rth` at `rocq/quantum/QiLocalization.v:21`; removing it requires replacing the custom-ring automation, not a one-line tactic spelling change.

**Applicability**
- **Remaining sixteen columns:** `[proved]` `localize` fits. The generator uses one shared `iso_gens` construction for every column at `ci/quantum-sources/iso_qi_column.py:206`, and `gens1/gens2` allow the distinguished generator at any list position.
- **The 126 span identities:** `[proved]` the bridge fits any formalized span membership using the same `J_g`, `v*u0-1`, and `s_r PF_q` generators. The retained span record uses those same generator families.
- **Independence:** `[proved]` the bridge does not fit. Independence is a quotient-rank statement plus cancellation of an arbitrary local unit, not membership with one distinguished zero-valued generator. The mechanism is described in `$GOROROBA_QUANTUM/docs/evidence/a5-exceptional-fibers/working/runs/iso-lift-column-certificate/independence.py:11`. It needs a separate localization/quotient independence theorem.

**Instance Cost**
- **`Zmod 5` smoke test:** `[computed]` cheap—roughly ten lines using the repository’s existing pattern at `rocq/quantum/CdTwistedProduct.v:230`. It catches an impossible inverse hypothesis and a wrong `v` index.
- **`Q(i)` rational-point smoke test:** `[hypothesis]` modest—define Gaussian rationals over canonical rationals, prove one `ring_theory`, and evaluate at the origin with `v = -1/64`. Expect tens of lines.
- **`Q(i)[s]_(s)` localization:** `[hypothesis]` not cheap. It needs a polynomial-ring carrier, localization equivalence, ring operations, the unit criterion, and the canonical valuation. It would prove the intended instance rather than merely smoke-test satisfiability.

**Proof Engineering**
- `[proved]` No fragile universe or template-polymorphism workaround appears in the change.
- `[proved]` `localize` is stronger in ambient-ring generality but narrower in mechanism than its name may suggest: it is an evaluation/specialization lemma, not a localization construction or universal property.
- `[observation]` Tactics such as `injection L; trivial` at `rocq/quantum/QiLocalization.v:257` are terse but passed Rocq 9.3 and introduce no semantic weakness.
- `[not rerun]` `.vo` compilation and `rocq check` were not run because the explicit read-only constraint forbids creating build artifacts and the worktree contains no project objects. Write-free source loading executed every proof and assumptions command under Rocq 9.3.0.
- `[computed]` `git diff --check origin/main...HEAD` passed; the worktree remained clean at `83b94cdc41ede6d69d3e834b0fc67f295363ffab`. Network, browser, MCP, and subagent use: none.
