# Review verdict

The kernel checker is sound for its stated global polynomial predicate. Column 1 matches the cleared certificate identity encoded in the generated source. The pull request remains an intermediate result: Rocq does not establish the localization bridge or the semantic binding from the retained Singular inputs to `u0` and `J0`.

Two defects require correction before the generator can claim confined output and complete source binding.

## Ranked findings

1. **SERIOUS — `--out` can overwrite a checkout file through a hard link.**
   `[proved, source inspection]` `ci/quantum-sources/iso_qi_column.py:401` rejects symbolic links and lexical paths inside the checkout, but accepts an existing regular file outside it. An outside hard link to a tracked `.v` file passes lines 405–409; `write_text` at line 440 then truncates the shared inode. The documented confinement guarantee is therefore false. Open the output with exclusive creation or compare device/inode identities against tracked files before writing. Add a hard-link calibration beside the symbolic-link checks.

2. **SERIOUS — the rendering path does not recompute or validate `u0` and `J_g`.**
   `[proved, source inspection]` The generator calls `load_all` at `ci/quantum-sources/iso_qi_column.py:233`. That function recomputes `W` and `N_H`, but reads `U0` and `JG` from `unit.txt`. The generator then copies those values at lines 287–299. The retained checker contains the missing comparisons in `check_column.py:369–410`, but the rendering path never calls `frame_problems` or `unit_problems`. The headers at `rocq/quantum/IsoLiftColumn1.v:13` and `ci/quantum-sources/iso_qi_column.py:7` overstate the live binding. Invoke both validations before rendering, or state that the pin binds exported `unit.txt` values whose provenance rests on a separate retained check.

3. **SERIOUS — the span-time estimate applies the column rate despite measured span-specific overhead.**
   `[hypothesis falsified by the supplied measurements; runs not rerun]` The product ratio is 688,406 / 385,404 = 1.786, while the column compile ratio is 1.802–1.855. Those values support approximately linear large-column scaling and provide little evidence for a superlinear trie term.
   The column rate projects 4,783,355 span products to 299.1–310.6 seconds, which explains the claimed 303–310 seconds. The measured eight-identity block instead projects 633.8 seconds at its aggregate rate. The stated 1.3–1.5 span/column rates for the five large identities project 388.8–465.9 seconds before the small-identity fixed costs. Host load 50 weakens the block wall-time comparison, but it does not support the lower estimate. Literal elaboration, reported as 53% of column 1, is another omitted term. Treat 303–310 seconds as a column-rate lower model rather than an estimate of span compile time.

4. **SLOPPY — “every input is pinned” needs a certificate-input qualifier.**
   `[proved, source inspection]` `PINS` covers the five certificate files at `ci/quantum-sources/iso_qi_column.py:42`. The pinned `check_column.py` imports and executes unpinned `gororoba_quantum/parallel.py`; the rendering path does not call `ordered_map`, so its result currently remains independent of that module after import-time execution. Python-flint, SymPy, `quantum_checkout.py`, and the generator itself also lie outside `PINS`. The defensible claim is “all retained certificate data read for column 1 is digest-pinned.”

5. **BOUNDARY — the final local-ring theorem remains absent, as claim 8 acknowledges.**
   `[proved, diff inspection]` `rocq/quantum/IsoLiftColumn1.v:13626` states global membership over the list encoding of `Z[i][s,v]`. The header explicitly leaves localization as prose at lines 34–37. The result is necessary for the certificate, but insufficient for a kernel-checked claim in the local ring.

## Claims C1–C8

- **C1 Soundness — proved; build not rerun.**
  `rocq/quantum/QiCofactorCertificate.v:96` accumulates
  `f_re - c_re g_re + c_im g_im`; lines 99–100 accumulate
  `f_im - c_re g_im - c_im g_re`. `qcheck` uses `tall 0` at line 103, and `tall0_get` invokes `Z.mod_0_r` at lines 105–106. `qcheck_sound` proves both coefficient identities and the length equality at lines 108–119. `qcheck_in_ideal` states exactly the named implication at lines 121–122. Source inspection found no nonzero modulus.

- **C2 Column statement — proved as encoded; computation not rerun.**
  `rocq/quantum/IsoLiftColumn1.v:3212` constructs four `J_g`, `v u0 - 1`, and 9 × 126 products. The computed length theorem states 1,139 at line 13623. Lines 3216–3231 encode
  \(32\cdot524288\,(H_1-(i/524288)PF_{\mathrm{sel}\,6})\), since `dW=dN=1` and `iso_lm_1=[(6,(0,1))]`. The clearing scalar is 16,777,216 and is nonzero by the computed lemma at lines 13620–13621.

- **C3 Nonvacuity — proved mathematically from the literals; absent as a Rocq theorem.**
  `rocq/quantum/IsoLiftColumn1.v:3187` gives `u0(0)=-64`. The four generators at lines 3196–3202 vanish at the origin, as do every `s_r PF_a`. Evaluation at `s=0`, `v=-1/64` sends `v u0-1` and every other generator to zero in `Q(i)`, while it sends 1 to 1. The global ideal is therefore proper.

- **C4 Mutant — computed, not rerun.**
  `rocq/quantum/IsoLiftColumn1.v:3221` changes only `(0,1)` to `(0,-1)`. The mutant uses the same cofactors and generators at lines 13632–13634. Since the original check accepts the same structural inputs, the changed target is the only source of rejection. The generator selects the first nonzero entry at `ci/quantum-sources/iso_qi_column.py:256`.

- **C5 Binding — partly proved and partly falsified.**
  The five current digests match `PINS`; `sha256sum` reproduced all five values. The generated file hash is `56be901858994b015f77cabe26ebb7a776186b2e599c0a956b7a5afdcb7f1e2a`. The generator checks every lift-map entry at lines 245–255 and the Python identity at lines 271–303. The missing `u0`/`J_g` validations and hard-link containment defect falsify the full claim. `ci/check_quantum_sources.sh:105` mutates rendered output, not these five semantic inputs.

- **C6 Trusted base — source clean; retained verdict not rerun.**
  Searches found `vm_compute` and `Print Assumptions`, with no `Admitted`, `Axiom`, `Parameter`, `bypass_check`, or `native_compute`. The generic soundness theorem uses ordinary proof terms; the toy and column instances use `vm_compute` at `rocq/quantum/QiCofactorCertificate.v:150` and `rocq/quantum/IsoLiftColumn1.v:13626`. `vm_compute` adds Rocq’s bytecode evaluator to the compile-time trusted path. A default `rocq check` independently re-reduces the conversion; the reported closed assumptions and checker verdict were not rerun.
  The four warning rows at `ci/rocq-warnings/allowed.tsv:827` and line 851 are exactly `deprecated-transitive-library-file-since-Stdlib-9.0` and `disj-pattern-notation`. Their recorded causes identify imported-library migration warnings rather than suppressed proof defects.

- **C7 Scaling — measurements not rerun; column model plausible; span estimate unsupported.**
  The two columns support near-linear large-instance scaling. A single run per point does not settle a fixed-cost or curvature model. The 17-column estimate remains a hypothesis because the brief omits the total column product count and per-file elaboration decomposition.

- **C8 Scope — proved by the diff.**
  `git diff origin/main...HEAD` adds only `IsoLiftColumn1.v` for this certificate. Columns 2–17, span identities, localization, and formal frame/source binding remain outside the kernel result.

## Exact localization bridge

Let

- \(K=\mathbb Q(i)\),
- \(R=K[s_1,\ldots,s_9]\),
- \(\mathfrak m=(s_1,\ldots,s_9)\),
- \(I_W=(PF_q\mid q\in\binom{\{1,\ldots,9\}}4)\),
- \(A=S^{-1}R\), where \(S=\{a\in R\mid a(0)\ne0\}\),
- \(D_1=H_1-\frac{i}{524288}PF_{\mathrm{sel}\,6}\),
- \(\iota:R\to A\) the localization map.

The required Rocq conclusion is exactly:

``text
Theorem iso_lift_column_1_local :
  Ideal.mem (iota D_1)
    (Ideal.map iota (J0 + m * I_W)).
``

The bridge lemma should consume the proved global relation

``text
16777216 * D_1 ∈ J0·R[v] + (v*u0 - 1) + m*I_W·R[v]
``

and construct the evaluation homomorphism `R[v] -> A` with
`v |-> (iota u0)^-1`. Its proof uses `u0(0)=-64` to make `iota u0` a unit, kills `v*u0-1`, and cancels the nonzero scalar 16,777,216 in the \(K\)-algebra \(A\). A complete bridge must also identify the rendered `iso_JG` ideal with \(J_0\).

## File organization for columns 2–17

Use one shared generated data module and 16 separate column modules.

- Separate column modules preserve the present kernel trust model, bound each process’s memory, isolate failed certificates, and keep review diffs attributable. Cap parallel compilation by available memory.
- One monolithic file shares imports and common data, but concentrates every large literal and proof in one process. Its failure and review surface become coarse, and peak memory becomes harder to bound.
- Direct compile-time reading of external certificate data moves parsing and byte binding outside ordinary Gallina terms. A plugin widens the trusted path; an unverified external reader proves only a theorem about the data it emitted. Generated Gallina remains the safer mechanism.

## Conjectures

- **Large-column reduction is approximately affine in trie products.**
  Falsifier: three idle-host repetitions of columns 1, 8, and 16 show systematic curvature after separating literal elaboration. Cheapest test: `rocq compile -time-file` plus instruction counts for the `vm_compute` command.

- **Span identities carry a distinct elaboration or per-identity cost.**
  Falsifier: a comparable idle-host block reaches the 303–310 second all-span projection after normalizing by products. Cheapest test: time one large span identity and the eight-identity block under the same load, recording wall time, CPU time, instructions, and command ranges.

- **Shared data plus per-column leaves lowers total elaboration without raising single-process peak memory.**
  Falsifier: a two-column pilot shows equal or higher serial CPU and resident memory after factoring the common definitions. Cheapest test: factor columns 1 and 16 in a scratch branch and compare serial compile and default checker measurements.

## Commands and limits

`git diff --check origin/main...HEAD`, `sh -n ci/check_quantum_sources.sh`, and `shellcheck -S error ci/check_quantum_sources.sh` exited 0. The worktree remained clean. Rocq compilation, `rocq check`, `Print Assumptions`, Python, generator checks, and scaling runs were not run under the brief’s host restrictions. Network access remained unused.
