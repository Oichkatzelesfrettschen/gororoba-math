### Verification (commit `476dd3665`, clean tree)

- `lake build --wfail GororobaMath.CayleyDickson.CommonKernelParity` on the compute workstation: `Build completed successfully (9066 jobs)` (`measured`).
- `lake env lean --run ../ci/replay_modules.lean GororobaMath.CayleyDickson.CommonKernelParity`: `PASS GororobaMath.CayleyDickson.CommonKernelParity` (`measured`).
- `#print axioms` on `Module.even_finrank_of_mul_self_eq_neg_one`, `CayleyDickson.Tower.mul_iota_mul_eq_zero_of_mul_eq_zero`, and `CayleyDickson.Tower.even_finrank_ker_mulLeft_inf`: each reports `[propext, Classical.choice, Quot.sound]` (`measured`).
- `sh ci/check.sh --quick` locally: exit 0 (`shellcheck`, `check_signal_traps`, `ruff`, `check_headline_results` 110 rows, `check_claims_ledger` 1384 rows, `actionlint` all pass; `measured`). Hosted `quick` workflow on PR 155 (`quick`, `build`, `rocq-changed`, `main-gate`): all 4 `SUCCESS` (`measured`).
- Independent scratch probe (`Probe.lean` under workstation scratch, exit 0, `PROBE_ALL_PASS`): verified all generality strengthenings and next-target sketches below (`proved`).

### Findings (ranked by consequence)

1. **Unnecessary specialization to `ℝ` and `[LinearOrder K]`, breaching `AGENTS.md:356` (Claims 1, 2, 3 partial fail).**
   - [AGENTS.md:356](WORKTREE/AGENTS.md#L356) requires stating each theorem at the generality its proof has.
   - [CommonKernelParity.lean:69-83](WORKTREE/lean/GororobaMath/CayleyDickson/CommonKernelParity.lean#L69-L83) fixes `Tower ℝ (j + 1)` and routes through `ScaledPairAnnihilator.mul_cs_mul_eq_zero` (`[Field K]`). Using `ScaledPairAnnihilator.re_halves_eq_zero_of_mk_mul_eq_zero` and `DoublingUnit.mul_unit_mul_eq_zero` (already on `main` at parent commit `1da881d80`), the exact same proof holds over every ordered commutative domain with trivial star and nonnegative squares (`ℤ`, `ℚ`, `ℝ`, etc.) — verified in `probe_mul_iota_general` (`proved`).
   - [CommonKernelParity.lean:88-100](WORKTREE/lean/GororobaMath/CayleyDickson/CommonKernelParity.lean#L88-L100) fixes `ℝ` and a binary intersection. The same proof holds over every field `K` with `[StarRing K] [TrivialStar K] [PartialOrder K] [IsOrderedAddMonoid K]` and `hsq : ∀ t : K, 0 ≤ t * t` (matching [AnnihilatorBound.lean:83-84](WORKTREE/lean/GororobaMath/CayleyDickson/AnnihilatorBound.lean#L83-L84)) and any indexed intersection `⨅ i, ker (mulLeft K (j + 1) (a i))` — verified in `probe_even_finrank_iInf` (`proved`).
   - [CommonKernelParity.lean:43-57](WORKTREE/lean/GororobaMath/CayleyDickson/CommonKernelParity.lean#L43-L57) requires `[LinearOrder K] [IsStrictOrderedRing K]`, whereas the determinant argument needs only `hnsq : ∀ c : K, c * c ≠ -1` (via `det (-1) = det ((-1 : K) • 1) = (-1)^dim`), which holds over non-orderable fields such as `ZMod 3` — verified in `probe_even_finrank_of_not_sq_neg_one` and `probe_zmod3_not_sq_neg_one` (`proved`).

2. **BDI citation fails on the page (Claim 4 fail).**
   - [CommonKernelParity.lean:24-25](WORKTREE/lean/GororobaMath/CayleyDickson/CommonKernelParity.lean#L24-L25) states: "Row A5-671 ... states the evenness from the same complex structure; the paper derives it in Lemma 9.9 and Proposition 9.10."
   - In Biss, Dugger, and Isaksen (`arXiv:math/0511691`, checked against [literature-math_0511691.txt:718-780](WORKSPACE/gororoba-quantum/docs/local/a5-failed-runs/reviews/data-review/codex/literature-math_0511691.txt#L718-L780)), **Lemma 9.6** (lines 718–724) and **Lemma 9.9** (line 769) derive the evenness of `Ann(x)` and `Ann(a) ∩ Ann(b)`. **Proposition 9.10** (lines 771–780) derives the upper bound `dim Ann(x) ≤ 2^n - 4n + 4` (giving `≤ 4` at `A_4`, which is why `A5-671` cites Prop. 9.10 for `dim Ann(x) <= 4 in A_4`, not for evenness). Remove Proposition 9.10 from the evenness attribution and cite Lemma 9.6 and Lemma 9.9 (`measured`).

3. **Scope gap relative to `A5-671` (Claim 3 boundary).**
   - `A5-671` ([ledger.tsv:649](WORKSPACE/gororoba-quantum/docs/evidence/a5-exceptional-fibers/ledger.tsv#L649)) asserts that for sedenion zero divisors `p, q ∈ A_4`, `ker L_p ∩ ker L_q` is complex and has dimension `0, 2, or 4`. `even_finrank_ker_mulLeft_inf` establishes only `Even (finrank ...)` (the PR body acknowledges the omitted `dim ≤ 4` bound under Residual risk). Combining it with `AnnihilatorBound.finrank_ker_mulLeft_add_le` closes the `{0, 2, 4}` trichotomy in ~10 lines (`probe_sedenion_common_kernel_values`, `proved`).

4. **Commit-body line length exceeds 72 columns (workspace rule breach).**
   - `git show -s --format=%B 476dd3665` reports a 130-column body line (`measured`), violating [WORKSPACE/AGENTS.md:119](WORKSPACE/AGENTS.md#L119) ("Commit-body lines wrap at 72 columns"). Because the commit is pushed and force-push is forbidden, record as a boundary on `476dd3665` and wrap any follow-up commit at 72 columns.

5. **Minor docstring and PR-body inaccuracies (Claim 4).**
   - [CommonKernelParity.lean:18-19](WORKTREE/lean/GororobaMath/CayleyDickson/CommonKernelParity.lean#L18-L19) describes `Module.even_finrank_of_mul_self_eq_neg_one` as applying to "A finite-dimensional real space ... and a real square is nonnegative", contradicting lines 30 and 43–45 (ordered field).
   - PR 155 body (`Validation`) reports `CommonKernelParity` and `GororobaMath` as "both complete (9,150 jobs)"; `CommonKernelParity` alone is 9,066 jobs (`measured`).

### Claim verdicts

- **Claim 1 (`Module.even_finrank_of_mul_self_eq_neg_one`):** Sound, standard axioms, replay PASS, terminal `simp` at `:49` (`proved`/`measured`). Over-constrained hypothesis (`[LinearOrder K] [IsStrictOrderedRing K]` vs. `∀ c : K, c * c ≠ -1`).
- **Claim 2 (`CayleyDickson.Tower.mul_iota_mul_eq_zero_of_mul_eq_zero`):** Sound; `x = 0`, `y = 0`, and `j = 0` (`ℂ`) handled cleanly; level index `j + 1` matches BDI `A_n` (`n ≥ 1`) (`proved`). Fails generality (`ℝ` instead of any ordered domain with `hsq`) and ignores `DoublingUnit.mul_unit_mul_eq_zero`.
- **Claim 3 (`CayleyDickson.Tower.even_finrank_ker_mulLeft_inf`):** Sound at every `j : ℕ` (including `j = 0` and `j = 3` sedenions) (`proved`). Covers the evenness half of `A5-671` (not the `≤ 4` bound); fails generality (`ℝ` and 2 elements instead of any ordered field and arbitrary `⨅`).
- **Claim 4 (docstring, citations, rules):** Fails on Prop. 9.10 citation (`:25`), real-space vs. ordered-field prose (`:18-19`), generality (`AGENTS.md:356`), and 130-col commit body (`WORKSPACE/AGENTS.md:119`). Passes SPDX header, `module`, `@[expose] public section`, convention docstring, `GororobaMath.lean:62` import, terminal-only `simp` (`:49`, `:100`), and `namespace Module` precedent (`QuaternionModule.lean`).

### PR body, commit, and headline-row assessment

- **PR body & draft state:** Conforms to [WORKSPACE/AGENTS.md:98,113-121](WORKSPACE/AGENTS.md#L98-L121) and [reference.md:220,262-269](WORKSPACE/gororoba-infrastructure/workspace/reference.md#L220-L269): `isDraft: true`, `component: mechanism` title, four required sections in indicative present tense, exact commands with `not run` marks, no AI attribution (`measured`). Only defects are the minor job-count conflation in `Validation` and the unwrapped 130-col commit body.
- **Headline row?** **No.** [gororoba-math/AGENTS.md:303-325](WORKTREE/AGENTS.md#L303-L325) requires every new row of `ci/headline-results.tsv` to land with a Rocq partner; none of the BDI Section 9–10 real-algebra modules (`AnnihilatorBound`, `ScaledPairAnnihilator`, `DoublingUnit`) are headline rows, and [ci/claims/ledger.tsv:1222](WORKTREE/ci/claims/ledger.tsv#L1222) places the parent W8 claim `A5-667` in Lean alone.

### Next PROOF-68 target (cheapest from this parity theorem)

Two immediate ~10-line corollaries (both compiled and verified in `Probe.lean`, `proved`):

1. **Full BDI Lemma 9.9** (sharpening `AnnihilatorBound.finrank_ker_mulLeft_mk_le_add_inf` from `2 ^ k - 1` to `2 ^ k - 2` using evenness on both sides; holds over every ordered field `K` once `even_finrank_ker_mulLeft_inf` is generalized):
   ```lean
   theorem finrank_ker_mulLeft_mk_le_sub_two_add_inf
       (hsq : ∀ t : K, 0 ≤ t * t) {j : ℕ} {a b : Tower K (j + 1)} (h : mk a b ≠ 0) :
       finrank K (LinearMap.ker (mulLeft K (j + 1 + 1) (mk a b))) ≤
         2 ^ (j + 1) - 2 + finrank K ↥(LinearMap.ker (mulLeft K (j + 1) a) ⊓
           LinearMap.ker (mulLeft K (j + 1) b))
   ```
2. **Sedenion `A5-671` trichotomy** (combining `even_finrank_ker_mulLeft_inf` at `j = 3` with `AnnihilatorBound.finrank_ker_mulLeft_add_le` at `n = 4`):
   ```lean
   theorem sedenion_common_kernel_finrank_mem {p q : Tower ℝ 4} (h : p ≠ 0 ∨ q ≠ 0) :
       let d := finrank ℝ ↥(LinearMap.ker (mulLeft ℝ 4 p) ⊓ LinearMap.ker (mulLeft ℝ 4 q))
       d = 0 ∨ d = 2 ∨ d = 4
   ```
The remaining background search tasks completed with exit 0 and no findings beyond the report above.
Addendum from the completed `PROOF-68` lookup: in addition to the two corollaries above (full BDI Lemma 9.9 and the sedenion `{0, 2, 4}` trichotomy closing target 7 / `A5-671`), the cheapest next distinct `PROOF-68` target is **target 5** (statement 13 of [a5-nullity-transitions/README.md:109-112](WORKSPACE/gororoba-quantum/docs/evidence/a5-nullity-transitions/README.md#L109-L112)): for nonzero `y = mk p q` over an ordered ring with `hsq`, `ker L_y` meets both halves `{(c, 0)}` and `{(0, d)}` in `ker L_p ∩ ker L_q` (`AnnihilatorBound.mul_eq_zero_of_mk_mul_mk_zero` already proves the forward lower-half direction, and `mul_eq_zero_iff_rev` + `mul_eq_zero_iff_star_mul_eq_zero` close both iff statements and hand their common dimension directly to `even_finrank_ker_mulLeft_inf`; `hypothesis`, not yet compiled in scratch):

```lean
theorem mk_mul_mk_zero_iff_and_mk_zero_mul_iff (hsq : ∀ t : R, 0 ≤ t * t)
    {k : ℕ} {p q c d : Tower R k} (h : mk p q ≠ 0) :
    (mk p q * mk c 0 = 0 ↔ p * c = 0 ∧ q * c = 0) ∧
    (mk p q * mk 0 d = 0 ↔ p * d = 0 ∧ q * d = 0)
```
