# Review record: bentness and row sums of the sign table (PR 375)

Tier T3 (a proof). Readers on one brief (local/reviews/sign-table-bent/brief.md, ignored): agy on
gemini-4-neon-low read d89bc5fa7 (PR 374, closed and republished as PR 375 with a commit body that wraps at 72
columns and carries the build evidence); opencode-go/subq-savant-1.4-free read the same module at 30b794a58 with its
shell refused; the Advisor reads last. The hosted Codex round is omitted (owner, 2026-12-18; Codex usage spent until
2026-12-21).

Build evidence: `lake build --wfail GororobaMath.CayleyDickson.SignBent`, the scoped `#audit_axioms` (62 declarations,
none outside the allow list) and the kernel replay (`ci/replay_modules.lean`, PASS) on Lean 4.35.0 at e1403509c.

## agy (gemini-4-neon-low)

| Finding | Disposition |
|---|---|
| Claims 1 to 5 (transform, bentness, row sums, docstring, proof hygiene) | hold (proved by the reader) |
| The commit body of d89bc5fa7 exceeds 72 columns and omits the build evidence | survives: republished as 30b794a58 under a new branch, since the harness denies a force-push |
| The docstring omits `k ≥ 1` for `sum_abs_rowSum` | survives: stated |
| The docstring states an unproved distance corollary and loosens the recursion's signs | survives: the corollary is labeled unproved, the recursion reads `±2` and `0` or `±4` |

## Savant (opencode-go/subq-savant-1.4-free)

| Finding | Disposition |
|---|---|
| Claims 1 to 5 | hold (proved by the reader) |
| The row-sum sentence does not say where the off-diagonal 2 comes from | survives: the terms `p = 0` and `p = r` are named |
| `signWalsh_values` is missing from the main results | survives: listed |
| `simp_rw [sum_bitVec_succ]` is the one non-terminal simp-family step outside `simp only` | boundary: it rewrites by one named lemma, which no change of the simp set moves |

## agy repair pass (gemini-4-neon-low, diff 30b794a58..02d6075af)

The Advisor read the module last and found that it proved bentness of `negSign k p q` while the law reads the
translate table `sign k p (r ^^^ p)`; 02d6075af adds `shiftWalsh_eq` and `shiftWalsh_sq`. A short agy pass on that
diff reports no defect and proves its five claims (table alignment with `rowSum`, unconditional statements, parity
additivity, docstrings and hygiene, commit bodies). The run exited 5 because this record changed in the tree while
the reader ran; the state file shows that edit alone.

| Finding | Disposition |
|---|---|
| Claims 1 to 5 | hold (proved by the reader) |

Kernel replay: `lake env lean --run ../ci/replay_modules.lean GororobaMath.CayleyDickson.SignBent` prints `PASS`.

## Further readers (owner, 2026-12-19: vibe, grok, a free Nemotron, free Muse and free DeepSeek, as available)

One brief (local/reviews/sign-table-bent/final/brief.md, ignored) at head 1b458d103. vibe ran
`zai-glm-5-3-flash-vibe-free` interactively in tmux in the review sandbox; grok ran through `workspace/grok-review.sh`;
opencode ran `opencode/nemotron-3.5-lightning-free` after `opencode/nemotron-3.5-super-vl-free` refused. Muse
(`opencode/muse-ember-1.1-free`) and DeepSeek (`opencode/deepseek-v4.1-flash-free`) did not run: the OpenCode Zen free
limit refused both at 00:56 and again at 01:10 UTC on 2026-12-20.

| Reader | Finding | Disposition |
|---|---|---|
| vibe | Claims 1 to 4 and 6 hold | holds |
| vibe | The associator mean needs the ±1 normalization, which the tree does not state | refuted for the law (gororoba-quantum `gororoba_quantum/cd_scaling.py` defines it as the mean basis associator sign); the statement now stands in Lean as `sum_intSign_assocPhase` (48ee1c1d1) |
| vibe | `simp_rw [sum_bitVec_succ]` | boundary, as above |
| vibe | The record cites evidence at 02d6075af while the head is 1b458d103 | refuted: 1b458d103 changes this record alone; the evidence line now names the final head |
| vibe | Conjecture: the signs of the transform follow a cons recursion | survives: a direct computation of H S H agrees at every coefficient for k = 1 to 7, and `signWalsh_cons_of_ne` and `signWalsh_cons_zero` (3926dea9f) prove it |
| vibe | The sign is multiplicative in one frequency only through k = 2 | consistent with a sampled check: the dual equals the sign table under a relabeling drawn from {a, b, a XOR b} with three quadratic corrections only for k ≤ 2 (k = 1 to 6 tested) |
| grok | Claims 1 to 4 and 6 hold | holds |
| grok | The law's n is the doubling count in (7 * 2^(n-2) - 3) / 2^(3n-4) and the dimension in (n - 2)(n - 4)(n + 6) | survives in the PR body: the body and `sum_intSign_assocPhase` name the dimension n = 2^m and the doublings m apart |
| grok | Conjecture: the same sign recursion | survives: proved, as above |
| Nemotron | Claims 1 to 6 hold | holds |
| Nemotron | Conjecture: a sign relation between W(a, b) and W(b, a) | refuted as a restatement of `signWalsh_cons`; superseded by the proved recursion |

## agy repair pass (gemini-4-neon-low, diff 1b458d103..3926dea9f)

| Finding | Disposition |
|---|---|
| Claims 1 to 5 (associator corollary and its symbols, dual recursion, import graph, hygiene, commit bodies) | hold (proved by the reader) |
| `signWalsh_cons_of_ne`'s docstring does not name `B` as the sign bit | survives: e1403509c names it |
| The mean's exponents are negative at m = 1 | holds as stated: the identity holds over the rationals for m ≥ 1 |

## Advisor

| Round | Item | Disposition |
|---|---|---|
| 1 | The PR body's sign table of the translated transform disagrees with the module | survives: `shiftWalsh` and `shiftWalsh_eq` (02d6075af) state the translate's transform as the original's at (a XOR b, a) |
| 1 | The validation names no kernel replay | survives: `replay_modules.lean` reads PASS at e1403509c, with `lake build --wfail` and `#audit_axioms` (62 declarations, none outside the allow list) |
| 1 | A T3 change takes an offer of further readers | done: the owner named vibe, grok, a free Nemotron, Muse and DeepSeek (2026-12-20 00:54 UTC) |
| 1 | The associator-mean law stands only in the quantum tree | survives: `sum_intSign_assocPhase` (48ee1c1d1) |
| 1 | PROOF-284 has no closure decision | owner, 2026-12-20: close it with a successor row |
| 2 | The record has no Advisor section | survives: this table |
| 2 | The claims ledger may owe SignBent rows | boundary: the three laws are stated in gororoba-quantum `gororoba_quantum/cd_scaling.py` and a review record, outside the sources `ci/claims/README.md` admits (claim registry, theorem index, evidence READMEs, topic notes, findings ledger), so no row is owed |
| 2 | Closing PROOF-284 by commit and digest needs a fully gated main commit | carried to the closure: the row cites the merge commit once its full Lean gate and Rocq push run are green |
| 2 | The mismatch count D(D-1)/2 of PROOF-284 law 1 (two values) is unproved here | carried to the successor row with the multiplication count (D^2 - D + 4)/2 and the 10-doubling horizon |

## Root-import clashes

The hosted `build` at 7fd8a05df failed on the root module `GororobaMath`, which imports every module: main's
`TwoTermGramMoment` (merged after the branch point) defines a ring-valued `Tower.bsign`, and `SignCode` already
exported `Tower.sum_bitVec_succ` with another statement. The integer sign is now `Tower.intSign` and the split sum
`Tower.sum_bitVec_cons_split`. A name audit of all 31 SignBent declarations against main finds no other full-name
clash (`GramTransition`'s `parity` lives in `Tower.Projection`). On the workstation, `lake build --wfail` of
SignBent passes (9058 jobs), and a file importing SignBent, SignCode, TwoTermGramMoment and GramTransition elaborates.

## Evidence at the final head

At 3fd8e7a95, on the workstation: `#audit_axioms GororobaMath.CayleyDickson.SignBent` reads 62 declarations, 0 outside the allow list; the kernel replay prints `PASS`; the module text equals that at e1403509c after mapping `intSign` and `sum_bitVec_cons_split` back and deleting whitespace (equal md5).
