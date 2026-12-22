# Split kernel blocks and the nullity bound at level 4: review record

PR 396 adds `SplitKernelBlocks.lean` and `SedenionNullityBound.lean`, removes two theorems that two modules declared under
one name, and adds a scan for repeated names to `ci/check.sh`. `workspace/review_tier.py` rules read tier T3 (Lean sources
and `ci/`, over 300 changed lines). Both readers of the pair read 9c053c94c on one brief that named each claim and what
refutes it; the brief stays in the ignored `local/`.

## Checks behind the statements

- Exact ranks over `F_5` with `I = 2`, from the sign table of `cd_core.py` of gororoba-quantum and independent of the Lean
  sources: 1,500 operands at level 4 and 400 at level 5. No exception to the split sum, the bound 10, the values 10 and 8 at
  `(p, I p)`, the block nullity `2 ^ k - 2` or the bound `2 ^ k` for elements with scalar parts. The one-block formula
  fails on 696 and 215 of them, as `finrank_ker_mulLeft_mk_smul_self_ne_two_mul` states.
- Two instances over `ZMod 5` in a scratch file evaluate the theorems to 10 at `p = e_1 + 2 e_2` and 8 at `p = e_1`.
- Import behavior of repeated names: ten pairs of scratch modules under Lean 4.35.0, each with and without the `module`
  header. The code read is `subsumesInfo` in `src/lean/Lean/Environment.lean` of the toolchain.
- The scan reports three repeated names on 9a8b4f0ff and one after this change.

## Readers

| Reader | Route | Outcome |
|---|---|---|
| agy `gemini-4-neon-low` | `workspace/agy-review.sh` | report, 1 finding; exact ranks over `F_5` at the named operands and at `k = 1` to `4` for the block nullity |
| opencode `opencode/hy4-flash-free#high` | `workspace/opencode-redteam.sh --visibility public` | refused: the shared Zen free limit was reached |
| opencode `opencode-go/subq-savant-1.4-free#high` | the same | report, 3 findings and 2 notes; its shell was denied, so it checked by reading and by hand |

## Dispositions

| # | Reader | Finding | Disposition |
|---|---|---|---|
| 1 | agy | `map_dot` restates `dot_map` of `StiefelRealZeroDivisor.lean` | Fixed in ec1efce68: removed; the coordinate lemma uses `repr_map` |
| 2 | Savant | two polarization lemmas restate `mul_add_mul_of_re_eq_zero` of `PureDoublingTransport.lean` | Fixed in ec1efce68: one is replaced by that theorem, the other is inlined |
| 3 | Savant | the scan drops a repeated name without a declaration range, and a scan of part of the library passes | Fixed in 8333b3857: only names of the form Lean generates are left out, and the module count equals that of the tracked modules and the root |
| 4 | Savant | the paragraph on repeated names could not be checked without the toolchain source | Refuted: the scratch modules decide each clause it states, and `Expr` equality ignores binder names and kinds; agy read the same source and agrees |
| 5 | Savant | the header of `SplitKernelBlocks.lean` says "minus" where the statement adds a multiple of `1` | Fixed in ec1efce68 |
| 6 | Savant | the docstring of `scalarKer` says "pure", which equals real part `0` only when `2 ≠ 0` | Fixed in ec1efce68 |

The clash of a new lemma name with `AnnihilatorBound.lean` appeared in the first build of the root module, before the
review, and led to the scan.
