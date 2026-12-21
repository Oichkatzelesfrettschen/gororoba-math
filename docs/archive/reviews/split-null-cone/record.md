# Review record: half nullity on the split null cone

Pull request 379 (`cayley-dickson-split-null-cone`), reviewed head b3429c83e. Tier T3 (proof paths). The workspace reader pair read it: `agy` on gemini-4-neon-low, and opencode on muse-ember-1.1-free. On the owner's pick, opencode subq-savant-1.4-free read it as well; its fallback chain of free Go and Zen rows, then NVIDIA, went unused. The Advisor reviews last.

## Brief

One brief went to all three readers. It listed five claims, each with a falsifier:

1. `Tower.two_mul_finrank_ker_mulLeft_of_dot_self_eq_zero` holds with the hypotheses `k <= 3`, `(2 : K) != 0`, `a != 0` and `dot k a a = 0`, over a field with the identity star. The falsifier is a hypothesis that is unused or one whose omission keeps the statement true.
2. The argument in the module docstring is the proof's argument.
3. The non-vacuity sentence is correct: over the complex numbers at levels 1 to 3, over a finite field of odd order at levels 2 and 3, and at level 1 exactly when -1 is a square.
4. The module follows `AGENTS.md` and `docs/statements-and-proofs.md`.
5. `Tower.finrank_ker_mulLeft_lt` needs no further hypothesis.

It also asked whether `(2 : K) != 0` can be weakened, and what the nullity of a nonzero sedenion of norm 0 is over the complex numbers.

## Verification

On the compute workstation, Lean 4.35.0, at b3429c83e:

- `lake build --wfail GororobaMath.CayleyDickson.SplitNullCone`: exit 0.
- `#audit_axioms GororobaMath.CayleyDickson.SplitNullCone`: 8 declarations, 0 outside the allow list.
- `lake env leanchecker --fresh GororobaMath.CayleyDickson.SplitNullCone`: exit 0 in 1781 s. A first run under a 1500 s cap ended at the cap with exit 124.
- Hosted checks on the head: `build` (1 h 8 min, which builds the root module), `quick`, `main-gate` and `rocq-changed` all pass.

Commit 11ac58479 changes the proof of `star_mul_mul_add_of_le_three` and the choice of a nonzero coordinate. Its evidence is the build, audit and replay above.

## Level 4 over the complex numbers (computed)

All three readers answered the level-4 question; Savant conjectured a nullity of 8 throughout. An exact rank of the left-multiplication matrix in the Gaussian integers settles it. The computation used fraction-free elimination over BigInt entries and the product `(a, b) (c, d) = (a c - star d b, d a + b star c)`, and gave these values:

| Element | Norm | Nullity |
|---|---|---|
| `e1 + i e2`, level 3 (theorem: 4) | 0 | 4 |
| `1 + i e1` | 0 | 8 |
| `e1 + i e2` | 0 | 8 |
| `e1 + i e8` | 0 | 8 |
| `e1 + i e9` | 0 | 8 |
| `e1 + i e10` | 0 | 4 |
| `e1 + e10`, real control (Biss, Dugger and Isaksen: 4) | 2 | 4 |
| `e1`, invertible control | 1 | 0 |

At level 4, norm 0 does not fix the nullity. A level-4 statement needs a parameter such as purity or the rank of `C_z`.

## Dispositions

| # | Finding | Readers | Disposition |
|---|---|---|---|
| 1 | Every hypothesis of the main theorem is used. `2 != 0` fails over F_2 at level 2: `a = 1 + e1 + e2 + e3` has norm 0 and nullity 3 | all | survives as confirmation |
| 2 | `k <= 3` is sharp: at level 4 over C, norm-0 elements have nullity 4 or 8 | agy, Muse | survives as confirmation (computed above); a level-4 statement is new work |
| 3 | The docstring argument matches the proof | all | survives as confirmation |
| 4 | The non-vacuity sentence is correct | all | survives as confirmation; a formal instance over a split field stays open |
| 5 | The module follows the repository rules | all | survives as confirmation |
| 6 | `finrank_ker_mulLeft_lt` could be stated over a nontrivial commutative ring | Muse, Savant | boundary: the statement has the generality of its proof, since `Submodule.finrank_lt` needs a division ring; a ring statement needs another proof, such as base change to the fraction field |
| 7 | The summary bullets omit `k <= 3` and `2 != 0` | Muse | refuted: the prose above the bullets states both, and the theorems carry them |
| 8 | `star_mul_mul_of_le_three` is declared in both `AlternativeIdentities.lean` and `OctonionMoufangLoop.lean` | Muse | boundary, pre-existing: an environment that imports both holds one constant of that name, owned by `AlternativeIdentities` (measured with `getModuleIdxFor?`), and the root build passes; why the second declaration adds no constant is open |
| 9 | `IsLeftRegular 2` gives nothing over a field, and the proof inverts 2 | all | survives as an answer |
| 10 | The level-4 nullity on the null cone is always 8 | Savant | refuted by `e1 + i e10` (nullity 4) |
| 11 | Import `AnnihilatorSymmetry` directly for the `dot` lemmas | Savant | refuted as a defect: the library imports transitively, and no rule asks for direct imports |
| 12 | The docstring omits `dot_star_self` | Savant | boundary: a proof step, not part of the argument |

Findings: 12, with repeats across readers counted once. 5 survive as confirmations and 1 as an answer, 3 are refuted, and 3 are boundaries. The module is unchanged.
