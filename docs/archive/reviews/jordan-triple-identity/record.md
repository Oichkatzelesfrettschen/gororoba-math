# Review record: the Jordan triple identity and the alternative laws

Pull request 439. Tier T3 (a path under `lean/`). `agy` on gemini-4-neon-high read 689a6b118, opencode on
deepseek-v4.1-flash read bf9c20db9 with the first dispositions, and the Advisor read 3af088610 with every disposition.

## Brief

One brief, with the head and the dispositions changed for the second reader. Its claims, each with a falsifier:

1. `JordanTripleOn` is the Jordan triple identity of the literature, and the factor 2 of `tripleProduct` multiplies both
   sides by the same number.
2. `IsAlternative.triple_identity` needs no hypothesis on 2 and no unit, and covers the starred identity through
   `b -> star b`, `y -> star y`.
3. The defect at `(y, 1, x, 1, x)` is `4 ((x x) y - x (x y))`; for the second reader, its polarized form
   `tripleProduct_sub_eq_associator`.
4. `Tower.jordanTripleOn_iff_isAlternative` covers every subalgebra, the zero one included, and uses its hypotheses.
5. `Tower.jordanTripleOn_univ_iff` has the exact range `k <= 3`.
6. Names, text and import follow the repository's rules, and no lemma of the library already states a result.

## Findings

| Finding | Reader | Verdict | Action |
|---|---|---|---|
| The level theorem and its helper ask for a linearly ordered field that their proofs do not use | Neon | survives | bf9c20db9: every commutative ring with the identity as star and `4 != 0`; the helper is gone |
| The difference named in a docstring is not a theorem | Neon | survives | bf9c20db9: `tripleProduct_sub_eq_associator` |
| The subalgebra theorem asks for a linear order | Neon | survives | bf9c20db9: a partial order with monotone addition and nonnegative squares |
| The subalgebra theorem may extend to an ordered integral domain | Neon | boundary: its proof divides by the norm; the extension scales by it instead | none |
| The order cannot be dropped: a subalgebra over the complex numbers satisfies the identity and is not alternative | Neon | survives | stated in the docstring as computed; part 3 of `checks.py` |
| Two docstrings omit the monotone addition | DeepSeek | survives | 3af088610 |
| `triple_identity` can close by `linear_combination` | DeepSeek | survives | 3af088610 |
| The level theorem may read `k <= 3` or `4 = 0` | DeepSeek | boundary: the divisibility of every defect by 4 is computed at level 4 alone | none |
| The root module has not been compiled with the import | Advisor | survives | the root build below; it also showed that the split file lacked a tactic import |
| Results of namespace `IsAlternative` stand in a Cayley-Dickson module | Advisor | survives | 4857877b3: `Alternative/TripleIdentity.lean` |
| A comparison script may be owed for `triple_product` of gororoba-open | Advisor | refuted: `tripleProduct` is defined for every star product and makes no statement about that function | none |

## Verification

On Linux x86-64 with Lean 4.38.0-rc2 and Mathlib v4.38.0-rc2, at df68f1472:

- `lake build --wfail GororobaMath AxiomAudit`: exit 0, 19793 jobs.
- `#audit_axioms` on both modules, imported through the root: 14 and 6 declarations, 0 outside the allow list.
  `IsAlternative.triple_identity` rests on `propext` alone.
- `lean/audit/RepeatedNames.lean`: `Tower.card_bitVec` alone, which the gate accepts.
- `ci/replay_modules.lean` on both modules: PASS.
- Altered statements that fail to compile, at 3af088610: the sign of the middle term flipped, `k <= 4` for `k <= 3`, the
  factor 4 for 2 in `tripleProduct_sub_eq_associator`.
- `python3 -I checks.py` (this directory): the eight-term certificate; the identity and the alternative laws agree on
  all 67 spans of basis elements closed under the product at dimension 16; the complex subalgebra.

The changes after 3af088610 move three lemmas to their own file and add two imports; the statements keep their text.

## Prior work

No novelty is claimed. A web search found Loos, Alternative Triplesysteme (Math. Ann. 198, 1972), as related work; the
paper was not opened.
