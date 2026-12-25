# Review record: coordinate valuations of a vanishing sedenion product

Subject: `lean/GororobaMath/CayleyDickson/VanishingProductValuation.lean`, sha256 after the local readers
`cf75200ab1cbb2d9eb71d365970f3887b6f63be918449a246db5820392765c42`, and its import line in `lean/GororobaMath.lean`.

Rounds:

1. agy on Neon (high), read-only, at ca99b4256; exit 5, since another session added branch entries to the shared git
   configuration during the run; the report is complete and the tree unchanged.
2. Fixes in 847358ad9.
3. opencode on iceman-contributor-free (the weekly allowance of deepseek-v4.1-flash was spent), read-only, at 847358ad9, with the dispositions of round 1.
4. Fix in ab6c12ba0, a docstring.

On ab6c12ba0 `lake build --wfail GororobaMath` completes (19807 jobs), the axiom audit reports 3 declarations and 0
outside the allow list, and `ci/replay_modules.lean` passes on the module. The full Lean gate `ci/check.sh` was not run.

| Finding | Source | Disposition |
|---|---|---|
| the lemma on orthogonal elements assumes a field | agy | Fixed in 847358ad9: a commutative ring with a star |
| the theorem drops the vanishing real coordinates and the nonzero factors | agy | Fixed in 847358ad9 |
| the theorem assumes a linear order through orthoVal_of_dot | agy | Fixed in 847358ad9: a compatible partial order with nonnegative squares |
| the module docstring omits "zero", the product, the index and the sign of the valuation | agy | Fixed in 847358ad9 |
| the commit body of ca99b4256 names no build | agy | Boundary: pushed history stays; the body of 847358ad9 names it |
| the name pairVal_of_dot_eq_zero names no predicate | agy | Fixed in 847358ad9: exists_ne_val_mul_le_of_dot_eq_zero |
| the docstring says "orthogonality" for the condition across the factors | opencode | Fixed in ab6c12ba0 |
| the conclusion names no nonzero coordinate of b and d | opencode | Boundary: `OrthoVal` bounds each coordinate valuation of a by one of b, so it follows; the docstring of ab6c12ba0 says so |
| each coordinate of a c - star d b and of d a + b star c is a vanishing sum, a stronger condition | agy | Boundary: it holds by `Tower.exists_ne_val_le_of_sum_eq_zero` and is no part of the corollary; both readers find it necessary, and whether it is exact is open |
| the product of the leading residues of the two factors vanishes | agy | Boundary: `ValuatedTower` holds that law of the residue map; it is no part of the corollary |
| "attained at two indices" stands for "some other index has a product at least as large" | opencode | Refuted: for the largest product the two agree, and the docstring speaks of the largest |

Checked against Corollary 3 of D4 in the note of gororoba-quantum: pure halves, T1 with a finite least valuation for
each factor, and T2 for each of the six pairs. The counterexample to sufficiency stands in the docstring alone.
