# Review record: coordinate valuations of the zero divisors of the sedenions

Subject: `lean/GororobaMath/CayleyDickson/SedenionZeroDivisorValuation.lean` and its import line in
`lean/GororobaMath.lean`, sha256 of the module after the local readers
`7fe789565f506289dc4a24a72794889c8ee0e17c1ce185470188cbb39ee0d94c`.

Rounds:

1. agy on Neon (high), read-only, at c9e5f3667.
2. Fixes in 5040cb2e9.
3. opencode on deepseek-v4.1-flash (high), read-only, at 5040cb2e9, with the dispositions of round 1.
4. Fixes in 3eb2374cd and 80c439ea9. On 80c439ea9 `lake build --wfail GororobaMath` completes (19767 jobs), the axiom
   audit of the module reports 15 declarations and 0 outside the allow list, and `ci/replay_modules.lean` passes.
5. The Advisor, on 35ea9eeaa with the reconciliation below: no finding on the module.

| Finding | Source | Disposition |
|---|---|---|
| exists_isLeftZeroDivisor_nrm_halves needs no order on K | agy | Fixed in 5040cb2e9, through exists_mul_eq_zero_star_eq_neg |
| val_dot_self and the nrm_halves theorems assume a linear order | agy | Fixed in 5040cb2e9: a compatible partial order with nonnegative squares |
| the finite-sum lemmas assume a field | agy | Fixed in 5040cb2e9: rings. Boundary: the index stays a Fintype, since a Finset is its subtype instance |
| docstrings omit surjectivity and the identity star | agy | Fixed in 5040cb2e9 |
| exists_isLeftZeroDivisor_nrm_halves carries an unused TrivialStar | opencode | Refuted: without it smul_mul_assoc' fails to elaborate, since scaling a right factor brings in the star of the scalar |
| exists_mul_eq_zero_star_eq_neg is stated over a field | opencode | Fixed in 3eb2374cd: every nontrivial star ring |
| exists_nonneg_val_eq is stated over a field | opencode | Fixed in 3eb2374cd: a ring with a compatible linear order |
| satisfiability of the hypotheses of the equivalence | agy, opencode | Boundary: Hahn series over the reals with rational exponents satisfy them; stated in the pull request, not proved in the library |
| the coordinate condition on both factors does not give a vanishing product | agy, opencode | Boundary: each reader gives a counterexample; no theorem here states the converse |

Open: the converse for pairs, that is, the coordinate valuations of vanishing products, has no statement here.
