# Review record: necessary conditions on the zero divisors of level 5

Subject: `lean/GororobaMath/CayleyDickson/LevelFiveNecessaryConditions.lean`, sha256
`9ef3f482f87c63990651c268356df7bfdbd0a5c782199100d838e4c74e21f017`,
`lean/GororobaMath/CayleyDickson/VanishingProductPlane.lean`, sha256
`2d2cc1773f62d6a7dc2960599d92ba29bba3205490148d3e50768e6102155859`, and their import lines in `lean/GororobaMath.lean`.

Rounds:

1. agy on Neon (high), read-only, at 7dfd3106e.
2. Fixes in e11ad9244.
3. opencode on iceman-contributor-free (the weekly allowance of deepseek-v4.1-flash was spent), read-only, at e11ad9244,
   with the dispositions of round 1.
4. A docstring in 88b6dc04e.
5. The Advisor, at 88b6dc04e: no finding on the modules; this record lacked its round.

With main at 168db8e73 merged, the root module failed to import: two modules that landed on 2026-12-25 export names that
older modules hold, `Tower.mul_star_mul_unit` (`PotentCounts`) and `Tower.pairEquiv` (`MorenoKernel`).
aa7e1b320 and 776f82da7 rename the newer ones, in `SedenionKernelGenerators.lean` and `DoublingSequences.lean`; no
statement or proof step changes. At 776f82da7 `lake build --wfail GororobaMath AxiomAudit` completes (19835 jobs), the
axiom audit reports 50, 2, 15 and 38 declarations for the two new and the two renamed modules with 0 outside the allow
list, and `ci/replay_modules.lean` passes on the four. The full Lean gate `ci/check.sh` was not run.

| Finding | Source | Disposition |
|---|---|---|
| four theorems assume a nonzero left factor that they do not need | agy | Fixed in e11ad9244: `Tower.criterion_of_mul_eq_zero` covers 0 |
| unequal norms are stronger than Q(z) != 0 | agy | Fixed in e11ad9244 |
| linear orders and fields where a partial order or a ring suffices, level 3 where every level works | agy | Fixed in e11ad9244 |
| the two units need not differ | agy | Fixed in e11ad9244 |
| the regular elements repeat the proof of the bound | agy | Fixed in e11ad9244: they follow from the valuation form |
| the valuation of 2 and the vanishing real part are proved again | agy | Fixed in e11ad9244 for 2; the real part is a lemma at every level, and the inline proof in `LevelFiveNormLaw.lean` keeps its pinned bytes |
| `sum_mul_mul_mul` and `dot_eq_add_of_repr_eq_zero` are short wrappers | agy | Boundary: each is used three times or more |
| docstrings: the part of G that `quarticRe_eq` states, the trivial star, two meanings of one symbol | agy | Fixed in e11ad9244 |
| the name `mul_ne_zero_of_nrm_lt` names no subject | agy | Fixed in e11ad9244 |
| the pull-request text omits the tier, a reason and the branch of the evidence | agy | Fixed in the text |
| the real part of G = 0 bounds Y by X and the inner product | agy | Adopted in e11ad9244: `Tower.sq_sub_sub_wedgeSubSq_eq_of_mul_eq_zero` |
| the plane example has coordinates with a lone term | opencode | Refuted: the reader counts the four half products; the terms are products of single coordinates, and each nonzero coordinate has two. The docstring now says so |
| the identity from the real part stands in a section with an order | opencode | Boundary: the criterion it uses needs the order |
