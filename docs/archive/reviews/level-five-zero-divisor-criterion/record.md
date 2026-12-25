# Review record: norm law and exact criterion for the zero divisors of level 5

Subject: `lean/GororobaMath/CayleyDickson/LevelFiveNormLaw.lean`,
`lean/GororobaMath/CayleyDickson/LevelFiveCriterion.lean` and their import lines in `lean/GororobaMath.lean`, sha256 of
the modules after the local readers `8581ab6b519b30d9c9484b76510fee39288ddbb9a9a9aebf88e34fdd58e8091a` and
`f86038458a935178c499996a3f63f017bf1fc768555ed8aebc2b9ecfe2f75be4`.

Rounds:

1. agy on Neon (high), read-only, at 899b320e8.
2. Fixes in c33da817b.
3. opencode on deepseek-v4.1-flash (high), read-only, at c33da817b, with the dispositions of round 1.
4. Fixes in b38399e85.
5. The Advisor, on 1af0259e1: the lemma behind crossTerm_self needs one import, so the swap is worth taking.
6. Fix in 06c14220b.

On 06c14220b `lake build --wfail GororobaMath` completes (19805 jobs), the axiom audit reports 39 and 51 declarations and
0 outside the allow list, and `ci/replay_modules.lean` passes on both modules.

| Finding | Source | Disposition |
|---|---|---|
| halves_of_mk_mul_mk_eq_zero repeats the proof behind pairKer_identities | agy | Fixed in c33da817b: a corollary of pairKer_identities. Boundary: the theorem stays, since no other one states the four halves of a product |
| halves_of_mk_mul_mk_eq_zero drops the nonzero norms | agy | Fixed in c33da817b |
| orthoVal_of_dot has two unused hypotheses and a fixed level | agy | Fixed in c33da817b |
| the norm law and the criterion assume stronger classes than their proofs use | agy | Fixed in c33da817b: ordered commutative rings, and a field with a compatible partial order and nonnegative squares |
| section Coordinates and exists_mul_eq_zero_iff_det hold over weaker classes | agy | Refuted: repr_mk_cons_false is stated over a field and mulLeft needs the trivial star, so the compiler rejects both; opencode confirms |
| docstrings of quarticIm and of the three-term identity, two orphaned words | agy | Fixed in c33da817b |
| conjecture: the square of the real part of q is at most 2 times the squared norm of b' | agy | Proved in c33da817b as re_sq_le_of_mul_eq_zero, with the sharper bound by the area |
| bounds by the bivectors p ^ q' - r ^ s' and p ^ s' + r ^ q' | agy | Boundary: a written proof stands in the note of gororoba-quantum pull request 1469; no theorem here |
| the docstring of quartic_eq_zero_iff_of_re_eq_zero names four imaginary halves for two | opencode | Fixed in b38399e85 |
| two docstrings name an order that the statement does not take | opencode | Fixed in b38399e85 |
| crossTerm_self holds without IsDomain and 2 != 0 through mul_mul_self_eq' | opencode, Advisor | Fixed in 06c14220b |
| dot_le_add_of_mul_eq_zero is attained only with zero areas, as far as found | opencode | Refuted: a = 3 e_1 + e_10, b = e_2 + e_9 has rank 28 and 10 = 2 + 2 (3 + 1) |

Open: the coordinate valuations of zero divisors whose second octonion halves have a nonzero real part.
