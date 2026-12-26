# Claims rows of the note on coordinate valuations of zero divisors

`docs/notes/topics/surreal-number-core-and-valuation-law.md` of gororoba-quantum, read at ab6ca6806, enters the claims
ledger with 20 rows. The readings are of the declaration statements on main at 29af81bec. A Lean build did not run for
this change, which edits no proof; the dispatched full Lean gate is green on b32abd53e, which holds the same six modules.

| Statement | Status | What the declarations state |
|---|---|---|
| D1 birthday count | owed | none; elementary count of binary strings; scripts/surreal_core.py checks it through day 10 |
| D3 border rank over a Hahn field | owed | none; written transfer proof; Mathlib holds no border rank |
| D4 theorem | proved | `exists_isLeftZeroDivisor_val_iff` |
| D4 corollary 1 | proved | `nrm_halves_eq_of_isLeftZeroDivisor` |
| D4 corollary 2 | proved | `exists_isLeftZeroDivisor_nrm_halves` |
| D4 corollary 3 | proved | `halves_of_mk_mul_mk_eq_zero`, `val_halves_of_mk_mul_mk_eq_zero` |
| D4 three halves in a plane | proved | `mk_mul_mk_ne_zero_of_repr_eq_zero` |
| D4 pattern with signs | owed | none; written proof from four coordinates of the product and N(c) = N(d) |
| D5 theorem | proved | `val_re_le_nrm_of_mul_eq_zero`, `nrm_mk_sub_re_le`, `nrm_eq_of_mul_eq_zero`, `exists_ne_val_mul_le_of_mul_eq_zero`, `mk_swap_mul_eq_zero`, `re_halves_eq_zero_of_mk_mul_eq_zero` |
| D5 sharper real-part bound | proved | `re_sq_le_of_mul_eq_zero`, `re_sq_le_two_mul_of_mul_eq_zero`, `four_mul_halfArea_le` |
| D6 theorem | proved | `mk_isLeftZeroDivisor_level_five_iff` |
| D6 corollary 1 | proved | `mk_isLeftZeroDivisor_level_five_iff_of_re_eq_zero` |
| D6 corollary 2 | proved | `exists_isLeftZeroDivisor_level_five_val_iff` |
| D6 corollary 3 | proved | `sq_sub_le_and_sq_dot_le_of_mul_eq_zero` |
| D6 corollary 4 | partial | `re_sq_sub_mul_le_of_mul_eq_zero`, `val_re_mul_nrm_le_of_mul_eq_zero`; the bound in the coordinates of p, q, r and s, by the ultrametric inequality, is not stated in Lean |
| D6 corollary 5 | owed | none; written proof; scripts/surreal_derive.py checks the product on 40 elements |
| D6 regularity at x' | owed | none; written proof; exact rank 32 at e = 1/1000 |
| D6 real part of G | proved | `sq_sub_sub_wedgeSubSq_eq_of_mul_eq_zero` |
| D6 monomial condition | proved | `monomialBalanced_of_mul_eq_zero` |
| D6 regularity at x | proved | `mk_mk_mul_ne_zero_of_dot_eq_zero` |

- T1: the least coordinate valuations of the two halves agree and are finite. T2: the least alpha_i + beta_i is attained
  at least twice or is infinite. Lean writes valuations multiplicatively, so least becomes largest and infinite becomes 0.
- The Lean theorem of D4 assumes a linear order, a convex surjective valuation and square roots of nonnegative elements,
  which every real-closed field with a convex valuation onto its value group meets.
- L1 of D5 follows from the sharper `val_re_le_nrm_of_mul_eq_zero` with `nrm_mk_sub_re_le`.
- Corollary 2 of D6 is placed for q_0 = s_0 = 0. The remark that the vectors of Q(z) = 0 with free q_0 and s_0 follow
  from the proof of D4 stays outside the row.
- The negative examples of the note (e_1, e_2) (e_3, e_4), e_1 + e_18 + e (e_3 + e_19) and the balanced element of
  Corollary 3 are exact computations of its script and have no row.

## Validation

- `python3 -I ci/check_claims_ledger.py` exits 0.
- `python3 -I ci/claims/expected_sources.py` with both checkouts exits 0 on 1664 sources.

## Reviews
