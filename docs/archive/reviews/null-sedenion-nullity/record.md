# Review record: the nullity of a null sedenion

Tier T3. The change adds `lean/GororobaMath/CayleyDickson/OctonionAssociatorPfaffian.lean` and
`lean/GororobaMath/CayleyDickson/NullSedenionNullity.lean`, their imports in
`lean/GororobaMath.lean`, this record and `checks.py` beside it.

The three goals that `../octonion-associator-kernel/record.md` left open are settled as follows:

- the row of nullity 6: `Tower.finrank_assocSpace_eq_six` gives dimension 6 from the Pfaffians of
  the associator matrix, without the rank of
  `span {1} ⊔ range (mulLeft K 3 (a - m • 1)) ⊔ range (mulRight K 3 (b - l • 1))`, whose own
  dimension stays unproved;
- the generic row at G = 0: `Tower.assocSpace_eq_span` holds for every G;
- null sedenions with `re a = 0`: `Tower.finrank_ker_mulLeft_mk_eq_four` holds whenever
  `1, a', b', a' b'` are independent, with no condition on `re a` or G.

Not proved: the nullity 8 on the row of nullity 6 when `a`, `b` are pure and
`N(a) = N(b) = dot a b = 0`, which row A5-794 of gororoba-quantum
proves by hand and `checks.py` finds on 68 samples, and the nullity when
`1, a', b'` are dependent.

`checks.py` (`python3 -W error checks.py`, standard library only) draws 6000 null sedenions over
each of F_3, F_5 and F_7, computes `dim assocSpace` and the nullity by elimination, and exits 0
when both agree with the theorems and with the exception above. The 35 Pfaffian identities and
the 21 minor formulas were checked symbolically before the Lean source was written. Lean closes
each one inside `Tower.minor_of_pfaffian`, `Tower.pfaffian_of_minor` and
`Tower.pluck_of_assocMatrix`, whose statements are the vanishing forms. A copy of `checks.py` with
`a d` in place of `d a` in the product is rejected.

Checks on Lean 4.38.0-rc2, on a 16 GB cloud host at 16ff82ac8: `lake build --wfail` of
`NullSedenionNullity`, the scoped `#audit_axioms` of both modules (none outside the allow list) and
`ci/replay_modules.lean` on both. The 51 new names are each declared once in
the library. Later commits change docstrings and this record; the hosted `lean` run builds them.

| Finding | Reader and commit | Verdict | Disposition |
|---|---|---|---|
| The two root imports lack `public`, so `GororobaMath` does not re-export the modules | agy (`gemini-4-neon-high`) and opencode (`auto-t3`, iceman), on 9c1375e12 | survives | both lines are `public import` |
| `checks.py` fails `ruff format --check` | agy | survives | formatted |
| The docstring and this record credit three theorems with equalities, while their statements are vanishing implications | agy | survives | both name the vanishing forms |
| `sorted_quadruples` uses `decide +kernel` without its size and cost | agy and opencode | survives | docstring states 4096 quadruples and 0.58 s |
| `associator_self_outer` repeats `Tower.flexible_three` | agy | survives | removed; the proof uses `flexible_three` |
| `main-gate` is red from the nightly Lean run of 2026-12-26 on main | agy | pre_existing | that run predates the repair in pull request 466; a `lean` and a `rocq` run on this head decide the exemption |
| The final tree lacked a name search, an audit and a replay, and the cost of `sorted_quadruples` was read off a whole-file profile | Advisor, on 16ff82ac8 | survives | all three run at 16ff82ac8; the declaration alone takes 0.58 s in the kernel, not 1.01 s |
| The isotropic exception may contradict rows A5-794 and A5-798 | Advisor | refuted | both rows list nullity 8 there; the docstring and this record cite them |
| The body of commit 9c1375e12 says the quick gate passes, while `ruff format` failed there | Advisor | survives | the gate passes from 16ff82ac8 on; the commit keeps its message |

Both readers tested the nullity 4 and 6 theorems with their own implementation of the product over
F_3, F_5, F_7 and F_11 and found no counterexample. agy sampled 8078 null sedenions with
`1, a', b', a' b'` independent, 2206 of them pure and isotropic, and 4875 on the row of nullity 6:
4676 with the last hypothesis, all of nullity 6, and 199 without it, all of nullity 8. The opencode
reader could not open the pull-request body.
