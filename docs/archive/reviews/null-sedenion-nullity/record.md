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
`N(a) = N(b) = dot a b = 0`, which `checks.py` finds on 68 samples, and the nullity when
`1, a', b'` are dependent.

`checks.py` (`python3 -W error checks.py`, standard library only) draws 6000 null sedenions over
each of F_3, F_5 and F_7, computes `dim assocSpace` and the nullity by elimination, and exits 0
when both agree with the theorems and with the exception above. The 35 Pfaffian identities and
the 21 minor formulas were checked symbolically before the Lean source was written; Lean now
proves them.
