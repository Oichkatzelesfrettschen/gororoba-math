# Eakin–Sathaye decomposition of real tower automorphisms

The local round read commit 36099ff1 against base 0c9764268 on the
brief beside this record. Codex (gpt-6.2-sol, high effort) and agy
(Gemini 4 Neon high) read it as the standing T3 pair. The offer of
further readers through the question tool is open, and the pair's
reads are the complete local round until the owner answers it.

Both readers confirm the headline statements against the source:
`compatible_rotation`, `left_form`, `product_surjective`,
`exists_rotation_preservesLower`, `productEquiv`, `towerEquiv` and
`towerPermEquiv`. Both solve the sedenion base by hand and get the
three cube roots of unity. Both check the four multiplication cases of
`dihedralPerm` against Mathlib's `DihedralGroup`. Both find that
`automorphisms k` assumes only real linearity and multiplicativity.

## Findings and dispositions

| Finding | Reader | Disposition |
|---|---|---|
| Item 7 of the scope notes still read "partial" | agy | Fixed: item 7 names `productEquiv` and `towerPermEquiv` |
| The sign correction negates both V and θ, not θ alone; `pure_mul` covers pure pairs only | codex, agy | Fixed in the prose |
| `swap_perp` carries an unused unit hypothesis and a dead binding | codex, agy | Fixed: hypothesis and binding removed |
| `exists_rotation_preservesLower` docstring calls the obligation open | codex | Fixed |
| The Rocq replay item omits `towerPermEquiv` | agy | Fixed |
| Module docstrings omit the doubling convention and the upper-half conjugation of `tens` | agy | Fixed: each module states `Tower.mk_mul_mk` |
| The axiom report of `towerPermEquiv` and `symmetricEquiv` is unrecorded | codex, agy | Fixed: both report propext, Classical.choice and Quot.sound on 64e83e6cf |
| `hc` and `hd` of `coeff_sign` follow from the other hypotheses | codex | Kept: the single caller supplies them, and a derivation inside the lemma changes no headline |
| `hxn` of `coeff_sign` stands at the end of its parameter list | agy | Kept: order only |
| `ci/headline-results.tsv` has no row for the decomposition | codex | Boundary: a headline row needs a Rocq partner and a challenge configuration, which wait for the open Rocq replay |

The session also found escaped backticks in the docstrings of the three
modules, which rendered as literal backticks; a separate formatting
commit removes them.

## Validation

`sh ci/check.sh` passed on 36099ff1 (Lean 4.35.0, Mathlib v4.35.0, ruff
0.14.11): the `--wfail` build, the axiom audit of 19,013 declarations and
the kernel replay of 436 tracked modules, with both fixtures rejected.
On the fix commit 64e83e6cf the three modules build with `--wfail`, each
replays through `leanchecker`, and the eight headline declarations report
only propext, Classical.choice and Quot.sound.

## Conjectures recorded, not proved here

- For fixed σ the pair (g, θ) of `compatible_rotation` is unique. Both
  readers derive this by hand from `coeffAt`, `coeffMul_neg_neg` and
  `pairWith`. A Lean lemma would falsify or confirm it.
- An upper split doubling over the definite octonions admits no real
  order-three mixing automorphism. agy argues this by hand from the
  system whose nonzero branch needs b² = −3/4. Codex shows only that the
  displayed rotation fails multiplicativity there, on the image of (x, 0),
  and leaves the classification open. The definite-norm steps
  (`exists_normalize`, `unit_sign`) block a direct port.

## Open

The Rocq replay of the headline statements stays open. Both readers
estimate 2,500 to 4,500 Rocq lines on existing `rocq/quantum`
foundations; the estimate is a hypothesis.
