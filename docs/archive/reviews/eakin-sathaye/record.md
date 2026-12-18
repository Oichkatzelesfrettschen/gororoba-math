# Eakin–Sathaye decomposition of real tower automorphisms

The local round read commit 36099ff1 against base 0c9764268 on the
brief beside this record. Codex (gpt-6.2-sol, high effort) and agy
(Gemini 4 Neon high) read it as the standing T3 pair. The owner then
chose two further readers, grok at high and free Muse, on the same
brief.

- grok reached its six-minute cap with no findings (exit 124).
- Muse returned no verdict. The Go row has no route today
  (`provider.no-route`), and the Zen row refused with
  `provider.free-limit`.
- Under the standing fallback, DeepSeek and HY4 refused with the same
  Zen free limit. The free vibe GLM route stopped at its turn limit after
  its shell calls were denied, with no findings.
- The first rung of the fallback, agy on Claude Sonnet 5.5 high, was
  tried for grok's vacancy on beb3c9140 and returned no report: the
  third-party quota was spent (HTTP 429, reset in 41 hours).
- SubQ Savant on OpenCode Go returned a report. It read the branch head
  c22ce84c0 (the fixes below included), not 36099ff1, since its launcher
  reads the checkout.

Codex and agy confirm the headline statements against the source:
`compatible_rotation`, `left_form`, `product_surjective`,
`exists_rotation_preservesLower`, `productEquiv`, `towerEquiv` and
`towerPermEquiv`. Both solve the sedenion base by hand and get the
three cube roots of unity. Both check the four multiplication cases of
`dihedralPerm` against Mathlib's `DihedralGroup`. Both find that
`automorphisms k` assumes only real linearity and multiplicativity.
Savant confirms claims 1 to 4, confirms claim 5 with a correction to
the brief's wording, leaves the axiom half of claim 6 unchecked, and
calls claim 7 mostly confirmed, where agy finds it partially
falsified (the fixed rows below). Savant had no shell beyond `pwd` and
`ls`, so it read no git history, and it could not read the workspace
guides outside the checkout.

The owner accepted the Neon, Savant and Advisor reads as this pull
request's review on 2026-12-18 and deferred the hosted Codex round,
since its plan usage stands at 4 percent until 2026-12-21.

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
| `left_form` has no docstring | Savant | Fixed |
| "At level four the idempotent unit coefficients" misnames `base_theta` | Savant | Refuted: at level four (n = 1) the coefficient θ lies in `Tower ℝ 1`, the type `base_theta` classifies |
| "Equal orders" overstates how `symmetricEquiv` is built | Savant | Refuted: the sentence states faithfulness first; equal orders are the equal cardinalities the proof uses |
| The terminal `simp [axis]` of CompatibleRotation could be `simp only` | Savant | Kept: the proof-hygiene rule admits a `simp` that closes its goal |
| The brief lists unit and star as conditions of `automorphisms` | Savant | Boundary: brief wording; the carrier requires multiplicativity alone, as the brief's falsifier asks the reader to check |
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
only propext, Classical.choice and Quot.sound. On 768fc7e13, which adds
the `left_form` docstring, EakinSathaye builds with `--wfail` and
replays through `leanchecker`.

## After the review

`sedenion_automorphisms` states the level-four case of `towerPermEquiv`
as a theorem, so the claims ledger can cite it: Aut(S) ≅ Aut(O) × S₃. It
builds with `--wfail`, reports propext, Classical.choice and Quot.sound,
and `leanchecker` replays its module (exit 0). Rows gororoba-open C-028
and the gororoba-quantum statement Aut(sedenions) = G2 × S3 cite it and
read partial: Aut(O) as the Lie group G2, the S₃ action on the three
octonion subalgebras and the map from cd_core's convention to the tower
stay open. The branch merges main at 39ec64c40
before its final gate.

The delta from 39ec64c40 to 20a4f16d5 went to agy on Neon low and SubQ
Savant (OpenCode Go, free, its shell denied); Muse was not reached, since
the launcher stops at the first model that answers. Both confirmed the
statement, the level index and the two partial rows.

| Finding | Reader | Disposition |
|---|---|---|
| The scope note names only the G2 identification as open | agy | Fixed: it names the S₃ action and the cd_core map too |
| C-028 keeps placement `rocq` while citing a Lean proof | Savant | Boundary: placement records the prover the clause assigns; the Rocq statement stays owed |
| `Nonempty` returns no usable map | Savant | Boundary: `towerPermEquiv 1` is the map; the theorem form lets the ledger cite it |
| Build, axiom and replay figures unverified by the readers | Savant | Measured by the session; the readers' shells were denied |

The full gate `sh ci/check.sh` on 20a4f16d5 (the branch merged with main
974fc379f) exited 0 on the compute workstation: 437 tracked modules built
with no warning, 19043 declarations audited with 0 outside the allow list,
437 modules replayed by the kernel and the fixtures rejected, in 7706 s at a
peak of 11.2 GB. The commit status `lean-full-gate` on 20a4f16d5 records it.
The branch then merged main 624544351, whose Cataldo modules lie outside
the import closure of the three new modules; the merge commit on main gets
its own gate.

## Conjectures recorded, not proved here

- For fixed σ the pair (g, θ) of `compatible_rotation` is unique. Codex
  and agy derive this by hand from `coeffAt`, `coeffMul_neg_neg` and
  `pairWith`; Savant derives it from `blocks_inf` and `tens_injective`.
  A Lean lemma would falsify or confirm it.
- An upper split doubling over the definite octonions admits no real
  order-three mixing automorphism. agy argues this by hand from the
  system whose nonzero branch needs b² = −3/4. Codex shows only that the
  displayed rotation fails multiplicativity there, on the image of (x, 0),
  and leaves the classification open. The definite-norm steps
  (`exists_normalize`, `unit_sign`) block a direct port.

## Open

The Rocq replay of the headline statements stays open. Codex and agy
estimate 2,500 to 4,500 Rocq lines on existing `rocq/quantum`
foundations, and Savant 3,000 to 5,000; each estimate is a hypothesis.
