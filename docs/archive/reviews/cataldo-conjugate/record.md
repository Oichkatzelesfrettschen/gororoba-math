# Conjugation of the exterior columns

The T3 review at 81bed02f7 covers `CataldoConjugate.lean`, four new
rows of the exterior ledger and the section "Real base data" of the
analysis note. Three readers receive one brief with eight claims:
codex on gpt-6.2-sol high, agy on Gemini 4 Neon high and grok on
grok-4.7 high in the review sandbox. The acting review was recorded
before any report was read. The Muse free route failed before reading
(provider.no-route), and grok replaced it on the owner's choice.

All three readers find the four Lean claims proved as stated:
`star_product`, `star_branch` with `real_branch`,
`translated_reality` and `conj_translated`. The fix revisions
525d5cde9, 04a34c82a and db11e106b change prose, rows, note text and the
visibility of one lemma. The Advisor read the reconciliation last and
raised the positive-height ordering and the unverified note sentences,
both fixed in db11e106b.

## Findings and dispositions

- Uniform control in stiffness (codex, agy, grok). The note requires
  it and the upper-zero row omitted it. Fixed in 525d5cde9: the new row
  uniform-jet bounds the connection remainder, angular variation and
  off-axis error along the zero path, and upper-zero depends on it.
- Positive height in upper-zero (agy). `projected_secant` and the
  slope hypothesis of `normalized_width` need 0 < Y, and its sign comes
  from q/S > 0 through `positive_prefactor`. Fixed in db11e106b: the new
  row neutral-slope identifies q at the neutral columns, positivity
  depends on it in place of slope, upper-zero depends on positivity, and
  slope keeps the bound at the zero alone.
- Reality of S and P (agy). `positive_prefactor` and
  `normalized_width` take S and P as real numbers. Fixed in 525d5cde9:
  real-data now covers Q, S and P.
- Slope wording (codex). `projected_secant` fixes q as the real part
  of Q_z at (C,0). Fixed in 525d5cde9: the slope row reads
  q = Re Q_z(C,0).
- Note diagnosis (codex, agy). The punctured complex scale filter of
  `moving_window` already contains small positive real scales.
  `ProjectedCoefficients` drops the throat equation and 0 < b < a.
  Without the equation, the jets of f + λg keep its conditions and
  change Q to Q − λS (codex counterexample). Fixed in 525d5cde9: the
  note names the interface as the obstruction and states the proposed
  three-step route. Refuted in part (agy): the filters of b and a in
  `neutral_exterior_contact` still give 0 < b < a; db11e106b corrects the
  note and the real-selection row, and marks the route as hypotheses.
- Docstrings (codex, agy, grok). They omitted "near zero", the
  bracket 327/100 ≤ C ≤ 105/32, the indicial equation, the positive
  first scale, the limit of the family and u(0,0) = 0. Fixed in
  525d5cde9. In 04a34c82a the reality row also names the bracket and the
  zero constant coefficient.
- Declaration count (agy). The first commit body says ten public
  declarations. The module exports ten theorems and two definitions.
  Fixed: the audit at 525d5cde9 covers all twelve, and its commit body
  says twelve. The earlier commit keeps its text.
- Duplicate basis extension (agy). `basis_ext'` repeated the private
  `basis_ext` of `CataldoSymmetry`. Fixed in 04a34c82a: the original is
  public, no other module declares the name, and the copy is gone.
- Agy exit 5. Only the tracking entries of the primary checkout's Git
  config changed during the run, the class that a concurrent
  worktree operation writes. The report is kept.

## Routes recorded for the open rows (hypotheses)

- agy: uniqueness of a real physical series and induction on total
  degree in `ColumnAt` determine the selected columns globally once
  the constant coefficients vanish. This would make real-selection
  independent of `ColumnBranch`.
- codex and agy: the normalized throat modes are real for real (c,z).
  The singular mode follows the A(x)² = xW² argument. The regular mode
  has a Wronskian with its conjugate that vanishes at the throat.
- grok: after a real-scale selected family exists, `energyMode` is
  real at real arguments, and conjugation passes through
  `throat_project`. Schwarz reflection alone cannot start from
  Q(C,0) = 0, since Q(c,z) = iz satisfies it (codex, agy).

## Evidence

Warning-strict build of `GororobaMath.Analysis.CataldoConjugate`,
`leanchecker` replay of it and of `CataldoSymmetry`, and twelve
standard-axiom reports at 04a34c82a.
Two mutations fail: a complex translation in `translated_reality`
and a complex gap in `star_branch`. `ci/check_cataldo.py` reports 192
obligations, 182 theorem references, ready: real-selection,
uniform-jet. `sh ci/check.sh --quick` passes.
