# Gram limits and findings placement

The T3 review covers 1282eb50a. Read the three findings at c720db57c,
the Gram transfer at 77f092a828, the placement clauses and
`TwistInvariantForm.lean`. Check whether the cited theorem has the stated
hypotheses, whether a computation implies the claimed generality and
whether the proof obligations cover each conjunct. Return a locator,
evidence class, falsifier and remedy for each gap. The acting review,
Neon high and Grok 4.7 high read separately.

## Findings

- A5-728 reports 1,522 generators after 27,249 seconds in the first
  resumed round. Both readers distinguish its fiber from saturation.
  The second round times out. The row keeps its stalled classification.
- A5-741 needs the characteristic-zero fiber identification as well as
  both real arc inclusions. Both readers identify the missing equality.
  Grok questions which theorem the instance would specialize. The
  proposed Lean obligation is a graph closure and curve selection
  argument for semialgebraic sets. Its application to the negative
  slice and the fixed fiber certificate remain owed. The rank and
  assignment checks alone prove neither conjunct.
- Neon identifies the risk of extending A5-745 to unrestricted forms.
  The source README under "Findings-ledger row" states the symmetric
  classification. Its G(Q) comparison describes a finite test set.
  The acting and Grok readings agree that the three declarations cover
  the symmetric result. The note repeats symmetry in the existence
  clause. The commutator is pure by `re_mul_comm`, so extending Q by
  zero on scalars leaves the product unchanged. Linearity makes
  `twMul` twice the source product. Over the reals the common factor
  cancels in the skew equation. This is a convention check outside
  the declarations. The ledger claims neither a separate Lean theorem
  for the halved syntax nor a classification of nonsymmetric forms.
- Both external reviews identify missing obligations for the fourth
  moment. Annihilation, the recurrence, its six initial values and
  the two small levels belong to the numerator row. The limit and
  the spectral exclusion have separate rows. A finite fit alone
  would miss a deviation at the next level.
- The fifth moment needs the sphere factor, contraction, terminal
  weights and pairing certificate. The support cap has its own pin.
  The difference is 6926461/7567875. The sign of this difference
  leaves positive mass above four undecided.
- Neon flags stale placement counts. The README now gives a query
  over the findings rows and distinguishes the new Gram claims.

## Checks

The acting session runs `python3 -I ci/check_claims_ledger.py` and
`python3 -I ci/claims/expected_sources.py` with both source checkouts.
All 1497 locators resolve. The five new digests cover lines 26, 54,
66, 153 and 154 of the Gram README. The previous findings pins stay
unchanged. The checks resolve names and bytes. The source reading
determines the scope of the proof.
