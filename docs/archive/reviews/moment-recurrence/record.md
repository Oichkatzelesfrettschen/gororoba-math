# Rational limit moments by self-row elimination: review record

The review covers GramLimitValue and GramMomentRecurrence, two
claims-ledger rows and one paragraph of docs/gram-limit.md at 8dfb1d533
against main 03b69c6f0. Readers: agy gemini-4-neon-low and opencode
subq-savant-1.4-free on one brief, each read-only, at tier T3
(review_tier.py); the owner's reviewer ruling of 2026-12-19 for this
session (agy Neon low, Savant, the Advisor, no Codex) answers the offer
of further readers, and the Advisor read last. The hosted Codex round is
skipped: Codex usage is exhausted until 2026-12-21.
Both readers pass the six claims with no blocker.

## Findings and disposition

- The cost sentence of the docs paragraph had no measurement (agy nit,
  savant N4). Fixed: `#eval momentValue 4` did not finish
  in 1500 s under a 2 GB cap (one run, Lean 4.35.0), and the paragraph
  states that.
- The ledger note of "Finite moment recurrence" explained the open gap by
  a doubling term that no Lean declaration states (savant N3). Fixed: the
  note keeps the gap and drops the explanation.
- With R empty, selfSign = card R = 0, and limitValue returns 1 where the
  row average is 0 (savant N1). Boundary: limitValue_tendsto requires a
  zero row, which an empty R lacks, so no theorem speaks of that case.
- The docstring of momentValue_small gives the module time, not the time
  of the check (savant N2). Boundary: it states the size of the check
  (codes and rows per order) and the measured build of its module.
- Orders four to six are proved one by one in GramFourthMean,
  GramFifthMean and GramSixthMean and are not evaluated through
  momentValue. Both readers: through moments_eq and uniqueness of limits,
  momentValue 4, 5 and 6 equal 2216/155, 87970/1953 and
  63332348/413385 as theorems; only an evaluation could differ.

## Statements the code suggests

- Zero-row necessity (savant, computed by hand): with A = BitVec 1, two
  rows both true, and one edge of sign -1, selfSign = -2 = -(card R), the
  iterate from 1 is (-1)^n, and limitValue is 0. The zero-row hypothesis
  is therefore necessary for convergence, not a convenience.
- Fuel saturation and the fixed-point equation (both readers,
  hypothesis): for s.card < f, limitAux at fuel f equals limitValue, and
  limitValue is the unique solution of its one-step equation. The
  falsifier is a state where two fuels or two solutions differ. A Lean
  statement of it would license memoized evaluation of the higher orders.
