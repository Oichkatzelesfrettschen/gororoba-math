# Gram moment passage and dimension-32 traces

## Brief

The T3 review tests the multiplicities at quartic equality, the two
lift signs, the five source comparisons, the passage from empirical
traces to unbounded tests and the sense of each tail inequality.
Counterexamples include a missing zero weight at order zero, a
sample-dependent limit law, reversed Portmanteau or a cubic square
below 4624 at x ≥ 4. The follow-up tests cover uniformity in the cutoff,
Rocq normalization, and scaling the measure back to the original law.

## Reconciliation

The acting review checks the theorem statements and compares the five
papers at the results cited in docs/gram-limit.md. The A₅ table ends at
66056, with the zero eigenspace omitted only at positive orders.
The comparison concerns the cited results and makes no priority claim.

Neon medium and Muse review fa7bfc184. Both identify the signed
classification, deterministic limits, growth estimate and empirical
window as inputs. GramSigns handles both signs conditional on shape.
The base at dimension 16 uses the separate equality result.
The singleton bound in GramConvex supplies the A₅ cap.
The seven Newton inputs use one fewer norm representative.
The open interval gives an upper bound for every weak cluster law.
The polynomial comparison gives a bound, leaving the probability open.
Z3 and cvc5 both reject q² < 4624 on x ≥ 4 and accept q² < 4625.

Both readers check the 8c2aa53b5 delta. The next moment controls every
positive radius after the same sample-dependent index for each order.
The 559e14802 delta addresses the missing Rocq link from finite sums.
Both readers confirm the common denominator. The statement assumes
positive row sizes everywhere. Only the truncation argument needs
nonnegative entries. The limit of capped moments uses dyadic caps on
powers. The doc clarifies the finite scope and threshold.
The two recorded warnings originate in the Stdlib import. Rocq checks
the row theorems but lacks the probability measure construction.

Neon medium and Muse check rescaling at 0ef6d3681. The pair count
recurrence multiplies by 2k+1, bounded by 2(k+1). Both readers
confirm the inverse scaling and distinguish uniqueness from the
stronger factorial estimate used for the quantitative readout.
The introduction now separates those hypotheses. Lean builds and
replays the local probability instances that Muse questions.
As Neon observes, the atom and strict fraction conclusions alone
need only the window and weak convergence. The separate results
Window.noAtom and Window.strictTailLimit already expose that interface.

Savant stalls on the first three reads and times out on the scaling
delta. The optional GLM route lacks provider authentication.
Neither route supplies a verdict.
