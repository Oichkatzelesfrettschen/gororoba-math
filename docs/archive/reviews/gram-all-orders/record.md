# All-order Gram convergence

## Brief

The T3 review covers proofs and numerical inequalities at 9febfd4d4.
Test the assignment denominator, the unused coordinate and order zero.
Check the direction of the open-set inequality, the role of growth,
the maximal-kernel implication and the Rocq enumeration. Seek a
duplicate word, a missing hypothesis or an unsupported precision claim.
The follow-up at 9274df35c tests recovery of the partner slot, empirical
strict convergence and the moment cutoff.

## Reconciliation

The acting review checks the fixed denominator, the scaled bound for
uniqueness and the dependence of the tail on compression. The owner
selects Neon medium and free Muse. Both read the proof changes and
the follow-up. Static reviews share the supplied replay evidence.

| Reader | Finding | Disposition |
|---|---|---|
| Muse | The normalization need only converge at fixed order. | Accepted. In walk_limit the independent starting vertex contributes one factor of the dimension even at order zero. Theorem normalization fixes k before taking the limit. |
| Both | Growth and compression play different roles. | Accepted. Theorem target_limit needs neither. Represents includes support, integrability, moments and pairing growth. Scaling gives determinacy. MeanCompression remains an input to limiting_window. |
| Both | The halves need complex dependence. | Accepted. Theorem converse_of_complex takes the universal hypothesis for the full tower. Its scope includes dimension 32. The separate dimension-16 base does not require that hypothesis. |
| Neon | Several sufficient hypotheses exceed local needs. | Boundary. The universal line assumption matches signed_converse. The common integrability hypothesis serves all orders. The nonzero assumption in halves makes the input explicit. Minimal hypotheses remain separate. |
| Both | Real limits have no general rational evaluation or numerical error certificate. | Fixed in 9274df35c. The notes distinguish truncation from rounding and give the first bound below one. |
| Neon | The empirical strict convergence implication needs a separate theorem. | Fixed in 9274df35c. Theorem empirical_tail applies GramWindow.lean, Window.strictTailLimit, to empirical_limit under MeanCompression. |
| Both | Counting words does not establish the trace expansion. | Partial. Neon gives a constant-slot mutation. Theorem distinct now excludes duplicates by recovering both slot and source. Rocq still needs the signed walk limits and trace expansion. |
| Both | The initial evidence omits Rocq replay and imported statements. | The follow-up includes Rocq compilation and kernel replay. The Stdlib import produces the two warnings registered in allowed.tsv. Lean replays the five changed proof modules with imports. Static readers do not independently check those imports. |
| Both | Check the cutoff against the definition. | GramApproximation.lean defines momentMass with j below 8·64^n. In seriesTerm the index m/2 is at most j since m ≤ 2j+1. The highest indices at n = 1 and 3 are 511 and 2097151. |
| Both | Label the scalar solver checks. | Z3 and cvc5 each reject the negated quarter turn under both balance equations. Each accepts it after dropping 2uv = 0. The pair (4/3,5/3) witnesses that control. Lean proves the scalar implication separately. |

The follow-up readers accept recovery and the conditional strict limit.
The references to GramOrders.v and GramPassage.v resolve in rocq/quantum.
The latter covers finite rows. The current Rocq replay targets GramOrders.
The proof of complex dependence and the finite compression estimate
remain outside these checks.
