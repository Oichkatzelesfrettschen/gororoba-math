# Scalar impedance certificates

The T3 review covers the four real inequalities in
the initial Rocq source at
5ba9b2fdaab19d1526014700eafe098d3962bdd8.
The brief requests arithmetic checks at the endpoints, sign counterexamples
and a comparison with the external analytic hypotheses. The review tests
the transfer of bounds. The differential equation stays outside the kernel.

Neon high reports a quota limit. Sonnet 5.5 high supplies the independent
static review. The in-session review checks the same statements and
reconciles each observation.

| Reader | Finding | Verdict and evidence |
|---|---|---|
| Sonnet | A disk supremum alone fails to give the center correction. | Accepted distinction. The application supplies the stronger pointwise bound 13 times the squared modulus. The center uses modulus m. The Cauchy estimates use 1.27m. |
| Sonnet | Tail positivity alone leaves the sign of the regular energy open. | Accepted distinction. Integration from the regular end gives positive energy. The numerical test requires it separately. Dropping the nonnegative inverse term deliberately covers every admissible exterior datum. |
| Sonnet | The scaled bound can exceed one and needs nonzero frequency for division. | Boundary. The estimate is absolute. Zero uses the limiting bound. |
| Sonnet | The other Newton inequalities hold under the stated inputs. | Confirmed by the kernel and the majorant at m/40. |
| Sonnet | The edge equivalence needs the positive square root. | Confirmed. At u = -2, a = 1 and v = 0 the equivalence fails. |
| In-session | The edge comparison changes sign on either side of equality. | Confirmed by the positive factor four times the sum of the squared edge and squared imaginary part. The zero case gives a contour contact. |

The rocq-9.3 switch compiles with `-w all,+default`.
The two transitive library diagnostics match existing warning causes.
The default `rocq check -silent -o CataldoImpedance` reports predicative Set,
disabled rewrite rules and a subset of the quantum assumption ledger.
The extended assumption prints contain no theory override.

## Hosted placement correction

Hosted review identifies the statement rule in
[the proof reference](../../../statements-and-proofs.md).
These symbolic real inequalities belong in Lean. The
[Lean module](../../../../lean/GororobaMath/Analysis/CataldoImpedance.lean)
supersedes the Rocq source. Its four statements retain the constants and
signs. The transverse theorem drops an unused lower bound on the tail.
The source comparison checks the principal-root restriction explicitly.
The new module builds with warnings fatal. Each axiom report lists only
propext, Classical.choice and Quot.sound.
