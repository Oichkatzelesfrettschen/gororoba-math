# Rotated comparison and contour transfer

The T3 brief tests the disk, normalization, cancellation of singular
terms, observability of the exact samples and the status of the
physical connection at 2de69ff04. The acting check finds the common
static term cancels because the second bracket has weight z/q. The
projection uses the conjugate of the limit. The signed Wronskian
itself remains bilinear.

Neon high times out at five minutes. Sonnet high returns a quota
refusal. Go Muse high returns a static report.

| Reviewer | Finding | Disposition |
|---|---|---|
| Go Muse | The common linear map assumes the physical connection at a zero. | Accepted. Commit 61732c1e0 replaces the map with the two contour equations and their endpoint identification. Transfer is required only at zeros. |
| Go Muse | The joined solution assumes the simultaneous realization of a normalized decaying combination. | Accepted. Basis.join constructs the solution from individually normalized columns. Grönwall transfers the outgoing decay. |
| Go Muse | Rescaling either throat column can change the quotient. | Accepted. Basis fixes the even expansion and the regular shifted slope at 3/2. The weaker Radial data alone give only a quotient. |
| Go Muse | Samples require separate evidence. | Boundary. Both source claims remain partial. The contraction needs the point and secant bounds for the same quotient. |
| Go Muse | Polynomial normalization needs a kernel check. | Verified. Lean 4.35.0 builds the revised module with warnings fatal. Scoped leanchecker replay and the quick checks pass. The spectrum uses propext, Classical.choice and Quot.sound. |
| Go Muse | Coercivity and the disk error have slack. | Accepted. The constants suffice for contraction. The note makes no claim of optimality. |

The conditional theorem leaves construction of the families, their
parameter derivatives and endpoint data, the actual two-ray outgoing
continuation, and the exact numerical certificates open.

## Independent checks of the integrated proof

DeepSeek and HY4 at high effort review 11aed5d28 independently after
the Muse revisions. Both find the signs and secant estimate consistent.
Neither repeats kernel replay.

| Reviewer | Finding | Disposition |
|---|---|---|
| DeepSeek | The basis and transfer hypotheses have different domains. | Accepted. The derivation now distinguishes every point of the open continuation disk from zeros in the closed localization disk. |
| DeepSeek | The claim ledger suggests that the proof constructs transfer. | Accepted. The ledger names the supplied data and the implication in Transfer.connection. |
| DeepSeek | The source comparison covers a stiffness interval. | Boundary. The row retains the source statement. The proof treats only 105/32. |
| DeepSeek | The angular derivative formula divides by h. | Clarified. Transfer.nonzero and Transfer.pos supply the physical restrictions. Arc.transport preserves proportionality using the given endpoint identities without canceling h. |
| HY4 | Existence of the normalized basis, exact samples and contour solutions remains essential. | Boundary. Both claims retain partial status. The result excludes real temporal rates under those hypotheses. |
| HY4 | The two theorem references share inputs. | Accepted. They represent two reductions of one claim and share the same sample bounds. |
