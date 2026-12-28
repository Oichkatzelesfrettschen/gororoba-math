# Review reconciliation: line-section points of V(f_6) at A_6

Tier T3. The first reader (agy, Neon high) read `da6c3b318`; the second (opencode, DeepSeek V4.1 Flash high) read
`6761960ea`, which carries the fixes of the first. No stage had run, so the predictions could still change; the revision
note of `PREDICTIONS-z6.md` names each change.

| Finding | Disposition |
|---|---|
| A1: the p1 record hashes the timing of the p0 record | Fixed in `6761960ea`: the digest covers the record without `meta`; the self-test compares two timings. |
| A2: a direction on V(f_6) fails P0a, and lines with a_1 = 0 are dropped | Fixed in `6761960ea`: the line uses the first moved coordinate, and the degree falls exactly when D_j(b) = 0; both cases are self-test inputs. |
| A3: failed lines enter the no-root count; excluded roots are not checked; P0e contradicts itself; P1e has no time per rank; the file never says why block 18 replaces block 9 | Fixed in `6761960ea`. |
| A3: the index-map control does not touch block 1 | Fixed in `6761960ea` by P1f, corrected after B4. |
| A4: corrupted records pass, and the self-test ignores the reason of a refusal | Fixed in `6761960ea`: each refusal is matched to its reason; p1 has its own cases. |
| A, missing: about 12 percent chance of a zero bivector over 8192 points | Refuted: two random vectors of a 3-dimensional space over F_p are dependent with probability about p^-2, so about 2e-6 over 8192 points. The producer refuses a zero row all the same. |
| A, missing: peak memory of one block | Boundary: P1e predicts under 3 GB for the process, and the record holds the peak. |
| B2.1: no code reads the P1e limits | Boundary, stated in P1e: timing stays out of the validator, and a person reads `meta`. |
| B2.2: the validator also checks the two maps themselves | Boundary: they are conditions of the control, not outcomes. |
| B2.3: P1b and P1d are recorded and not enforced | Boundary: a mismatch is a counterexample to keep, so the record must store it. |
| B3.1, B3.2: a fabricated record that agrees with itself passes the validators | Fixed as a statement: the docstrings limit the validators to self-consistency and the points, and `--check` recomputes the whole record. The prime is now checked. |
| B4.1: wrong maps keep bivectors decomposable, so no wrong map can exceed a rank at the P1a bound, and a correct record would be refused | Fixed: the wrong-map control applies below the bound and is void at it, as the finding `rank_1_below_bound` records; the self-test holds a record at the bound. |
| B6.1: the revision note misstates what changed | Fixed: the note lists each change. |

Both readers confirmed the minor identity on lines at p = 1009 and the sign convention of the valid map.

Not run: stages p0 and p1, the Advisor (the tool is absent from the session), and a second read of the last fixes.
