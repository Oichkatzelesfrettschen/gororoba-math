# Review of the level-six section control results

## Brief

Two claims: P1f failed as registered and the page does not soften it; each digest, count and rank matches the producer. The falsifier of the first is a
reading under which P1f passes; of the second, a number that differs from a replay.

## First pass

| # | Finding (first reader) | Disposition |
|---|---|---|
| 1 | one sign-blind quadric fixes index 16 and explains the P1f failure | Fixed in d600546ad: tested on all points with two predictions, both hold; the dot-product property stays a hypothesis |
| 2 | "the first replay block" is ambiguous | Fixed in d600546ad |
| 3 | python-flint of the second host | Fixed in d600546ad |
| 4 | peak memory differs between hosts | Boundary: the page names the host of each figure |

## Second pass

Iceman and Iceman contributor answered "fix first" and Mistral 5 Flash "proceed", each on d600546ad. One reader replayed the p0 stage and got the digest of the page.

| # | Finding | Disposition |
|---|---|---|
| 1 | the reason for the blind control is wrong: both maps move 17 | Fixed: a map that fixes 16 carries a vanishing row 16 to a vanishing row 16 |
| 2 | the relation is a whole row, not one entry | Fixed |
| 3 | two sentences read as general | Fixed: each names the 8192 points |
| 4 | row 17 was measured without its entry at 16 | Fixed: the text says so |
| 5 | hypothesis: the dot product on the kernel has rank one, carried by coordinate 16 | Tested and stated: it holds on 8191 points with factor (z·z)/z₁₆², and on the last one coordinate 16 of the kernel is zero |
| 6 | "leave the incidence condition" reads both ways | Fixed: "break" |
| 7 | the contrast with the joint kernel test reads inverted | Fixed |
| 8 | the findings list of the validator is not reported | Boundary: a refused run writes no record, and the page gives the ranks the list derives from |

## Last local seat

The Advisor timed out three times on 2026-12-30 and then refused the session, so the fallback list filled the seat. Its earlier routes gave no
report: a spent pool, a free limit, a reader that ruled on no row and a time limit. DeepSeek v4.1 Flash at high effort read a57046f00 and answered "fix first".
It let all 12 dispositions stand and recomputed every number of the page from the p0 record.

| # | Finding | Disposition |
|---|---|---|
| 1 | "row 16" in the falsifier can read as a row of P | Fixed: it names P² and the diagonal |
| 2 | three replays print counts they do not assert | Fixed: each asserts its counts |
| 3 | the memory of the retained p0 record is a third figure | Boundary: the digest leaves the timing and the memory out, and the page names the host of each figure |
| 4 | the second pass names no commit | Fixed: its fixes stand in a57046f00 |
| 5 | consequence: the vanishing row caps every block other than 0 and 16 | Fixed: the page says so, for the sampled points |

## Replay

The last Python block of the page ends with `[0, 8190] ranks agree`.
