# Review of the shifted lower bound for the moments

## Brief

Test three claims of the section "A shifted lower bound for all moments": the bound holds for every k of 0 or more; the
exponential moment diverges at 4, so the radius lies in [1,4]; the bound passes the Jensen value 1 from order three.
Each reader gets the file, the Lean names, the replay and the falsifier of each claim.

## First pass

Gemini Helium medium read e640ec226 and answered "fix first".

| # | Finding (first reader) | Disposition |
|---|---|---|
| 1 | limitMoments cited for a convergence it assumes | Fixed in e01f75636: target_limit and represents |
| 2 | phases of the Walsh step unnamed | Fixed in e01f75636 |
| 3 | m_1 = 1 and the radial factor uncited | Fixed in e01f75636 |
| 4 | the sign factor is real | Fixed in e01f75636 |

## Second pass

Iceman, Iceman contributor and Mistral 5 Flash read e01f75636. Iceman answered "fix first", the other two "proceed".

| # | Finding | Disposition |
|---|---|---|
| 1 | Iceman: the step from the phased submatrix to one block per frequency is asserted. Mistral: not checked entry by entry | Fixed: the sum over the input string is written out, and an exact replay at dimensions 8, 16 and 32 builds the matrix from the doubling. A wrong phase makes it fail |
| 2 | Iceman: one letter names a vector and a string | Fixed: the strings are u, s and r |
| 3 | all three: the finite inequality between the Gaussian and the sphere mean is implicit | Fixed |
| 4 | Mistral: the theorem on sphere means is `sphere_moments` | Fixed |
| 5 | Mistral: E ‖L v‖² = 1 has no reason; `moments_small` has no link | Fixed |
| 6 | Iceman contributor: the trace on the retained space can be misread | Boundary: the text places A on the retained submatrix and counts the remaining inputs apart |
| 7 | Mistral: a blow-up rate of 32e/(4−t)³ follows | Boundary: it follows from the closed form in the text |

## Last local seat

The Advisor timed out three times on 2026-12-30 and then refused the session, so the fallback list filled the seat. Its earlier routes gave no
report: a spent pool, a free limit, a reader that ruled on no row and a time limit. DeepSeek v4.1 Flash at high effort read 0af1e09c5 and answered "proceed".
It let all 11 dispositions stand.

| # | Finding | Disposition |
|---|---|---|
| 1 | "no Lean proof" is too wide for the block step and the spectrum | Fixed below |
| 2 | the third replay builds the part A alone | Fixed: the page says so |
| 3 | its coordinates are unseeded | Fixed |
| 4 | the passage to the limit along d = 4h is implicit | Fixed |
| 5 | consequence: A has rank at most 2h | Boundary: it follows from `block_gram`, and the bound does not need it |

## Replays

The convolution block prints "33 orders pass". The block replay prints "one cross product block per frequency". The bound has
no Lean proof. The block step and the spectrum have one each, `retained_action` and `block_gram`.
