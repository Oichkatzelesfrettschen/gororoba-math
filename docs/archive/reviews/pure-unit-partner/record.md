# Review of the partner for a pure unit

## Brief

Test three claims of the crosswalk section "A partner for a pure unit". Every pure unit of A_n, n of 3 or more, has a pure partner
that makes a zero divisor; Theorem 3.5 and Corollary 3.6 of Moreno fail at level five; the construction gives two
independent real annihilators, and a wrong vector fails exactly where the text says. Each reader gets the file, the
Lean names, the replay and the falsifier of each claim.

## First pass

Gemini Helium medium read 024e0bb8d and answered "proceed".

| # | Finding (first reader) | Disposition |
|---|---|---|
| 1 | replay omits nonzero isotropic X | Fixed in 2ad34fffb |
| 2 | replay never asserts zw = 0 | Fixed in 2ad34fffb |
| 3 | rotated pair drops a factor 1/2 | Fixed in 2ad34fffb |
| 4 | skipped steps: existence of R, RT+TR, z^2 = 0 | Fixed in 2ad34fffb |
| 5 | PYTHONPATH and the norm three of b unnamed | Fixed in 2ad34fffb |
| 6 | Moreno and Pixton pages unopened by the reader | Boundary: local copies are private; the two statements that fail are refuted in Lean, and Pixton is cited for priority alone |

## Second pass

Iceman, Iceman contributor and Mistral 5 Flash read 2ad34fffb. Mistral answered "proceed", the other two "fix first".

| # | Finding | Disposition |
|---|---|---|
| 1 | Iceman and Iceman contributor: left multiplication by (b,0) is (L_b, −R_b) | Refuted: the convention of the page gives (b,0)(c,d) = (bc, db). Both products are written out in d7577bf17 |
| 2 | both: the induction step for b(bR) = −R is thin | Fixed in 89d66c3fe |
| 3 | Iceman contributor: the replay path does not exist | Refuted: the path stands in the reviewed tree; the reader looked outside it |
| 4 | Mistral: no reader opened the paper cited for the minimum alternator dimension | Confirmed on the page: Lemma 4.3 and its proof on pages 862 and 863 give the minimum at every level from five, and Lemma 2.7 removes the part in the span of 1 and u |
| 5 | Mistral: two identities behind (α,β)(c,d) = (0,0) are unnamed | Fixed in 89d66c3fe |
| 6 | Mistral: the matrix C_z is unnamed; the replay carries a factor three | Fixed in 89d66c3fe |
| 7 | Mistral: the replay asserts no perpendicularity of b | Fixed in 89d66c3fe |
| 8 | Mistral: the argument needs equal norms alone, not unit norm | Boundary: the page states the unit case that Corollary 4.5 needs |
| 9 | Iceman: list addition concatenates in the replay | Boundary: the block runs as printed |
| 10 | Iceman contributor: all four dot products may vanish | Boundary: a hypothesis on sampled cases, outside the three claims |

## Last local seat

The Advisor timed out three times on 2026-12-30 and then refused the session, so the fallback list filled the seat. Its earlier routes gave no
report: a spent pool, a free limit, a reader that ruled on no row and a time limit. DeepSeek v4.1 Flash at high effort read 04b585e4f and answered "fix first".
It let all 16 dispositions stand.

| # | Finding | Disposition |
|---|---|---|
| 1 | the replay accepts a zero or a repeated second annihilator | Fixed: it asserts that the two are orthogonal and of equal length |
| 2 | the rank 60 has no computation in the change | Fixed: the replay computes it over the integers |
| 3 | the two named theorems do not state the span | Fixed: `mul_mul_eq_iff_mem_unitPlane` is named |
| 4 | the replay tests z·z in place of z² | Fixed: it tests both |
| 5 | hypothesis: the construction holds for every nonzero norm | Boundary: scaling carries the unit case over, and the page states the case Corollary 4.5 needs |

## Replay

The printed block passes its 70 cases at levels 3 to 7 with the added assertion. The written argument has no Lean proof.
