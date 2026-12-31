# Review of the pure partners, the row 16, the doubled nullities and the Gram moments

## Brief

The claims: a partner for every pure unit; the dot identities on the kernel of C_z and the strata where row 16 of the squared bivector
vanishes; the two nullity laws and the power of the quartic under doubling; the shifted lower bound for all moments of the limiting Gram law.
The falsifier of each is a hypothesis that no element meets, a statement weaker than its page, a point that breaks an identity, or a definition
that does not mean what the page says.

## Pure partners and row 16

Gemini Neon high read 02fcedd0a, DeepSeek V4.1 Flash and Mistral 5 Flash the head ed9dc2e35 with its fixes.

| # | Finding | Disposition |
|---|---|---|
| 1 | the prose of the halves drops a term (Gemini) | Fixed in ed9dc2e35: another argument |
| 2 | the open assertion of Moreno lacks "orthogonal to a" (Gemini) | Fixed in 653ee0c66 |
| 3 | the closure step names no closure over the prime fields (Gemini) | Fixed in ed9dc2e35: an algebraic argument |
| 4 | no lemma ties the kernel predicate to `czMatrix`, and a field is more than the identities need (Gemini) | Fixed in 653ee0c66 |
| 5 | an unused step and a docstring (Gemini) | Fixed in 653ee0c66 |
| 6 | the row also fails at nullity five, off the diagonal (Gemini) | Fixed in ed9dc2e35. The witness printed in the report has a zero row; another one stands in the replay |
| 7 | the nullities of the halves are missing at both points (Mistral) | Fixed in ec2f1b7e3: computed in the replay, 3 and 3, 3 and 1 |
| 8 | the docstring of `exists_partner` claims more than its statement (Mistral) | Fixed in 40bc6a026 |
| 9 | "fail in this way" hides the zero diagonal entry (Mistral) | Fixed in ec2f1b7e3 |
| 10 | Moreno's theorem is refuted at level five, not from there on; the star is the identity; one sentence contradicts the next (DeepSeek) | Fixed in 40bc6a026 and ec2f1b7e3 |
| 11 | the hypothesis on the diagonal entry follows from the same argument (DeepSeek) | Fixed in ec2f1b7e3: it is now a written argument |

## Doubled nullities

Gemini Neon high read ec2f1b7e3, DeepSeek V4.1 Flash the head 0c136a73b with its fixes.

| # | Finding | Disposition |
|---|---|---|
| 1 | the first case asks for z.z ≠ 0 and leaves a stratum out (Gemini) | Fixed in 0c136a73b: a kernel vector that is not orthogonal to z suffices |
| 2 | the level-six formula is missing from the list of written arguments (Gemini) | Fixed in 0c136a73b |
| 3 | `splitCofactor_coeff_zero` stands beside "every field" without its hypotheses (Gemini) | Fixed in 0c136a73b |
| 4 | a header asks for Q ≠ 0 where the theorem does not (Gemini) | Fixed in 0c136a73b |
| 5 | the argument on the diagonal entry leaves hypotheses implicit (Gemini) | Fixed in 0c136a73b |
| 6 | the diagonal-entry argument holds over any field with 2 ≠ 0, the replay covers Gaussian integers alone (DeepSeek) | Boundary: a written argument, with a replay at two points |
| 7 | the general level-six formula is replayed at one s (DeepSeek) | Boundary: the page says so and lists it as a written argument |

## Gram moments

Gemini Neon high and DeepSeek V4.1 Flash read 0c136a73b.

| # | Finding | Disposition |
|---|---|---|
| 1 | two modules are missing from the root file (Gemini) | Fixed in 933950386 |
| 2 | `finrank_pureKernel_mk_zero` keeps the stronger hypothesis (Gemini) | Fixed in d7b9a6ee5 |
| 3 | an open `simp` before the last step (Gemini) | Fixed in d7b9a6ee5 |
| 4 | the tangent points are not the conditional means (both) | Fixed in d7b9a6ee5 |
| 5 | `gaussian_trace_bound` covers the orders from one on (Gemini) | Fixed in d7b9a6ee5 |
| 6 | the limit of the radial factor is in the library (Gemini) | Fixed in d7b9a6ee5 |
| 7 | "no eigenbasis of A*A" (DeepSeek) | Refuted as an error: the proof diagonalizes L*L, not A*A. Fixed in d7b9a6ee5: the page names both |
| 8 | the first vector of the frame does not span the kernel at z = 0 (DeepSeek) | Fixed in d7b9a6ee5 |

## Last local pass

Mistral 5 Flash read 2120a08fc whole, checked the dispositions above against the source and answered "proceed". One finding: "over every
field" on the page of the quartic drops that the star is the identity. Fixed in the commit that adds this section. The root module builds
with all six modules, 19877 jobs, under `--wfail`.

## Advisor

Ruling on 8d1ca1067: proceed to the hosted round. Its points concern this record and the text of the pull request. Main had not moved.

## Conjectures left open

- The moment bound is strict at every order from one on. Equality at one order refutes it.
- Splitting three low bits gives a better bound. An order at which the 7 x 7 blocks fall under the present bound refutes it.
- At level four with z8 = 0 and z.z = 0, z is orthogonal to ker C_z exactly when each of w+ and w- is orthogonal to the kernel of the other. A
  sweep over a small prime field tests it.
- The level-six formula holds as a polynomial identity in s. One more value of s with a nonzero difference refutes it.
- The diagonal entry vanishes at nullity five over odd primes. One point over a small prime refutes it.
