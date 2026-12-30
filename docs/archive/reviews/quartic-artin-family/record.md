# Review of the quartic Artin factor on tower sections

## Brief

Test four claims of docs/quartic-artin-family.md: the joint Galois group over the rationals and Q(i) along the progression;
the nullities at the roots of G and their growth; the geometric monodromy over C(m); the level convention against the
cited note. Each reader gets the page, its two replays and the falsifier of each claim.

## First pass

Gemini Helium medium read 5e141e4cd.

| # | Finding (first reader) | Disposition |
|---|---|---|
| 1 | n used in three senses | Fixed in 7f70f5784 |
| 2 | leading units, simple roots and simplicity modulo 41 unstated | Fixed in 7f70f5784, with an assertion |
| 3 | the Pfaffian vector is not shown nonzero; a shorter argument exists | Fixed in 7f70f5784: the shorter argument stands there now |
| 4 | leading coefficients in the monodromy argument | Fixed in 7f70f5784 |
| 5 | m = 13951 repeats m = 2 modulo the three primes | Boundary: the check covers the progression arithmetic, and the text claims no more |
| 6 | the resultant of Q and G unasserted in the last block | Boundary: check() of the first block and the split types modulo 41 show them coprime at m = 2 |
| 7 | hypothesis: nullity 47 at the shared root of the next size | Tested: holds, asserted in the replay, stated without proof |

## Second pass

Iceman, Iceman contributor and Mistral 5 Flash read 7f70f5784. The first two answered "fix first", Mistral "proceed".

| # | Finding | Disposition |
|---|---|---|
| 1 | Iceman: "newest coordinate zero" and "every added coordinate zero" are two conditions | Fixed: the text says the second is the special case |
| 2 | Iceman: the resultant must share no zero with the discriminants | Refuted: the action on the roots of one polynomial does not see a root of the other |
| 3 | Iceman: the norm criterion is unnamed | Fixed |
| 4 | Iceman contributor: the Sylvester argument is invalid | Refuted: the corank is the degree of the gcd, and a determinant vanishes at least to the order of the corank. The text now says both |
| 5 | Iceman contributor: the degree bound n/2−2 has no support | Refuted: the Pfaffian is z₁ times a polynomial of that degree. The text now says it |
| 6 | Iceman contributor: no check that Q and G are coprime at m = 2 | Fixed: the replay asserts the resultant |
| 7 | Mistral: Q and G as global labels need a source | Fixed: the ledger row is named |
| 8 | Mistral: a mechanism for the nullities at the shared root, with 95 at size 256 | Proved from one finite check; the replay asserts 47 and 95 |
| 9 | Mistral: the discriminant of G is irreducible of degree 12 | Boundary: the replay prints the factorization, and the argument does not need it |

## Replays

Both blocks pass under Python 3.14.10 and SymPy 1.14.0. The argument has no Lean proof.
