# Split scrolls and Frobenius on line sections

This is a prediction before an A_5 histogram run. The A_6 producer
already has a separate root-count prediction in [PREDICTIONS-z6.md](PREDICTIONS-z6.md).
Neither experiment needs a reciprocity theorem.

## A local factor for the split model

See [A5-611 and A5-357](https://github.com/Oichkatzelesfrettschen/gororoba-quantum/blob/main/docs/evidence/a5-exceptional-fibers/ledger_resolved.tsv)
and the [component checks](https://github.com/Oichkatzelesfrettschen/gororoba-quantum/tree/main/docs/evidence/a5-exceptional-fibers/quadric-census/vb-components).
For the model over Q(i), choose a good place with residue field F_q.
A choice of i in this field does not establish splitting of the geometry.
Assume the smooth scroll, the cone with rational vertex over the cubic
scroll, and their common plane have the stated split descriptions there.
For t = q^r, the projective bundle over the line, the cone with its
vertex counted once, and the plane give by inclusion-exclusion

    N(t) = (t+1)(t²+t+1) + 1 + t(t+1)² − (t²+t+1)
         = 2t³ + 3t² + 2t + 1.

The base counts 4928 at q = 13 and 10728 at q = 17 agree. If the
count N(t) holds over every extension F_t of F_q, the logarithmic
series gives

    exp(Σ_{r≥1} N(q^r) T^r/r) = 1/[(1−T)(1−qT)²(1−q²T)³(1−q³T)²].

The [trace formula](https://stacks.math.columbia.edu/tag/03SJ) gives a
cohomological interpretation. These counts supply neither a global
automorphy theorem nor a decomposition of individual cohomology groups.
The [anonymous challenge](https://github.com/constantterm/gln/blob/2e2c0bfdd88e/Challenge.lean#L37661-L37675)
requires hypotheses on local data. [Sutherland's check](https://math.mit.edu/~drew/gln/)
at 15:31 UTC on December 29, 2026 reports five passes, comparator
running and two inconclusive con-ron checks. Statement fidelity is
a separate question. No result here depends on that library.

## Registered comparison

For each p in {65521,65537}, take lines a+t b with the first and last
15 entries of `draw(f"a5fg/{p}/{j}", 30, p)` in
[z6_line_sections.py](z6_line_sections.py), j = 0 through 4095.
In coordinates (u,μ,v) of lengths 7,1,7 take Q = u·u + μ² + v·v and
G = Q² − 4((u·u)(v·v) − (u·v)²). Count separately in order of first
failure a degree drop from (2,4), a repeated factor within either
polynomial (including inseparability), and a nonconstant common factor.
Keep all other sections. Factor over F_p and record both the ordered
pair of sorted degree lists and their sorted union, per prime.

For a partition λ of d with m_j parts of size j write
P_d(λ) = 1/∏_j (j^m_j m_j!). This is the fraction of permutations
of that cycle type, by arranging cycles and dividing by rotations
and permutations of equal-length cycles. Under independent uniform
S₂ and S₄ Frobenius classes the ordered frequencies target P₂ P₄.
Sum over pairs with each union to compare with P₆ for an unrestricted
sextic. The respective mean root counts are 2 and 1, and the rootless
fractions are (1/2)(9/24) = 3/16 and 265/720. A 6-cycle is impossible
on a good product section. Report total variation (half the sum of
absolute differences) against both union models. Predict the product
model is closer at each prime. A tie or reversal fails that prediction.

For A_6 compare good degree-14 sections to P₁₄, with mean 1 and
rootless fraction Σ_{j=0}^14 (−1)^j/j!. Use existing aggregate counts
only for the registered root comparison. They lack the full factor
types and squarefree filter. A later producer can retain the factor
degrees after halving the square multiplicities, recording degree drops
and repeated factors separately. These are conditional equidistribution
models. Neither agreement nor disagreement at two primes determines
generic monodromy or constructs a number-field Galois representation.

## Measured comparison after registration

The registration is commit `39e299ce2687de55f31b13fb2252ab2689572c01`.
All 4096 lines per prime passed all three filters. In the table each
entry counts a pair of degree lists. The five columns for G are in
lexicographic order.

| p | Q | 1111 | 112 | 13 | 22 | 4 |
|---|---|---:|---:|---:|---:|---:|
| 65521 | 11 | 81 | 502 | 674 | 267 | 492 |
| 65521 | 2 | 97 | 476 | 706 | 260 | 541 |
| 65537 | 11 | 88 | 529 | 699 | 273 | 511 |
| 65537 | 2 | 74 | 478 | 662 | 256 | 526 |

| p | Roots | Rootless lines | Ordered TV | Union TV to product | Union TV to S₆ |
|---|---:|---:|---:|---:|---:|
| 65521 | 8080 | 801 | 79/4096 | 29/2048 | 19681/46080 |
| 65537 | 8223 | 782 | 67/4096 | 29/3072 | 78799/184320 |

The product model is closer on both samples, as registered. That
comparison cannot reverse. S₆ puts 1/6 + 1/5 + 1/18 = 19/45 on the types
6, 1+5 and 3+3, which no union of a type of S₂ and a type of S₄ has, so
neither a sample of good sections nor the product model puts mass there.
On each of the other eight types the product model m is at least S₆'s
probability s, with equality on 1+1+4, 1+2+3 and 2+4, and the differences
m − s sum to 19/45. For a sample with frequencies k,

    TV(k,m) − TV(k,s) = ½ [Σ(|k−m| − |k−s|) − 19/45] ≤ 0,

since each term of the sum over the eight types is at most m − s. A tie,
which fails the registered prediction, needs k ≤ s on the five types
where m exceeds s. Every sample of good sections, whatever its
distribution, is at least 19/45 from S₆, and the product model is at
exactly 19/45. For the first bound, the three types give 19/45 to
Σ|k − s|, and the eight others at least 1 − 26/45 = 19/45, since k has
mass 1 there and s has 26/45. Half the sum is at least 19/45.
The measured 0.4271 and 0.4275 sit near that floor of 0.4222, so they
say little about S₆.

The ordered counts exclude one alternative. If the two sign characters
agreed on every Frobenius class, the group they generate would lie in the
subgroup of index two of S₂ × S₄ where the signs agree, and the cells 11 with 112, 11 with 4, and 2 with 1111, 13 or
22 would be empty. The first two together hold 994 lines at 65521 and
1040 at 65537, and all five hold 2057 and 2032. This check was read
after the counts, so it is exploratory.

For A_6 the 14,000-line samples of the producer
`z6_line_sections.py` (stage p0) give 13,779 and 13,937 roots and 5184
and 5170 rootless lines, respectively. Both fractions lie in the band
0.36788 ± 0.017 that [P0c](PREDICTIONS-z6.md) registers. Stage p0
recomputes the four counts, which this directory does not retain. Neither is a full type comparison.

### Replay of A_5

Run in this directory with NumPy and python-flint 0.9.0. The original run
used Python 3.12.16, and a second run under Python 3.14.10 and NumPy 2.5.5
prints the same counts. The block prints the table and asserts the
three distances and the count of lines with unequal signs of each prime.

```python
from z6_line_sections import draw, nmod_poly
from fractions import Fraction as F
from collections import Counter
from math import factorial,prod
def parts(n,b=1):
    if not n: yield ()
    for j in range(b,n+1):
        for t in parts(n-j,j):yield (j,)+t
def prob(t):
    return F(1,prod(j**m*factorial(m) for j,m in Counter(t).items()))
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def degrees(f):return tuple(sorted(g.degree() for g,m in f.factor()[1]))
def tv(h,q):return sum(abs(F(h[t],h.total())-q[t]) for t in h.keys()|q.keys())/2
ordered=Counter({(a,b):prob(a)*prob(b) for a in parts(2) for b in parts(4)})
model=Counter()
for (a,b),w in ordered.items():model[tuple(sorted(a+b))]+=w
sextic=Counter({t:prob(t) for t in parts(6)})
want={65521:(F(79,4096),F(29,2048),F(19681,46080)),65537:(F(67,4096),F(29,3072),F(78799,184320))}
for p in (65521,65537):
    h,k,e=Counter(),Counter(),Counter()
    for j in range(4096):
        d=draw(f"a5fg/{p}/{j}",30,p)
        z=[nmod_poly([d[i],d[i+15]],p) for i in range(15)]
        u,m,v=z[:7],z[7],z[8:]
        a,b,c=dot(u,u),dot(v,v),dot(u,v)
        q=a+b+m*m
        g=q*q-4*(a*b-c*c)
        if (q.degree(),g.degree())!=(2,4):e['degree']+=1
        elif any(f.gcd(f.derivative()).degree()>0 for f in (q,g)):e['repeat']+=1
        elif q.gcd(g).degree()>0:e['shared']+=1
        else:
            x,y=degrees(q),degrees(g)
            h[x,y]+=1
            k[tuple(sorted(x+y))]+=1
    assert (tv(h,ordered),tv(k,model),tv(k,sextic))==want[p] and not e
    unequal=sum(n for (a,b),n in h.items() if (len(a)+len(b))%2)
    assert unequal=={65521:2057,65537:2032}[p]
    print(p,e,[h[t] for t in sorted(ordered)],sum(t.count(1)*n for t,n in k.items()),sum(n for t,n in k.items() if 1 not in t),tv(h,ordered),tv(k,model),tv(k,sextic))
print(sorted(ordered))
```
