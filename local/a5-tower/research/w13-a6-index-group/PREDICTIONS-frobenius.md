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

The base counts 4928 at q = 13 and 10728 at q = 17 agree. Only under
the extension-count hypothesis does the logarithmic series give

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
