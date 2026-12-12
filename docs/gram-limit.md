# Random Cayley-Dickson Gram spectra

Let L be the matrix of left multiplication by a real operand at level n
in the recursive basis. Count the eigenvalues of its transpose times L
with multiplicity and give each weight 1/2^n. The intended operand
has the uniform law on the real unit sphere at each level. The matrix
definition is [Tower.gram](../lean/GororobaMath/CayleyDickson/GramSpectrumBound.lean).
The conditional trace theorem allows other laws satisfying the same bounds.

## What the kernels check

`CayleyDickson.Tower.gramMeasure_power` identifies every raw moment with
the normalized trace of the corresponding Gram power. The theorem
`CayleyDickson.Tower.gram_tail_of_trace_bounds` is conditional. For any
coupling of operands it proves an eventual eigenvalue fraction of at
least 10^(-154) strictly above 43933/10000 almost surely, provided that

- the normalized traces through order eight have integrable squared
  errors around deterministic targets, bounded in mean by C(k)/2^n,
- the targets through order seven converge to the listed moments, and
- the order-eight target never exceeds 2027025.

The error bounds imply almost sure convergence to the targets by
summability. The proof uses the test polynomial

    (10000x - 43933)(174x^3 - 713x^2 + 674x - 73)^2.

Its limiting integral exceeds 1/100. Below the cutoff the polynomial
is nonpositive. Above it, 40000000000 x^7 bounds the polynomial.
Truncating at 10^20 makes the discarded integral at most
40000000000 times the eighth moment divided by 10^20. The resulting
lower bound proves positivity and gives a poor numerical estimate.
For a single limiting measure, `GramLimit.gramTail` needs only the
seven moments, total mass one and integrability.

## Finite computation and proof boundary

Run `python3 -B -Werror ci/gram_transfer.py` from the repository root.
The checker enumerates all matchings and evaluates every terminal bit
row. At order seven, 5040 of 135135 matchings survive. Their partner
permutations give 676 reduced words and 59 classes under cyclic shifts
and reflection. The recurrence visits 297094 states counting separate
classes separately. It includes children of net coefficient zero.
It computes a candidate by a linear sign correction, checks the grouped
signs and every individual row sign by the doubling rule. It compares
symbolic edge factors modulo squares across rotations, reflection and
a second cancellation order. It verifies the local rational equation,
trace bound and halving of the surviving-form count.

| Order | Reduced words | Classes | Moment |
|---|---:|---:|---:|
| 0 | 1 | 1 | 1 |
| 1 | 1 | 1 | 1 |
| 2 | 1 | 1 | 2 |
| 3 | 2 | 2 | 5 |
| 4 | 4 | 3 | 2216/155 |
| 5 | 17 | 7 | 87970/1953 |
| 6 | 97 | 16 | 63332348/413385 |
| 7 | 676 | 59 | 5019681961/9035415 |

The generator emits Lean with `--emit` and Rocq with `--emit-rocq`.
The default run compares both sources byte for byte. Lean checks the
weighted sums conditional on the supplied values. Rocq checks the
reduced chord involutions, canonical forms, distinct keys, denominators,
counts and integer sums after clearing denominators. For a nonempty
core of length 2j the multiplicity check uses the size of the dihedral
orbit times binomial(2k,k-j). The empty core has Catalan multiplicity.
The agreement with enumeration covers k through seven. The general
counting formula and the exhaustiveness of the particular tables
remain outside the kernel.

`GramLimit.Transfer.converges` proves convergence from local row
equations and a halving potential, including the terminal initialization
condition. For the retained words the initial function is one. At
zero potential the candidate is exactly one. Elsewhere its absolute
value is at most one and the potential is at least one. The concrete state tables are checked by Python. The Lean
and Rocq arithmetic checks share those inputs.

## Open proof obligations

The [research derivation](https://github.com/Oichkatzelesfrettschen/gororoba-quantum/tree/2939eb2414dd1307e754dfdbe4f7af6ab3d74906/docs/evidence/cd-gram-limit)
gives the written argument. An unconditional formal proof still needs
the sphere integration identity, the expansion of the trace into signed
walks, preservation under reductions, verification of the concrete
transition tables in the kernel, and the two-trace variance estimate.
The almost sure weak limit at all orders further needs tightness, passage
of moments to subsequences and determinacy. The support result by itself
does not determine an edge, an atom at four or the limiting tail fraction.
