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

The uniform-sphere specialization `tail_of_one_limit` requires only the
seventh mean limit beyond the marginal law.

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

Binary elimination supplies an additional finite check. For surviving forms
of rank r in m bits, the Python replay requires exactly 2^r children. A
correction outside the span cancels on every fiber. Inside the span each
fiber has absolute signed weight 2^(m-r), with positive self-loop weight.
Each strict child has smaller rank. The replay checks that each reduced
denominator divides the product of (2^j - 1) for j from 1 through r.
[GramRank.lean](../lean/GororobaMath/CayleyDickson/GramRank.lean)
proves the abstract divisibility statement. `signed_character` derives
multiplicativity from XOR addition and a trivial terminal sign.
`character_fiber` evaluates each fiber by translation and `strict_rank`
proves rank loss when a linear functional removes a surviving form.
`raw_denominator` takes a signed average with an additive profile map,
kernel size times 2^r equal to the row count, a zero profile that fixes
the state, a rank-zero value of one and strict rank descent for nonzero
profiles. Dividing the raw equation
by the kernel size leaves a self term of one when the character survives.
Moving that term to the left gives the factor 2^r − 1. If the character
cancels, all coefficients and the value vanish. Applying this theorem
to every Gram word requires the concrete profile, kernel size, rank descent,
zero-profile identity, terminal character, base value and fixed-point equations.
The raw equation and character hypotheses also cover rank zero.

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
counting formula and the exhaustive pairing proof for order seven
remain outside the kernel.

`GramLimit.Transfer.converges` proves convergence from local row
equations and a halving potential, including the terminal initialization
condition. For the retained words the initial function is one. At
zero potential the candidate is exactly one. Elsewhere its absolute
value is at most one and the potential is at least one. Python checks the
full set of state tables. The Lean and Rocq arithmetic checks share those inputs.

## Uniform sphere theorem

[GramUniform.lean](../lean/GororobaMath/CayleyDickson/GramUniform.lean)
proves `trace_concentration` for any coupling with uniform sphere
marginals. For almost every sample, simultaneously for every integer
order k ≥ 0, the normalized trace minus its deterministic mean tends
to zero. The only distributional input is the marginal law. The mean
can still vary with the dimension.

Let d = 2^n. For k ≥ 1 the variance is at most

    (2k)^2 (4k−3)!! / d.

The variance at order zero vanishes. The proof also bounds the mean
at order k by (2k−1)!!, giving 2027025 at order eight. The variance bound sums
over levels for every fixed k. Countable intersection gives simultaneous
concentration.

### Derivation

1. `GramLimit.surface_even`
   and `surface_odd` integrate coordinate monomials
   against real surface measure. Two reflections realize a rotation.
   Differentiating its action and summing the squared coordinates gives
   the recurrence in `SphereRotation.lean`. For exponents 2bᵢ and
   k = Σ bᵢ, divide the product of (2bᵢ−1)!! by
   D(d,k) = d(d+2)…(d+2k−2) and multiply by surface area.
   One odd exponent forces zero by reflection.
2. `GramWalk.lean` expands the Gram power in the actual recursive
   basis. The label p takes vertex j to p XOR j. Transposed steps
   evaluate the sign at the output. `GramSymmetry.lean` proves cyclic
   rotation for paired words, reversal for even words and boundary
   cancellation. `cancel_inside` handles adjacent pairs inside a word.
3. `GramAverage.lean` integrates one trace and a product of two traces.
   `mean_contractions` in `GramContraction.lean` sums over the partner
   of the first position recursively. Its test may depend on order.
   Repeated labels contribute with multiplicity.
4. Write W(v) for the product of Gaussian coordinate moments.
   `wick_mul` proves W(vw) ≥ W(v)W(w). Disjoint alphabets give equality.
   When p occurs a and b times in the two words, removing one copy
   from each costs at most ab because a+b−1 ≤ ab. Charge a shared
   label to a pair of marked positions. Closing the first walk fixes p
   after erasure. Summing the remaining weights gives
   d^(2k−1)(4k−3)!! by `cover_total` and `wick_total`.
   The absolute walk signs are at most one. The inequality
   D(d,2k) ≥ D(d,k)^2 permits subtracting the square of the mean,
   and D(d,2k) ≥ d^(2k) gives the stated bound. See `GramOverlap.lean`
   and `GramDecay.lean`.
5. `GramSecond.lean` reindexes the orthonormal basis of
   `DefectSphereAverage.lean`. Its aligned pair formula gives the
   second mean limit 2. Orders zero and one equal one at every level.
6. `GramThird.lean` splits off the high bit of every assignment.
   `assignment_walk` proves the row identity for any bijection between
   rows and bit assignments on the chosen coordinates. For the third
   mean, the starting vertex and three labels give sixteen rows.
   The partner indices have five and three choices. Five words reduce
   to the empty walk, nine have nontrivial terminal character and the
   triangle contributes zero in the limit. Multiplication by
   d^3 / D(d,3) preserves the limit 5.

7. [GramFourthMean.lean](../lean/GororobaMath/CayleyDickson/GramFourthMean.lean)
   proves `uniform_fourth_limit` directly for the normalized integral
   over the unit sphere. The partner positions give 7 × 5 × 3 choices.
   Fourteen words reduce to the empty walk. Eight reduce to the triangle,
   including a pair across the trace boundary. Two rotations of the same
   irreducible core contribute 23/155 each. A negative terminal character
   kills the other 81 limits. The resulting sum is 2216/155. Multiplication
   by d³/((d+2)(d+4)(d+6)) preserves the limit. The excess over 14 tends
   to 46/155. The finite Gaussian numerator remains a separate claim.

8. [GramFifthMean.lean](../lean/GororobaMath/CayleyDickson/GramFifthMean.lean)
   proves `uniform_fifth_limit`. The trace start and five independent
   labels give 64 possible bit rows. The partner indices take
   9 × 7 × 5 × 3 values. The normalization after dividing the assignment
   sum by 64ⁿ is d⁴/((d+2)(d+4)(d+6)(d+8)). This tends to one.
   The limit is 87970/1953. Its gap below 5520797/120125 is
   6926461/7567875. The numerical comparison leaves the support
   interpretation of that cap separate.

### Fifth pairing reduction

[GramFifthPartition.lean](../lean/GororobaMath/CayleyDickson/GramFifthPartition.lean)
checks a witness for each of the 945 partner tuples. An explicit negative
terminal character gives a zero limit. A cyclic rotation moves an adjacent
pair to the front, including a pair across the trace boundary. Relabeling
permutes the entire assignment space and fixes the starting coordinate.
Deleting the adjacent pair frees one coordinate with d possible values.
The denominator changes from 64ⁿ to 32ⁿ by the same factor. The remaining
ten-letter words rotate and relabel directly to four representatives.

| Reduction or directed distances | Multiplicity | Limit |
|---|---:|---:|
| Negative terminal character | 825 | 0 |
| Empty | 42 | 1 |
| 333333 | 45 | 0 |
| 35353535 | 20 | 23/155 |
| 3357733577 | 5 | 0 |
| 3557535575 | 5 | 74/1953 |
| 3737373737 | 2 | −74/1953 |
| 5555555555 | 1 | −74/1953 |

The last four rows contribute (5−2−1)·74/1953. Adding the shorter
terms gives 42 + 20·23/155 + 148/1953 = 87970/1953. Lean sums the
individual contributions at denominator 9765. The Python enumeration
also checks the multiplicities independently of that sum.

### Signed transition equivalence

[GramQuotient.lean](../lean/GororobaMath/CayleyDickson/GramQuotient.lean)
uses the weighted transition principle of Dorsch, Milius, Schröder and
Wißmann, [Efficient Coalgebraic Partition Refinement](https://doi.org/10.4230/LIPIcs.CONCUR.2017.32).
The generator starts with the number of surviving forms. Each split
distinguishes states by the multiset of pairs (child class, sign).
This preserves the counts of positive and negative transitions into
each class. Even an exact cancellation retains both raw transitions.

The four state counts are 550, 555, 555 and 555. The stable partition
reduces 2215 fixed-point equations to 168. The generator packs each
class row in nine bits, with the sign in the low bit. Each state stores
64 six-bit target slots and their inverse. A left inverse on a finite
set gives a permutation. For every one of the 141760 raw transitions,
[GramFifthRows.lean](../lean/GororobaMath/CayleyDickson/GramFifthRows.lean)
checks child presence, the child class, the sign from the doubling rule
and the inverse slot. The quotient checks the initial error, potential
halving and signed integer equation for each class.

The common initial value is one. Reindexing the next sum by the
checked permutation proves agreement at every iteration. In particular,
`Fifth.negative_pair` identifies the two negative representatives at
every level, including before convergence. The shared recurrence
concerns assignment averages. Individual paths can have different signs.
The class count measures compression of the recurrence. It gives no
timing guarantee. Regenerate with `ci/gram_transfer.py --emit-fifth`.

### Transition certificates

`Projection.walk_replay` proves that the projected sign recurrence agrees
with recursive multiplication on closed XOR words for every sequence
of linear bit rows. `Projection.certificate_limit` proves convergence
for a table whose positive scale, initial discrepancy, potential
halving, successor closure and signed equations pass the integer check.
The checker visits each row before any grouping by successor.

The Lean kernel checks the 50 states and 800 transitions of the word
abcabc and proves that its transfer tends to zero in `GramTriangle.lean`.
`Projection.mean_walk` in `GramRowMean.lean` identifies each finite iterate
with the uniform average of the actual signed walk over sequences of
XOR-preserving rows. `triangle_walk_limit` applies this identity to abcabc.
`GramCharacter.lean` proves convergence for a closed paired word when
the linear rows separate its edge forms and row translations permute the
sample space. Polarizing the terminal sign leaves a telescoping endpoint
term and one term per label occurrence. Closure cancels the endpoints
and pairing cancels the labels. A row with negative sign then pairs
opposite signs by translation. After one step the empty state has value
zero in that case. The expected number of surviving forms halves at
every step, so the entire average tends to zero. A trivial terminal
character gives convergence without specifying the limit.

[GramMask.lean](../lean/GororobaMath/CayleyDickson/GramMask.lean)
checks the raw transition equations on a binary search tree. A lookup
that succeeds inherits the local check. Mask intersection agrees with
the survival update. The convergence proof uses the checked potential
and transports the resulting recurrence to the signed replay.
[GramFourth.lean](../lean/GororobaMath/CayleyDickson/GramFourth.lean)
identifies all 32 row masks with binary dot products on five coordinates.
The ordered tree contains 163 states and 5216 transitions for chord
distances 35353535. Its root gives 483/3255 = 23/155. Generate
`GramFourthData.lean` with `ci/gram_transfer.py --emit-fourth`.
The default run compares the generated bytes.

The Rocq kernel checks the integer equations for the two nonempty cores
through order four in `rocq/quantum/GramRowTables.v`. Their initial
values are 0 and 23/155. Rocq uses a binary search tree keyed by masks
and exact integers. The checker requires exactly two copies of each
label bit and one extra bit for the starting vertex. Lean and Rocq have distinct definitions. The Rocq
results do not discharge hypotheses in Lean.

[GramFifthRows.v](../rocq/quantum/GramFifthRows.v) checks the four new
ten-letter cores directly. For each length-ten entry of `orbits5`,
`bound5` checks the partner positions against the word and supplies
the orbit numerator and denominator to `GramRows.accepts`. That check
starts at the union of the edge forms. Every state visits 64 rows.
It requires the child even when signs cancel. The value bound and
the value at the empty state imply the initial error inequality.
The theorem `fifth_instance` joins those checks to `orbit_sum_5`.
The empty orbit requires a positive denominator and equal numerator.
The triangle and fourth core use the earlier tables with the fractions
from the corresponding fifth-order entries. Unknown distances fail.
The checker bounds each mask by its form width and excludes self-pairs. The sphere expansion and the
945 individual pairing witnesses remain Lean proofs.

Regenerate with `ci/gram_transfer.py --emit-fifth-rows`. Both generators
read the same rational state values. Rocq checks them directly while
Lean proves the permutation identity and convergence. The two kernels
share inputs and implement the sign and child rules separately.

The Python replay checks the generated Lean and Rocq tables byte for byte. To render a larger table separately, run the following commands
from the repository root with the project Rocq switch active. The key
is a canonical cyclic distance string from `GramOrbits.lean`, without 0x.

```sh
set -eu
PYTHON=${PYTHON:-python3}
scratch=$(mktemp -d)
cp rocq/quantum/GramRows.v "$scratch/"
"$PYTHON" -B -O -Werror ci/gram_transfer.py --emit-core 3737373737 > "$scratch/Core.v"
cd "$scratch"
rocq compile -w all,+default GramRows.v
rocq compile -w all,+default Core.v
rocq check -silent -o Core
```

### Sixth pairing reduction

[GramSixthMean.lean](../lean/GororobaMath/CayleyDickson/GramSixthMean.lean)
connects the deterministic mean to the integral in `uniform_sixth_limit`.
Adding the vanishing centered trace from `trace_concentration` gives
`almost_sure_sixth_limit` for any coupling of uniform sphere marginals.
The argument uses no independence across levels.

[GramSixthBase.lean](../lean/GororobaMath/CayleyDickson/GramSixthBase.lean)
expands the sphere contractions by choosing the partner of the first
remaining position. Removing this pair recovers the smaller matching and
the partner index uniquely. Thus the five free indices have sizes
11, 9, 7, 5 and 3, with the last pair forced. The six labels and the
trace start range independently over d = 2ⁿ basis indices. Dividing
their sum by 128ⁿ = d⁷ leaves the factor

    d⁵ / ((d+2)(d+4)(d+6)(d+8)(d+10)),

which tends to one. Each pairing has a bounded signed average, so the
finite sum commutes with the limit.

The terminal character is negative on an axis exactly when the two
occurrences of that label occupy positions of the same parity. A row
translation by that axis cancels the terminal average. The probability
that any edge form still survives after n levels is at most 36/2ⁿ
by the union bound on the three forms per edge. Each form is nonzero
because a vertex contains the trace start and each label is a separate
coordinate. This leaves 6! ways to match odd positions to even positions.
The other 9675 terms tend to zero.

A cyclic shift preserves the closed trace. Reversal preserves the sum
for even length. A bijection fixing the starting coordinate permutes
assignments. An adjacent pair cancels and its free coordinate supplies
exactly the factor d needed to lower the normalization. The route checker
uses these identities on each tuple. A reflected representative is
necessary for one orientation of the distance key 335995373979.

The generator independently groups the surviving tuples by cyclic
distances after cancellation. The multiplicities sum to 720.

| Reduced distances | Count | Limit per matching |
|---|---:|---:|
| Empty | 132 | 1 |
| 333333 | 220 | 0 |
| 35353535 | 132 | 23/155 |
| 3357733577 | 60 | 0 |
| 3557535575 | 60 | 74/1953 |
| 3737373737, 5555555555 | 24 + 12 | −74/1953 |
| 333999333999, 335995373979 | 6 + 24 | 0 |
| 355955773779 | 12 | −2078/137795 |
| 357973739595, 375955575777 | 12 + 12 | 2078/137795 |
| 357935793579, 575757575757 | 4 + 2 | 5798/413385 |
| 375975375975, 393939393939 | 6 + 2 | 1525/27559 |

The signed multiplicities reduce the sum to

    132 + 132·23/155 + 24·74/1953 + 12·2078/137795
        + 6·5798/413385 + 8·1525/27559
      = 3989937924/26043255 = 63332348/413385.

Each shortened term has integer units at scale 9765. Multiplication
by 2667 changes that scale to 26043255 because 9765·2667 = 26043255.
`short_limit` checks this identity for an arbitrary integer numerator.
`mean_contractions` in `GramContraction.lean` expands the deterministic
mean and `uniform_mean` in `GramFourthMean.lean` identifies that mean
with the integral for every order and level.

The nine new representatives use 16849 states and 2156672 transitions.
For each state s and each of 128 rows r the child is the intersection
of s with the kernel of r. The weight counts surviving forms. Each
nonzero form survives exactly half the rows, so the average weight
halves. Write V for the integer numerator, D for 26043255 and σ for
the sign. The checked equations give

    128 V(s) = Σᵣ σ(s,r) V(child(s,r)),
    |D − V(s)| ≤ 2 D weight(s).

Iterating bounds the difference between the signed average started
at one and V(s)/D by 2 weight(s)/2ⁿ. This proves convergence at each
root. The smaller orbit denominator 1240155 in Rocq clears root
values alone. The larger D also clears intermediate values.

[GramPacked.lean](../lean/GororobaMath/CayleyDickson/GramPacked.lean)
computes 128 sign bits at once. For edge columns p and q the three
cases use intersection, difference and union, respectively. XOR across
edges gives the parity. The bit theorem recovers each scalar sign and
the lookup checks retain children even when opposite signs cancel.
Run `python3 -I -B -Werror ci/gram_sixth.py` to compare all generated
tables. Lean sums 693 groups of 15 tuples. Rocq checks the fractions
against the orbit list and its weighted sum. Both consume the same
generated numerators.

### Seventh moment convergence

`GramSeventh.lean` proves convergence of the normalized seventh trace
both in uniform mean and almost surely under any coupling of uniform
sphere marginals. The limit `Projection.Seventh.moment` is the sum of
135,135 real limits. Each summand uses the limit of its own signed-walk mean.
The proof of existence uses neither a proposed rational value nor
a transition table.

* The six partner choices have sizes 13, 11, 9, 7, 5 and 3. Inserting
  the second endpoint permutes a doubled label list. The last pair
  has one choice. The resulting walk closes by XOR cancellation.
* A row assigns eight bits independently. The first bit selects the
  starting vertex and the seven others select the chord labels. Every
  vertex retains its first bit as a linear form because each chord
  omits that coordinate. The first coordinate therefore separates
  both endpoints of every edge from zero. The all-ones row selects each chord
  through its unique coordinate. This proves the separation hypothesis of
  `paired_limit` for every partner tuple at once.
* `Seventh.surviving_sum` restricts the sum to tuples whose terminal
  sign is positive on all rows. A survivor may still have zero limit.
  `Seventh.same_parity` proves cancellation for any chord with an odd
  number of interior edges. Select only its label. The endpoints
  flip twice and every interior edge flips once. Outside that interval
  the selected bit stays zero. The parity audit in `lean/audit/GramSeventh.lean`
  checks zero, one and two intervening edges.
* With d = 2ⁿ, the eight assignments contribute d⁸. The trace divides
  by d and the sphere denominator contributes d(d+2)⋯(d+12).
  The residual factor ∏ⱼ₌₁⁶ (1+2j/d)⁻¹ tends to one.
* `cancel_iterate` (in the projection namespace) applies
  when the terminal sign is positive on every row. A row that vanishes
  on the surviving forms and has negative current sign translates
  every row to one with the same child and opposite sign. The signed
  average vanishes for every continuation after any positive number of
  steps. At step zero the initial continuation still applies.
  `Seventh.zero_continuation` specializes the argument to the 256 rows.
  This optimization serves future table checks. Convergence uses `paired_limit`.

## Open proof obligations

`tail_of_seventh_value` reduces the almost sure eventual lower bound
of 10⁻¹⁵⁴ on the fraction strictly above 4.3933
to the equality `Projection.Seventh.moment = 5019681961 / 9035415`.
The imported `tail_of_one_limit` uses the lower moments, the eighth
moment bound and concentration to apply the polynomial in `GramTail.lean`.
The [research derivation](https://github.com/Oichkatzelesfrettschen/gororoba-quantum/tree/2939eb2414dd1307e754dfdbe4f7af6ab3d74906/docs/evidence/cd-gram-limit)
and the exact enumeration supply evidence for that equality.
Run `python3 -B ci/gram_transfer.py` at 4662224d3 to reproduce the
finite computation. Subtract the order-six totals from the order-seven
totals to count the new orbits and their states. Each new state
has 256 rows. The replay checks 130,095 discarded pairings and 5,040
survivors, 676 reduced words and 59 orbits. The 43 new orbits
account for 277,816 states and 71,120,896 raw transitions.
The discard count also follows from the endpoint classes. If k chords
join two even positions, k others must join two odd positions. Choose
2k endpoints from each class, pair within each chosen set and match
the remaining classes by a bijection. The count is
`binom(7,2k)^2 ((2k−1)!!)^2 (7−2k)!`, with the empty matching counted
once. For k = 0, 1, 2, 3 the counts are 5,040, 52,920, 66,150 and
11,025. The last three sum to 130,095. This counting argument
cross-checks the finite enumeration outside Lean.

`GramCarry.lean` proves the terminal criterion in both directions.
For a row, write b for the vertex bit and p for the current step bit.
A bit addition changes b to b XOR p and produces carry b AND p.
For two steps p and q, the terminal sign exponent equals q XOR the
two carries. Swapping adjacent steps preserves the parity of the
carries and the outgoing vertex bit. Rearrange a word containing exactly two copies of each of the seven
distinct labels into
adjacent equal pairs. Each pair contributes its label bit to the
carry parity. Consequently the terminal exponent compares the XOR
of the odd-position label bits against the XOR of one copy of
every label, with positions numbered from zero.

If a label is absent at odd positions, selecting that coordinate
detects a mismatch. Seven odd positions leave room for each of
the seven labels exactly once. The complementary list then has
the same property. Conversely two permutations give equal XORs
on all 256 rows. `Seventh.survivor_iff` proves this for every
permutation of the doubled label list. The theorem `paired` supplies
this hypothesis for `pairing` at every input tuple. Freely labeled
survivor words allow (7!)² choices. The kernel still needs the
bijection from surviving partner tuples to permutations, transport to the
orbit multiplicities and the rational fixed points for the new
orbits. Retain child coverage even when signs cancel.
The general counting formula
remains open. Almost sure weak convergence additionally requires the
all-order mean limits, tightness, passage of moments and identification of a unique limit.
`GramDeterminacy.lean` gives uniqueness under its factorial growth hypotheses.
The support bound alone determines neither the edge nor an atom at four.

## Convex comparison at dimension 32

For a real unit operand in A₅, let x range over the 32 Gram eigenvalues
with multiplicity. The theorem `GramClip.a5_convex_trace` in
[GramConvex](../lean/GororobaMath/CayleyDickson/GramConvex.lean) proves

    Σ f(x) ≤ 16 f(0) + 8 f(1) + 4 f(2) + 4 f(4)

for every real function convex on [0,4]. This finite statement uses
neither the random law nor the limiting trace hypotheses.

The trace is 32. The clipped sum Σ min(x,t) has lower bounds 0, 16,
24 and 32 at t = 0, 1, 2 and 4 by `GramClip.all_levels`. For any k
distinct indices, the sum on those indices is at most k t plus the full excess
32 − Σ min(x,t). Thus `GramClip.a5_prefix` bounds even the largest k by

    min(4k, 2k + 8, k + 16, 32).

The slopes change at ranks 4, 8 and 16. Successive differences give
four 4s, four 2s, eight 1s and sixteen zeros in the comparison vector.
In particular each eigenvalue lies in [0,4] by positivity and the singleton bound.

Put p = f(1) − f(0), q = f(2) − f(1), r = (f(4) − f(2))/2.
Convexity gives p ≤ q ≤ r. The three chords give the upper envelope

    f(0) + r x − (q − p) min(x,1) − (r − q) min(x,2).

Summation gives 32 f(0) + 32 r − 16(q − p) − 24(r − q).
Collecting terms gives the four coefficients above. Constant, identity
and square functions give comparison values 32, 32 and 88.
`CayleyDickson.Tower.GramExtremum.maximum` at n = 2 separately gives
an attaining unit operand for the square function. The upper bound
alone does not prove attainment for a general convex function. A finite derivative at zero
is unnecessary. The separate `GramPrefix.supporting_gap` keeps the
supporting-line remainder when slopes exist.

### Scope and next checks

1. Preserve the rank bound for arbitrary subsets. A test at ranks
   4, 8 and 16 must give 16, 24 and 32 respectively.
2. For higher levels, use the dyadic knots of `GramClip.model`. Prove
   the chord identity by induction and account for the zero multiplicity
   by dimension. The dimension-32 theorem alone gives no such induction.
3. For strict convexity, characterize equality by vanishing chord gaps
   and tight clipping at every knot. Check the connection to maximal
   nullity separately from existence of an attaining operand.
