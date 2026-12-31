# Random Cayley-Dickson Gram spectra

Let L be the matrix of left multiplication by a real operand at level n
in the recursive basis. Count the eigenvalues of its transpose times L
with multiplicity and give each weight 1/2^n. The intended operand
has the uniform law on the real unit sphere at each level. The matrix
definition is [Tower.gram](../lean/GororobaMath/CayleyDickson/GramSpectrumBound.lean).
The conditional trace theorem allows other laws satisfying the same bounds.

## Uniform-sphere result

For every coupling of the uniform sphere laws, almost surely the
normalized seventh Gram trace converges to **5019681961 / 9035415**.
The expected normalized seventh trace has the same limit. Almost
surely, for all sufficiently large levels, the fraction of Gram
eigenvalues strictly above **43933 / 10000** is **at least 10⁻¹⁵⁴**. The starting
level may depend on the sample. The proof uses the marginal laws
without assuming independence across levels. The theorem
`uniform_coupling_exists` constructs one example using the product of
the normalized sphere laws. At level zero the ambient dimension is one.

The [on-demand limit statements](../lean/certificates/GramSeventhLimits.lean)
are `CayleyDickson.Tower.uniform_seventh_value`,
`almost_sure_seventh_value` and `uniform_spectral_tail` in the same
namespace. The [assembly](../lean/certificates/GramFoldAll.lean)
discharges the finite table premise. These modules sit outside the
default Lake library. The [replay record](archive/reviews/gram-assembly/record.md)
identifies the checked inputs and the verification boundary.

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
The agreement with enumeration covers k through seven. The general counting formula remains separate.
At order seven the canonical pairing bijection and the partition of
5,040 survivors supply the exhaustive Lean proof.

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

## Seventh moment evaluation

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
survivor words allow (7!)² choices. The nested partner indices instead record
each matching once. [GramCanonical](../lean/GororobaMath/CayleyDickson/GramCanonical.lean)
proves this distinction. The first letter determines which mate to remove.
Its index in the tail lies between zero and twice the number of remaining
labels. Erasing that mate leaves another doubled permutation. Inserting
at the recovered index reconstructs the original word. Distinct labels
make the index unique. The last pair has index zero.

`Seventh.pairingEquiv` identifies actual surviving tuples with permutations
of the list [1,2,3,4,5,6,7]. Rename the even endpoints in order and read
the odd endpoints. The even endpoints determine the renaming on every
letter. The renaming fixes coordinate zero, so precomposing the eight
assignments preserves every finite mean. Uniqueness of limits gives
`transport`. The theorems `survivor_count` and `canonical_sum` give 5,040
terms with unit multiplicity.

[GramSeventhReduction](../lean/GororobaMath/CayleyDickson/GramSeventhReduction.lean)
indexes the odd ordering by insertion positions of sizes 7, 6, 5, 4, 3 and 2.
Removing letters in order proves surjectivity. Both types have size 7!,
so `orderingEquiv` is a bijection. Summing the trace coordinate separately
proves invariance under rotation and reversal. Each label occurs twice.
Canceling an equal pair removes its label completely. Its unused
assignment contributes exactly the factor 2ⁿ
needed to change the denominator from 256ⁿ to 128ⁿ.

`moment_of_reductions` requires verified routes for all orderings,
the integer total and the 43 representative limits. A short route
checks its sixth-order witness and uses the existing sixth-order theorem.
The common denominator is 765 times the sixth scale and 2205 times
the proposed seventh denominator. This theorem proves preservation
for every accepted route.

[GramSeventhPartition](../lean/GororobaMath/CayleyDickson/GramSeventhPartition.lean)
groups the 5,040 codes into 210 batches of 24. Fixing the first three
positions leaves 4 × 3 × 2 choices. Each batch checks the word identity
and the subtotal together. A short route uses a rotated pair, a
permutation fixing zero and a sixth-order verified word. A full route
maps a representative to the rotated or reflected word. The route
witnesses need no assumption about the uniqueness of a representative.
The kernel checks the sum directly over all orderings. Regenerate with
`python3 -I -B -Werror ci/gram_routes.py --write` and omit `--write`
to compare bytes. The 43 candidate values enter `moment_of_full_limits`
through the single predicate `FullLimits representatives amounts`.

### Raw rows at order seven

[GramRaw](../rocq/quantum/GramRaw.v) uses the sorted distinct forms
from the seven labels and fourteen vertices. The closing vertex repeats
the start. A state therefore fits in 21 bits. Each of the 256 rows yields
a keep mask from the binary dot product. The child is the intersection
with that mask. The checker examines every row before cancellation.
A missing lookup returns a sentinel outside the range of a sum.

Write p and q for the two edge bits. Removing the empty-state sign
p OR q leaves p XOR q when the right form survives, q when only one
or both other forms survive, and zero otherwise. `correction_bit`
checks the Boolean identity. The checker independently tests the empty
sign on each row. XOR of the selected forms then represents the sign
correction by a single dot product.

The rank denominator D = ∏ᵢ₌₁⁸ (2ⁱ − 1) = 19,923,090,075 bounds
the scale needed by the generator. A cell stores v = D(1 + f) between
zero and 2D. The table stores the state above bit 35. The checker
recomputes the population and places it at bit 44 of the working value.
A negative sign replaces v by 2D − v. The two sums cannot overlap
because 256 × 2D < 2⁴⁴. The population sum is at most 256 × 21 < 2¹³.
The combined sum stays below 2⁵⁷, below the missing marker 2⁶¹.
The checker compares the two fields to 256v and 128 times the parent
population. It enforces f(0) = 1, strict state order and the rational
root value by cross multiplication.

Run `python3 -I -B -Werror ci/gram_seventh.py` to compare generated
bytes. [GramSeventhRows](../rocq/quantum/GramSeventhRows.v) binds the
tables to the distance keys in `orbits7`. The coverage check counts 43
full orbits and 71,120,896 transitions. The 16 shorter entries match
sixth-order keys and rational values. `GramSixthRows.sixth_rows` checks
their tables separately. The theorem
`seventh_rows` checks the 43 full tables.

Rocq 9.3 lists 31 Corelib integer primitives and seven array primitives
in the kernel context for `GramRaw`. The quantum assumption ledger
records their exact names. The checker uses primitive operations for
finite evaluation. The row equalities introduce no user axiom.

[GramSeventhCount](../rocq/quantum/GramSeventhCount.v) gives an independent
finite check of the multiplicities. `orders_spec` identifies membership in
the insertion list with permutation. `seventh_unique` proves that
the input orderings and the orbit keys each have no repetitions.
`seventh_counts` checks length 7!,
weaves each ordering with the fixed list, cancels adjacent pairs and then
equal endpoints, and minimizes directed chord distances over rotations
and reflections. The occurrence count agrees with every orbit entry.
`seventh_instance` includes the distinct-key and length checks in
`accepted`, the transition count, the row check and the weighted sum.
The Boolean identity `correction_bit` covers one edge. Equivalence of
the packed checker to the binary-tree checker remains unproved.

The Rocq Boolean equalities do not supply Lean proof terms.
[GramSeventhTransfer](../lean/GororobaMath/CayleyDickson/GramSeventhTransfer.lean)
reduces the real limit to a finite predicate in Lean. Form a occupies
bit a of the mask. The root contains the edge forms of the representative
and the row keeps a exactly when its dot product vanishes. The predicate
checks closure of the walk, presence of the root and its numerator.
At each stored state, `Mask.valid` checks every child lookup, halving of
the mean potential, the signed fixed point and the initial error bound.
Theorem `table_limit` transports the certified root through the row average
to the real limit. Theorems `moment_of_tables` and `tail_of_tables` use
these checks for all 43 representatives.

The assembly proves `tables_checked : Verified tables` by a case
split on `Fin 43`. Each case applies the matching `FoldN.accepted`
to its own representative, numerator and tree.
The Rocq encoding indexes the sorted active forms densely. Lean indexes
all 256 possible forms directly. Decoding must restore each form index,
subtract the common scale 19,923,090,075 from each shifted value and
retain population as the potential for these representatives. Theorem
`form_balance` excludes the zero form and proves that exactly 128 rows
keep each form. Translation by a separating row swaps the two halves.
Summing over any subset of the root therefore halves its mean population.
The Lean proofs discharge the original acceptance predicate for
every tree. The resulting `seventh_value` and `seventh_tail` carry
all table proofs internally.

## Compressed Walsh coordinates

[GramWalshCompression](../lean/GororobaMath/CayleyDickson/GramWalshCompression.lean)
proves GramLimit.High.involution and block_action. For each retained low
output c ≠ 0, slice omits b = 0 and b = c. These remove the zero low
input and zero low operand respectively. Divide the output by its phase
and multiply the input by its phase before applying the normalized Walsh
transform. Each frequency then sees the low signed matrix with unnormalized
operand amplitudes. Theorem amplitude_scale gives their factor √(2^h)
relative to the normalized transform of the phased operand. Theorem
parseval preserves the Hermitian product. These are two different unitary
coordinate changes on input and output. Eigenvalues of the original
multiplication matrix need not survive. Theorem gram_form cancels the
output phase in the Hermitian product of two block images at each
retained low row. The identity includes h = 0.
At k = 0 there is no retained output. At k = 1 both inputs drop.
Projecting the operand matters because a nonzero high label with zero
low part can still contribute to a retained output.
[GramRetained](../lean/GororobaMath/CayleyDickson/GramRetained.lean)
proves retained_eq for the actual left multiplication matrix. Compression
omits low input b = 0 and low output c = 0. The
retained action equals slice plus the low-diagonal term from the
zero low operand label. The latter can still mix high frequencies.

[GramNormal](../lean/GororobaMath/CayleyDickson/GramNormal.lean)
takes h+1 high bits and m = 2^k low labels. Complementation sends
the normalized phased Walsh output to its complex conjugate.
Store √2 times its real part at each first-bit-zero frequency and
√2 times its imaginary part at the complement, using the value at
that complement. The imaginary coordinate therefore enters with a
minus sign. Parseval and the two-element pairing preserve real energy.
The resulting real linear isometry is onto in finite dimension.

Theorem array_law preserves the product of independent standard
normal laws over all labels and frequencies, leaving the entire
zero-label row unchanged. For inputs divided by √(m·2^(h+1)) and
a nonzero low label, scaled_pair expresses the amplitude at a first-bit-zero
frequency as (X−iY)/√(2m) for two distinct output coordinates.
Disjoint pairs therefore use independent real coordinates. The two
complex amplitudes within a pair are conjugates.

[GramRadial](../lean/GororobaMath/CayleyDickson/GramRadial.lean)
proves the scalar Gaussian integration by parts identity. For standard
normal X and bounded differentiable f with bounded measurable derivative,
E[X f′(X)] = E[(X²−1) f(X)]. Differentiating x times the density gives
the factor 1−x². The product and its two derivative terms are integrable
by the Gaussian second moment. Theorem radial_product integrates this
identity over an arbitrary finite measure on the other variables. It
allows a reference b independent of X and replaces f by f−b on the
right. The difference and derivative must be bounded and measurable.
[GramInterlace](../lean/GororobaMath/CayleyDickson/GramInterlace.lean)
compares strict upper counts for symmetric operators on finite real
inner product spaces. Record the first operator's coordinates at or
below the threshold, the image's coordinates above the threshold for
the second operator, and a linear defect. If the defect vanishes and
the source shifted form is at most the target shifted form, a nonzero
vector in the joint kernel would give a positive form bounded by a
nonpositive one.
The map is therefore injective. Dimension comparison gives rank_count
for a perturbation and compression_interval for the interval (l,u].
Theorem interval_comparison bounds the absolute count difference
by the deleted dimension, including ties at either endpoint. Theorem
interval_card also covers a reversed interval, whose count is zero.
Integrating the signed difference of counts gives primitive_rank.
For an integrable f the sum of its primitives over the eigenvalues
changes by at most the perturbation rank times the integral of |f|.

[GramRemainder](../lean/GororobaMath/CayleyDickson/GramRemainder.lean)
identifies the low-diagonal term when the zero row has the scaled
Gaussian coordinates. For m = 2^k low labels and H = 2^(h+1) high
labels, each entry has expected square modulus 1/(mH). Summing H
entries per column gives 1/m. On any set of r retained labels,
diagonal_mean gives expected squared Frobenius norm rH/m.
For a measurable list with this pointwise energy, diagonal_threshold
bounds the expected count above η by rH/(mη²) for η positive.
The singular list needs a measurability proof and the energy identity.
Use each singular value once. The full signed dilation counts both
signs, which doubles the energy. The operand realization also needs
the scaling equation. This estimate does not evaluate either shifted Gaussian
expectation. The limiting window still needs the dilation and trace
derivative, the application of these estimates to the frequency pairs,
and transfer from Gaussian to sphere inputs.

## Terminal-trivial pairings at every order

[GramFactorial](../lean/GororobaMath/CayleyDickson/GramFactorial.lean)
works in CayleyDickson.Tower.Projection.AllOrders.Pairing. In a doubled
word the row supported on one label reads the parity of the number
of intervening letters. At positions i < j this is j − i − 1 modulo
two, equivalently 1 + j − i. Thus a same-parity chord gives a nontrivial
character. The carry identity proves the converse for the whole row.
Theorem survivor_iff requires the even and odd lists each to contain
every label once.

A code gives one slot per insertion, including the unique innermost
slot. Peeling the first label recovers the slot and the shorter word.
Relabel the first endpoint list in order. The second list is then an
arbitrary permutation and determines the code uniquely. Theorem
pairingEquiv implements the bijection. Theorem survivor_count gives
k! codes, including one empty code. The counts at orders four through
seven are 24, 120, 720 and 5040. A trivial terminal character leaves
the contribution eligible for summation. The count alone gives no positive lower bound on its value.

Theorem expansion identifies these codes with the actual contractions
before taking limits. Each normalized walk sums over d^k assignments
and d starting vertices and divides by d^(k+1). The signed summands
have absolute value at most one. Each nontrivial character forces the
limit to zero by paired_limit. The sphere correction tends to one
at fixed k. Hence factorial_bound gives m_k ≤ k! and factorial_law
applies at the original scale of limitingLaw. The finite pairing
estimate stays (2k−1)!! by CayleyDickson.Tower.mean_upper in
[GramDecay](../lean/GororobaMath/CayleyDickson/GramDecay.lean).

### Shared child lookups

[GramChildFold](../lean/GororobaMath/CayleyDickson/GramChildFold.lean)
visits each row once. A successful lookup contributes a signed numerator
and an unsigned population. A missing lookup returns `none`, even if
the missing child's signed coefficient would vanish. The theorem
`scan_spec` identifies every prefix with the two sums and the universal
presence test. Theorems `fused_eq` and `reindex` preserve the original
predicate and allow a bijection of the rows.

The lookup `findKey` splits the intersection into zero or a successor
before descending the tree. Different row expressions can then expose
the same numeric search term. The theorem `findKey_eq` proves equality
with direct lookup for every tree and key by the two natural number
cases. Each row keeps its own sign and contributes its full population,
including rows that share a child. The optimization targets closed
intersections under `decide +kernel`. For a symbolic key, rewrite with
`findKey_eq` to recover the original search even on an empty tree.
The [paired measurements](archive/reviews/gram-key/record.md) cover
kernel reduction on two samples. Compiled evaluation can still search
once per row.

[GramSeventhFold](../lean/GororobaMath/CayleyDickson/GramSeventhFold.lean)
numbers rows by their eight low bits. For j from 0 through 7 let
b = 2^(2^j). Then b(2^256 − 1)/(b + 1) repeats a block of 2^j zero
bits followed by 2^j ones, starting at the low end. XOR of the selected
stripes gives the column of a form. Symmetry of the binary dot product
gives the keep mask by complementing within 256 bits. The theorem
`numbered_accepts` equates the resulting checker to `accepts` on every
word, numerator and tree.

### Three digits for a complete row scan

[GramDigitFold](../lean/GororobaMath/CayleyDickson/GramDigitFold.lean)
adds one natural number for each of the 256 rows. Write d for the
positive common scale, v for a child numerator, p for its population
and e for the sign of the row. A present child with |v| ≤ d contributes

```text
1 + 257 ((d + e v) + (512 d + 1) p).
```

A missing or out-of-range child contributes zero. The low digit counts
successful lookups. Even 256 successes fit below 257. Only the full
count permits decoding. The middle digit then lies between zero and
512 d because each summand lies between zero and 2 d. This leaves the
entire high part for population. Two opposite signs at the same child
contribute two successes, bias 2 d and population 2 p. A missing pair
loses two successes even when its signed sum would vanish.

The prefix invariant recovers the original scan when every row in the
prefix succeeds. `Digit.check` enforces the parent bound so `Digit.sound` can remove
the bias without clipping. `Digit.all_sound` transfers acceptance to the original fold
on every subtree. The implication runs from the stricter digit check
to the pair check. The generator also checks the numerator bound before
emission. This use of bounded digits adapts the general packing idea in
[OpenAI math, Pack.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Scl/Pack.lean)
to presence, signed bias and population. The Lean proof depends only
on the local fold and its imports.

[gram_fold.py](../ci/gram_fold.py) emits Lean source to standard output.
From the repository root, set `out` to a fresh absolute scratch directory
and `PYTHON` to a Python 3 interpreter. Build the checker first. Each
full orbit compiles independently. For example, orbit 2 uses

```sh
(cd lean && lake build --wfail GororobaMath.CayleyDickson.GramSeventhFold \
  GororobaMath.CayleyDickson.GramSixthData GororobaMath.CayleyDickson.GramDigitFold \
  AxiomAudit Mathlib.Tactic.FinCases Mathlib.Probability.ProductMeasure)
"$PYTHON" -I -B -Werror ci/gram_fold.py --orbit 2 > "$out/GramFold2.lean"
(cd lean && lake env lean -DwarningAsError=true -R "$out" \
  -o "$out/GramFold2.olean" "$out/GramFold2.lean")
```

The generator expands each state to absolute form positions, builds
a balanced tree, checks subtrees and joins them with `Sixth.fork`.
The final theorem checks the root and its numerator against the
representative. For timing, add `--sample 32` to the generator and
write a separate file. Add `--fused` to compare the preceding pair
fold or `--baseline` to compare the separate sums
on the same evenly spaced states with the same masks. A sample checks
individual keys and supplies no `accepted` theorem.

### Replay all 43 certificates

The quick gate compares the assembly and contact proofs with their generators and all
consumer sources with the recorded replay hashes. The full
library build checks the imported library theorems. The files in
`lean/certificates` require a separate on-demand run. From the repository
root with the dependencies above and GororobaMath.CayleyDickson.GramFactorial built, run

```sh
set -eu
PYTHON=${PYTHON:-python3}
root=$(pwd -P)
campaign=$(mktemp -d)
campaign=$(cd "$campaign" && pwd -P)
mkdir "$campaign/out" "$campaign/log"
for i in $(seq 0 42); do
  "$PYTHON" -I -B -Werror ci/gram_fold.py --orbit "$i" >"$campaign/out/GramFold$i.lean"
done
cp lean/certificates/Gram*.lean "$campaign/out/"
cd lean
ELAN_TOOLCHAIN=$(cat lean-toolchain)
export ELAN_TOOLCHAIN
lake env sh -ec '
  cd "$1"
  export LEAN_PATH="$1/out:$LEAN_PATH"
  for i in $(seq 0 42) All; do
    sh "$2/ci/replay_gram_certificate.sh" "GramFold$i"
  done
  for module in GramSeventhLimits GramExactMoments GramPencil GramFraction GramContact GramEmpiricalFraction; do
    sh "$2/ci/replay_gram_certificate.sh" "$module"
  done
  sha256sum -c log/*.checked
' sh "$campaign" "$root"
```

Use an absolute Lean search path and the pinned Lean toolchain.
The first 43 calls may run independently. Each call requires a
fresh object path. It audits every declaration in the staged module
against the allow list (propext, Classical.choice and Quot.sound),
prints the target axioms, replays the module against its imports and
publishes the object and hash pair. All consumers verify the digest
pairs of their certificate dependencies first. Keep the same
imports throughout. Inspect `log/` on failure. Regenerate in a fresh
directory after changing any dependency. The
[recorded hashes](archive/measurements/gram-seventh.sha256)
identify the source and object files from one build. Object hashes
can vary across builds.

The [additional hashes](archive/measurements/gram-pencil.sha256) cover the five new consumer sources.

### Cubic threshold and a quantitative fraction above four

In `CayleyDickson.Tower.Projection.AllOrders`, `exact_moments` identifies
the first eight entries of the limiting law by uniqueness of limits.
Set Hᵢⱼ = mᵢ₊ⱼ and Aᵢⱼ = mᵢ₊ⱼ₊₁ for indices 0 through 3.
[GramPencil](../lean/certificates/GramPencil.lean) proves positive
definiteness of both matrices by completing squares. The roots of
det(xH − A) correspond exactly to Av = xHv with v nonzero. Translation
by 4.393300 leaves a negative constant and four positive coefficients.
The determinant changes sign before 4.393301 and increases strictly
on the entire right ray. Thus the largest generalized root lies in
(4.393300, 4.393301). This is the cubic threshold. A support endpoint
would require further information.

Write p = Pr(X > 4) and F(x) = (x − 4)q(x)² for a cubic q. Only moments
through seven enter E F. For the monic cubic in
[GramFraction](../lean/certificates/GramFraction.lean), F ≤ x⁷ above
four and F ≤ 0 below or at four. The scaled Young inequality
23 t¹⁶ x⁷ ≤ 16 t²³ + 7 x²³ for nonnegative x,t gives
(E F)²³ ≤ (23!)⁷ p¹⁶. The resulting strict lower bound is
94256750181272081 / 10²⁶. Raising its numerator by one exceeds
the estimate, as `holder_grid_ceiling` checks.

A direct majorant retains the lower powers of F. For n = 22 take
q with coefficients (−827040, 20130743, −31605371, 10000000)
in ascending order and r = 22.559477. Set β = F′(r)/(n rⁿ⁻¹)
and α = F(r) − βrⁿ. Both are positive. Above four,
α + βxⁿ − F(x) = (x − r)² R(x), where every coefficient of R is
positive. On [0,4] the term βxⁿ alone dominates F.
Integration gives p ≥ (E F − β n!)/α.
[GramContact](../lean/certificates/GramContact.lean) checks the
identity and exact rational bounds at orders 23 and 22. Their strict
decimal bounds are 187692535410457 / 10²³ and 189464581932715 / 10²³,
respectively. The latter also holds almost surely for the empirical
fraction at all sufficiently large levels under any coupling with
uniform sphere marginals. [GramEmpiricalFraction](../lean/certificates/GramEmpiricalFraction.lean)
uses the open-set inequality for weak convergence. An atom at four
does not affect the argument.

The [generator](../ci/gram_contact.py) chooses integer coefficients by
rounding a multiple of (A − 4H)⁻¹v(r), with v(r) = (1,r,r²,r³)ᵀ.
For the unscaled solution u, E F = uᵀ(A − 4H)u = uᵀv(r).
Equating E F / F(r) to n! / rⁿ suggests the contact equation
rⁿ = n! (r − 4) v(r)ᵀu. The search only proposes witnesses.
Lean checks the rounded polynomial identities independently.
The bounds leave optimality and the exact tail probability open.

[Lasserre, Theorems 3.3 and 3.5](https://arxiv.org/abs/1011.0138v1)
give the support hierarchy and its polynomial dual.
[Helton and Nie, Theorem 1.2](https://arxiv.org/abs/1105.0410v2)
describe the extra flatness conditions for finite atomic reconstruction.
The evaluation formulas of [Pauwels, Putinar and Lasserre, Lemma 1](https://arxiv.org/abs/1810.08480v2)
and [Lasserre, Lemma 2.3](https://arxiv.org/abs/2011.08566v1)
motivate the search. A − 4H is indefinite, so positive-kernel
extremality does not transfer. [Van Eekelen, Theorem 1](https://arxiv.org/abs/2401.00090v1)
studies strong duality under additional hypotheses. Pointwise
domination suffices here.

## Convergence at every order

[GramAllOrders](../lean/GororobaMath/CayleyDickson/GramAllOrders.lean)
proves `Projection.AllOrders.target_limit` for every natural k.
[GramMeanWindow](../lean/GororobaMath/CayleyDickson/GramMeanWindow.lean)
identifies the same limit for the sphere integral in `sphere_moments`.

At order k use k+1 binary coordinates per bit. Coordinate zero
records the starting vertex. The other k coordinates label the pairs.
`read_axis` recovers a row entry from its unit vector. The row
selecting coordinate zero evaluates to one on every visited vertex
and zero on every step. Each step has its own selecting row.
Thus every form in the transfer has a row that detects it.
Two copies of each label return the walk to its start in every order.
These are the hypotheses of `paired_limit`.

The induction in `assemble` holds the denominator fixed. At order
k+1 remove the first label and its partner. For each of the 2k+1
possible partner slots, the new functional sums over the removed
coordinate after reinserting both occurrences. `cons_sum` recovers
the full assignment sum. `insert_pair` proves the permutation invariant
needed at the preceding order. The empty word gives the base case.
The finite sum therefore converges, including terms with zero limit.

At dimension d = 2^n the k+1 free coordinates supply d^(k+1)
assignments. One factor d cancels the trace normalization. The
remaining sphere correction is the product of 1/(1+2j/d) over
0 ≤ j < k. Each factor tends to one at fixed k. The argument
establishes existence without computing the limiting value.

[GramLimitValue](../lean/GororobaMath/CayleyDickson/GramLimitValue.lean)
evaluates each limit. A row whose child equals the current state
multiplies the current value by its sign. Moving those rows to the left
leaves the denominator 2^(k+1) − c, where c sums their signs. The zero
row keeps every form with sign one, so c exceeds −2^(k+1), and c equals
2^(k+1) only when every row keeps the state with sign one. Every other
child is a strict subset, so recursion on the number of surviving forms
terminates. [GramMomentRecurrence](../lean/GororobaMath/CayleyDickson/GramMomentRecurrence.lean)
sums this value over the insertion codes. `Pairing.moments_eq` gives
moments k = momentValue k with momentValue k rational, for every k.
Kernel evaluation recovers 1, 1 and 2 at orders zero through two, and
`#eval` gives 5 at order three. The recursion recomputes shared
children; `#eval` at order four did not finish in 25 minutes (one run,
Lean 4.35.0).

The Rocq module [PairInsertion](../rocq/quantum/GramOrders.v) enumerates
partner slots with labels in descending order. It proves the doubled
word invariant and the double factorial count. The fresh label determines
the partner slot and recovers the shorter word, so `distinct` excludes
duplicates. Rocq proves convergence of the sphere
correction and convergence of the sum given individual walk limits.
Rocq still needs the signed walk limit and trace expansion.


## From traces to a law

[GramPassage](../lean/GororobaMath/CayleyDickson/GramPassage.lean)
uses the actual empirical laws. For x ≥ 0 and R > 0,

    x^k − x^(2k)/R ≤ min(x^k,R) ≤ x^k.

For each fixed R, weak convergence passes the bounded continuous test
min(max(x,0)^k,R) to the limit. The two trace limits bound its integral
between m_k − m_(2k)/R and m_k. Monotone convergence first gives
integrability, then the exact moment. The open negative half-line has
zero mass by Portmanteau. This proves `GramLimit.limitMoments` without
assuming compact support.

`omittedMoments` gives a separate uniform tail estimate without assuming
mean convergence. On one probability-one event, for each k and all
sufficiently large n, the integral of x^k over x > R is at most
(pairCount(k+1)+1)/R simultaneously for all R > 0. The next trace
moment controls the loss. The cutoff index may depend on k and the sample.

`uniformLimit` combines tightness, this argument, factorial determinacy
and trace concentration. The all-order theorem supplies convergence of every deterministic
sphere mean. The finite bound (2k−1)!! ≤ 2^k k! suffices for
uniqueness. Scaling by one half gives factorial moment bounds,
so `FactorialLaw.determinate` identifies the scaled laws. Multiplication
by two recovers the original laws. The infinite product of sphere
laws supplies a coupling for existence. `unique_law` gives the unique
representing probability measure. The theorem `empirical_limit` gives
almost sure convergence to the same `limitingLaw`
for any coupling with the required marginals.
`towerTail` additionally needs m_k ≤ k! at the original scale and
an eventual empirical compression bound.
It gives absence of an atom at four, convergence of the strict fraction
and error at most 50/4^n for the moment readout. The theorem `open_bound`
transfers expected upper bounds on open sets by Portmanteau and Fatou.
At each radius the measurable majorants must dominate the empirical
mass almost everywhere at all sufficiently large levels. The lower limit
of their expectations suffices. Theorem `limiting_window` reduces the
closed window estimate to this marginal bound, `MeanCompression`.
[GramSphereCoupling](../lean/GororobaMath/CayleyDickson/GramSphereCoupling.lean)
proves the coupled form of the finite Gaussian estimate: `gauss_coupled`
is a witness of `CoupledCompression`, so `gauss_tail` and
`gauss_window` state the zero mass at four, the moment readout error
23/4^n and the window bound 7 r^(2/3) without hypothesis, and
`sphere_tail_limit` gives almost sure convergence of the strict fraction.
The marginal form `MeanCompression` stays conditional on `PairEstimates`
(`mean_of_pairs`).

## Tail readout using the pairing bound

[GramPairTail](../lean/GororobaMath/CayleyDickson/GramPairTail.lean)
removes the sharp factorial input for the actual limiting law. Write
T = 8^n and k = 8T². Integration of the Taylor remainder bounds its
mean absolute contribution before division by π by

    T^(2k) 2·4^k (4^k + m_k) / ((2k)! · 2k).

Here m_k ≤ 2^k k!, 4^k ≤ 2 k! and (2k)! ≥ k! k^k. The numerator
is at most 6 k! k^k since 2^k 4^k T^(2k) = k^k.
The remaining factor 3/k is at most 4^(−n). Thus the same real
moment inputs and the same scale indices give the error bound
50·4^(−n) and an absolutely convergent series of differences under
the singular window hypothesis alone.

For the limiting Gram law, `tail_of_mean` requires only
`MeanCompression` for absence of an atom at four and that error
estimate. This does not evaluate high order moments efficiently.
Under the same hypothesis, `empirical_tail` gives almost sure convergence
of the strict fraction for any coupling with uniform sphere marginals.
The definition of `moments` chooses real limits. It supplies neither
rational evaluations nor rounding guarantees. At n = 1 the sum uses
moments through order 511 and the error bound is 12.5. The bound first
falls below one at n = 3, requiring moments through order 2,097,151.

[Rocq](../rocq/quantum/GramPassage.v) checks the finite truncation,
the scalar limit passage at dyadic cutoffs, the finite cubic bound
and the rational comparison. `row_passage` applies the loss estimate
to normalized nonnegative rows with positive sizes and converging
raw, doubled and capped moments. `row_upper` bounds their strict
fraction strictly above four for each finite row, even with negative
entries. The measure construction remains open in Rocq.

[GramSine](../rocq/quantum/GramSine.v) proves the uniform Taylor bound
for the n-term odd sine polynomial at every real x. Applying the mean
value theorem to both signs of the error alternates between cosine and
sine. The resulting error is at most |x|^(2n)/(2n)!, including n = 0.
The tapered integral and the probability measure still require a bridge.

## A six-moment bound above four

For q(x) = 3x³ − 9x² + 5x, q(4) = 68 and

    q(x) − 68 = (x−4)(3x² + 3x + 17).

Thus q²/4624 majorizes the strict indicator of (4,∞). Its integral
converges almost surely to

    (9m₆ − 54m₅ + 111m₄ − 90m₃ + 25m₂)/4624
    = (18386008/137795)/4624 < 0.02886.

[GramUpper](../lean/GororobaMath/CayleyDickson/GramUpper.lean)
proves the empirical fraction is eventually below 0.02886 almost
surely. Every subsequential weak limit then has mass at most 0.02886
on that open interval. Neither claim requires a seventh moment,
uniqueness of the weak limit or regularity at four. This is an upper
bound. It leaves the decimal value of the limiting probability open.

A cubic fitted to the same six moments sharpens the bound. For
Q(x) = 8589885241455x³ − 25645328554860x² + 13991143394370x − 12118769228,
Q(4) = 195379853383612 and Q(4 + y) − Q(4) has positive coefficients, so
Q²/Q(4)² majorizes the same indicator, and its integral against the limit
moments is 5637793722697/195379853383612 < 0.0288556.
[GramTail](../lean/GororobaMath/CayleyDickson/GramTail.lean) proves
`GramLimit.gramUpper` for every law with these moments, and
[GramUpperExact](../lean/GororobaMath/CayleyDickson/GramUpperExact.lean)
applies it to `limitingLaw` as `AllOrders.limiting_upper_exact`.

## The dimension-32 trace convention and prior work

[Biss, Christensen, Dugger and Isaksen](https://arxiv.org/abs/0905.2987v1)
study the normalized left Gram operator. Corollary 4.8 bounds its
eigenvalues by d/8. Theorem 8.2 gives the full spectrum for a nonzero
operand of maximal nullity. Squaring and summing those eigenvalues gives
8 + 4 Σ_{j=1}^{n−3} 4^j = (d²+32)/12 at d = 2^n. This yields the
converse on paper for unit operands at levels n ≥ 4. Their proof uses a classification by signed
lifts above dimension 16. Dimension 16 supplies the base case. [GramSigns](../lean/GororobaMath/CayleyDickson/GramSigns.lean)
proves invariance of the quartic under reflection of the second half
and reduces the converse to that signed form. The geometric classification
remains a hypothesis in `signed_converse`.

[GramHalves](../lean/GororobaMath/CayleyDickson/GramHalves.lean)
proves the descent in Lemma 15.1 of Biss, Dugger and Isaksen,
*Large annihilators in Cayley-Dickson algebras*.
In dimension 2d with d = 2^(n+4), a nonzero pair of maximal nullity
has two nonzero halves of nullity d−12−4n. Their kernel intersection
has dimension at least d−14−4n. Each half is orthogonal to the unit
and the last adjoined unit J.

If the second half equals (u+vJ) times the first, a failure of either
balance equation forces the parent nullity to equal twice that of
the first half, contradicting the strict gap. The equations
1+u²−v² = 0 and 2uv = 0 force u = 0 and v = ±1. Normalization gives
the signed form. The Lean theorem maximal_turn below supplies complex dependence
at every level from dimension 32.
Proposition 15.6 uses the dimension
32 classification from Corollary 14.7 as its induction base.

[GramSecondProjection](../lean/GororobaMath/CayleyDickson/GramSecondProjection.lean)
proves a restriction on the two child kernels A and B of a and b.
Assume the halves are pure, the parent is nonzero and b is perpendicular
to A. Let d be the child dimension, r = dim A, p the parent nullity
and s = dim(A ∩ B). The map from A times the parent kernel sends
(c,(x,y)) to cb + y. The first multiplication equation gives ax = −yb.
Skew adjointness and ac = 0 imply that y is perpendicular to cb.
Both summands are pure. The image has dimension at most d − 1.
If the sum vanishes then both terms vanish. Mapping to (c,x) embeds
the kernel into two copies of A ∩ B. Theorem projection_rank yields

    r + p + 1 ≤ d + 2s.

For maximal parent nullity the dimension formulas give 2(r−s) ≤ 3.
Parity forces r = s. Theorem equal_kernels then gives A = B.
The direct split below bypasses the perpendicularity hypothesis.

[GramSplit](../lean/GororobaMath/CayleyDickson/GramSplit.lean)
proves the converse directly. Let a = (p,q), b = (r,s) and write a
parent kernel vector as (x,y) with x = (u,v), y = (w,z).
Maximality and descent give pure p,q,r,s. The kernel gives pure u,w.
Restrict to the kernel of six real linear functionals

    Re v, Re z, ⟨z,p⟩, ⟨w,q⟩, ⟨w,s⟩, ⟨z,r⟩.

For ε = ±1, the two product equations imply

    (a + εJb)(x + εJy) = 0.

Indeed Jb = (s,−r) and Jy = (z,−w). For the plus sign the first
coordinate differs from the sum of the first and fourth parent
equations by (pz+zp)−(qw+wq). The second differs from the second
minus the third by (rz+zr)−(sw+ws). The last four cuts kill these
anticommutators. Negating b and y gives the other sign.
The map to (x+Jy,x−Jy) is injective because J² = −1.

If both rotated operands are nonzero, split_rank bounds parent
nullity by 2(d−12−4n)+6. Maximality requires 2d−16−4n, larger by
2+4n even at n = 0. Thus the Lean theorem maximal_turn gives b = ±Ja. For every
unit x of dimension D = 2^(n+4), maximal_iff_quartic proves

    dim ker L_x = D−12−4n  ↔  12 tr((L_xᵀ L_x)²) = D²+32.

Theorem nullity_iff_maximum also covers the octonions. For D = 2^(n+3)
it gives the same equivalence with nullity D−8−4n.

[GramTurn](../rocq/quantum/GramTurn.v) proves the two product
identities, injectivity at zero and the numerical rank gap in Rocq.
Theorem combine_tests pulls back two separating families of dot products
and adds the six cuts. If each nonzero child kernel needs at most c
tests and the parent needs more than 2c+6, maximal_turn forces b = ±Ja
for a nonzero parent with pure quarters. Theorem tower_turn derives
purity and the gap from the separation bounds at every parent dimension
from 32. Indeed the second half of any kernel vector has real part zero.
Testing its other d−1 coordinates cannot separate a parent kernel that
requires at least d tests. This gives a nonzero vector (x,0) in the
kernel. Both halves annihilate x, so all four quarters are pure.
Proving the general child bound and the quartic equivalence in Rocq
remains open.


### Matrix eigenvalues under doubling

[Shezifi and Vishkautsan](https://arxiv.org/abs/2612.13949v1)
study a matrix A with entries in the base algebra and an eigenvalue c
in that algebra. [HiddenEigenvalues](../lean/GororobaMath/CayleyDickson/HiddenEigenvalues.lean)
proves the splitting directly for the tower product.
Multiplication by (a,0) takes (x,y) to (ax,ya). The second equation
therefore sums yⱼ Aᵢⱼ. Its right side is yᵢ c for a left eigenvalue and
yᵢ star(c) for a right eigenvalue. If the original equation has only
the zero solution, `MatrixSpectrum.hidden` forces x = 0 and y nonzero.
Conjugating the second equation gives a left equation for the entrywise
conjugate matrix with scalar star(c) or c, respectively. The scalar
sides use the product (a,b)(x,y) = (ax − star(y)b, ya + b star(x)).
[Chapman, Levin and Vishkautsan](https://arxiv.org/abs/2607.23613v3)
study right eigenvalues for two-by-two octonionic matrices through
polynomial roots. Those existence results concern algebra-valued scalars.

For the real Gram matrix, `gram_det` gives det B = (det L)² and
`gram_det_double` squares this determinant on embedding an operand as
(a,0). Thus the factorization det L = N² D₁₄² in Koebisu's abstract
would give det B = N⁴ D₁₄⁴. The polynomial factorization remains external.
Neither matrix eigenvalue existence nor this determinant determines the
seventh normalized trace.

### Trace convention in dimension 32

For A₅ let B = LᵀL and N be the squared operand norm.
[Koebisu](https://arxiv.org/abs/2608.08232v1), Definition 3.1,
Lemma 4.1 and Proposition 4.3, uses q_k = tr(B^k)/4 − N^k.
The eight quartet representatives include N. The subtraction leaves
seven representatives for the Newton recursion. For a unit attaining
88, [GramPower](../lean/GororobaMath/CayleyDickson/GramPower.lean)
proves tr(B^k) = 4(2 + 2^k + 4^k) for every positive k by finite
interpolation of clipped sums. The representatives are 0,0,0,0,1,1,2,4.
Removing one unit leaves four zeros, so the seventh elementary
symmetric function vanishes.

| k | tr(B^k) | q_k | Empirical moment tr(B^k)/32 |
|---:|---:|---:|---:|
| 1 | 32 | 7 | 1 |
| 2 | 88 | 21 | 11/4 |
| 3 | 296 | 73 | 37/4 |
| 4 | 1096 | 273 | 137/4 |
| 5 | 4232 | 1057 | 529/4 |
| 6 | 16648 | 4161 | 2081/4 |
| 7 | 66056 | 16513 | 8257/4 |

Rescaling to squared norm N multiplies the kth trace by N^k.
By `GramClip.a5_prefix` on singletons the A₅ cap is four, so every unit operand has zero mass
strictly above four in this dimension. A high-dimensional limiting
tail cannot be read off this table.

[Bose, Gangopadhyay and Sen](https://doi.org/10.1214/09-AIHP329),
Theorem 6, isolate pair-matched words for patterned Gram matrices
under their link and input hypotheses. [Meckes](https://arxiv.org/abs/1109.5675v2),
Theorem 4.1, gives a control for unsigned group convolution. On binary
groups every element squares to the identity. For real inputs satisfying
the theorem the spectral limit is real Gaussian. Squaring gives the
unsigned Gram control with second moment three, versus two for the
signed tower. [Ren and Zhao](https://arxiv.org/abs/2205.07986v2),
Theorem 1, give a signed XOR multiplication formula. The basis
convention matters when transporting individual signs.

Within these five comparisons, the distinct calculation is the signed
walk average across doublings, including the fourth through sixth sphere
limits 2216/155, 87970/1953 and 63332348/413385. The comparison supplies context for
the calculation. The separate seventh-order assembly proves the
eventual lower bound above 4.3933. Priority remains a literature question.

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

### Convex comparison at every finite level

[GramConvexComparison](../lean/GororobaMath/CayleyDickson/GramConvexComparison.lean)
extends the bound to a unit real operand at level n + 3. Put d = 2^(n + 3).
The singleton estimate at t = 2^n bounds each squared singular value x by
2^n. The eight units and n quartets leave d − 8 − 4n zero entries.
For f convex on [0,2^n], GramClip.convex_trace gives

    Σ f(x) ≤ (d − 8 − 4n) f(0) + 8 f(1) + 4 Σ_{j=1}^n f(2^j).

Let L denote the right side minus the left. Dimension kills constants,
and trace gives L(id) = 0. Put mₜ(v) = min(v,t). The clipped bound gives
L(mₜ) ≤ 0. Form the finite union of both supports and the endpoints.
For consecutive grid points a < b, put s = (f(b) − f(a))/(b − a).
Every support point lies at or below a or at or above b. Hence

    L(f ∘ mᵦ) − L(f ∘ mₐ) = s (L(mᵦ) − L(mₐ)).

Summation cancels the endpoint terms. Each interior knot contributes
the increase in secant slope times −L(mₐ). The empty interior for the
unit octonion spectrum gives equality. A repeated eigenvalue adds mass
at one knot and introduces no division by zero.

Strict convexity makes every interior weight positive. Equality forces
each clip gap to vanish. The same recurrence then gives L(g) = 0 for
every real test function g, including indicators of single values.
Conversely the quartic equality gives every clip equality by
GramClip.quartic. Thus strict_convex_eq identifies precisely the
quartic maximizers. For an affine function, direct substitution cancels both terms by
dimension and trace.
The theorem common_witness chooses one operand for all functions using
the quartic maximum. This establishes simultaneous attainment for convex f.

This is the finite majorization inequality of Karamata.
The theorems descending_spectrum and descending_model construct descending
enumerations x and b. The model uses the operand supplied by common_witness.
Both constructions sort negated eigenvalues and repeat the final
entry at indices i ≥ d. For any such enumerations,
spectral_distance gives Σ(bᵢ − xᵢ)² ≤ Σbᵢ² − Σxᵢ². At prefix length 0 ≤ k ≤ d
the convex hinge max(v − bₖ, 0) bounds the observed excess by the model
excess. Adding k bₖ gives the prefix inequality even at ties. Writing
Bₖ = Σ_{i<k}(bᵢ − xᵢ), the cross term left after subtracting squared
distance is 2 Σᵢ (xᵢ − xᵢ₊₁) Bᵢ₊₁ ≥ 0 by summation by parts.
The sum uses 0 ≤ i < d. Its last term vanishes since B_d = 0.
A bound on the distance
between operands or frames requires a separate geometric argument.

## Reflection, contact and strict counts

[GramReflection](../lean/GororobaMath/CayleyDickson/GramReflection.lean)
defines excess by minimum codimension. Intersecting the two minimizing
subspaces controls the average operator by the triangle inequality.
A low and high subspace split identifies this count even at equality.
The strict limit uses closed rays [b,∞) inside (x,∞) for b > x.
For a nonnegative law with finite moments and positive mass above every
b, the mass above 2b eventually exceeds 2⁻ⁿ. Thus the nth moment exceeds
bⁿ and the moment roots diverge. [GramQuaternionTail](../lean/GororobaMath/CayleyDickson/GramQuaternionTail.lean)
checks the Gram matrix and its characteristic determinant u(u−S)².
For x ≥ 0 the six-dimensional Gaussian integral over ‖v‖² > 8x equals
exp(−4x)(1+4x+8x²) times its total integral. The radial factor r⁵
gives the coefficient 8 after y = r²/2 and Gamma normalization.
The identification of the retained operator with these scaled blocks
and the eventual count bound for the tower remain open.

[GramQuadrature](../lean/GororobaMath/CayleyDickson/GramQuadrature.lean)
reduces degree seven to interpolation through degree four and
orthogonality through degree two for a monic polynomial of degree five.
The intermediate budgets use 22559/1000 as the lower radius. Above
order 22 a support cap of 23 suffices by induction. For nonnegative weights on
[0,4] ∪ [22559/1000,23], the caps m₇ ≤ 5019681961/9035415 and m₂₂ ≤ 22!
control every order from eight onward.
[GramMinorant](../lean/GororobaMath/CayleyDickson/GramMinorant.lean)
bounds the strict indicator by combining Bernoulli's inequality with
a tangent inequality for the reciprocal product. Take x ≥ 0, r > 4 and k > 0.
Write W(x) = (x−4)∏ᵢ(x−zᵢ)² with zᵢ ≤ 4. Let D have nonnegative
coefficients and satisfy k∑ₐ 1/(r−a) = D′(r), counting all roots a
of W with multiplicity.
The normalized quantity
W(x)(D(r)+k−D(x))/(k W(r)) is at most the strict indicator.
At four the product vanishes.
The integral inequality permits an atom there and uses the moment cap
at order 22.
The five nodes, positive weights, order-22 crossing and the polynomial
division that produces D still need a concrete Lean instance.

[GramCellBounds](../lean/GororobaMath/CayleyDickson/GramCellBounds.lean)
checks how two shifted counts, a window and finite integration errors
give converging endpoints. With t = 2⁻ⁿ the window costs at most 41t²
by cubing. Taking m = 1/(4t⁸) leaves the full width at most 64t²
under the stated comparisons. The module supplies
neither the Gaussian integrals nor a numerical value of the strict tail.

## A shifted lower bound for all moments

The Lean theorem `shifted_moments` of
[GramShiftedMoments](../lean/GororobaMath/CayleyDickson/GramShiftedMoments.lean)
proves the bound at every order, and `factorial_moments` the shorter one
below it. The consequences for the support, the exponential moment and the
endpoints are written arguments from it.
Let m_k be the moments of limitingLaw. For every integer k ≥ 0,

    m_k ≥ 1/4 + (1 + Σ_{j=0}^k binom(k,j) (j+2)!) / 4^(k+1).

In particular m_k ≥ (k+2)! / 4^(k+1). The moment roots tend to
infinity, so no bounded interval carries the law. Its exponential
moment diverges at 4 by monotone convergence. Together with
`factorial_bound` above, this puts the radius of the exponential
generating function in [1,4]. The argument leaves its value open.

Take d = 4h, h a power of two at least two. Use independent real
Gaussian operand coordinates of variance 1/d and mean zero.
Write L for left multiplication. Retain input and output indices with
nonzero low two bits as in [Compressed Walsh coordinates](#compressed-walsh-coordinates).
On this submatrix write L as A + B by separating operand labels with
nonzero and zero low two bits, respectively.

The Lean proof replaces both uses of Jensen by a tangent line of x^k, at the
lower bound of the conditional mean for the retained waves and at one for
the h remaining inputs (`tangent_trace` of
[GramTangentTrace](../lean/GororobaMath/CayleyDickson/GramTangentTrace.lean)),
so it uses the eigenbasis of L*L at a fixed operand and none of A*A: at
each frequency a frame whose first vector is parallel to the three
amplitudes does the same work. The Gaussian
moments and the passage to the sphere are in
[GramGaussianMoments](../lean/GororobaMath/CayleyDickson/GramGaussianMoments.lean).

Condition on A. The independent centered B satisfies E[B*B] = I/4.
Each of its h labels acts by a signed permutation of the retained
indices, and mixed products have mean zero. Thus the conditional
expected compressed Gram matrix is A*A + I/4. This shift keeps the
mean energy of the omitted operand labels.

Use an orthonormal eigenbasis of A*A on the retained input and the
coordinate basis on the h remaining inputs. For each such unit vector v,
scalar Jensen on the spectral weights gives

    ⟨v,(L*L)^k v⟩ ≥ ‖L v‖^(2k).

For retained inputs project the output to the retained rows, then
apply conditional scalar Jensen to the squared norm. For the other
inputs apply unconditional Jensen. There E ‖L v‖² = 1, since each of
the d operand labels acts on a basis vector by a signed permutation and
has variance 1/d. Equivalently, for each fixed A integrate over B in the first
inequality before taking the trace in the chosen basis. This avoids
any measurable choice of eigenvectors. Hence for k ≥ 1,

    E tr((L*L)^k)/d ≥ 1/4 + E tr((A*A + I/4)^k)/d.

For distinct nonzero low operand and input labels, each high bit
pair p,q contributes (−1)^(p OR q) by doubling, since the lower
operands are distinct and pure. Thus for an operand string u and an
input string s the sign factor is i^(wt(u)+wt(s)+wt(u XOR s)), a real
sign. Multiply the input s by i^(−wt(s)) and the output r = u XOR s by
i^(−wt(r)). The entry left is i^wt(u) g_(a,u) times the sign of the low
labels, which depends on neither s nor r. The orthonormal Walsh
transform on both sides sums (−1)^(η·r+ξ·s) = (−1)^(η·u) (−1)^((η+ξ)·s)
over s and u. The sum over s vanishes unless η = ξ, so the matrix has one
block per frequency. That block is, up to one overall sign, the cross
product matrix of [GramQuaternionTail](../lean/GororobaMath/CayleyDickson/GramQuaternionTail.lean)
at ξ, with entries built from the three amplitudes

    z_a = Σ_u (−1)^(ξ·u) i^wt(u) g_(a,u).

Half the strings have even weight. The six real components at one
frequency are independent normals of variance 1/8. No independence
between frequencies is needed. By `block_gram`, the three eigenvalues
before the shift are 0,S,S with S = Σ_a |z_a|². Since 8S has the
chi-square law with six degrees of freedom, E S^j = (j+2)!/(2·4^j).
Summing h blocks and expanding (S+1/4)^k gives the stated bound for
the Gaussian trace. Its mean equals the sphere mean times
E ‖g‖^(2k) = ∏_{j=0}^{k−1}(1+2j/d), by independent radius and direction
and the chi-square law of d‖g‖². So the sphere mean is at least the
bound divided by this factor, which tends to one at fixed k.
Let d = 4h run through the powers of two from 8. The sphere means
converge to the m_k along all levels, so along these, by `sphere_moments`
([GramMeanWindow](../lean/GororobaMath/CayleyDickson/GramMeanWindow.lean)),
and `represents` makes the m_k the moments of the law
([GramAllOrders](../lean/GororobaMath/CayleyDickson/GramAllOrders.lean)).
Order zero holds by total mass.

The first four lower bounds, starting at order zero, are 1, 13/16,
55/64 and 277/256. At orders one and two they lie below the Jensen
bound m_k ≥ m_1^k = 1 ([`moments_small`](../lean/GororobaMath/CayleyDickson/GramMomentRecurrence.lean) gives m_1 = 1), so the
comparison improves on it from order three. The comparison applies to convex increasing powers. A strict count would require a separate argument.

### Exponential moments and endpoints

For real t ≥ 0 let M(t) be the integral of exp(tx) against the limit.
Monotone convergence identifies it with the exponential generating
series, allowing infinity. The comparison above is the moment sequence
of a probability law with weights 1/4, 1/4 and 1/2 on 1, 1/4 and
1/4 + S respectively. Thus for 0 ≤ t < 4,

    M(t) ≥ exp(t)/4 + exp(t/4)/4 + exp(t/4)/(2(1−t/4)³).

At t = 4 the kth summand is at least (k+1)(k+2)/4. Divergence
holds also for larger t. The [factorial bound](../lean/GororobaMath/CayleyDickson/GramFactorial.lean)
gives M(t) ≤ 1/(1−t) for 0 ≤ t < 1. Neither estimate decides
M(1) or the exact radius R. For real negative t the integral is
finite, even where the Taylor series diverges. At every complex
argument of modulus 4 the terms fail to tend to zero.

A second check conditions on the retained operand coordinates and
pairs each B with −B. The average of the two compressed Gram matrices
is A*A + B*B. On each eigenvector of A*A average the squared image
lengths over the two signs and then the omitted Gaussian coordinates.
The result is the eigenvalue plus 1/4. Scalar convexity gives the
same power bound without any matrix convexity assumption. Conditioning
on the full operand instead would lose the independent variance step.

The replay convolves six Gaussian square moments independently of
the radial integral. Orders 0 through 32 agree. The final inequality
checks against the dimension-eight Gaussian mean from norm composition.
It tests a finite case of the comparison, separate from passage to
the limit.

```python
from fractions import Fraction as F
from math import prod,comb,factorial as fac
# Six squares of independent N(0,1/8) variables, shifted by 1/4.
mom=[F(1,4**k) for k in range(33)]
for _ in range(6):
    mom=[sum(comb(k,j)*mom[k-j]*F(prod(range(1,2*j,2)),8**j) for j in range(k+1)) for k in range(33)]
for k,v in enumerate(mom):
    L=F(1,4)+F(1,4**(k+1))+v/2
    assert L==F(1,4)+F(1+sum(comb(k,j)*fac(j+2) for j in range(k+1)),4**(k+1))
    assert L*4**k/fac(k)>=F((k+1)*(k+2),4)
    assert L<=F(prod(range(8,8+2*k,2)),8**k)
print("33 orders pass")
```

A third replay builds the part A of the retained submatrix entry by
entry from a doubling routine, with seeded integer coordinates of
nonzero low bits.
After the phases and an unnormalized Walsh transform every block between
two frequencies is zero, and every diagonal block is h times the cross
product matrix of z_a up to sign, at d = 8, 16 and 32. The arithmetic is
exact. PYTHONPATH names `local/a5-tower/research/w13-a6-index-group`.

```python
import random
from z6_line_sections import cd_mul
wt=lambda n:n.bit_count()
phase=lambda n:(1,1j,-1,-1j)[n%4]
low=(1,2,3)
random.seed(0)
for h in (2,4,8):
    g=[random.randrange(-9,10) if i%4 else 0 for i in range(4*h)]
    col={(s,c):cd_mul(g,[int(i==4*s+c) for i in range(4*h)]) for s in range(h) for c in low}
    for x in range(h):
        z=[sum((-1)**wt(x&u)*phase(wt(u))*g[4*u+a] for u in range(h)) for a in low]
        cross=[[0,-z[2],z[1]],[z[2],0,-z[0]],[-z[1],z[0],0]]
        for e in range(h):
            got=[[sum((-1)**(wt(e&r)+wt(x&s))*phase(-wt(r)-wt(s))*col[s,c][4*r+b]
                for r in range(h) for s in range(h)) for c in low] for b in low]
            assert got in [[[k*v for v in row] for row in cross] for k in ((h,-h) if e==x else (0,))]
print("one cross product block per frequency")
```
