# Seventh Gram convergence review

## Scope and brief

The T3 review covers proof code, exact arithmetic and the distinction
between convergence and evaluation. The acting review, Neon medium and
Muse examine the public diff from 4662224d3 to c9d6260a5. The brief
asks for counterexamples to the normalization, input coverage, edge
separation, sign translation and claimed proof boundary. It asks each
reader to identify a simplification and a falsifier. The follow-up on
cb3bb3a6a tests the odd-interior argument, the filtered sum and the
parity controls. Static review supplies questions. Lean checks proofs.

## Findings

* The acting review counts the trace vertex once and the chord labels
  seven times. The sum uses 2⁸ choices per bit. Dividing by the trace
  dimension and the sphere denominator leaves the product in
  `seventh_limit`. The endpoint labels of a pair agree by construction.
  A vertex retains its trace bit. The all-ones row separates each chord.
* Neon identifies a narrow elaboration margin. The original ceiling is
  2,500,000 heartbeats and the measured expansion uses 2,321,320.
  The scoped ceiling follows the profiler suggestion of 3,200,000.
  The nested sum exchange remains expensive. A reusable induction on
  contraction order could replace it if it preserves the expansion.
* Neon and Muse distinguish the existence proof from the exact value.
  The enumeration at 4662224d3 supplies the rational and the counts.
  The revision gives the replay command and a second count by endpoint
  classes. The counts describe partner tuples. A formal inverse from
  words to tuples remains outside the expansion proof. The sum follows
  the recursive definition of contractions directly.
* Muse asks for a restriction to surviving tuples. `surviving_sum`
  follows by deleting only terms that `vanishes` proves zero.
  `same_parity` supplies a concrete rejection criterion. A survivor
  may have zero value. The audit compares adjacent endpoints and
  two intervening edges against the single intervening edge.
* Both readers flag the scope of the sign translation. The terminal
  parity in `zero_continuation` is precisely the parity defining
  `terminal` on the edge list. The transfer needs a negative current
  sign and a translation invisible on surviving forms. The proof
  applies to every positive iterate. The convergence proof uses
  `paired_limit` independently. The revision renames a shadowed
  binder and removes an unused decidability assumption.
* Muse questions the extra inputs to the tail. The specialization
  uses `uniform_mean`, `trace_concentration` and `tail_of_one_limit`.
  The latter already supplies the lower moments and the eighth
  moment bound. The witness and truncation in `GramTail.lean`
  use those inputs. The seventh rational equality stays explicit.
* Nemotron Lightning reaches its free usage limit. The free GLM
  routes lack verified access or pricing for this round. These
  routes supply no verdict.

## Follow-up

Neon medium asks for controls on the survivor predicate itself and the
actual words at both even interior lengths. The audit now checks all
three shapes and both predicate outcomes. The positive case cancels
adjacent pairs for an arbitrary row. The negative case gives one
explicit row. The documentation separates exhaustive multi-bit replay
from the single-bit rejection theorem. The higher heartbeat budget
provides margin above the original measurement.

At cb3bb3a6a the quick checks pass. The warning-fatal Lean build and
separate kernel replays pass for GramFiber and GramSeventh. The two
limit results, tail specialization, same-parity rejection and positive
iterate cancellation use only propext, Classical.choice and Quot.sound.
The additional controls pass with warnings fatal.

## Carry criterion

The acting review and Neon medium examine b3717a236 against 673720095.
The brief tests invariance under adjacent swaps, the vertex bit, the
converse and the difference between words and partner tuples. Neon
identifies two scope risks. The converse needs seven distinct labels
in the base list and independent coordinate tests. A base list with
two copies each of two labels permits four occurrences of each in
the doubled word. The two endpoint lists may then differ despite
agreeing modulo two. The revision states the multiplicity hypothesis.

The proposed missing map from tuples to words already appears as
`pairing`. The theorem `paired` supplies the doubled-word hypothesis.
Neither result counts canonical representatives. The count 5040
requires the remaining bijection and differs from the square of 7!
for freely labeled survivor words.

The warning-fatal build, the parity audit and three kernel replays
pass at b3717a236. The survivor criterion has the same three standard
axioms as the convergence results. A separate finite check compares
the OR recurrence with the odd-position XOR plus the XOR of all seven
labels over every tuple and row. All 34,594,560 comparisons agree.
Each rejected tuple has 128 negative rows. Changing one label column
in the prediction breaks agreement.

Muse checks the eight Boolean cases of the adjacent swap and the
two-step identity. The follow-up excerpt omits some dependencies.
At b3717a236, `terminal_cons` in `GramFiber.lean`
uses a linear row, contributes the OR of step and vertex and updates
the vertex by XOR. The declarations `labels7` and `survives` in
`GramSeventh.lean` fix the labels 1 through 7 and quantify over all
rows. `GramCharacter.lean` proves `bitsum_perm`. The module replay
checks the application of these imports. The tuple count and orbit
transport remain separate obligations.
