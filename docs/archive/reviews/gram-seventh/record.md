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
