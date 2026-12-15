# Components and octonion automorphisms

The T3 review tests the count, maximality, both inverse identities,
normalization, continuity and the assumptions of the two proof systems.
A counterexample consists of a missing sign, a separated sheet, a
zero product outside the parametrization, a map that fails a real
algebra law or a preimage that fails relative openness.

## Lean, ecc10bc62

Acting review checks that the five tests on seven coordinates leave a
nonzero kernel and the two simultaneous rotations preserve all three
frame equations. The inverse label map uses a fixed frame at every sign.
The octonion extension uses alternativity and the middle Moufang identity.

Neon medium identifies a nonterminal simplification and asks for a
measured elaboration budget. The next commit uses the simplifier's
explicit list and records 223837 heartbeats in Lean 4.35.0. Free Go Muse
reports a clean review. Free HY4 Flash asks for evidence that the first
factor loses information and a narrower attribution. The added Lean proof
`forget_partner` constructs opposite partners with distinct images. This
witness is separate from the interpretation of Moreno's corollary.

## Rocq and the Lean corrections, 5ffb1604b

Acting review checks that connectedness tests every relatively clopen
subset and maximality quantifies over all connected supersets in the
locus. The Rocq algebra proof derives the isometry of an automorphism,
and surjectivity follows from the full rank of the image. The finite
pointwise tests use arbitrary positive squared radii.

Neon medium, free Go Muse and free HY4 Flash ask for precision about
normalization, the partner fiber or the literature mapping. The revised
text distinguishes the witness from the full fiber. The proof of
`unit_entries` at 8d80a4593 treats unit sedenion factors in each prover.
The two choices of third generator agree as parametrizations because
`pairs_iff` determines c from d and Lean's `pair_data` determines d from c.

Muse and HY4 question the unused radius in `sheet_clopen`. The definition
`sheets_open` fixes the sign before quantifying over nearby frames.
The imported proof of `frame_open_iff` uses the separation bound in the
reverse implication. Both calls to `sheet_label` therefore use the same
sign. The proof works at any positive radius within that sheet.

HY4 flags sensitivity to a future change in the elaborator and the
simplifier. The strict build tests the pinned release. The explicit
simplifier list follows the repository rule. Reflexivity closes the
remaining definitional equality. The repeated rewrites in `double_rep`
and `recover_auto` act on the two summands and successive nested
doublings. The four Rocq warning pairs arise at the two Stdlib imports
and match the existing warning categories.

## Normalization, 8d80a4593

Acting review checks the scalar and sign conventions against
`mk_mul_mk` and the real Rocq pair multiplication. Both provers use
(ac − conjugate(d)b, da + b conjugate(c)). HY4 uses a different
convention in its informal norm calculation. The norms agree under
conjugation. The checked proofs use the zero product and its reversal.

Neon medium, free Go Muse and free HY4 Flash confirm that the four
squared norms equal one half. Neon asks for the real dimension of the
quaternion subalgebra. The scope guide now gives its four generators.
The crosswalk separates the literature interpretation from the
additional Lean witness and normalization statement.

## Verification

The quick gate, strict targeted Lake build and sequential leanchecker
replay pass. A consumer specializes the component count to four at level
six and checks the inverse on pairs. The Lean endpoints depend on
propext, Classical.choice and Quot.sound. Rocq 9.3.0 compiles both
modules and checks them together at default conversion. The context
lists functional extensionality, classical logic and the two classical
Dedekind real decisions in the quantum ledger. The checker reports
predicative Set, disabled rewrite rules, guarded recursion and checked
positivity. Altering the label count to 3^m or requiring a squared norm
of two on the last entry breaks compilation in the respective proof.

## Generator comparison, 67f886f0d

The hosted finding identifies a missing comparison. Acting review checks
the two coordinate conventions against one eight-row table. Lean uses C
as the new axis. Rocq uses D and reads C as (AB)D. Both recover c = (ab)d
for every admissible input. The columns agree after this change of basis.

Neon medium flags the gap between a failed tactic and an inequality.
The Rocq lemma wrong_axis proves that inequality by injectivity and the
first coordinate of the second half. Neon medium and free Go Muse accept
the revised comparison. Free HY4 Flash predicts that rewriting a fixed
generator leaves repeated occurrences unchanged. Rocq 9.3.0 compiles
the full positive table with those repeated occurrences and refutes
that prediction. Replacing the fifth generator alone leaves the columns
proof unfinished. The diagnostic check targets the pinned switch and
fails closed if the wording changes. ShellCheck and
`sh ci/compare_moreno.sh` pass.
