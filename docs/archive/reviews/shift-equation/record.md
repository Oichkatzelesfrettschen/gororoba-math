# Derivation coefficients and associator witnesses

The T3 review covers 77af74fa9ed40e52816f322f1f6c82f280cf7c4f.
The in-session check follows output w = i XOR j XOR p through
`repr_mul_e` and `repr_e_mul`. Their input coordinates are i XOR p
and j XOR p. The first sign evaluates the product in that order
with j on the right. Swapping its arguments in `equation` breaks
`at_shift` at the final comparison. The product witness reads
`associates k x z y` for the triple (x,y,z).

## Checks

Rocq 9.3 compiles both modules with `-Q . "" -w all,+default`.
Each tower import on line 7 reports the existing transitive
`Stdlib.ZArith.ZArith_base` deprecation. The two warning rows match
those reports. The warning gate rejects stale pairs.
The command `rocq check -Q . "" CdTowerShiftEquation CdTowerAssociatorWitness`
passes in rocq/quantum with default conversion.

`Print Assumptions` reports closed proofs for `common_witness` and
`quaternion_boundary`, and for the following instantiations over
`CdTowerRingBaseChange.IntegerRing`.

* `Products.common_failure`
* `ShiftEquation.leibniz_iff` and `assemble_leibniz_iff`
* `entry_assemble` and `assemble_entry`
* `scalar_entry` and `diagonal_entry`

The statements retain their explicit hypotheses. A separate finite
check finds a common witness for all 42 ordered pairs of distinct
imaginary indices at level three. The triples (1,2,4), (1,5,2),
(4,1,2) and (1,4,2) pass both tests. The triple (1,2,3) fails the
combined test as its axes lie in one quaternion plane.

## Findings

Free SubQ Savant and Muse Ember flag the characteristic-two case
on the coefficient proof. The documentation names `two_regular`.
The cancellation argument applies only to scalar and diagonal
vanishing. Both inverse laws use ring operations alone, with table
recovery on bounded indices and map recovery pointwise.

Neon medium and Muse Ember ask for actual unequal products and a
wider boundary test on the sign proof. The product theorem compares
the two output coordinates under the explicit condition that 1
differs from −1. The level-two test covers all ordered basis triples.
Muse accepts the four cases and both argument orders. Neon
accepts the revision and distinguishes a sign test from a
low-level algebra classification. The witness statement supplies
the two failures required for restriction. It leaves distinctness
of the witness implicit. The proof uses the imported bit tactic
`xbits`, whose final step uses `btauto`.

Free Nemotron Lightning questions the level and coefficient bounds.
The level hypothesis starts at three. The quaternion test supplies
the counterexample below that bound. The final read accepts the
product argument. Cross-half elimination and all-level spanning
remain separate proofs.

## Simultaneous witnesses in Lean

Hosted review identifies a general theorem that requires a Lean
counterpart. The review of b62c586abb395bd3616dc8575e7fbaaeb7c44fe7
checks the shared existential quantifier and the reversed argument
order of the sign test. Neon medium, free Muse Ember and free Nemotron
Lightning accept the proof. The coefficient specialization in the
module header refers to Rocq. Lean assumes a nonassociative ring
with star, and the product statement requires 1 ≠ −1. The existing
`assocPhase_two` proves the quaternion boundary.

The strict module build and leanchecker replay pass on Lean 4.35.
Both axiom reports contain only propext, Classical.choice and
Quot.sound. Changing the final witness from the new doubling unit
to the identity leaves False in the distinct lower index case.
