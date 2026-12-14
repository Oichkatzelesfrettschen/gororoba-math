# Associator phase and mixed Gram coefficients

## Review scope

The T3 review covers the new Lean proof at 0b658465f. The mathematical
reader also checks the direct enumeration at b8f623044. The static brief
tests argument order, the scalar and quaternion-line exclusions, the
singleton, mixed coordinate scaling, orbit collisions and small levels.
The comparison sources are SignedXorGram, AssociatorPhase, AssociatorCensus
and the Rocq theorem paired_phase.

## Findings and disposition

- Acting review verifies the subtraction of the input in signedGram.
  The mixed unit vanishes there for an eligible triple. The remaining
  sum has exactly two terms by XOR cancellation. The two independent
  orientation choices give four ordered triples per position.
- The mathematical reader, Neon and Muse distinguish a count of canonical
  multipliers from a direct matrix enumeration. The correction orders
  both coordinates. magnitudeTwoPositions_eq sums over all pure mixed
  columns. otherColumn eliminates incompatible XOR labels. ownColumn
  uses odd parity to exclude magnitude two. The mathematical reader
  verifies the corrected coverage and both orientations.
- Neon and Muse flag diagonal misuse. mixedGramUnit names the restriction
  and documents the doubled value for coincident arguments. The row and
  column orders exclude equality. The Rocq sign identity allows equal
  row labels. The mixed coefficient interpretation requires distinct ones.
- Flint requests full theorem names. The README supplies them. The proposed
  reversal of phase fails against assocPhase_eq and gram_phase_witness.
  A true phase means unequal association signs, consistent with
  card_assocPhase_true. The primitive phase preserves support only.
- Savant confirms the four-sign product and the count. The two factors
  are sign(c,w) and sign(d,w). Its proposed zero singleton example
  conflicts with signedGram_mixed, which makes the coefficient odd.
  Row reversal uses symmetry of the input with the same multiplier.
- The free GLM sandbox lacks a keyring backend. It supplies no verdict.
  The owner accepts the mathematical reader, kernel checks and hosted
  review for unavailable external routes.

## Validation

Lean 4.35.0 runs from lean/ with the pinned dependencies.

```sh
lake build --wfail GororobaMath.CayleyDickson.GramCancellation
lake env leanchecker GororobaMath.CayleyDickson.GramCancellation
```

The module replay assumes its imports. The eight axiom reads cover
signedGram_cancel_iff, signedGram_double_iff, gramColumn_iff,
gramCancellations_count, doubledGramEntries_count, pathion_doubled_entries,
gram_phase_witness and magnitudeTwoPositions_count. Each reports only
propext, Classical.choice and Quot.sound. Reversing the phase in the
initial proof breaks the sign identity.

A separate finite comparison enumerates gororoba-quantum phi_row with
four workers. For each mixed row c,d and different same-XOR column a,b,
set w = d XOR a. Compare the signed entry with the product of cd_sign
at (c,w) and (d,w) times one plus the product of the two triple_sign
values at (c,w,d). Compare the transpose as an independent indexing
check. The transpose check follows the mathematical reader's suggestion.

| Dimension | Paired positions | Zero | Magnitude two | Surviving transpose pairs |
|---:|---:|---:|---:|---:|
| 4 | 0 | 0 | 0 | 0 |
| 8 | 42 | 42 | 0 | 0 |
| 16 | 630 | 462 | 168 | 84 |
| 32 | 6510 | 3990 | 2520 | 1260 |
| 64 | 58590 | 32550 | 26040 | 13020 |

The transpose column records finite evidence. The universal count uses
ordinary symmetric entries. Expanding a mixed quadratic monomial
introduces an additional factor of two.
