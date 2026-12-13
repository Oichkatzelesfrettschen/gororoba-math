# Derivation restriction

The T3 review covers 90e376e61. The full Lean gate accepts 196 modules
and 7871 declarations, rejects the negative fixtures and replays the
196 modules. The individual axiom reports for extension bijectivity,
the real dimension theorem and the Lie equivalence list propext,
Classical.choice and Quot.sound.

## Brief

Check the doubled rows, the two associator slots, zero and diagonal
cases, characteristic assumptions, support, dimension and the Lie
bracket. Distinguish transport to level three from classification.

## Source checks

The acting review compares the imported theorems at 90e376e61.
Muse Ember asks which argument varies. The definition of assocPhase
uses the order p, x, q in associates for the triple p, q, x.
The first count uses card_associates in AssociatorSpace and
alignedPairCount_add_four_le_of_three_le in AlignedPairSpectrum.
Together they leave at least four witnesses in the middle slot.
The second count uses anfDegree_assocPhase in AssociatorPhase,
where the final slot varies. LeibnizShift supplies zero_shift,
finrank_leibniz_eq_sum_shifts and finrank_octonion_derivations.
The disjoint matrix coordinates give an actual direct sum of kernels.

## Findings

Neon medium and Muse Ember request explicit field hypotheses and
a downstream bracket check. A separate import proves the bracket
formula by reflexivity without installing an instance. The library
now exposes derivationLie_bracket. The equivalence names the standard
tower and trivial base star. The classification questions stay open.

Neon medium identifies the weaker characteristic hypotheses and a
characteristic-three shift. The generalized proof uses nonzero two
in the paired rows and nonzero three on binary lines. The new example
checks the 256 basis pairs at level four. Reversing the upper sign
makes the kernel reject exceptional_rows. The external theorem
exporter rejects a definition as a target, so the theorem
real_derivationLie_nonempty packages the constructed equivalence.

The free GLM reader reaches its deadline without a verdict.
The free DeepSeek reader reaches its usage limit without a verdict.
SubQ and Flint time out without a verdict. The additional independent
review remains outstanding.

## Kernel checks

Lean 4.35 checks the expanded module with warnings fatal. Individual
kernel replay accepts it. The theorem targets extendDerivation_bijective,
finrank_real_derivations and real_derivationLie_nonempty pass con-leche,
con-ron and nanoda. The targeted run uses the calibration and export
checks of ci/check_external_kernels.sh with a three-module target list
and an isolated search path for the candidate objects. The restriction
export contains 31267 declarations and the same three allowed axioms.

## Integration review at a73e06b6d01bfecbec9797d7733437c522e74ed9

The in-session review checks the shift decomposition and the bracket.
Neon medium and free Muse Ember accept the import join and the proof.
Free GLM completes the independent review and distinguishes the field
assumptions on coefficient rows from the star instances on the tower.
The derivation notes name the sign reduction in odd_row explicitly.
Two additional free endpoints report quota limits.

Neon asks whether the exceptional shift produces an actual obstruction.
The new nonsurjectivity theorem reconstructs the full map and reads its
upper coefficient at the first imaginary input. The control is the same
coordinate of an arbitrary componentwise extension, which vanishes by
linearity. Lean checks the added theorem with warnings fatal.

## Boundary and simplification checks

Free Nemotron flags characteristic three. The signature of
derivationLieEquiv already requires NeZero (3 : K), and the real
instance satisfies that bound. The reconstruction theorem proves
failure at the excluded characteristic.

Hosted review identifies three nonterminal simplification sites.
Lean supplies the explicit rewrite lists for the two sign branches,
the zero row and the Boolean degree bound. The revised module passes
the project linter with warnings fatal.
