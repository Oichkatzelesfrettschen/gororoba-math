# Integral derivation certificate

The T3 review covers 42eb0b5ef. The brief tests the signed
projections, the full Leibniz law, the selected rows, the dual
and the real specialization. Neon medium, free Go Muse Ember and
free GLM Flash find the argument sound subject to the imports.
Muse and GLM ask for a direct check of the scalar.

The acting review checks the imported contracts in rocq/quantum.

- CdTowerRingBaseChange.derivation_transport lifts the integer
  basis identities using a ring homomorphism. IntegerHom supplies it.
- CdTowerLeibnizSystem.system_solved takes the selected in-range
  equations to zero for a linear Leibniz map.
- MatrixSplittingCertificate.solutions_spanned gives the scaled
  expansion for every solution. The inverse rows take the real
  components of the original back matrix. The integer splitting
  identity tests the result after projection.
- MatrixLeftInverseCertificate.relation_coefficients kills the
  coefficients of a relation after multiplication by the left
  inverse scalar, which equals one here.

G2SpanTables.scalar in CdTowerG2DerivationSpan.v is (6, 0).
The application in basis_of_regular requires conversion to six.
A separate Rocq 9.3 check accepts RealDerivations.scalar = 6 by
reflexivity and rejects the same proof at five. Replacing subtraction
by addition in dual makes the splitting test compute false.

The direct compile and the quick gate pass. Both assumption reports
for real_sedenion_derivation_basis list sig_forall_dec and
functional_extensionality_dep within the quantum tree allowance.
The all-assumptions form adds the standard equality index annotation.
The two import warnings match the existing Stdlib categories for
ZArith_base and pattern notation. Importing the target ring from LS
removes the redundant ring registration and its location warnings.
