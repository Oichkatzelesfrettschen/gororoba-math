# Derivation lift review

The T3 review covers acabad1f4723db283321f6f25abe9d52189d14a9.
The in-session check traces conjugation on the two right factors
and the use of linearity at zero in the embedding argument. Replacing
subtraction by addition on the left of `extend_commutator` breaks
the base case. The original proof passes Rocq 9.3 compilation and
the bytecode-assisted kernel check.

Neon medium accepts the proof and asks for the assumptions of the
real specialization. The column laws and independence use
`ClassicalDedekindReals.sig_forall_dec` and
`FunctionalExtensionality.functional_extensionality_dep`, the same
pair as the original independence theorem. The commutator uses only
the former.

Free Muse Ember accepts the proof and requests the scalar step in the
explanation. Free Nemotron Ultra accepts the signs and scope. Integer
base change uses the tower map. The ring registration handles the
coordinate rearrangement in the doubled product. Free Nemotron
Lightning reaches quota and supplies no verdict.
