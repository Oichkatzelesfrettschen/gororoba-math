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

## General theorem and certificate

Hosted review requests the general theorem in Lean. The review of
88b9039781a58bee74f1bf3359e29ca34c35c7a1 confirms the projection
and the iterated injection. Neon medium calls out the coefficient
involution. Free Muse Ember distinguishes pointwise vanishing from
equality in the endomorphism module. The additional free Ultra
request returns no verdict.

The follow-up covers a219d672b1d4fe84888f26f723d5c7671c331bff.
The in-session check traces the pointwise sum through evaluation
and the bounded coefficient through its finite index. The Lean
corollary and the Rocq theorem now give the same coefficient test
with the identity involution. Each prover checks its own proof.
Neon medium accepts the argument and flags a missing comma between
parameters. Free Nemotron Lightning accepts the bounded translation.
Free Muse Ember accepts the separate statements and requests explicit
wording about the translation. The Rocq comment names the independent
counterpart and separates the parameter assignments.
