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

## Integral certificate imports

The expanded warning check flags a repeated transitive dependency
and the generated ring registration in the separate source.
The review of d8709ff7633f58c7a77ae9cd25e6b9bde8d894fc checks the
module inside the original certificate file. The tower tactic
`TB.dring` reuses the ring structure. Free Nemotron Ultra accepts
the move. Neon medium and free Muse Ember request consumer and
assumption checks. The removed path existed only on the topic branch.
The tracked tree contains no remaining reference to that path.
The certificate and its bridge compile with `-w all,+default`.
The warning checker accepts the four existing pairs across the two
sources. The assumption reports match before and after the move,
and bytecode-assisted kernel checking accepts the combined module.

## Commutators

The review of 2bbc9782fe1a72dc91b813515d502162ea24e34e checks the
additional symbolic theorems requested in hosted review. Free
Muse Ember and Neon medium accept the distinction between arbitrary
functions and linear maps. As Neon notes, the type of `liftEnd`
carries linearity. The theorem `liftEnd_laws` supplies the star
and product laws. Free Ultra exhausts its response before a verdict.

Free Nemotron Lightning reports a missing negative term on the right
of `extend_commutator`. The diff context ends after the first argument
of `TB.add`. The next source line supplies the reversed composition
scaled by `TB.neg_one`. The in-session check reads both terms in
the complete declaration. The strict Lean build, module replay and
Rocq bytecode-assisted kernel check pass.
