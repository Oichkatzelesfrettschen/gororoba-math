# Affine lag staples

The T3 review covers the local Artin argument and the induction in
`AffineStaples.lean` at f1e735750. The brief asks whether the closed span
contains both generators, whether every bit selects the claimed quaternion
and whether linear trends associate at every level. A contrary leaf value,
missing closure law or unapproved axiom refutes the result.

| Reader | Finding | Disposition |
|---|---|---|
| In-session review | The recursive pair needs an explicit connection to the lag formula. | The leaf theorem at 50aea71ab selects the top bit last. The linter correction at f1e735750 removes a redundant assumption. |
| Neon high, partial before timeout | A permutation can destroy binary additivity. A different base could be studied. | The statement quantifies over coefficients on bits. For a time ramp bit j contributes 2^j. Arbitrary rearrangements and other bases stay outside the claim. |
| Sonnet high, fallback | The induction is sound. The leaf family restricts the result. | Keep the bit-affine hypothesis. A signal with a nonlinear fourth channel needs a separate argument. |
| Muse, mathematical read | The local induction and base check agree with the statement conditional on imports. | Kernel replay checks the actual imported environment. |

The warning-fatal module build succeeds under Lean 4.35. The module axiom
audit reports 51 declarations with zero outside the allow list. The three
public results depend on propext, Classical.choice and Quot.sound. Kernel
replay passes. The hosted quick and build jobs pass on the proof commit.
