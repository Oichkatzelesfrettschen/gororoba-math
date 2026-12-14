# Convex Gram comparison

The T3 brief asks for counterexamples to strict equality, coefficients,
endpoint handling, ties, simultaneous attainment and sorted stability.
The first input is d4f236796. The follow-up at 8f982b15c checks the two
enumeration constructors. The acting review traces the clip sign,
the constant and trace cancellations and the endpoint B_d = 0.

| Reader | Finding | Disposition |
|---|---|---|
| Neon Medium | The first proof assumes descending enumerations and uses their value at d. | The second input constructs both. The final index repeats the last value, and the final prefix gap vanishes. |
| Neon Medium | The zero block disappears at n = 0. The argument uses classical majorization. | The revised comment names multiplicity and the derivation credits Karamata. Affine equality follows by substitution. |
| Neon Medium and free Muse | The follow-up constructs both lists and preserves ties. | The model constructor sorts the witness from common_witness. Clamping preserves order for either sign. |
| Free Savant | Both calls reach the 210-second limit. | Neither supplies a verdict. Muse also times out on the first input. |

The initial Neon run reports a concurrent branch tracking change. The
follow-up passes the state check. Both reviews use static patches.
Lean 4.35.0 builds the final module with warnings fatal. Kernel replay
passes. The axiom audit accepts all 28 declarations. Reducing the zero
coefficient by one breaks the constant test. The local quick gate passes.
The spectral bound supplies no estimate of distance between frames.
