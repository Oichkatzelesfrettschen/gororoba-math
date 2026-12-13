# Octonion derivation coefficients

The T3 review covers 720abf386. The proof treats an arbitrary field with
trivial involution and two nonzero. The decomposition itself permits
characteristic two.

## Brief

Check the shift equation, inverse assembly, diagonal, coverage of each
nonzero shift, rotation signs and characteristic assumptions. Compare the
real conclusion with the exact theorem type. Give the mechanism, falsifier
and repair for each discrepancy.

## Findings

- Acting review checks the scalar equation against `Tower.e_mul_e_sign`,
  `CzMatrix.lean` (right multiplication by a basis element) and
  `TowerModule.lean` (left multiplication). The output index is the XOR
  of the two input indices and the shift. `BasisExt.lean` lifts Leibniz
  from basis pairs by bilinearity. `Derivation.lean` defines the full
  submodule by the ordinary product rule.
- Neon medium requests sizes and timings for kernel decisions. The
  synchronous Lean 4.35 run with one thread measures 18 ms for coverage,
  16 ms for the readings and 416 ms for the product equations. The unit
  calculation now uses both zero-index sign lemmas. The final sum reduces
  to the cardinality of the nonzero shifts.
- Muse Ember checks the two-sided inverse and the role of two. In
  characteristic two a nonzero additive binary coordinate can occupy
  the diagonal. The dimension conclusion retains the exclusion. The
  two-coordinate equivalence is internal to the dimension proof.
- Both readers flag the limits of the supplied diff. The imported sign
  lemmas above match the argument order and the underlying field.
  The result concerns the vector space of derivations. The all-level
  classification requires surjectivity of extension and compatibility
  with the Lie bracket.

## Negative control

Changing the rotation on the second pair from the opposite sign to the
same sign makes the integer Leibniz assertion false. Lean rejects the
mutant at `rotation_rule`. The unmodified real dimension theorem reports
only `propext`, `Classical.choice` and `Quot.sound`.

## Extension

The follow-up review of cf696a4b9 adds the star argument, linear
extension and dimension inequality to the original brief. The acting
review evaluates the proposed left inverse on (x,0). Neon medium
confirms the field and level restrictions. GLM Flash raises the module
finiteness instances, the one-step projection, the orientation of
the basis sum and imported signatures as elaboration risks. With
Lean 4.35, the warning-fatal module check and independent kernel replay
accept all four steps. The projection returns the previous level.
The sum expands the input to D, which lets the equation on basis
images apply to every term. The timing measurements stay with their
tables under the proof hygiene rule.

The free DeepSeek route reports a usage limit and SubQ times out.
GLM Flash supplies the additional report.

Muse Ember also checks the extended proof. It asks about implicit star
parameters, imports and timing provenance. Printing the types with
`#check @OctonionShift.finrank_nonzero` and `#check @leibnizEquivShifts`
shows only the field and nonzero two in the first case. The second uses
the field, star ring and trivial star and permits characteristic two.
The kernel accepts the imported signatures and the extended module.
Both final dimension statements report only the three permitted axioms.
The measurements above use a scratch copy of 720abf386 with `#time`
before each of the three private theorems, on Linux x86-64 with
`LEAN_NUM_THREADS=1 lake env lean -DElab.async=false Cost.lean`.
