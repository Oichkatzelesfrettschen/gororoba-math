# Exterior exponent review

The T3 packet covers the public source at d75c45635ee7b0d63989793c4ff882b7f05ca5a9.
The brief asks for a counterexample to each derivative, the indicial gap,
the translation and the coefficient elimination. It asks which hypotheses
supply the normalization and which claims need further analysis.

## Findings and scope

- The in-session review checks the pullback with radial derivative p
  and the carrier with logarithmic derivative q. The Wronskian theorem
  gives a pointwise derivative. Global constancy requires an interval.
- Neon high identifies an energy-sign ambiguity. The application uses
  u″ = [κ²(1 + a/x) + V]u before continuation. The oscillatory example
  replaces κ² by a negative square. That substitution reverses the
  logarithmic sign. An unscaled a/x would change the indicial analysis.
- Neon and Muse Ember 1.1 Free distinguish the algebraic implication at
  μ > 2 from nonresonant matching. Only the latter needs the gap.
  The n = 0 estimate gives equality and supplies no inverse. At n = −5
  and 2μ = 4.91 the constant 0.09 is sharp.
- Muse asks how the factor two and the missing energy feedback enter.
  With ν = μ + γκ²/2 + higher powers, ν² contributes μγ at second
  order. The scaled energy starts at degree two in the scaled radius.
  A second use has degree at least four. The diagonal source at degree
  (2,2) therefore contains just −ah, p and Dq after the shift.
  Convergence and the derivation of these input equations remain analytic.

- SubQ Savant 1.4 Free independently recovers the two off-diagonal
  terms and the factor of two. With a = b = 0 and c = 1 the correction
  to ν is −1/[4μ(μ² − 1)]. Doubling it gives the stated logarithm.
  All three external reads use the source. The compiler checks run separately.

## Verification

Lean 4.35.0 builds the module with warnings fatal. The five axiom reports
contain only propext, Classical.choice and Quot.sound. The module passes
kernel replay and the repository quick gate passes. Run from lean/

```sh
lake build --wfail GororobaMath.Analysis.CataldoWigner
lake env leanchecker GororobaMath.Analysis.CataldoWigner
```
