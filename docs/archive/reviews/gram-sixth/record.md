# Sixth Gram moment review

The T3 review covers proof code, exact arithmetic and replay scheduling
at 03043185c. The acting review and independent readers receive the
public change, with generated tables represented by their SHA256
digests, generator, consumers and examples. The static reports provide
questions for source checks. Regeneration and the kernels check the data.

## Mathematical checks

The acting review traces the seven free coordinates, sphere factor,
terminal cancellation, reversal and fixed-point potential. Every
child is a subset of its parent. The largest generated key is the
root because the generator visits the full state and only subsets.
The Lean theorem `starts` separately compares each root with the
actual edge forms. A missing child matters even when its signs cancel.
Commit bfef411e3 exercises that check and flips one sign bit in the
recurrence. The unchanged positive control and both mutations give
their expected verdicts in the isolated Lean audit.

Nemotron Lightning raises three questions.

- The short route rescales the fifth numerator by 2667. The scales in
  `GramFifthData` and `GramSixthData` satisfy 9765 × 2667 = 26043255.
  `short_limit` proves the ratio identity for every integer numerator.
  Commit b4af80bdc states the conversion in the derivation.
- `mean_contractions` in GramContraction and `uniform_mean` in GramFourthMean
  in the respective source modules supply the two intermediate
  identities. Both hold for arbitrary level and order. The former
  expands the deterministic mean. The latter specializes the integral.
- Reflection acts after the rejection test. It preserves the terminal
  count. The search tests both orientations and the verifier requires
  a concrete equality under a permutation fixing the trace start.
  Commit b4af80bdc adds the check that all twelve normalized rotations
  of the reflected second representative miss the original word.
  The test passes. A key-specific rule would duplicate the search.

The independent report infers a test count and build result from static
input. Those inferences carry no validation weight. Its event stream
also records scratch directory reads and failed searches despite the
text-only brief. The mathematical checks above use repository sources.

## Reader availability

Neon high, Muse Ember, SubQ Savant, Flint and Grok high time out at six minutes.
Sonnet high reports exhausted quota. DeepSeek Flash reports a free
usage limit. The free Vibe GLM route lacks a usable sign-in. The live
OpenCode catalog lists no eligible free Go GLM route. These attempts
supply no verdict. Nemotron Lightning supplies the independent report.

## Qualification

The Lean 4.35.0 build of the theorem dependency graph passes at bfef411e3
with `lake build --wfail GororobaMath.CayleyDickson.GramSixthMean`.
The eleven groups each check 945 tuples. The partition combines 693
subtotals to 3989937924. The nine row modules take 327 to 532 seconds
each in single runs. These measurements motivate the batch ordering
and timeout allowances. They give no hosted timing guarantee.

The final mutation audit at b4af80bdc passes with warnings as errors
against those theorem objects. The seven assumption reports for
`Packed.test_eq`, `Sixth.coverage`, `Sixth.numerator`, `Sixth.sixth_limit`,
`uniform_sixth_limit`, `almost_sure_sixth_limit` and `tail_of_one_limit`
list only propext, Classical.choice and Quot.sound. The last theorem
takes the seventh mean limit as an explicit hypothesis.

Rocq 9.3.0 compiles `sixth_instance` and reports closure under the global
context. Expanded assumptions identify the equality index convention.
The orbit calculation and Lean tables share the generator. The Lean
proof independently checks the passage from all partner tuples to the
integral. The default Rocq kernel replay and Lean object replay have
separate results from compilation.
