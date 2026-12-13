# Signed fifth moment review

The T3 review covers proof code and exact arithmetic at fddc3ef02.
The acting review and independent static readers check the same public
diff. The generated table enters the brief by generator, consumer and
SHA256 0aefd4629e94ae04a6be0e9d13b3ffef04f55aee3a4995d946b2cecc163e7133.
Static review leaves byte validation to regeneration and proof checking.

The acting review checks the finite injection, normalization, four signed
contributions and hypothesis boundary. The separate fifth-moment
implementation in gororoba-quantum agrees on each of 945 unsymmetrized
pairings. Both implementations use the same doubling convention.
This tests the arithmetic and leaves the emitted table to the kernel.

## Findings and disposition

- Neon high identifies an ambiguous inverse mutation. The audit flips
  only the inverse field and checks that the forward slot stays fixed.
  It exercises a moved origin, the cyclic boundary, a negative terminal
  and a broken walk. The repeated halves of the antipodal word also
  separate it from every rotation of the other negative word after
  relabeling. Equality concerns their averages.
- Neon and Muse Ember identify noncanonical fields. The generator checks
  packing width, distinct forms, unique states and sorted tree keys.
  A decoded color uses modular indexing. A different encoding with the
  same decoded data has the same semantics. Byte comparison separately
  guards canonical output. Ordering helps lookup and the proof checks
  presence directly. A valid upper bound on the potential suffices.
- Muse and Flint require complete build evidence. Run 49137847968
  compiles the mean but fails on a line-length warning. Commit ae3ff907f
  wraps the search. The build gate checks the actual imports, audit and
  axiom closure. A static report supplies no build verdict.
- Flint questions omitted or duplicated transitions. The generator
  checks 64 rows at each of 2215 states and checks multiplicities.
  The stronger check lives in Lean. At every raw row, matchesRow checks
  the inverse, child presence, child class and sign. A duplicate target
  violates the left inverse. Deleting the empty child fails even when
  its grouped weight vanishes. The audit exercises both failures.
- Flint questions the 825 cancellations and imported lemmas. The 825 are
  pairings, separate from transitions. The generator enumerates 945
  matchings and checks the 120 survivors against every permutation.
  Lean expands contractions by four partner indices, checks each
  reduction and sums the nine subtotals. The normalization and constant
  enter fifth_limit directly. Only tail_of_two_limits requires the
  sixth and seventh hypotheses. The Hankel support implication and
  independent Rocq certificate remain separate obligations.

OpenCode Go Muse Ember and OpenCode Flint return reports. OpenCode Go
SubQ Savant and OpenCode DeepSeek Flash time out. Direct NVIDIA
Nemotron Ultra and MiniMax Flash time out. NVIDIA GLM Flash reaches
its token ceiling with an empty answer. These attempts supply no verdict.
