# Ordered Gram sums

The T3 review covers 96d762bb1. Sonnet high reaches its third-party
quota. DeepSeek Flash free reaches its usage limit. Neither returns a
verdict. Muse supplies an independent static review.

## Brief

Review change.diff at 96d762bb1 with file read tools only. Do not execute commands, edit, delegate or use network. Give up to 12 lines with severity, locator, evidence, falsifier, remedy and untested assumptions. Challenge the claimed ordered partial sum bound for arbitrary tie choices, overlarge selections, the base dimension, the last quartet and the cast of the remainder. The imported model is eight min(1,t) plus four min(2^i,t) for each i=1..n. all_levels gives model <= sum min(eigenvalue,t) on unit operands for nonnegative t. Identify any gap between the theorem and this claim.

## Findings

The acting review and Muse agree on the three ranges. At k = 4q + r
with q < n, the first q quartets sum to d − 8·2^(n−q) and r entries
contribute r·2^(n−q). At q = n the next eight entries are ones.
The trace caps the expression after the last one. At n = 0 this gives
min(8,k). Every tie choice supplies a finite subset.

Muse questions whether subtraction truncates and whether the imported
thresholds and levels match. Lean prints the remainder as
`↑s.card - 4 * ↑q`. The casts precede subtraction.
GramClip.all_levels uses level n + 3. The low formula admits t ≤ 2
and the high recurrence admits t ≥ 2. The trace identity specializes
to 2^(n+3) under the unit hypothesis. The result gives an upper bound.
A converse from maximal nullity remains open.

## Checks

Lean 4.35.0 builds and replays the module.

```sh
lake build --wfail GororobaMath.CayleyDickson.GramOrdered
lake env leanchecker GororobaMath.CayleyDickson.GramOrdered
```

The axiom reports for cutoff, subset_bound and ordered list only
propositional extensionality, classical choice and quotient soundness.
A separate integer check expands the comparison spectrum at every
power of two from 8 through 65,536. All 131,078 prefix sums including
the empty sums match. Lowering the cap by one fails at full rank in
all 14 dimensions. The finite check covers the formula alone.

Vibe GLM returns no report within 100 seconds with the diff on disk
or 200 seconds with the diff in the prompt. Both runs lack a verdict.
