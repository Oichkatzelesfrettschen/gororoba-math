# Signed XOR arithmetic review

The T3 review covers the tower proof and exact tensor arithmetic. The initial public
snapshot pairs gororoba-math 173a46558 with gororoba-quantum 787864a34. The independent
mathematical reader also checks 6237e5e55 and 251023de6 respectively.

## Brief

Compare the zero-extended sum with phi_row and the sign convention with cd_core.
Try to break the XOR reindexing, primitive support and orientation tests, numerator
descent, coordinate packing, local restrictions, averaging and the rank argument for
sums. Distinguish the finite comparisons from universal theorems. Give each failure
a source location and falsifier. Use static inspection and public files alone.

## Findings and disposition

| Reader | Finding | Verdict |
|---|---|---|
| Acting | A single polynomial test matrix can mask coefficient errors. | Accepted. Base-eight digits separate bounded coefficients at the first differing digit through dimension 16. |
| Acting | A sign cocycle forces associativity. | Accepted. The matrix floor note uses cochain and leaves finite attainment open. |
| Mathematical | A common shift can miss errors. | Accepted. Independent shifts give multiplicity m on the selected syndromes and zero elsewhere. |
| Mathematical | The phase identity alone allows equal row labels. | Bounded. The paired interpretation requires distinct labels. The Python function rejects equality and the proof handles the diagonal separately. |
| Mathematical | A stale compiled file can mask a source change. | Accepted. The comparison rebuilds the three sources in a fresh directory. |
| Mathematical | A frozen leg must precede selection of a summand. | Accepted. Matrix rank selects one term across all separating cuts. The disk proof applies to a single product. |

The owner accepts the independent mathematical review and kernel checks for these
two changes. The other routes supply no verdict for this record. Neon, Savant and
Muse time out, the GLM sandbox lacks a keyring backend, and the Sonnet route reports
quota exhaustion. Additional fallback attempts have no completed report at filing.

## Proof checks

Rocq 9.3.0 compiles SignedXorGram with the project warning set. The three existing
warning categories appear in the warning inventory. Print Assumptions closes
primitive_residues, association_signs, gram_phase, paired_phase and rational_kernel.
The expanded inspection lists index irrelevance and the default kernel check reports
an empty axiom list. The rational statement uses common positive denominators.

The comparison compiles the generated rows by explicit path. An earlier bare
Compare.v lookup found a standard library file. The fresh comparison passes 155
rows and rejects a Python sign flip at (D,c,d,w)=(4,1,2,3) on row (1,2).

## General theorem and instance

The hosted review identifies the general statement's Lean placement and the
scratch cleanup dependency. The Lean 4.35.0 module SignedXorGram builds with
warnings as errors. The module replay succeeds and rational_kernel uses
propext, Classical.choice and Quot.sound. The level-five instance
pathion_gram_kernel passes the Rocq assumption and kernel checks. The three
implementations agree on all 155 packed rows. The dependency preflight
returns status 2 without trash-cli before creating the scratch directory.
