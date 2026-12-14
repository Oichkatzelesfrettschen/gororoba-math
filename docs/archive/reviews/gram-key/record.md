# Numeric search keys in the seventh Gram fold

## Review scope

The T3 brief at bd263dceb asks whether a natural number case split
preserves lookup on arbitrary trees, including a missing child with
opposite signs. It asks which checks could miss a regression and which
performance claims the evidence supports.

The acting review checks the zero and successor equations against
`Tree.find`. The proof uses neither tree ordering nor key uniqueness.
The scan still visits every row. Neon medium finds gaps in regression
coverage, open-key reduction and the timing evidence. Savant times out.
The free GLM sandbox lacks a keyring backend. The latter two supply
no verdict.

Commit 3d9ae02c1 adds a right child and a nonempty walk. Two rows
reach key 9 with opposite signs and total weight four. The parent
at key 13 has numerator zero and weight four. A second pair reaches
missing key 1 twice. Substituting zero for missing data would satisfy
both sums and the error bound, so the rejection tests presence.
For symbolic keys, `findKey_eq` recovers direct search explicitly.

## Kernel measurements

Lean 4.35.0 on Linux checks 96 evenly spaced states per orbit with
`decide +kernel`. Each sample includes root and numerator checks.
Generate with `ci/gram_fold.py --orbit I --sample 96`. For the control,
include the original `Packed.fused` from 915995974 under a fresh name
in both files and select it only in the direct file. Give the final
sample assertion a theorem name. Compile with
`lake env lean -DmaxHeartbeats=1000000 -DwarningAsError=true -R "$out" -o "$out/$name.olean" "$out/$name.lean"`.
The direct orbit 2 assertion exceeds the default 200,000 heartbeats.
The comparison gives both versions the same larger limit.

| Orbit | States in table | Distinct children in sample | Direct seconds | Numeric key seconds |
|---|---:|---:|---:|---:|
| 2 | 3,725 | 1,737 | 34.098 | 15.445 |
| 41 | 7,621 | 1,870 | 39.686 | 19.100 |

The run order is direct then numeric on orbit 2 and numeric then
direct on orbit 41. Each timing includes process startup and table
elaboration. Each sample covers 24,576 rows. A single measurement per
cell supports a sample comparison. The full campaign time remains open.

For each leaf, enumerate the intersections of its states with all 256
masks and count distinct results within that leaf. The 2,752 leaves
contain 275,107 states and 70,427,392 rows. The sum of distinct counts
is 1,888,304. This counts opportunities for sharing. Kernel cache hits
remain unmeasured. The 2,709 internal states have separate obligations.

Orbit 41 parts 0 and 120 contain 119 and 118 states. Part 120 has
the largest distinct count, 3,190. The generated table and these two
subtree proofs compile together in 36.732 seconds at the default limit.
Independent module replay takes 32.647 seconds. Increasing the expected
root numerator by one in the orbit 2 sample triggers rejection at that
comparison. These tests leave complete orbit acceptance and assembly
as separate obligations.
