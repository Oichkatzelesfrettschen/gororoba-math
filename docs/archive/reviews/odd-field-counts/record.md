# Odd-field point counts

## Brief

Check the odd-dimensional character sum, the coordinate slice and the
translation from the two quadratic identities to cardinalities. Challenge
the involution, the lower endpoint and the sign of the second term.
Use the declarations in OddFieldCounts.lean and the A5-662 claims entry.
The review covers the change from 3a59f6fbc through e39770359.

## Reconciliation

Codex and agy check the two public theorem types. The tower uses the
identity involution, the characteristic differs from two and the level
is at least two. The proof specializes to a prime field with those
instances. It does not prove that an external sign table implements
the tower. The bridge to the counting argument is the quadratic
identity and the diagonal norm. At level two the character exponent is
one. At level one over the field of three elements the proposed second
count would be two, while the actual count is zero.

The free OpenCode review of the abstract Gram question covers a separate
finite computation. It supplies no independent Lean verification.

## Evidence

The Lean 4.35.0 build with --wfail accepts the module. Its axiom audit
checks 26 declarations with zero outside the allowlist. The kernel
replay of GororobaMath.CayleyDickson.OddFieldCounts passes. The claims
check validates 1,474 rows. The two public declarations depend only on
propext, Classical.choice and Quot.sound. A downstream commit-and-digest
citation waits for both hosted gates on main.

The full sh ci/check.sh run at e39770359 builds all 133 modules without
warnings. The audit accepts 5,205 declarations. Kernel replay accepts
all 133 modules and rejects the planted bad declaration.
