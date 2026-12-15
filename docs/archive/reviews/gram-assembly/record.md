# Seventh Gram moment and spectral tail

## Proof chain

The T3 review covers the concrete acceptance of 43 orbit tables,
the expected and almost sure limits, the strict empirical tail and
the scope of the replay gate. The mathematical input is a real unit
operand with uniform law at each level. The product measure witnesses
existence. The limit and tail theorems allow other couplings.

The seventh trace expansion has 135,135 pairings. The canonical
bijection leaves 5,040 odd-even pairings. In
`GramSeventhPartition.lean`, theorem `moment_of_full_limits`,
the checked instructions reduce these pairings to lower orders or
one of the 43 full representatives. The summed numerator is
5019681961 times 2205. The common scale is 19923090075, equal to
9035415 times 2205. Each of 277,816 states retains all 256 row
obligations, including children whose signed weights cancel.

The acting review follows the types of `tables_checked`,
`moment_of_tables` and `tail_of_tables`. The case split on Fin 43
provides one acceptance per index. The seventh moment alone does
not imply the tail. `tail_of_one_limit` supplies the sixth limit and
the earlier specializations supply the rest. In GramUniform,
`tail_of_six_limits` invokes `gram_tail_of_trace_bounds` with the
variance estimates and the uniform eighth bound 2,027,025. This
yields an eventual fraction at least 10⁻¹⁵⁴ strictly above 4.3933
almost surely. It gives neither a deterministic starting level nor
the exact asymptotic fraction above four.

## Compatible replay

Lean 4.35.0 checks the [first assembly](../../measurements/gram-seventh-compatible.sha256)
against a common set of imports from 91fc7901f. The generator there
produces indices 0 through 26. The generator at b94998377 produces
27 through 42 with the digit import replaced by GramDigitBridge.
The bridge copies GramDigitFold from b94998377 with both occurrences
of `findKey t` replaced by `t.find`. Lean checks its soundness proof
against the earlier lookup directly. The two generator revisions emit
the same assembly. Every orbit source regenerates byte for byte.

Index 2 carries its retained replay from the child-fold run. The other
26 earlier receipts follow `leanchecker`. The bridge, remaining 16
modules and both consumers pass `ci/replay_modules.lean`. Each replay
checks the named module against its imports in the Lean kernel. The
library imports have their own gate. The measurements identify a
particular build. They do not license exchanging objects across
revisions.

## Negative controls

Replacing only the last proof name with `Fold41.accepted` reaches
the 200,000 heartbeat limit during reduction. That experiment gives
no mismatch verdict. The stronger test changes the table itself.
The kernel checks the following declaration and replays it.

```lean
import GramFoldAll
open CayleyDickson.Tower.Projection
namespace CayleyDickson.Tower.Projection.Seventh
theorem wrong_table :
    accepts (representatives 42) (amounts 42) Fold41.table = false := by
  have h : (Fold41.table.find (root (representatives 42))).isSome = false := by
    decide +kernel
  simp [accepts, h]
#print axioms wrong_table
end CayleyDickson.Tower.Projection.Seventh
```

## Review and resolution

The initial brief at 954a5c3ff asks Neon medium, Muse and DeepSeek
to challenge coverage, the marginal laws, compatibility and the
quick gate. Savant times out. The expanded review at 928f0cbd4
includes Savant and checks the product witness, polynomial inputs,
replay interface and negative control. The staging review at
141a8ab81 includes Neon medium, Muse and DeepSeek. Savant times
out on that round. The free GLM sandbox lacks a keyring backend.
Sonnet reports quota exhaustion, the live catalogs lack an eligible
free GLM route and the Grok CLI cannot report the plan allowance.
These routes supply no verdict.

- The readers distinguish checking a list from proving its coverage.
  The canonical equivalence and partition supply coverage. The
  concrete tables supply the remaining premise. The eighth bound,
  lower moments and concentration answer the moment-only objection.
- The level-zero space has dimension one. The local probability
  proof supplies the instances for the product law and coordinate
  maps. The theorem constructs a coupling without assuming one.
- The quick gate compares generated text. The on-demand campaign
  compiles the consumers outside the Lake library. The staging
  review checks `replayFromImports` and its use of the kernel. A
  separate run uses the unmodified current generator throughout.
- The staged checker compares both hashes for every prerequisite,
  audits each module through AxiomAudit and checks each named target
  with `Lean.collectAxioms` at 5a53374b8. It retains the audit inputs
  in the campaign log. Lean parses `Fold2` as one identifier. A test
  importing an extra axiom through `Fold2.accepted` fails the named
  check. An unrelated foreign axiom in the same module fails the
  module audit. Missing and altered receipts both stop assembly.
  Both genuine consumers pass with zero disallowed declarations.
- Run in a fresh trusted directory with a fixed toolchain, sources
  and imports. Assign one writer to each module. A failed check
  leaves the rejected object in staging. An interruption between
  publication of the object and its receipt requires a fresh run.
  The consumer requires both. Archive digests identify evidence
  separately from verification.

## Current generator

At 5a53374b8 the final static review includes Neon medium, Muse,
DeepSeek and HY4. The brief includes the replay driver and audit
implementation. The reviewers ask for the complete receipts, a
deterministic audit control, and a check for changes to the consumer
outside the default library. The quick gate checks both consumer
sources against the [campaign manifest](../../measurements/gram-seventh.sha256)
and parses the shell runner. An extra newline in the limit source
fails the digest check. This check detects drift. A new proof still
requires the on-demand run.

The fresh campaign uses Lean 4.35.0, library sources at b94998377
and the two consumers at 5a53374b8. GramChildFold, GramSeventhFold
and GramDigitFold compile and replay against the shared unchanged
imports. Each `ci/gram_fold.py --orbit N` output matches a separate
generation. The first compile starts at 23:38:26 UTC on December 14,
2026. The last replay finishes by 00:16:22 UTC on December 15.
The interval covers compilation and replay with up to 16 concurrent
workers. It excludes input generation, dependency builds and the
subsequent aggregate audit.

All 45 calls to `lean --run ci/replay_modules.lean MODULE` return
PASS for the named module. All 90 source and object hashes verify.
The campaign uses the runner at 22974ff1b, then imports
GramSeventhLimits and AxiomAudit and runs `#audit_axioms` on each
of the 45 modules. The audit counts 16,606 declarations with zero
outside the allow list. The separate wrong-table control passes
kernel replay here too. The staged runner incorporates the audit
per module for future runs. Its two consumer checks use the compatible
campaign above. The full library gate separately replays the library
modules. The on-demand result relies on their imports.
