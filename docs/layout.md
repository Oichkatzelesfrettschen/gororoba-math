# Layout

What each directory holds, its logical root, its inventory, its gate and its generator. This text is the binding expansion
of the `AGENTS.md` heading of the same name, moved here verbatim; `AGENTS.md` lists the tasks that need it. Paths are
relative to the repository root.

- `lean/GororobaMath/` is the library; `lean/GororobaMath.lean` imports every
  module of it, and a new module is added there in the commit that creates
  it. A file sits under the directory of its subject
  (`CayleyDickson/`, `KernelMap/`) and declares its results in that subject's
  namespace.
- `lean/ReplayFixture.lean` is the known-bad input of the kernel replay:
  a declaration of type `False` added under `debug.skipKernelTC`, which
  the build and the axiom audit both accept and the kernel replay rejects. No
  library module imports it.
- `lean/AxiomAudit.lean` defines `#audit_axioms`; `lean/AuditFixture.lean` is
  its known-bad input and no library module imports it; `lean/audit/` holds
  the files the gate and the on-demand checks run. The gate takes the module
  list from `git ls-files`, so it builds and audits a module the root file
  omits and then fails on the omission.
- `rocq/open/` is the proof tree that gororoba-open held under `proofs/`
  (imported at its commit 604b7e74 with history): `theories/` under the
  logical root `OpenGororoba`, `verified/` under `OpenGororobaVerified`, its
  own `Makefile` and `_RocqProject`, and `opam/`, an opam repository of the
  ports its switch needs.
- `rocq/quantum/` is the set of proof files that gororoba-quantum held under
  `proofs/` (imported at its commit a3237e3dc with history), compiled under
  the empty logical root, so `Require Import CdTowerDomain.` carries no
  prefix; `StiefelWitnessInvertible.v` imports `OpenGororobaVerified` from
  `rocq/open/verified`. The retained replay of that one file in
  gororoba-quantum compiles it as `GororobaQuantum.StiefelWitnessInvertible`
  (`-Q quantum GororobaQuantum`); no source imports it, so both names
  compile the same source, and the object this gate builds carries the
  unprefixed name.
- `rocq/delegation/` is the delegation model (`Model.v`, logical root
  `GororobaDelegation`) and three sources that
  `ci/delegation-sources/render_inventory.py` renders from the statement
  inventories of gororoba-open (`curated/01_theory_frameworks/
  confine_theorems_N.v`); a rendered source changes through the generator,
  and `ci/check_delegation_sources.sh` renders them again from the checkout
  `GOROROBA_OPEN` names, on demand.
- `rocq/k2-instances/` holds the rendered K2 cofactor certificate of the
  fiber E8-bar to VB (65 modules, `K2Split.order` as its inventory,
  `kernel-assumptions.txt` as its axiom ledger);
  `ci/quantum-sources/k2_cofactor_split.py` renders it,
  `ci/check_k2_instances.sh` is its gate (twice a week, the `k2-instances`
  workflow), and the admission gate holds its inventory and compiles none
  of it.
- `rocq/iso-lift-columns/` holds the rendered columns 2 to 17 of the Iso
  lift certificate over Q(i) (16 modules, `IsoLiftColumns.order` as its
  inventory, `kernel-assumptions.txt` as its axiom ledger);
  `ci/quantum-sources/iso_lift_columns.py` renders it,
  `ci/check_iso_lift_columns.sh` is its gate (twice a week, the
  `iso-lift-columns` workflow), and the admission gate holds its inventory
  and compiles none of it. `rocq/quantum` holds the data module and
  column 1.
- `rocq/analysis/` holds sources that import rocq-mathcomp-analysis
  1.20.0 (measure and integration over a `realType`), under the logical
  root `GororobaAnalysis`, with `modules.order` as its inventory and
  `kernel-assumptions.txt` as its axiom ledger. The switch that
  `ci/install_rocq.sh` builds lacks the library, so each source is a line
  of the uncompiled list of `ci/rocq_inventory.sh` and no workflow compiles
  it; `ci/check_rocq_analysis.sh` compiles and kernel-checks the tree on
  demand. `ci/check_rocq.sh --changed` compares the inventory and rejects
  admissions, declared assumptions and kernel-check switch-offs in its text. `docs/plans/gram-rocq-measure.md` orders its
  work.
- `agda/` is an Agda library (Agda 2.8.0.2, agda-stdlib v2.4, `--safe --without-K`)
  that checks the Lean packaging of the unit-norm octonions as a Moufang loop
  against agda-stdlib's `IsMoufangLoop`. No gate reads it; `ci/check_agda.sh`
  type-checks it on demand and rejects two planted copies (`agda/README.md`).
- `cuda/` is a Lake package of device kernels on a toolchain of its own
  (`cuda/lean-toolchain`, an experimental Lean with a CUDA backend). No
  library module imports it and the admission gate builds none of it;
  `cuda/README.md` holds the pinned release and the measured limits of the
  backend.
- `ci/check.sh` is the Lean half of the admission gate and
  `ci/check_rocq.sh` the Rocq half; `ci/check_signal_traps.sh`, which
  `ci/check.sh` runs, requires each `trap` of a tracked shell script to
  read `trap ACTION EXIT`, `trap 'exit 130' INT` or `trap 'exit 143' TERM`
  on one line, since a trap action on INT or TERM that returns lets the
  script run on, and interrupts five scripts under stub tools; `ci/install_rocq.sh` builds the opam
  switch the Rocq half needs. `ci/compare_signs.sh` runs on demand and needs
  `GOROROBA_QUANTUM` and `ROCQ_BUILD_TREE`, the `rocq` directory of a tree
  that `make rocq` compiled; `ci/audit/SignTable.v` is its Rocq source,
  kept outside `rocq/` because the gate admits there only project-listed
  sources.
  `ci/flocq_manifest.py` checks `ci/flocq-manifest.json`, which holds one entry
  per producer of kernel replay evidence (schema_version 2): its name, its
  toolchain identity (gcc, binutils, glibc, and the md5 of the switch's
  `ltac_plugin.cmxs` that selects the entry) and the sha256 of each Flocq
  `.vo` of its rocq-9.3 switch. `ci/check_flocq_manifest.sh` calibrates it.
  Both run on demand on a producer: a `.vo` records the md5 of each OCaml plugin
  it loads, and the plugin bytes depend on the install prefix and the native
  toolchain (measured: the same opam export gives other object bytes on the
  hosted runner, first at `Calc/Bracket.vo`, and under another prefix), so
  each producer holds its own 35 digests and no admission check compares a
  switch with the manifest. `ci/flocq_manifest.py --record` adds or replaces
  the entry of the producer it runs on.
  `ci/kernel_replay_evidence.py` produces the kernel replay evidence that
  gororoba-open ingests for a theorem receipt, and
  `ci/check_kernel_replay_evidence.sh` calibrates it; `ci/check_rocq.sh` runs
  that calibration from its export of `HEAD`.
- `ci/quantum-sources/` holds the generators of thirteen `rocq/quantum` sources
  (`CdSignPythonSemantics.v`, `CdSignSourceCertificate.v`, `TargetFlipN21.v`,
  `CdTowerCanonicalKernels.v`, `CdTowerG2Derivations.v`,
  `A5W8ArcMatrixRanks.v`, `CdTowerG2DerivationSpan.v`,
  `StiefelWitnessInvertible.v`, `E8ConjugationMap.v` from
  `conjugation_map_certificate.py`, `E8ConjugationIdeal.v` from
  `e8_conjugation_ideal.py`, `A5KernelCompression.v` from
  `kernel_compression_certificate.py`, and `IsoLiftData.v` and
  `IsoLiftColumn1.v` from `iso_qi_column.py`), the JSON records three of them render
  (`certificates.json`, `left-inverses.json`, `span.json`), the helpers of
  the span certificate, and `hilbert_cell_certificate.py`, which renders
  `HilbertCellA5_108.v` and `HilbertCellA5_111.v` from the pinned cell
  certificate export named on its command line (its `--check` compares the
  rendering with the tracked source, outside `ci/check_quantum_sources.sh`). A generator reads `gororoba_quantum/cd_core.py`,
  `parallel.py` and evidence records of the checkout `GOROROBA_QUANTUM`
  names, so no admission check runs it. `ci/check_quantum_sources.sh` renders
  each source again, requires it to equal the tracked file, rejects a copy
  with one digit changed and a `cd_core.py` with one changed shift, refuses
  unsafe writes, and compares the Stiefel package cross-check with the retained
  record; `ci/replay_quantum_bundles.sh` compares the
  ledgers of the retained bundles of gororoba-quantum with `rocq/quantum`
  (`--ledgers-only` stops there and needs no Rocq) and runs their replays.
  Both run on demand. The generator files here are the live ones: a source
  of `rocq/quantum` that a generator renders changes through its generator,
  in the same commit. A write (`--write`, `--generate`, and the default mode
  of `span_certificate.py`) goes only to `rocq/quantum` of this checkout and
  to the JSON record beside the generator: the generators refuse
  `QUANTUM_SOURCES_ROCQ` and every option but the write flag in a write, and
  refuse a `rocq/quantum` that is a link or holds a linked `.v`; only
  `--check` honors `QUANTUM_SOURCES_ROCQ` (an existing directory, nothing
  created), which the calibration of `ci/check_quantum_sources.sh` uses. The
  helper scripts `make_mutants.py` and `make_span_mutants.py` write to the
  directory named on their command line, a scratch directory by use. A
  replay script of a retained bundle runs from a shadow root: it holds copies
  of the bundle and of `rocq/quantum`, and symbolic links to the entries of
  the gororoba-quantum checkout that the bundle's ledgers name, which the
  script could write; it is not given `GOROROBA_QUANTUM`. A generator that a
  retained ledger of gororoba-quantum binds (`cd_sign_rocq_ast.py`,
  `cd_sign_source_ast.py`, `target_flip_certificate.py`,
  `kernel_certificates.py` with `certificates.json`; and
  `span_certificate.py`, `render_span.py` and `span.json`, which row A5-500 of
  the findings ledger of gororoba-quantum cites, with `gaussian_certificates.py`,
  which both import, and `left-inverses.json`, which they read) keeps its bytes
  there, as the record of the commit that ledger names or cites, and no gate
  there renders a source from it. The rendered
  sources keep their header and marker lines, which name the path of the
  generator in gororoba-quantum, because the retained records cite those bytes.
