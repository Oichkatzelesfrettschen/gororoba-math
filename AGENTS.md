# gororoba-math agent guide

This repository is public. It holds the workspace's machine-checked
mathematics: Lean 4 under `lean/` and Rocq under `rocq/`, with `ci/check.sh`
and `ci/check_rocq.sh` as the admission gate, and an on-demand Agda cross-check
under `agda/`.
The workspace guide (`workspace/AGENTS.md` in gororoba-infrastructure, linked
as `AGENTS.md` in the directory above this checkout) holds the rules every
gororoba repository shares; this file governs where the two differ.

## Layout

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
  `ci/check_k2_instances.sh` is its gate (nightly, the `k2-instances`
  workflow), and the admission gate holds its inventory and compiles none
  of it.
- `rocq/iso-lift-columns/` holds the rendered columns 2 to 17 of the Iso
  lift certificate over Q(i) (16 modules, `IsoLiftColumns.order` as its
  inventory, `kernel-assumptions.txt` as its axiom ledger);
  `ci/quantum-sources/iso_lift_columns.py` renders it,
  `ci/check_iso_lift_columns.sh` is its gate (nightly, the
  `iso-lift-columns` workflow), and the admission gate holds its inventory
  and compiles none of it. `rocq/quantum` holds the data module and
  column 1.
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
- `ci/quantum-sources/` holds the generators of twelve `rocq/quantum` sources
  (`CdSignPythonSemantics.v`, `CdSignSourceCertificate.v`, `TargetFlipN21.v`,
  `CdTowerCanonicalKernels.v`, `CdTowerG2Derivations.v`,
  `A5W8ArcMatrixRanks.v`, `CdTowerG2DerivationSpan.v`,
  `StiefelWitnessInvertible.v`, `E8ConjugationMap.v` from
  `conjugation_map_certificate.py`, `E8ConjugationIdeal.v` from
  `e8_conjugation_ideal.py`, and `IsoLiftData.v` and `IsoLiftColumn1.v`
  from `iso_qi_column.py`), the JSON records three of them render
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

## Statements and proofs

- A declaration of the Lean library depends only on `propext`,
  `Classical.choice` and `Quot.sound`. A statement that waits on a proof
  stays on its branch; under `lean/`, `main` holds no `sorry`, no
  `native_decide` and no declared axiom outside `lean/AuditFixture.lean`
  (a challenge module, below, holds `sorry` by design),
  and no `debug.skipKernelTC` outside `lean/ReplayFixture.lean`. The
  gate replays every tracked library module under `lean/GororobaMath/` through `ci/replay_modules.lean`, which
  calls `replayFromImports` of the toolchain's `leanchecker` source (copied
  verbatim from the Lean tag) on each named module, several processes at once,
  and keeps `lean/GororobaMath.lean` to `module` and its imports
  of the library, since `leanchecker` by hand reads its argument as a module-name
  prefix and replays every matching module at once, so a call on the root
  name replays the whole library concurrently (30.5 to 32.1 GB measured
  with Lean 4.35.0 on the eight-module library of an earlier commit,
  against 6.4 GB for one module); a
  metaprogram can add a declaration that the build and the axiom audit
  accept and the kernel rejects. The replay assumes what a module
  imports, so a library module imports only the library and the package's
  dependencies (Mathlib and what it requires), and
  `lean/lakefile.toml` sets no `srcDir`; the gate checks both.
- A definition that mirrors code in another gororoba repository names that
  function in its docstring and has a comparison under `ci/` that runs both
  on the same inputs and rejects a mutated reference: `ci/compare_signs.sh`
  for `Tower.sign`, which it also compares with both Rocq sign functions of
  `rocq/quantum/SignBridge.v`, `ci/compare_estimator.sh` for the nullity
  estimator and `ci/compare_estimator_rocq.sh` for its Rocq partner in
  `rocq/quantum/KernelMapEstimator.v`, `ci/compare_dot.sh` for `Tower.dot` and `Tower.re`,
  `ci/compare_alignment.sh` for `Tower.partner`, `Tower.alignedAdd` and
  `Tower.alignedSub`, which it compares with the integer instance of
  `rocq/quantum/CdTowerTwoTermBridge.v`,
  `ci/compare_aligned_pair_count.sh` for `Tower.alignedPairCount` against
  `aligned_pair_count` of `rocq/quantum/CdTowerTwoTermRecursion.v`, and
  `ci/compare_aligned_pair_forms.sh` for `Tower.alignedPairCountMultiplicity`,
  `Tower.closedForm`, `Tower.clearedXorBit`, `Tower.DegenerateSplit`,
  `Tower.clearedXorParity` (at every `t` from 0 to `k`), `Tower.associates` and `KernelMap.binContract` against their partners in
  `rocq/quantum/CdTowerAlignedPairSpectrum.v`,
  `CdTowerAlignedPairClosedForm.v`, `CdTowerAssociatorSpace.v` and
  `CdTowerTwoTermBins.v`.
  `ci/compare_isum.sh` compares the coordinates of `Tower.isum` over the integers with `isum` of
  `rocq/quantum/CdImaginarySumConference.v` at levels 1 to 6, and `ci/compare_am_exponent.sh` compares
  `Tower.amExponent` with `am_exponent` of `rocq/quantum/CdTowerBasisSign.v` at levels 1 to 6; each
  rejects a mutated Rocq reference, reads no other repository, and runs on demand.
  `ci/compare_split_tower.sh` compares `ZT.mul` of `rocq/quantum/SplitDoublingTower.v` with
  `cd_multiply_split` of gororoba-open over the 12 signatures of levels 2 and 3, rejects a negated
  signature, and needs `GOROROBA_OPEN`, cargo and `rocq-9.3`.
  `ci/compare_anf.sh` compares `Tower.anfCoeff`, `Tower.anfEval` and `Tower.anfDegree` with
  `anf_coef` and `anf_eval` of `rocq/quantum/CdSignRowAnf.v`, `anf_degree` of
  `rocq/quantum/CdAssociatorCensus.v` and with `boolean_anf.anf_coefficients`,
  `boolean_anf.evaluate_anf` and `boolean_anf.anf_degree` of gororoba-quantum, and `ci/compare_assoc_phase.sh`
  compares `Tower.assocPhase` with `assoc` of `rocq/quantum/CdAssociatorAnf.v` and with
  `predict.associator_phase` of gororoba-quantum; both need `GOROROBA_QUANTUM`.
  `ci/compare_open_tree.sh` compares `Tower.anfCoeff`, `Tower.anfEval` and `Tower.anfDegree` with
  `anf_evaluate` and `anf_degree` of `rocq/open/theories/BooleanANFDegree.v`, and `Tower.assocPhase`
  with `associator_phase` of `rocq/open/theories/CDAssociatorDoubling.v`; it compiles those two
  sources and `SchreierSignCode.v` from copies, rejects a mutated coefficient transform, a mutated
  degree and swapped phase arguments, reads no other repository and needs `rocq-9.3`.
  `ci/compare_order_three.sh` compares `Tower.orderThree` with `OrderThreeMap.psi2` of
  `rocq/quantum/CdTowerOrderThreeMap.v` on the 16 basis images of level 4 over `ℤ[√3]`, and
  `ci/compare_schreier.sh` compares `Tower.schreier` with `schreier` of
  `rocq/open/theories/SchreierSignCode.v` on every triple at orders 1 to 5; both reject a
  mutated Rocq reference and need `rocq-9.3`.
  `ci/compare_e8_conjugation.sh` renders
  `lean/GororobaMath/CayleyDickson/E8ConjugationIdeal.lean` again from the `ideal J=` lines of
  gororoba-quantum's `conjugation_map.sing` (pinned by sha256) through
  `ci/quantum-sources/e8_conjugation_ideal_lean.py`, requires the tracked module to equal the rendering,
  rejects a copy with one changed digit and a `conjugation_map.sing` with one changed digit (refused by its
  pinned sha256), needs `GOROROBA_QUANTUM`, and runs on demand.
  `ci/compare_cz_matrix.sh` compares the entries of `Tower.czMatrix` (through
  `Tower.czMatrix_apply`, since the matrix is noncomputable) with `_c_matrix` of
  gororoba-quantum's `holomorphic_kernel_lemma.py` on seeded integer vectors at levels 4
  and 5, and rejects a reference with one negated sign; `ci/compare_hilbert_cell_header.sh`
  binds the J and G tables of `HilbertCellA5_108.v` and `HilbertCellA5_111.v` to the
  canonical header of those cells with its own header reader, and rejects a header copy
  with one changed coefficient. `ci/compare_walsh.sh` compares `KernelMap.walshChar` and
  `KernelMap.coeff` with `walsh_matrix` and `coefficients` of gororoba-quantum's
  `nhat_spectral.py` as exact fractions; `ci/compare_pfaffian.sh` compares
  `Matrix.pfaffianAux` with `pf` of `rocq/quantum/Pfaffian.v` over the integers on
  skew and general matrices and permuted, reversed and repeated index lists;
  `ci/compare_bordered_matrix.sh` compares `PfaffianSixteen.borderedA` and `PfaffianSixteen.rhsv` with `Amat` and `rhs` of
  `rocq/quantum/StiefelA5Certificate.v`, evaluated through `ev` of `StiefelA5Pfaffian.v`, on 24 seeded integer vectors,
  and `Matrix.pfaffian` of `PfaffianSixteenSchur.A16` with `P.pf` over the evaluated matrix at three of them;
  `ci/compare_transport.sh` compares `Tower.phi` at `ι` and at `-ι` (Rocq `phi` and `psi` of `StiefelTransport` in
  `rocq/quantum/StiefelA5Transport.v`) at level 5, on 24 seeded triples `u`, `y`, `x` and on `y * x`, over `ZMod 998244353`;
  `ci/compare_complexification.sh` compares `Tower.map` along `Int.castRingHom` into the Gaussian integers (a wrapper with
  the identity star, standing in for the noncomputable `TrivStarComplex` of `StiefelRealZeroDivisor.lean`) and the real and
  imaginary coordinates with `emb`, `re` and `im` of `rocq/quantum/StiefelA5Real.v`, and the tower products `map y * x` and
  `map (y * xr) + I • map (y * xi)` with the two sides of `mul_emb` there, at levels 4 and 5 on 24 seeded cases; its mutated
  references change `re`, `im` and `emb`, not the products;
  `ci/compare_box_kite_census.sh` compares `sed_sign` of
  `rocq/open/verified/C1467_XORSignCocycle.v` with `cd_sign(16, i, j)` on the 256 index
  pairs and the associator signs of `C1630_BasisAssociatorTensor.v` with `triple_sign` on
  the 4096 ordered triples; `ci/compare_jordan_witness.sh` compares the witness matrices, both sides of the
  Jordan identity and their difference in `CayleyDickson/SedenionJordanWitness.lean` with `hermitian` and
  `jordan` of gororoba-quantum's `cd_derivations_jordan.py` on the first failing triple of its retained
  record; `ci/compare_qet_closed_forms.sh` states within `10^-9` (and exactly where the value is
  rational) `QuantumEnergy.injected`, `QuantumEnergy.bobDrop`, `QuantumEnergy.noisyDrop` and the entries of
  `QuantumEnergy.hamiltonian` and `QuantumEnergy.bobHamiltonian` against `protocol` and both matrices of
  `hamiltonians` of gororoba-quantum's `qet_two_qubit_reference.py` in a generated Lean file at thirteen
  rational couplings with both signs, and rejects a shifted reference value by a compiled proof that it lies
  outside the tolerance. Each runs on demand and rejects a mutated reference; the table
  after this item names the provers and checkouts each one needs.
  `ci/compare_kernel_map_bins.sh` evaluates `KernelMap.binContract`,
  the hypothesis of `KernelMap.nullity_eq_alignedPairCount_of_binContract`,
  on `pathion_kernel_map.kernel_map_circuit` for every two-term operand at
  level 5, 6 or 7, and on the coset-block circuits of the wide runs.
  `ci/check_external_kernels.sh` exports the dependency closure of each
  module's headline theorems with the toolchain's `leanexport` and checks it
  with the external checkers Lean 4.35 bundles: `con-leche --verified` and
  `con-ron --verified`, whose `--help` states proved theorems that no file
  declaring a theorem of type `False` is accepted, and `nanoda_bin`; an export
  may declare only `propext`, `Classical.choice` and `Quot.sound`. It first
  requires each to reject `ReplayFixture.bogus`, the export check to refuse
  `AuditFixture.declaredAxiom`, and each to accept a known-good theorem, and
  runs on demand (`docs/archive/measurements/external-kernels.md`).
- The on-demand checks need these provers, read from each script's tool list (`ci/install_rocq.sh`
  makes the `rocq-9.3` switch; a Lean check runs `lake build --no-build` or `lake env` on a built
  `lean/.lake`; `agda/README.md` pins Agda 2.8.0.2 and agda-stdlib v2.4):

  | Provers | Checks (`ci/compare_*.sh` unless named) |
  |---|---|
  | Lean and Rocq | `aligned_pair_count`, `aligned_pair_forms`, `alignment`, `am_exponent`, `anf`, `assoc_phase`, `bordered_matrix`, `complexification`, `dot`, `estimator_rocq`, `isum`, `open_tree`, `order_three`, `pfaffian`, `schreier`, `signs`, `transport` |
  | Lean | `cz_matrix`, `estimator`, `jordan_witness`, `kernel_map_bins`, `qet_closed_forms`, `surreal_coefficients` (also cargo), `walsh`, `ci/check_external_kernels.sh`; `cuda_signs` on the `cuda/` package's own toolchain and CUDA 13 |
  | Rocq | `box_kite_census`, `hilbert_cell_header`, `split_tower` (also cargo), `ci/check_flocq_manifest.sh` |
  | Agda | `ci/check_agda.sh` |
  | none | `e8_conjugation` (Python against the gororoba-quantum file) |

  `GOROROBA_QUANTUM` is read by `anf`, `assoc_phase`, `box_kite_census`, `cz_matrix`, `e8_conjugation`,
  `estimator`, `hilbert_cell_header`, `jordan_witness`, `kernel_map_bins`, `qet_closed_forms`, `signs` and `walsh`; `GOROROBA_OPEN` by `split_tower`
  and `surreal_coefficients`.
- A new result, a statement that the README or a record cites, is placed
  on two axes, checked in this order; a helper lemma goes where its result
  is.
  - Pinned bytes. A source that a retained record cites by sha256 keeps its
    bytes and its tree ("Rocq sources").
  - Statement. A statement quantified over a class of rings, fields or
    modules, or over every level `k`, and a statement of real or complex
    analysis are proved in Lean on Mathlib. The Lean
    tower over `NonAssocRing` with `StarRing` is the general carrier:
    Mathlib holds no Cayley-Dickson or octonion development, and MathComp's
    rings are associative. A statement about one fixed algebra or one fixed
    coefficient type (a fixed level, the integers, the rationals) that
    instances a Lean theorem stays beside that theorem, also where its
    proof evaluates a finite table (as the fixed-level counts of
    `TwoTerm.lean` do). Any other such statement is proved in the prover
    that holds every definition it mentions; when both hold them, in Lean
    when its proof is symbolic and in Rocq when it is a decision by
    evaluation. A finite group or combinatorial structure goes
    to the prover whose library holds it: MathComp's finite groups in Rocq,
    Mathlib's group theory in Lean.
  - Evidence. A certificate that a proof evaluates (a rendered table, a
    rank, a kernel basis, a sign table), a definition that is extracted or
    compiled to running code, a statement about floating-point behavior,
    and a statement that a theorem receipt of gororoba-open rests on are
    Rocq artifacts: gororoba-open runs no prover and admits the kernel
    replay evidence that `ci/kernel_replay_evidence.py` writes from a Rocq
    build, and `vm_compute` evaluates certificates. Evaluation is faster in
    Rocq and the kernel re-check slower: on the sign-anticommutativity table
    of level `k`, `vm_compute` ran 3.4 to 8.5 times faster than Lean's
    `decide +kernel` for `k` from 5 to 8, and `rocq check` of the level-8
    object took 51 s against 19 s for Lean's kernel decision (measured
    2026-11-16, Rocq 9.3.0, Lean 4.35.0, one 4-vCPU host;
    `docs/archive/measurements/h1-vm-compute-decide-kernel.md`), so a large
    certificate states both costs. Built-in `Extraction`
    and CertiRocq (on its Rocq 9.1 switch) tie running code to Gallina
    terms within the trusted base that the skill `extract-verified-rocq-code`
    records, and Lean's compiled code carries no such tie. Flocq is the
    IEEE 754 model in which a floating-point statement is written.
  - A claim that lands on both axes has both artifacts, joined by an
    instance bridge: the general theorem in Lean, the certificate or
    receipt statement in Rocq, and a Rocq theorem whose comment names the
    Lean theorem by path and name and the values substituted for its
    parameters, and whose statement is the substituted proposition. Neither
    artifact replaces the other.
- A device kernel is a runtime probe. Its output is runtime evidence for
  the inputs it enumerates on a named device, and no record cites it as a
  certificate; a certificate that a proof evaluates stays a Rocq artifact
  under the evidence axis above. A kernel that mirrors a library definition
  names it in its docstring and has a comparison under `ci/`, as
  `ci/compare_cuda_signs.sh` compares `cuda/SignTable.lean` with
  `Tower.sign`, on demand on a host with an NVIDIA device.
- A headline result is a row of `ci/headline-results.tsv` (prover, path,
  theorem, partner, tracking issue). Its rows are the theorems the "Lean
  library" table of `README.md` names, and further rows by pull request;
  the generated inventories of `rocq/delegation` are never rows. A
  headline result is proved in both provers: the same claim, read through
  each side's convention docstring. The second proof is a bridge theorem in
  a new file whose comment names the first by path and theorem name, and
  the row's `partner` names it as `PATH:NAME` (`NAME` with the modules
  that enclose it), followed by ` narrower: REASON` when the other prover
  states less (the Rocq tower is a functor over commutative rings); until
  it lands the row reads `owed` and its tracking column holds the issue
  that orders the backlog, and a row with a partner holds `-` there.
  `ci/check_headline_results.py`, which `ci/check.sh` runs, checks that
  each row names a theorem of the library, that the rows are the theorems
  the README table names, and that each partner names a theorem of a
  project-listed Rocq source. Every identifier-shaped token of a Result
  cell of that table resolves to a declaration of its module or is listed,
  with its reason, in the script's `NON_DECLARATION_TOKENS`, so a prose
  edit that adds such a token adds its entry. A new row lands with its partner. A definition that both provers
  hold lands with a comparison under `ci/` as in the item above. Any other
  claim is proved once. A result already in either tree stays where it is,
  and its translation to the other prover is a bridge in a new file, never
  an edit of a cited source.
- Each Lean row of `ci/headline-results.tsv` has a challenge module: a
  short file that restates its statement and the definitions it needs, with `sorry` as the proof, and
  a JSON configuration beside it (challenge module, solution module,
  theorem names, permitted axioms). `lake comparator --config FILE`
  checks on demand that the library theorem has that statement (measured
  on a theorem over Mathlib's quaternions: 7.4 s). Challenge modules form
  a library of their own outside `lean/GororobaMath/`, which no library
  module imports and the admission gate does not build; their `sorry`
  is the one use the rule above allows beside `lean/AuditFixture.lean`.
  A challenge module that restates a definition clashes with any module of
  the same environment that imports the solution module declaring it, so
  `lean/Challenge.lean` imports the challenge modules among which no such
  clash arises, and the `Challenge.*` glob of `lean/lakefile.toml`
  builds every module. `ci/check_headline_results.py` requires each Lean
  row to have a tracked configuration that names its theorem and solution
  module, permits exactly `propext`, `Quot.sound` and `Classical.choice`,
  and names a tracked challenge module. A restated definition whose elaboration
  creates an auxiliary proof that refers to a private auxiliary declaration
  of its module (the index bound of `rest[k]` in `Matrix.pfaffianFuel`)
  elaborates to a different constant in a challenge module, so its
  configuration names that definition under `definition_names`
  (`Challenge.SchurPfaffianSix`). The comparator then checked the theorem
  statements over the solution's definition and rejected a wrong
  exponent; a changed definition was not tested.
- The claims ledger `ci/claims/ledger.tsv` places each stated mathematical
  claim of gororoba-open and gororoba-quantum by the clauses above and
  records its formal status; `ci/check_claims_ledger.py`, which `ci/check.sh`
  runs, checks its rules and that each proof entry names a declaration of
  the library or of a project-listed Rocq source (`ci/claims/README.md`), and
  the ledger sources to equal those of `ci/claims/expected-sources.tsv`, so a
  deleted row fails. `ci/claims/expected_sources.py` compares that list with
  the commits of gororoba-open and gororoba-quantum it names, on demand, and
  needs `GOROROBA_OPEN` and `GOROROBA_QUANTUM`.
- A module docstring states the convention the file fixes (the product, the
  index order, the sign) before its results, because the workspace's
  Rocq, Python and Rust code each carry one and a theorem reads on another
  repository only through it.
- State a theorem at the generality its proof has: every level `k`, every
  ring, every characteristic-zero field. A statement about `A_5` alone is the
  instance `k = 5` of a tower theorem where one exists.
- The library builds with warnings as errors (`lake build --wfail`), with
  Mathlib's standard linter set on (`lean/lakefile.toml`); its header
  linter, which checks Mathlib's copyright and authors header, is off,
  since each file here carries one SPDX line.

## Proof hygiene

- Write each `simp` that is not the last tactic of its goal as the
  `simp only [...]` that `simp?` prints, so a change of Mathlib's simp set
  cannot move the proof, and build the result with `--wfail`: `simp?` can
  omit a simproc (`↓reduceIte`, one of 145 calls pinned on 2026-11-26).
- Set no option for a whole file. Scope a raised `maxHeartbeats` to one
  declaration with `set_option ... in` and state its measured count there.
- Use `decide +kernel` only on a finite table whose docstring states its
  size and measured cost (`PfaffianSchurBlock.sedSign_eq_sign`: 210 goals,
  0.54 s). A larger evaluation is a Rocq certificate under the evidence axis
  above: a Pfaffian memo table check passed a 16 GiB cap before it reached
  the needed size (single runs, Lean 4.35.0; the Rocq certificate of the
  same identity compiles in 104 s at 549 MB).
- Bind a literal table that mirrors a library definition to it by a theorem
  (`PfaffianCross.octSign_eq_sign`), and confirm that the kernel rejects a
  copy with one bound entry changed.
- Prove an identity over every commutative ring in the polynomial ring over
  `ℤ` and carry it by evaluation, proving each cancelled factor nonzero
  there (`PfaffianSixteenSchur.pfaffian_A16_poly`).
- Check an identity by exact computation first and keep the prediction: the
  bordered sign convention held at 10 of 10 points, its swap at 0 of 9.
- Replay one module per `leanchecker` call by hand, as the gate does through
  `ci/replay_modules.lean` ("Statements and proofs"), and
  confirm the axiom report of a headline theorem with
  `ci/check_external_kernels.sh` before `README.md` cites it.
- Give the body of a commit that changes a proof one sentence of evidence:
  the build, audit or replay.

## Rocq sources

- A new source of `rocq/open/theories`, `rocq/open/verified`,
  `rocq/quantum` or `rocq/delegation` is listed in the `_RocqProject` of its tree in the commit
  that adds it; `ci/check_rocq.sh` fails on a tracked source the project
  file omits and on a listed source without a compiled object. A source
  anywhere else under `rocq/` is named in one of the two lists of
  `ci/rocq_inventory.sh` (compiled by a make target of `rocq/open` or by
  the script, or held uncompiled) or under `rocq/k2-instances` or
  `rocq/iso-lift-columns`, whose sources are the lines of `K2Split.order`
  and `IsoLiftColumns.order`, and the script fails on a tracked source
  none of them names.
- The three trees compile their project-listed sources, and `rocq/open`
  its checkpoints, plugin fixtures and `extraction/ExtractQuaternion.v`,
  with `-w all,+default`, and so does the script's compile of
  `checkpoints/schur-geometry/NullityTwelveCoefficientCertificate.v`:
  each warning of Rocq's default set is an error and every other warning
  prints (measured, Rocq 9.3.0). Three compiles of the gate stay outside
  the comparison below: the ratchet's own calibration fixtures; the
  mutation harnesses of `rocq/open/tests`, which compile the unaltered
  law and each mutant under `-w +default` into logs of their own (a
  retained record of gororoba-open cites
  `schur_acceleration_mutations.rs` by digest, so its options keep their
  bytes, and the unaltered law is a checkpoint the gate also compiles
  under the policy); and `ci/check_kernel_replay_evidence.sh`, whose
  producer keeps the warning options of its evidence contract with
  gororoba-open. The on-demand scripts (`ci/compare_dot.sh`,
  `ci/compare_alignment.sh`, `ci/compare_signs.sh`, `ci/replay_quantum_bundles.sh`) and the
  CertiRocq targets run outside the gate.
  `ci/rocq_warning_pairs.py` reads the build logs of each tree and compares
  the (source, warning) pairs they print with `ci/rocq-warnings/allowed.tsv`,
  and `ci/rocq-warnings/causes.tsv` gives each listed warning its cause and
  the condition that removes it. The gate fails on a pair the list lacks
  and on a listed pair that no log prints: a fix removes its rows in the
  same commit. A new source adds rows only for warning names that
  `causes.tsv` already lists, so the set of tolerated names only shrinks,
  and a new name in `causes.tsv` is the owner's decision (owner,
  2026-11-16). A source that a retained record cites keeps its bytes, so
  its warnings leave the list through a successor file.
  The retained replays of gororoba-quantum keep their own `-w @all`, which
  names no warning set (measured, Rocq 9.3.0: a warning that is off by
  default stays silent under it and prints under `-w all`). No source of
  `rocq/open/theories`, `rocq/open/verified`, `rocq/quantum` or
  `rocq/delegation` holds `Admitted` or `admit` (`rocq/open/admission_check.rs`).
- `ci/check_rocq.sh` re-checks every project-listed module with the kernel
  checker (`rocq check -silent -o`) and compares the axioms it reports with
  `rocq/open/kernel-assumptions.txt`,
  `rocq/quantum/kernel-assumptions.txt` and
  `rocq/delegation/kernel-assumptions.txt` (empty).
  A change that adds or removes an
  axiom a tree rests on changes that tree's ledger in the same commit.
- Kernel replay evidence for a gororoba-open receipt comes from
  `ci/kernel_replay_evidence.py`, which compiles, kernel-checks and writes the
  evidence file and the retained logs and object into a directory outside
  the checkout that tracks the tree; gororoba-open ingests the file and never runs Rocq.
  Evidence that lists Flocq objects names its producer in `flocq_producer`, the
  manifest entry whose objects equal the copied ones, and the run is refused
  when no entry matches. Rocq's default load path also holds the switch's
  own Flocq, so the producer compiles with `ROCQLIB` at a linked copy of
  the installation's library directory without Flocq, under which only the
  mapped `external/Flocq` resolves (same arguments, same objects), and
  reads the libraries the closure loads (`Print Libraries`, outside the
  evidence), refusing a run that loads a `Flocq` library while it maps
  none. A
  change to the compile or checker argument vectors, the closure order or
  the Flocq handling of the script changes the evidence contract that
  `theorem_replay.rs` of gororoba-open validates, so both land together, and
  `ci/check_kernel_replay_evidence.sh` runs before the script lands.
  Whether a source imports Flocq is decided by one rule in both
  repositories, `command_imports_flocq` here and in `theorem_replay.rs`,
  and both read `ci/flocq-import-corpus.tsv`: the calibration here, and a
  vendored copy in gororoba-open pinned by sha256 and the gororoba-math
  commit. A change to the rule changes the corpus and the pin together.
- Retained records in gororoba-open and gororoba-quantum cite sources of
  these trees by sha256. Before editing a source, `git grep` its digest in
  both repositories; a cited source keeps its bytes, and a change lands in a
  successor file.
- `ci/check_rocq.sh` builds in an export of `HEAD` outside the checkout, so
  commit before running it; `ROCQ_BUILD_DIR` names the parent directory of
  that export.

## Toolchain and build tree

- `lean/lean-toolchain` and the Mathlib tag in `lean/lakefile.toml` move
  together: set both, run `lake update` and `lake exe cache get` in `lean/`,
  and commit `lean/lake-manifest.json` with them.
- On the workstations `lean/.lake` is a symbolic link, made before the first
  `lake` command, to a Lake tree outside the checkout, since the Mathlib
  build tree is about 7 GB and build trees stay outside checkouts. The
  primary checkout's tree holds the packages, fetched there first with
  `lake exe cache get`. Each session worktree has a tree of its own, made
  in three steps, with `TREE` a new directory outside every checkout and
  `PRIMARY_TREE` the primary checkout's tree: `mkdir -p "$TREE"`,
  `ln -s "$PRIMARY_TREE/packages" "$TREE/packages"`, and, from the
  worktree root, `ln -s "$TREE" lean/.lake`. The worktrees then share one
  Mathlib and each keeps its own `build/`. `ci/check.sh` builds the library
  and then audits the compiled objects in a second step, and a `build/`
  that two worktrees share lets a build in one replace the objects the
  other audits or elaborates against.
- The shared `packages` link holds only while the worktree's
  `lean/lean-toolchain` and `lean/lake-manifest.json` equal the primary
  checkout's. A worktree that changes either, the toolchain bump above
  included, replaces the link with a `packages` directory of its own before
  `lake update` or `lake exe cache get`, since both rewrite the packages.
- `lake comparator` materializes the Mathlib dependency again and stops
  on a `packages` symbolic link (`error: already exists (error code: 17,
  file already exists)` on `lean/.lake/packages`; measured with Lean
  4.35.0 and Mathlib v4.35.0 on Linux, `docs/archive/reviews/challenge-modules/record.md`),
  so a worktree that runs it holds a `packages` directory of its own, a
  copy or a hard-linked copy of the primary checkout's.
  Its `bwrap` sandbox stopped when `lean/.lake` was a symbolic link
  ("Can't bind mount ... Unable to mount source on destination"; Lean
  4.35.0, x86-64 Linux under WSL,
  `docs/archive/reviews/pfaffian-block-specialization/record.md`), and the
  measured run passed from a scratch worktree whose `lean/.lake` was a
  directory.
- `git worktree remove` deletes the `lean/.lake` link and leaves the tree
  it pointed at; the tree is removed with its worktree. The build-host
  record of gororoba-infrastructure names the directories.

- The root `Makefile` builds the working tree: `make lean`, and `make rocq`,
  which copies `rocq/` into `BUILD_DIR/rocq` (default `build`, ignored)
  and compiles the three trees there with the options of their `_RocqProject`
  files. On a workstation `build` is a symbolic link to a directory
  outside the checkout, or `BUILD_DIR` names one, one per worktree; the
  targets refuse any other path inside the checkout, and `make clean`
  removes only a tree that carries the marker file `rocq-sync` wrote. A
  compile inside `rocq/` leaves objects beside the sources; git ignores
  them, and `ci/check_rocq.sh` never reads them, since it exports `HEAD`.

## Skills

The shared skills `write-lean-proofs`, `write-rocq-proofs` and
`extract-verified-rocq-code`
(`agent-config/skills/` in gororoba-infrastructure) hold the toolchain,
trust, tactic, performance, version and library references for Lean 4.35
and Rocq 9.3, and the extraction routes with their trusted bases. Load the matching one before proof work here. Each carries
`scripts/check-examples.sh`, which replays its measured rows on the
installed toolchain; run it after a toolchain bump, and send the row it
names to the gororoba-infrastructure session, since the skills land
there.

## Landing

Edit in a session worktree under `~/worktrees/gororoba-math/<branch>`,
commit, run `sh ci/check.sh`, and `sh ci/check_rocq.sh` when the change
touches `rocq/` or the Rocq scripts, and land by pull request, merged by
merge commit so that an imported history stays, with the review chain of
the workspace guide ("Reviews and merges"). The gate runs in two tiers
(owner, 2026-11-23: the checks of a push stay near ten seconds each and long
checks run nightly, on `main` or by hand; owner, 2026-11-25: a pull request
merges on the quick tier and the full gates catch the rest).

- A pull request merges with the `quick` workflow green. The workflow runs
  on every pull request and every push to `main`, in four jobs.
  - `quick` runs `sh ci/check.sh --quick`: the lints, the headline
    registry and the claims ledger, no build (11 s measured).
  - `build` restores the Lean build tree that the last green gate on
    `main` saved and runs `sh ci/check.sh --build`: the changed modules
    and the modules that import them compile with warnings as errors and
    the axiom audit runs; without a saved tree it compiles every module
    (342 s measured).
  - `rocq-changed` runs `sh ci/check_rocq.sh --changed` on a pull request
    that changes a path the tier reads (`rocq/`, `ci/install_rocq.sh`, the
    Rocq gate scripts and warning lists, the evidence producer, the
    generators of `ci/quantum-sources/` and `ci/delegation-sources/`, a
    `.gitattributes` file). Every run checks the export of `HEAD` against
    its tree, scans the three trees for `Admitted` and `admit`, checks
    that a changed project source (every project source on a full compile)
    declares no `Axiom`, `Parameter`, `Conjecture`, plural or
    attribute-prefixed form of them, or top-level `Hypothesis` or `Variable`
    that its tree's `kernel-assumptions.txt` omits, and that no changed
    source switches a kernel check off (`bypass_check`, `Unset Guard
    Checking`, `Unset Positivity Checking`, `Unset Universe Checking`) or
    carries a flag of `ci/rocq-unchecked-patterns.txt` unless
    `ci/rocq-unchecked-allow.tsv` names its path, token and reason (a
    textual check, whose limits sit in `ci/rocq-declared-axioms.awk`;
    `rocq check` stays the authority), runs
    the inventory checks of `ci/check_rocq.sh` that need no compile, and
    calibrates itself. It compiles the changed Rocq sources and the sources
    that import them, with the `_RocqProject` options and the warning-pair
    check, over the objects that the last green `rocq` run on `main` saved,
    and compiles the checkpoints, tests and extraction sources outside the
    project files that name a recompiled module. A change to the warning
    parser or its lists, to a project file, a Makefile, the opam ports,
    `ci/install_rocq.sh`, a deleted source, or a missing or foreign saved
    tree compiles every source and runs the warning check without
    `--new-only`. A pull request that changes no path the tier reads
    reports skip with its reason (measured times:
    `docs/archive/measurements/rocq-changed-source-tier.md`).
  - `main-gate` fails a pull request while the latest completed `lean` or
    `rocq` run on `main` is not a success (a cancelled or skipped run is
    no verdict); a pull request whose own head is green in both full
    workflows passes it, which lets a repair merge. `main` has no branch
    protection, so this check is the whole rule. It runs at pull-request
    events and reads completed runs only: a merge can land while a push run
    on `main` is still in progress, and a run that turns red later does
    not re-evaluate the check of an open pull request until that check is
    run again. Before `gh pr merge`, read the runs of `main` with
    `gh run list --branch main --workflow lean.yml --limit 3` and the same
    for `rocq.yml`, and wait for the repair when the newest run with a
    verdict is red (a checklist line, chosen over a `workflow_run` job
    because it adds no merge latency and no workflow).
- The `lean` workflow runs `sh ci/check.sh` and the `rocq` workflow
  `sh ci/check_rocq.sh`, the full gate: nightly on `main`, on every push
  to `main`, and on manual dispatch (`gh workflow run lean.yml --ref
  BRANCH`, `gh workflow run rocq.yml --ref BRANCH`). A merge is fully gated
  within one push run, which took 16 minutes for `lean` (hosted run of
  2026-11-27, after the replay driver) and 31 to 102 minutes for `rocq`
  (six hosted push runs of 2026-11-27), queue time included; a
  push run that a newer push replaces while it waits reads cancelled, so
  only the last commit of a burst of merges is gated. The `rocq` runs of a
  push and of a dispatch set `ROCQ_CHECK_VM=1`, under which `rocq check`
  converts with the bytecode machine the compiler used; the nightly run, and
  a dispatch with `-f kernel=pure`, re-check with the checker's own
  reduction (owner, 2026-11-23: one certificate re-checks in 73 s against
  1,902 s). A red run on `main` opens the issue "The lean gate is red on
  main" or "The rocq gate is red on main", or adds a comment to it, and
  `main-gate` holds further merges at the next pull-request event.
- The quick tier leaves these checks to a later run. A change that only one
  of them rejects reaches `main` and turns that run red.

  | Check | Caught by | Stays on `main` at most |
  |---|---|---|
  | Lean kernel replay (`ci/replay_modules.lean`) | `lean` push run | 16 min (one run) |
  | `rocq check` and the axiom ledgers, bytecode conversion | `rocq` push run | 102 min |
  | `vm_compute` certificate that only the pure kernel rejects | `rocq` nightly run | 24 h |
  | K2 instance modules | `k2-instances` nightly run | 24 h |
  | Iso lift column modules | `iso-lift-columns` nightly run | 24 h |
  | Kernel replay evidence calibration (`ci/check_kernel_replay_evidence.sh`) | `rocq` push run | 102 min |
  | Mutation harnesses and kernel check of `check-schur-geometry` | `rocq` push run | 102 min |
  | Sources held uncompiled (CertiRocq targets) | no run compiles them | indefinitely |
  | Generated-source drift (`ci/check_quantum_sources.sh`, `ci/check_delegation_sources.sh`, `hilbert_cell_certificate.py --check`) | no scheduled run; run them on demand | indefinitely |
  | A stale row of `ci/rocq-warnings/allowed.tsv` after a source change | `rocq` push run | 102 min |
  | An unchanged Lean module outside the import closure of a changed one | cannot change; no run is needed | none |

- A pull request that adds a `vm_compute` certificate, or changes `ci/`, a
  workflow, the toolchain or a `_RocqProject`, may be dispatched by hand
  on its head (`lean.yml` for a change under `lean/`, `rocq.yml` for one
  under `rocq/`, both for the others) before the merge. The head of a pull
  request from a fork is pushed by a maintainer to a branch of this
  repository and dispatched there, so code from a fork runs with this
  repository's caches only after a maintainer read it. A dispatch of
  `rocq.yml` with `-f save_objects=true` saves the objects of its branch,
  which a dispatch of `quick.yml` on that branch restores.
- A commit of `main` is fully gated when its `lean` and `rocq` runs are
  green; a record that cites a proof by commit and digest names such a
  commit.

## Text

Checked-in text is emoji-free American English. Lean sources use the
Unicode notation of Mathlib; Markdown and shell stay ASCII where a symbol
has an ASCII spelling. The Rocq trees keep the ASCII convention of
gororoba-open.
