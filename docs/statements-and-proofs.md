# gororoba-math statements and proofs reference

The section below is the binding expansion of the root `AGENTS.md` heading of the same name, moved here verbatim so the startup guide stays inside the 32 KiB that Codex reads. It carries the authority it held in `AGENTS.md`, and a citation of `AGENTS.md`, "Statements and proofs" resolves here.

## Statements and proofs

- A declaration of the Lean library depends only on `propext`,
  `Classical.choice` and `Quot.sound`. A statement that waits on a proof
  stays on its branch; under `lean/`, `main` holds no `sorry`, no
  `native_decide` and no declared axiom outside `lean/AuditFixture.lean`
  (a challenge module, below, holds `sorry` by design),
  and no `debug.skipKernelTC` outside `lean/ReplayFixture.lean`. The
  gate replays every tracked library module under `lean/GororobaMath/` through `ci/replay_modules.lean`, which
  calls `replayFromImports` of `leanchecker` at Lean commit 4e48c961a (copied verbatim and held
  to its digest, since `leanchecker` reads export files alone at Lean 4.38) on each named module, several processes at once,
  and keeps `lean/GororobaMath.lean` to `module` and its imports
  of the library, since the `leanchecker` of Lean 4.35 read its argument as a module-name
  prefix and replayed every matching module at once, so a call on the root
  name replayed the whole library concurrently (30.5 to 32.1 GB measured
  with Lean 4.35.0 on the eight-module library of an earlier commit,
  against 6.4 GB for one module); a
  metaprogram can add a declaration that the build and the axiom audit
  accept and the kernel rejects. The replay assumes what a module
  imports, so a library module imports only the library and the package's
  dependencies (Mathlib and what it requires), and
  `lean/lakefile.toml` sets no `srcDir`; the gate checks both.
- One name has one declaration in the library. Lean 4.35 does not enforce
  this for theorems: an environment that imports two modules joins two
  theorems of one name without a message when their statements, universe
  parameters and mutual blocks agree, whatever their proofs and binder names
  or kinds, and a theorem joins an axiom of the same statement likewise. Two
  definitions or instances of one name stop the import even when they are
  identical, and so do two theorems with different statements (measured on
  scratch modules, with and without the `module` header; `subsumesInfo` in
  `Lean/Environment.lean` holds the rule). A clash therefore appears only
  when a module imports both files, at the latest in the root. `ci/check.sh`
  scans the compiled modules with `lean/audit/RepeatedNames.lean` and accepts
  `Tower.card_bitVec` alone, which stays in `TwoTermRecursion.lean` and
  `ScalarMutation.lean` because retained records cite both files by sha256.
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
  `Tower.clearedXorParity` (at every `t` from 0 to `k`), `Tower.associates`, `KernelMap.binContract` and
  `Tower.alignedPairTotal` against their partners in
  `rocq/quantum/CdTowerAlignedPairSpectrum.v`,
  `CdTowerAlignedPairClosedForm.v`, `CdTowerAssociatorSpace.v`,
  `CdTowerTwoTermBins.v` and `CdTowerAlignedPairTotal.v`.
  `ci/compare_isum.sh` compares the coordinates of `Tower.isum` over the integers with `isum` of
  `rocq/quantum/CdImaginarySumConference.v` at levels 1 to 6, and `ci/compare_am_exponent.sh` compares
  `Tower.amExponent` with `am_exponent` of `rocq/quantum/CdTowerBasisSign.v` at levels 1 to 6, and
  `ci/compare_gramgap.sh` compares `Local.dbl`, `Local.channels`, `Local.localCheck`, `Local.zeroSum` and
  `Local.cubeTrace` of `GororobaMath.CayleyDickson.GramGap` with `dbl`, `pair`, `local_check`, `zero_sum` and
  `trace_cube` of `rocq/quantum/GramGap.v` on all 128 orientation masks; each rejects a mutated Rocq
  reference, reads no other repository, and runs on demand.
  `ci/compare_trigintaduonion_cariow.sh` compares `r32_cariow_mul` and the multiplication count of
  `rocq/open/verified/C1636_TrigintaduonionDoubling.v` with `Trigintaduonion::mul_optimized` of gororoba-open on
  integer operands, and rejects two mutated Rust products;
  `ci/compare_twisted_dyadic.sh` compares the counts and outputs of
  `rocq/open/verified/C1802_TwistedDyadicSchedules.v` with `TwistedDyadicSchedule` of gororoba-open on 28 cases,
  and rejects two mutated evaluations;
  `ci/compare_split_tower.sh` compares `ZT.mul` of `rocq/quantum/SplitDoublingTower.v` with
  `cd_multiply_split` of gororoba-open over the 12 signatures of levels 2 and 3, rejects a negated
  signature, and needs `GOROROBA_OPEN`, cargo and `rocq-9.3`.
  `ci/compare_parameter_tower.sh` compares the product of `ParamTower` over the integers with `ZT.mul` of the same
  source on 90 seeded cases at levels 1 to 5, zero parameters included, rejects a reference that reads the
  parameters in reverse order, and needs `rocq-9.3`.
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
  with one changed coefficient. `ci/compare_chain_volume.sh` compares `Tower.chainAct` on the 128 basis indices of level 7
  with the columns of the matrix that `chain_volume_element` of gororoba-quantum's `gpt_ada_crosswalk_checks.py` composes,
  and rejects a first factor with one negated column. `ci/compare_walsh.sh` compares `KernelMap.walshChar` and
  `KernelMap.coeff` with `walsh_matrix` and `coefficients` of gororoba-quantum's
  `nhat_spectral.py` as exact fractions; `ci/compare_pfaffian.sh` compares
  `Matrix.pfaffianAux` with `pf` of `rocq/quantum/Pfaffian.v` over the integers on
  skew and general matrices and permuted, reversed and repeated index lists;
  `ci/compare_determinant.sh` compares `Matrix.det` and `Matrix.adjugate` of Mathlib with `det` and `adj` of
  `rocq/quantum/Determinant.v` over the integers on general, triangular and alternating matrices of size 0 to 6, and rejects
  a mutated expansion sign and a transposed adjugate;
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
  outside the tolerance; `ci/compare_three_plane.sh` compares `ThreePlane.split (ThreePlane.balance p v)` of
  `Algebra/ThreePlaneDigits.lean` with `three_plane_digits` of gororoba-quantum's `modular_echelon_gpu.py` on every
  residue of p = 2, 3, 251, 32497 and 32513, and rejects a split threshold of 126; `ci/compare_three_plane_device.sh`
  compares `ThreePlane.mmEntry` (and through it `subUpdate`, `addUpdate`, `chunkStep` and `laterMode`) with
  `DeviceArithmetic3.mm` of that file on a CUDA device, on every entry of 240 cases over modes 0, 1, 2 and 5 and inner
  dimensions up to 131073, once on the integer product of each chunk and once on `combine` of its HH, LL and SS
  accumulators over the `split` digits, and rejects both a kernel and a Lean recombination whose weight x * 128 becomes
  x * 129; each value of `combine` must lie in [0, p), and a recombination without its last reduction must leave that
  range; `ci/compare_wheel_elimination.sh` compares `WheelElimination.solve` of `LinearAlgebra/WheelElimination.lean`
  over the wheel and over the common meadow of the rationals with `solve` and `meadow_solve` of gororoba-quantum's
  `wheel_algebra.py` on 19076 systems of sizes 1 to 4, and rejects a wheel whose reciprocal of zero is bottom, a
  meadow with `0^-1 = 0` and a loop whose elimination passes start one row late.
  `ci/compare_structurable.sh` compares `vTensorCoeff`, `intTensorDefect`, `structurableV` and `structurableDefect`
  of `CayleyDickson/StructurableTensor.lean` with `TensorAlgebra::v_coefficient`, `structurable_v_operator`
  and `TensorAlgebra::structurable_defect` of gororoba-open's `crates/gororoba_structurable` on 220 seeded
  `v_coefficient` triples across all 10 magic-square pairs and `(4, 0)`, four 16-coordinate `structurable_v_operator`
  outputs, 20 `(3, 3)` 5-tuple defects that the Rust side forms from `v_coefficient`, the sedenion witnesses
  `[0, 1, 0, 2, 12]` and `[0, 1, 2, 4, 8]`, and the first failing `(4, 0)` tuple (`FIRST_FAIL`), which
  `TensorAlgebra::structurable_defect` returns and a scan over `vCoeff` finds in Lean, and rejects a negated `V`-operator output and a shifted defect coordinate.
  `ci/compare_twist_phase.sh` compares `probeVec`, `probZero`, `probPlus`, `probMinus`, `twMul`, `idPureTwist`,
  `negIdPureTwist`, `q1Twist`, `q3Twist` and `qindTwist` of `CayleyDickson/TwistPhaseReadout.lean` with
  `scripts/a5_twist_phase_reference.py` of gororoba-quantum on all 31 recovered columns (961 entries per twist), five unit
  Gram traces, 32 probe intensities and column-10 contrasts across all five named twists (`I`, `-I`, `q1`, `q3`,
  `qind`), and rejects a negated probe sign and a perturbed coordinate. Each runs on demand and rejects a
  mutated reference; the table
  after this item names the provers and checkouts each one needs.
  `ci/compare_kernel_map_bins.sh` evaluates `KernelMap.binContract`,
  the hypothesis of `KernelMap.nullity_eq_alignedPairCount_of_binContract`,
  on `pathion_kernel_map.kernel_map_circuit` for every two-term operand at
  level 5, 6 or 7, and on the coset-block circuits of the wide runs.
  `ci/check_external_kernels.sh` exports the dependency closure of each
  module's headline theorems with the toolchain's `leanexport` and checks it
  with the external checkers the toolchain bundles: `con-leche --verified` and
  `con-ron --verified`, whose `--help` states proved theorems that no file
  declaring a theorem of type `False` is accepted, and `nanoda_bin`, which Lean
  4.38.0-rc2 ships without (upstream PR 16903), so there the verdict names two
  checkers and says that nanoda did not run; an export
  may declare only `propext`, `Classical.choice` and `Quot.sound`. It first
  requires each to reject `ReplayFixture.bogus`, the export check to refuse
  `AuditFixture.declaredAxiom`, and each to accept a known-good theorem, and
  runs on demand (`docs/archive/measurements/external-kernels.md`).
- The on-demand checks need these provers, read from each script's tool list (`ci/install_rocq.sh`
  makes the `rocq-9.3` switch; a Lean check runs `lake build --no-build` or `lake env` on a built
  `lean/.lake`; `agda/README.md` pins Agda 2.8.0.2 and agda-stdlib v2.4):

  | Provers | Checks (`ci/compare_*.sh` unless named) |
  |---|---|
  | Lean and Rocq | `aligned_pair_count`, `aligned_pair_forms`, `alignment`, `am_exponent`, `anf`, `assoc_phase`, `bordered_matrix`, `complexification`, `determinant`, `dot`, `estimator_rocq`, `isum`, `open_tree`, `order_three`, `parameter_tower`, `pfaffian`, `schreier`, `sedenion`, `signed_xor_gram`, `signs`, `transport` |
  | Lean | `chain_volume` (numpy and sympy), `cz_matrix`, `estimator`, `jordan_witness`, `kernel_map_bins`, `qet_closed_forms`, `structurable` (also cargo), `surreal_coefficients` (also cargo), `three_plane`, `twist_phase`, `walsh`, `wheel_elimination`, `ci/check_external_kernels.sh`; `cuda_signs` on the `cuda/` package's own toolchain and CUDA 13; `three_plane_device` on an NVIDIA device with CuPy and PyTorch under `PYTHON` |
  | Rocq | `box_kite_census`, `hilbert_cell_header`, `split_tower` (also cargo), `trigintaduonion_cariow` (also cargo), `twisted_dyadic` (also cargo), `ci/check_flocq_manifest.sh` |
  | Agda | `ci/check_agda.sh` |
  | none | `e8_conjugation` (Python against the gororoba-quantum file) |

  `GOROROBA_QUANTUM` is read by `anf`, `assoc_phase`, `box_kite_census`, `chain_volume`, `cz_matrix`, `e8_conjugation`,
  `estimator`, `hilbert_cell_header`, `jordan_witness`, `kernel_map_bins`, `qet_closed_forms`, `signed_xor_gram`, `signs`,
  `three_plane`, `three_plane_device`, `twist_phase`, `walsh` and `wheel_elimination`; `GOROROBA_OPEN` by `split_tower`,
  `structurable`, `surreal_coefficients`, `trigintaduonion_cariow` and `twisted_dyadic`.
- A new result, a statement that the README or a record cites, is placed
  on two axes, checked in this order; a helper lemma goes where its result
  is.
  - Pinned bytes. A source that a retained record cites by sha256 keeps its
    bytes and its tree ("Rocq sources", which holds the one exception, a move
    of the Lean toolchain).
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
- The claims ledger, `ci/claims/ledger.tsv` with `ledger_resolved.tsv` beside it, places each stated mathematical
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
