# gororoba-math agent guide

This repository is public. It holds the workspace's machine-checked
mathematics: Lean 4 under `lean/` and Rocq under `rocq/`, with `ci/check.sh`
and `ci/check_rocq.sh` as the admission gate, and an on-demand Agda cross-check
under `agda/`.
The workspace guide (`workspace/AGENTS.md` in gororoba-infrastructure, linked
as `AGENTS.md` in the directory above this checkout) holds the rules every
gororoba repository shares; this file governs where the two differ.

## Layout

[`docs/layout.md`](docs/layout.md#layout) gives each directory's contents, logical root, inventory, gate and generator, and a citation of this heading resolves there. Read it before any of these:

- adding, moving or regenerating a source;
- running an on-demand check, or replaying a retained bundle;
- adding or editing a file under `ci/`, `agda/`, `cuda/`, `rocq/quantum/`,
  `rocq/analysis/`, `rocq/delegation/`, `rocq/k2-instances/` or
  `rocq/iso-lift-columns/`;
- editing a `kernel-assumptions.txt`, a file of `lean/audit/`,
  `lean/AxiomAudit.lean`, or either fixture below;
- writing a `trap` in a shell script anywhere.

These rules bind every edit, read or not; where the wording differs, the file's decides:

- Put a new Lean module in the directory of its subject, declare its results
  in that subject's namespace, and add it to `lean/GororobaMath.lean` in the
  same commit.
- Import neither `lean/ReplayFixture.lean` nor `lean/AuditFixture.lean` from a
  library module, and repair neither. The first is a declaration of type
  `False` under `debug.skipKernelTC` that the build and the axiom audit
  accept and the kernel replay rejects; the second holds the unproved
  statements the axiom audit rejects.
- Change a rendered source through its generator, in the same commit:
  the modules of `rocq/k2-instances/` and `rocq/iso-lift-columns/`, the
  rendered sources of `rocq/delegation/`, and those of `rocq/quantum/` that
  `ci/quantum-sources/` renders.
- The admission gate compiles none of `agda/`, `cuda/`, `rocq/analysis/`,
  `rocq/k2-instances/` and `rocq/iso-lift-columns/`, so a green pull request
  leaves their proofs unchecked. The last two have weekly workflows; the
  `k2-instances` workflow runs twice a week, and its Sunday run re-checks
  with the checker's own reduction. In
  `rocq/analysis/` the pull-request scan, a textual one, rejects an
  `Admitted`, a declared assumption, a kernel check switched off and a
  source `modules.order` omits. A proof that fails to compile or that the
  kernel rejects, an axiom an import brings and a wrong ledger line pass
  it, and only `ci/check_rocq_analysis.sh`, run by hand, catches those.

## Statements and proofs

Read [`docs/statements-and-proofs.md`](docs/statements-and-proofs.md#statements-and-proofs) before writing, placing, classifying or citing a statement, proof, claim or headline result, before adding or editing a definition that mirrors code in another repository or a CUDA kernel, and before editing `lean/lakefile.toml` or a results table of `README.md`.

## Proof hygiene

- Write each `simp` that is not the last tactic of its goal as the
  `simp only [...]` that `simp?` prints, so a change of Mathlib's simp set
  cannot move the proof, and build the result with `--wfail`: `simp?` can
  omit a simproc (`↓reduceIte`, one of 145 calls pinned on 2026-11-26).
- Set no option for a whole file. Scope a raised `maxHeartbeats` to one
  declaration with `set_option ... in` and state its measured count there.
- Use `decide +kernel` only on a finite table whose docstring states its
  size and measured cost (`PfaffianSchurBlock.sedSign_eq_sign`: 210 goals,
  0.54 s). A larger evaluation is a Rocq certificate under the evidence axis of
  `docs/statements-and-proofs.md`: a Pfaffian memo table check passed a 16 GiB cap before it reached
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
- Replay named modules by hand with `lake env lean --run ../ci/replay_modules.lean MODULE...`
  from `lean/`, the driver of the gate ("Statements and proofs"), and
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
  axiom a tree rests on changes that tree's ledger in the same commit. The
  ledgers of `rocq/k2-instances`, `rocq/iso-lift-columns` and `rocq/analysis`
  are compared by those trees' own checks ("Layout").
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
  successor file. One exception: a move of the Lean toolchain may edit the
  proof steps of a cited Lean source in place, never a statement, and the
  pull request lists the files (owner, 2026-12-23); the cited bytes stay at
  the commit that the record names.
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
trust, tactic, performance, version and library references for Lean 4.38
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
the workspace guide ("Reviews and merges").

[`docs/landing.md`](docs/landing.md#landing) holds the tiers of the gate, what each tier leaves to a later run and for how long, and the dispatch and status commands, and a citation of this heading resolves there. Read it before any of these:

- landing or merging a pull request, or working on one from a fork;
- adding a `vm_compute` certificate, or changing `ci/`, a workflow, a
  toolchain file or a `_RocqProject`;
- running or dispatching a gate, posting a gate status, or handling a red
  `main`;
- citing a proof by commit, or stating that a commit is fully gated.

These rules bind every landing, read or not; where the wording differs, the file's decides:

- No hosted run holds a merge (owner, 2027-01-01). On the head merged with
  `main`, the compute workstation or a cloud machine that is stopped or deleted
  after the run passes the checks of the changed paths: `lake build --wfail`
  for Lean, `sh ci/check_rocq.sh --changed` for Rocq, and
  `sh ci/check.sh --quick` with `ci/check_us_spelling.py` for every change.
- A nightly run that failed because GitHub started no job says nothing about
  `main`; `ci/main_gate.sh` counts it as red, and its exit 1 holds no merge. The `lean` workflow compiles `main` each night.
- A green `quick` is not a full gate. The full Lean gate, `sh ci/check.sh`,
  runs on the compute workstation on demand or by manual dispatch of the
  `lean` workflow, and no scheduled run produces its verdict. The full Rocq
  gate, `sh ci/check_rocq.sh`, runs nightly on `main` and on manual dispatch;
  only the nightly run, or a dispatch with `-f kernel=pure`, re-checks with
  the checker's own reduction.
- A commit of `main` is fully gated when its newest Lean verdict (a
  `lean-full-gate` status or a dispatched `lean` run) and its `rocq` run are
  green; a record that cites a proof by commit and digest names such a commit.
  No push starts a `rocq` run, so name the commit of a green nightly run, or
  dispatch `rocq.yml` on `main` for the newest one.

`docs/landing.md` holds the table of checks that run after a
merge, with the longest time a failure of each class stays on `main`. Its
K2 bound:

| Failure | Caught by | Stays on `main` at most |
|---|---|---|
| a K2 `vm_compute` certificate that only the pure kernel rejects | the Sunday `k2-instances` run | 7 days |

## Text

Checked-in text is emoji-free UTF-8 American English. Lean sources use the
Unicode notation of Mathlib, and Markdown, shell and Rocq text may use Greek
letters, mathematical symbols, arrows, box drawing and accented names. Bytes
a tool decodes as ASCII stay ASCII: `ci/quantum-sources/make_span_mutants.py`
reads its Rocq source with `encoding="ascii"`, and
`ci/quantum-sources/cd_sign_rocq_ast.py` and `ci/kernel_replay_evidence.py`
reject non-ASCII identifiers.
