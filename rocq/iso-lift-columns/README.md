# Columns 2 to 17 of the Iso -> N- lift over Q(i)

The 16 Rocq modules of this directory certify, for the header-frame Pfaffians H_2 to H_17 of the induced slice map
of the fiber Iso to N-, the exact ideal membership

    M den dW^2 dN^2 (H_j - sum_k Lm[k, j] PF_(sel k))  in  J0 + (v u0 - 1) + m I_W   in Z[i][s1..s9, v],

one module a column (`iso_lift_column_j`). Each module also states the evaluation identity in every commutative
ring with a square root of -1 in which v u0 = 1 (`iso_lift_column_j_local`, through `localize` of
`rocq/quantum/QiLocalization.v`), an instance over F_5 that shows the condition holds in a ring with 1 <> 0
(`iso_lift_column_j_mod5`), and the rejection of the target with one entry of the column negated. The local ring
Q(i)[s]_(s), the division by the cleared factor and the membership in J0 + m I_W there are prose and are no Rocq
statements. `rocq/quantum/IsoLiftData.v` holds the data the columns share (the Schur forms W and N_H, the axis unit
u0, the germ generators, the 1139 generators) and `rocq/quantum/IsoLiftColumn1.v` is column 1, which the admission
gate compiles and checks. `IsoLiftColumns.order` lists the modules of this directory; they compile under the empty
logical root beside `rocq/quantum` (`-Q . "" -Q ../quantum ""`) and depend on no other module here.

`ci/quantum-sources/iso_lift_columns.py` renders every source here, through the column render of
`ci/quantum-sources/iso_qi_column.py`, from the certificate directory
`docs/evidence/a5-exceptional-fibers/working/runs/iso-lift-column-certificate` of gororoba-quantum. The generator
pins the 17 column files, `unit.txt`, `check_column.py`, `map-im-qi.sing` and `induced-im.json` by sha256 and
checks each identity and its mutant over Q(i) before it renders. A source changes through the generator: `--write`
renders the directory and `--check` compares it.

`ci/check_iso_lift_columns.sh` is the gate of this directory and the `iso-lift-columns` workflow runs it each Wednesday,
each Sunday with the checker's own reduction, and on dispatch; each hosted run checks out the gororoba-quantum commit the
workflow names and fails without the drift verdict of the script. The admission gate `ci/check_rocq.sh` compiles
and checks none of these modules (it holds their inventory, and the changed tier scans a changed one for declared
assumptions). The script checks one module per process (`rocq check -norec`) and compares the axioms of the
context summaries with `kernel-assumptions.txt`. Its 26 lines are fields of Stdlib and Corelib modules that
`-norec` lists because it admits what a module imports; they equal the lines of
`rocq/k2-instances/kernel-assumptions.txt`.

Measured on 2026-12-04 (Rocq 9.3.0, a 32-thread x86-64 host that other jobs shared):

- Render of the 16 modules and the order file: 8.5 s, 93 MB; the sources take 9.6 MB.
- Compile, one module: 19.5 to 40.5 s and 1.33 to 2.00 GB; the objects take 129 MB with the sources.
- `rocq check -norec`, column 16, the largest: 18.4 s and 1.34 GB with the bytecode machine, 147 s and 3.0 GB
  with the checker's own reduction.
- `rocq/quantum/IsoLiftData.v`: 5.2 s and 1.04 GB; `IsoLiftColumn1.v`: 20.6 s and 1.36 GB.

Measured on 2026-12-05, the first hosted run (dispatch on main at 6e1b6647b, ubuntu-26.04 runner, `ROCQ_JOBS=2`,
bytecode machine): the job takes 16 min 20 s and the gate step 13 min 29 s, of which the compile of the 16 modules
takes 6 min 36 s with the rejection of a changed copy, the kernel checks 6 min 10 s with the comparison of the axioms
against the ledger, and the drift step 29 s.

The Wednesday run uses the bytecode machine; the Sunday run and
`gh workflow run iso-lift-columns.yml -f kernel=pure` use the checker's own reduction.
