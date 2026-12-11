# Record: square-zero and idempotent counts of A_2, A_3 and A_4 over finite fields

Finite check of the counts of the row A5-662 of gororoba-quantum (`ci/claims/ledger.tsv` of this repository cites it as
`ledger.tsv:641#A5-662`, placement lean, status owed). The row states, for every odd prime p and n >= 2, that A_n over
F_p holds p^(2^n - 2) elements with x * x = 0 and p^(2^n - 2) + p^(2^(n-1) - 1) idempotents other than 0 and 1. The same
expressions in q over F_9 and F_25 are a conjecture of the record of pull request 154 and of the sprint prediction, not
of the row. This record extends the A_2 enumeration of `docs/archive/reviews/iterated-squares-associator-indices/`
(pull request 154) to A_3 and A_4. The record is a computation on the listed cases and proves nothing about other q or n;
the Lean statement stays owed and the ledger row is unchanged.

## Method

`square_zero_idempotent_counts.py` builds the product of the Cayley-Dickson doubling (a, b)(c, d) = (ac - d* b,
da + b c*) over the integers, collects x * x into a quadratic map with one monomial list per output index, and
enumerates every element of F_q^(2^n) in chunks with numpy. For q = 9 and 25 the field is F_p[t] / (t^2 - r) and an
element carries two coordinate arrays. The count compares both numbers with the closed forms. No norm identity enters
the count.

Controls of `--self-test`:

- the square form equals the recursive doubling on 100 seeded integer vectors with entries in -9 .. 9 at each of the
  dimensions 2, 4, 8 and 16;
- the left-alternative identity (x * x) * y = x * (x * y) holds on 50 seeded pairs with entries in -3 .. 3 at dimension 8
  and fails on some at dimension 16. The probe samples one identity and does not fix the sign convention of the table;
  x * x is the same under the reversed product, so no count depends on the convention;
- A_2 over F_3 reads (9, 12) and over F_9 (81, 90);
- A_1 over F_3 reads (1, 0) against the closed form (1, 2), so the comparison can fail; A_1 over F_5 reads (1, 4)
  against (1, 2). The closed forms are stated for n >= 2;
- two mutants of the square form, a flipped sign of output 1 and a dropped monomial of output 0, change the counts at
  q = 3 and q = 9. The flip changes the idempotent count only; the dropped monomial changes the square-zero count;
- the index ranges of A_3 over F_5 sum to its whole count, and a range outside 0 .. q^(2^n), a field other than an odd
  prime, 9 or 25, and a q that overflows int32 each raise;
- `check_results` fixes the inventory (25 rows over 17 (n, q) pairs), requires the fields and a source and platform on
  each row, recomputes the closed forms from n and q, and rejects each of nine mutated copies of `results.json`;
  `compare_with_retained` rejects a changed retained count; `--out` refuses an existing path.

The default run also compares each fresh count with the retained rows of the same (n, q).

## Results

`results.json` holds 25 rows. Every row matches both closed forms; no case differs.

| Algebra | Field | Elements | Where | Seconds |
|---|---|---|---|---|
| A_2 | F_3, F_5, F_7, F_9, F_11, F_13, F_25 | up to 390,625 | host processor | at most 0.08 each |
| A_3 | F_3, F_5, F_7 | up to 5,764,801 | host processor, Kaggle processor | 0.002 to 1.6 |
| A_3 | F_9 | 43,046,721 | host processor | 15.49 |
| A_3 | F_11 | 214,358,881 | host processor, Kaggle processor | 16.1, 53.9 |
| A_3 | F_13 | 815,730,721 | host processor, Kaggle processor | 55.5, 205.7 |
| A_3 | F_17 | 6,975,757,441 | host in six concurrent index ranges, Kaggle Tesla T4 | 238.2 to 240.7 per range, 33.4 |
| A_3 | F_19 | 16,983,563,041 | Kaggle Tesla T4 | 80.9 |
| A_3 | F_23 | 78,310,985,281 | Kaggle Tesla T4 | 372.8 |
| A_4 | F_3 | 43,046,721 | host processor, Kaggle processor, Kaggle Tesla T4 | 6.43, 23.9, 0.811 |

The default run of the script (`python3 square_zero_idempotent_counts.py`) replays the A_2 cases and A_3 over F_3, F_5,
F_7 and F_9 in about 10 s on one core , checks `results.json` against the closed forms and compares each fresh count with the retained rows. The larger cases are retained
as rows. The replay of A_3 over F_9 by the retained script took 6 to 8 s, against 15.49 s for the sprint script `f9.py`; the
counts agree.

## Provenance

- The first prediction record, written 2026-12-11T00:49:05Z before any count ran, covers the prime-field cases: A_2 at
  p = 3, 5, 7, 11, 13; A_3 at p = 3, 5, 7, 11, 13 on the host processor; A_4 at p = 3 on the host, a Kaggle processor and
  a Kaggle GPU; A_3 at p = 17, 19, 23 on a Kaggle GPU within a time budget. Its inputs, controls and falsifier (one case
  whose count differs from a closed form) were stated there. It lists the Kaggle processor for A_4 over F_3 only: the
  Kaggle processor rows of A_3 over F_3, F_5, F_7 and F_11 and the replay of A_3 over F_13 came after it.
- The F_9 and F_25 cases (A_2 over F_9 and F_25, A_3 over F_9) ran under their own record, written 2026-12-11T00:51:27Z
  (`predict.json`), with the script `f9.py`.
- The host replay of A_3 over F_17 in six index ranges (`cd_part.py`) came after the first record and has no prediction
  of its own. The six ranges started within 4 ms of each other (2026-12-11T00:50:30Z) and ended about 240 s later, so they
  ran as six concurrent processes; the row of `results.json` takes the longest range as its seconds. The index-range
  mechanism was checked on A_3 over F_7 in three ranges, whose counts sum to the whole.
- The first Kaggle GPU kernel ran with a 400 s budget shared by four cases and skipped A_3 over F_23; a second kernel with
  a 460 s budget ran it, and a second processor kernel (460 s budget) replayed A_3 over F_13. The first record covers the
  F_23 formula and its GPU platform; the budgets differ, and the F_13 replay on a Kaggle processor is an added platform.
- The host rows of A_2 and A_3 up to F_13 and of A_4 over F_3 (`a.json`, `b.json`, finished 00:49:29Z and 00:50:01Z)
  ended before `cd_count.py` gained its index-range arguments (00:50:29Z). They ran the earlier text, which
  `cd_count.pushed.py` preserves (copied 26 ms before the edit); the equality of the run text with that copy is read from
  file times, not from a hash taken at run time. `cd_count.py` below is the text after the edit, which `cd_part.py`
  used.
- The Kaggle kernels were private script kernels (no internet, no dataset) pushed with the `kaggle` command line directly;
  the launcher and the session ledger of gororoba-quantum were bypassed. The Kaggle processor model is not recorded in
  the retained logs; the GPU is a Tesla T4 under torch; the logs show Python 3.13.
- The host runs used numpy, one process per case except the six concurrent F_17 ranges; the interpreter and numpy versions of
  those runs were not recorded.
- The sprint scripts are not retained as files. The counting script retained here is a rewrite that folds `f9.py` into
  the index arithmetic, adds the controls and drops the torch backend; the T4 rows come from the kernel text, which keeps
  the torch path. Source digests (sha256):

| File | sha256 |
|---|---|
| `cd_count.py` (host, after the index-range edit) | 71c63754ad5084c7e03ef7525ab04f23555b3a7ec305a2a5afc01a548e2b830d |
| `cd_count.pushed.py` (Kaggle pushes; host text before the edit) | 4d54874fe3d6332b8b5ab816dd6393e78ad1d62e499a02fb6b21c7521e139503 |
| `cd_part.py` | 79f25ab2bd942dfc2b9e42f3bdd558913594e65153ca8143eb7abcc3c404c9ba |
| first prediction record | 735590489911f7013e2f813692976139ba12305aa0a48d47950b154ad0e08a7a |
| kernel, Kaggle processor | 237f86d8cff9d120d937a5f18a9d6b91a2daa80d252e227cf241126dcff252d3 |
| kernel, Kaggle GPU | 3135836987037ea305aa6e953c17c201693c9f72755dd4c780ecb072d0dcae71 |
| kernel, GPU, A_3 over F_23 | cccc5d90642569846cb7c9a9a4688ade56d979f0b7c886dca26339998935d7cf |
| kernel, processor, A_3 over F_13 | 5de15af0f42f2adab02d87f70c789d14950427932f767162672bc712ad26ac32 |
| `f9.py` | 2ca6dd45a1f06eaddb53ed4c5cf6229570ba2b583312245671d2b0d0cac2ef76 |
| `predict.json` (F_9, F_25) | 824dfe69233f28127ab40b127bed6fe00db0ef2a45e569a4b473d2a904d4fb80 |

## Scope and residual gap

- Odd q only; q = 3, 5, 7, 9, 11, 13, 25 at n = 2, q up to 23 at n = 3, q = 3 at n = 4. The counts at n = 4 over
  F_5 and at n = 3 over F_25 were not run.
- The finite check supports the closed forms on these cases and is silent on every other q and n. The proof owed in Lean
  runs through A5-661 and the point counts of the diagonal quadrics N(v) = 0 and N(v) = -1/4 in 2^n - 1 variables.
- The seconds are wall-clock readings of single runs on shared platforms; they give orders of magnitude and carry no
  benchmark claim.
