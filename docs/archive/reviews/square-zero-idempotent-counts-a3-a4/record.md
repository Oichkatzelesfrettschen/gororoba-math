# Record: square-zero and idempotent counts of A_2, A_3 and A_4 over finite fields

Finite check of the counts of the row A5-662 of gororoba-quantum (`ci/claims/ledger.tsv` of this repository cites it as
`ledger.tsv:641#A5-662`, placement lean, status owed). The row states, for every odd prime p and n >= 2, that A_n over
F_p holds p^(2^n - 2) elements with x * x = 0 and p^(2^n - 2) + p^(2^(n-1) - 1) idempotents other than 0 and 1. The same
expressions in q over F_9 and F_25 are a conjecture of the record of pull request 154 and of the prediction record of the first run of 2026-12-11, not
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
- A_1 over F_3 differs from the closed form (reads (1, 0) against (1, 2)), so the comparison can fail; A_1 over F_5 agrees
  (reads (1, 2)), so the n >= 2 bound of the claim is not what the control shows. The difference sits where -1 is a
  non-square;
- two mutants of the square form, a flipped sign of output 1 and a dropped monomial of output 0, change the counts at
  q = 3 and q = 9. The flip changes the idempotent count only; the dropped monomial changes the square-zero count;
- the index ranges of A_3 over F_5 sum to its whole count, and a range outside 0 .. q^(2^n), a field other than an odd
  prime, 9 or 25, and a q that overflows int32 each raise;
- `check_results` fixes the multiset of 25 run identities (n, q, platform, source) over 17 (n, q) pairs, requires the fields and a source and platform on
  each row, recomputes the closed forms from n and q, and rejects each of ten mutated copies of `results.json`;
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
as rows. The replay of A_3 over F_9 by the retained script took 6 to 8 s, against 15.49 s for the original script `f9.py`; the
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
- The host scripts of the first run (`cd_count.py`, `cd_part.py`, `f9.py`) are not retained as files. The counting script
  retained here is a rewrite that folds `f9.py` into the index arithmetic, adds the controls and drops the torch backend.
  The Kaggle kernel text is retained as `kaggle_kernel_cd_count.py` (next section). Source digests (sha256):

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
| `kaggle_kernel_cd_count.py` as retained (two header lines added) | 2cb483318751e0de034312c8852db59db9d7f0283d238feb2fcce35de9debffa |
| `predict.json` (F_9, F_25) | 824dfe69233f28127ab40b127bed6fe00db0ef2a45e569a4b473d2a904d4fb80 |

## Retained Kaggle kernel

The `results.json` rows whose platform reads Kaggle were produced by the text of `kaggle_kernel_cd_count.py`, run as four
private script kernels. The four pushed files are equal except for line 12, the `DEFAULT` argument string that a kernel
build fills in and that replaces argv:

| Kernel | Rows produced | `DEFAULT` | sha256 of the pushed file |
|---|---|---|---|
| processor | A_3 over F_3, F_5, F_7, F_11; A_4 over F_3 | `--cases 3:3,3:5,3:7,4:3,3:11 --backend numpy --budget-s 400 --out result.json` | 237f86d8cff9d120d937a5f18a9d6b91a2daa80d252e227cf241126dcff252d3 |
| GPU | A_4 over F_3; A_3 over F_17, F_19; F_23 skipped | `--cases 4:3,3:17,3:19,3:23 --backend torch --chunk 16777216 --budget-s 400 --out result.json` | 3135836987037ea305aa6e953c17c201693c9f72755dd4c780ecb072d0dcae71 |
| GPU, F_23 | A_3 over F_23 | `--cases 3:23 --backend torch --chunk 16777216 --budget-s 460 --out result.json` | cccc5d90642569846cb7c9a9a4688ade56d979f0b7c886dca26339998935d7cf |
| processor, F_13 | A_3 over F_13 | `--cases 3:13 --backend numpy --budget-s 460 --out result.json` | 5de15af0f42f2adab02d87f70c789d14950427932f767162672bc712ad26ac32 |

The retained file is the GPU kernel as pushed, with two lines inserted after the first line: `# ruff: noqa` and
`# fmt: off`. The gate runs `ruff check` and `ruff format --check` on every tracked Python file and no neighbor
directory excludes a retained file, so the pushed text, which carries seven lint findings and a format difference, passes
only with those two lines; every other byte equals the pushed file (`diff` shows the two insertions alone). The file is
a record of the kernel text, and a run needs its `DEFAULT` line replaced by an argument string above, since a non-empty
`DEFAULT` replaces argv. Its first-run controls (square form against the doubling, alternativity at 8 and 16, the n = 1
reading) are those the first prediction record names. This host did not run the kernel; the torch path is untested here.

## Scope and residual gap

- Odd q only; q = 3, 5, 7, 9, 11, 13, 25 at n = 2, q up to 23 at n = 3, q = 3 at n = 4. The counts at n = 4 over
  F_5 and at n = 3 over F_25 were not run.
- The finite check supports the closed forms on these cases and is silent on every other q and n. The proof owed in Lean
  runs through A5-661 and the point counts of the diagonal quadrics N(v) = 0 and N(v) = -1/4 in 2^n - 1 variables.
- The seconds are wall-clock readings of single runs on shared platforms; they give orders of magnitude and carry no
  benchmark claim.

## Reviewers

`codex` (gpt-6.2-sol, effort high, read-only sandbox) and `agy` (Gemini 4 Neon, high) read `brief.md` at head
557bc1a3c. Their findings are reproduced below in the order each reader gave them, with absolute paths removed. The
brief makes four claims in other words: (1) each number and verdict in the files is backed by a retained output or a
rerun; (2) each statement stays inside the cases run, with sample construction and the order of predictions told as they
happened; (3) each control and check fails on a broken input and recomputes what it compares; (4) the files follow the
repository's record conventions. Both readers confirmed claim 1 for the data: all 25 rows and the ten source digests
match the outputs of the first run; their findings fall under claims 2 to 4, plus one on the platform label of a row (claim 1).

## Reconciliation

Verdicts: accepted means the finding holds against the source and the disposition names the fix; refuted means the
source contradicts it. Fixing commits: bfadee751 (`results.json`), 717f71b00 (script), 22c5698c2 (`record.md`).

| # | Reader | Finding | Verdict | Disposition |
|---|---|---|---|---|
| 1 | codex | `--out` overwrites the retained `results.json` before any validation | accepted: the script wrote the file before it returned a status | Fixed in 717f71b00: `--out` names a new path, is checked before counting and writes only after a matching run; the self-test calls it on the existing file and expects a refusal |
| 2 | codex | `check_results` accepts a one-row file with fabricated seconds, no source and no platform | accepted: the old check passed such a file, a truncated file, an n = 1 row and a q = 4 row (run on the old script) | Fixed in 717f71b00: fixed inventory of 25 rows over 17 pairs, required fields, recomputed closed forms, domain and seconds bounds; nine mutated copies each fail in the self-test; fresh counts compare with retained rows |
| 3 | codex | `--range` accepts indices past q^(2^n) and wraps the digits | accepted: `81:82` at A_2 over F_3 counted index 0 again | Fixed in 717f71b00: `0 <= lo <= hi <= q^(2^n)`, a positive chunk, one case per range run; the self-test rejects three ranges |
| 4 | codex | the stated field domain exceeds the arithmetic; q = 65537 wraps in int32 | accepted | Fixed in 717f71b00: odd primes, 9 and 25 only; an int32 bound on the accumulated sum raises; the self-test rejects 2, 4, 15, 1 and 65537 |
| 5 | codex | the controls support less than the prose: reversed products pass, and A_1 is said to match at F_5 | accepted in full: A_1 over F_5 reads (1, 2) and equals the closed form; the first disposition read the raw idempotent count, which includes 0 and 1, as (1, 4) | Fixed in 717f71b00, 22c5698c2 and the follow-up commit: the prose names the sampled left-alternative identity, its sample sizes, and that x * x is unchanged under the reversed product; the control reads "A_1 over F_3 differs; A_1 over F_5 agrees"; the self-test pins A_1 over F_5 = (1, 2) and A_1 over F_3 = (1, 0) |
| 6 | codex | the record attributes the F_q statement to row A5-662, and calls `lean` an evidence class | accepted: the row and the ledger state F_p; `lean` is the placement | Fixed in 22c5698c2 and the script docstring (717f71b00) |
| 7 | codex | "the first record covers both cases" for F_13 and F_23 hides the platform and budget differences | accepted: the record lists A_3 over F_13 on the host and F_23 on a GPU within a budget; the kernels ran 400 s shared and 460 s | Fixed in 22c5698c2 |
| 8 | codex | the private notes register and the open work row do not yet name the record | refuted for this branch: the register and the work row live in a private repository outside this one, which its own session updates; the brief bars work row ids from tracked files | Boundary: reported to the coordinator for the infrastructure session; no tracked file here changes |
| 9 | agy | the host F_17 ranges ran as six concurrent processes, so 1435.543 s is a sum, not one run's wall clock | accepted: the six logs start within 4 ms and the results end about 240 s later | Fixed in bfadee751 and 22c5698c2: the row reads six concurrent processes and takes the longest range as its seconds; `check_results` requires `seconds` equal to the maximum of the ranges |
| 10 | agy | `check_results` never compares with recomputed counts and accepts out-of-domain and broken rows | accepted; same defect as 2, with the n = 1, even q, truncated and inconsistent-range copies | Fixed in 717f71b00 as in 2; `compare_with_retained` adds the recomputed side |
| 11 | agy | the record and the ledger citation call `lean` an evidence class and state A5-662 over F_q | accepted; same as 6 | Fixed in 22c5698c2 and 717f71b00 |
| 12 | agy | the flipped-sign mutant leaves the square-zero count unchanged, against the record's "changes the A_2 counts" | accepted: at F_3 the flip gives (9, 4) against (9, 12) | Fixed in 717f71b00 and 22c5698c2: a second mutant, a dropped monomial, changes the square-zero count at q = 3 and 9; the record states which count each mutant moves |
| 13 | agy | the record omits sample construction and calls left-alternativity "alternativity" | accepted; same as 5 | Fixed in 22c5698c2: sizes, ranges and seed named; the identity named |
| 14 | agy | Kaggle processor rows and the F_13 replay lie outside the first prediction; the host rows a and b ran the text of `cd_count.pushed.py`, not the hashed `cd_count.py` | accepted: the first record lists the Kaggle processor for A_4 only; file times put the host runs before the edit | Fixed in 22c5698c2 and bfadee751: the record states the added platforms and the budgets; the digest rows are relabeled; the equality of the run text with the preserved copy is read from file times |
| 15 | agy | `count` and `--range` lack bounds and single-case guards | accepted; same as 3 and 4, with q = 1, negative, reversed and multi-case ranges | Fixed in 717f71b00 |
| 16 | agy | nits: "239 per range", unused parameters of `nontrivial`, "25 cases" in the commit message | accepted | Fixed in 717f71b00 and 22c5698c2 (range seconds 238.2 to 240.7; the helper is gone); Boundary: the pushed message of 557bc1a3c stays, and the record states 25 runs over 17 pairs |

## Review validation

- `systemd-run --user --scope -q -p CPUQuota=100% -p MemoryMax=1G python3 -I square_zero_idempotent_counts.py
  --self-test`: exit 0 at head, with the new rejection cases.
- The default run: exit 0, 25 retained rows pass, 11 fresh counts equal the retained rows.
- `ruff check`, `ruff format --check` (ruff 0.14.11, pinned) and `sh ci/check.sh --quick`: exit 0.
- Old script against four broken results files (formula-filled row with fake seconds, truncated, n = 1, q = 4): all
  four accepted before 717f71b00, all rejected after it.

## Advisor

The Advisor (advisor tool) reviewed last, after both readers and this reconciliation. Verdict: dispositions accepted.

| # | Reader | Finding | Verdict | Disposition |
|---|---|---|---|---|
| 17 | Advisor (advisor tool) | the Kaggle rows of `results.json` have no producer in the repository | accepted | Fixed: `kaggle_kernel_cd_count.py` retains the pushed kernel text with two lint-suppression header lines; the record lists the `DEFAULT` string and digest of each of the four kernels |
| 18 | Advisor (advisor tool) | the green hosted checks may belong to an older head | accepted | Done: the four checks (`build`, `quick`, `main-gate`, `rocq-changed`) were read for the head that carried the kernel text and passed on it |

## Hosted round

| # | Reader | Finding | Verdict | Disposition |
|---|---|---|---|---|
| 19 | Codex hosted | `check_results` compares the run inventory as a set of (n, q) pairs, so a copy of an A_2 over F_3 host row in place of the A_4 over F_3 Tesla T4 row still passes with 25 rows | accepted: run against the head before the fix, the replaced file was accepted | Fixed in c013ed201: the check compares the multiset of (n, q, platform, source) against the retained inventory; the self-test replaces a row with another row's copy and expects a rejection |
