# Nullity-twelve selected chart: review record

The review covers NullityTwelveSelectedChart.v and
RationalMatrixEquationChecker.v under rocq/open/checkpoints/schur-geometry
and their registrations at 9a295b45 against main 03b69c6f0. The chart is
salvaged from an archived gororoba-open branch, where it failed at line
697; adding StdlibRealFieldAdapter to its Require Import repairs it, with
chart_real_kernel_complete unchanged. Readers: agy gemini-4-neon-low and
opencode subq-savant-1.4-free on one brief, each read-only, at tier T3
(review_tier.py); the owner's reviewer ruling of 2026-12-19 for this
session (agy Neon low, Savant, the Advisor, no Codex) answers the offer
of further readers, and the Advisor read last. The hosted Codex round is
skipped: Codex usage is exhausted until 2026-12-21. Both readers find no
blocker. A diff against the archived commit 91d9ea7a of gororoba-open
shows two hunks in the chart (the first comment; the added import with
its one-line comment) and no change in the checker.

## Findings and disposition

- chart_basis and chart_basis_inverse are proved mutual inverses, and no
  theorem ties chart_basis to chart_complement and chart_kernel (agy;
  savant 1 and 4). Boundary: no headline theorem uses chart_basis.
  chart_actual_center_matrix binds chart_center to the sparse tower
  matrix, so the rank, residual and completeness theorems hold for the
  real center whatever generator produced the witness tables, whose source
  is lost.
- The coordinate theorem is conditional, and no direct-sum decomposition
  is stated (savant 2). Noted: the completeness theorems over Q and R
  carry the kernel statement.
- The first comment omits the index and sign convention (savant 3). Noted.
- The kernel dimension twelve of e_1 + e_18 at level five is already
  proved in rocq/quantum (CdTowerTwoTermNullity.v over the integers,
  CdTowerE1E18Kernel.v over every commutative ring with 2 invertible)
  (savant 5). Boundary: rocq/open cannot import rocq/quantum; the chart
  adds the explicit frame, decoder and pivot over Q and the bridge to the
  reals.
- Measured by the author on Rocq 9.3.0: both files compile, the three
  rational theorems are closed under the global context, the two real
  theorems rest on four classical axioms listed in kernel-assumptions.txt,
  and make -o all check-schur-geometry exits 0. Hosted rocq-changed passes.
