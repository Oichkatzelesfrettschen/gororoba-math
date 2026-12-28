# Z_6: line-section points of V(f_6) at A_6 and the degree-2 block ranks

Recorded 2026-12-22 and revised 2026-12-28 (UTC), both before any run of stage p0 or p1. The revision answers two
reviews of the producer. Changed: the line reads D_j for the first moved coordinate and P0a counts a direction on V(f_6)
instead of failing on it; P0e counts over all 400 points; P1b names block 18 and leaves block 9 out; P1e bounds the
whole process; P1f is new. P0d and the wording of P1c keep their content. The bands of P0b and P0c, the primes and the
line and point counts keep their first values. Status: test of derived claims, with one exploratory control (the valid
index map) whose sign convention is fixed here and kept if it fails.

Objects. The Cayley-Dickson doubling (a, b)(c, d) = (ac - conj(d) b, da + b conj(c)) gives SIGN[p][q] on 32 indices. C_z
is the 31 x 31 matrix with entry (a, b) = SIGN[a xor b][b] z_(a xor b) for a != b in 1..31 and zero diagonal. For j in
1..31 the minor D_j(z) = det(C_z without row and column j) equals (f_6(z) z_j)^2 (Pfaffian statement of gororoba-quantum
docs/evidence/stiefel-pfaffian-higher, statement 2), with deg f_6 = 14. Line section over F_p: a, b from shake_256
counters of the label a6z6/<p>/<line>; D_j(a + t b), j the least index with b_j != 0, is interpolated from t = 0..32
(degree <= 30) and divided exactly by (a_j + t b_j)^2 to h(t) = f_6(a + t b)^2. The t^28 coefficient of h is f_6(b)^2,
and the roots of h in F_p are the points. Locus sampled: the F_p points of V(f_6) in z-space, z = p + i q with w = p - i
q free. It is not the closure of the real zero-divisor set, which lies in V(f_6(z), f_6(w)). The point of a root z is
the bivector u ^ v of two random vectors of ker C_z (a 3-dimensional space when rank C_z = 28), in the 465 Plucker
coordinates p_ab, 1 <= a < b <= 31.

Inputs: p = 65521 and p = 65537 (both 1 mod 4), 14,000 lines each, N = 8192 points from the first lines at 65521, one
root per line.

P0 (producer).
- P0a (identity and degree). On every line the interpolated D_j has degree <= 30, is divisible by (a_j + t b_j)^2, the
  quotient has degree 28 exactly when D_j(b) is not 0, and every irreducible factor of it has even multiplicity (it is a
  square). Falsifier: one line that breaks any of the four. Lines with D_j(b) = 0 are counted; each has probability
  about 1/p, so a full run meets one or more with probability about 0.35.
- P0b (components). The mean number of distinct roots in F_p per line equals 1 within 0.035 (4 standard errors at 14,000
  lines) at both primes, reading V(f_6) as one absolutely irreducible component over F_p. Falsifier: a mean outside
  [0.965, 1.035] at either prime (then read the nearest integer k, or a component defined over an extension).
- P0c (monodromy). The share of lines with no root equals sum_(j=0..14) (-1)^j/j! = 0.36788 within 0.017 at both primes.
  Falsifier: a share outside that band; the histogram then points to a smaller monodromy group.
- P0d (points). At least 8192 lines at 65521 have a root; for each of the first 8192 points the exact integer rank of
  C_z over F_p, recomputed in Python ints with no flint, is 28 (nullity 3), and the minor D_j for the least j with z_j
  != 0 is 0. At most 5 sampled roots have another nullity (a stratum of codimension at least 1 in V(f_6) is hit with
  probability O(1/p) per root); those are excluded and counted. Falsifier: more than 5, or any root whose D_j is not 0.
- P0e (known-bad points rejected). 200 points z = a + t b at the root of the linear factor (z_1 = 0, f_6 != 0) all have
  rank 30; 200 accepted points with one coordinate raised by 1 all have rank above 28. Falsifier: two or more of the 400
  that break their statement.
- P0f (index-map control on the points). The admissible map of the 168-element index group, pi(i) = mul_alpha(i & 7) |
  (i & 24) with mul_alpha(v) = (v << 1) ^ (0b1011 if v << 1 & 8), and its sign vector s from the F_2 system SIGN[a][b]
  s[a xor b] = s[a] s[b] SIGN[pi a][pi b] (s[0] = 1, w13 convention), sends z to z' with z'_(pi k) = s_k z_k. Predicted:
  200 of 200 transported points keep rank 28. Wrong maps: the swap of index bits 0 and 3 with all signs +1, and pi with
  all signs +1 (bad signs); predicted: at least 199 of 200 transported points are rejected for each. Falsifier: one
  rejected valid point (the convention is then wrong and is recorded), or two accepted wrong points.

P1 (degree-2 ranks, blocks by character c = xor of the (a xor b) of the factors of a monomial p_ab p_cd, 3,386 columns
on average, 108,345 in all). N = 8192 points of P0d (rows), nmod_mat rank over F_p, p = 65521.
- P1a (bound). rank_c <= cols_c - pl_c, with pl_c the number of 4-subsets {a,b,c,d} of 1..31 with xor c (the Plucker
  quadrics of Gr(2, 31) are independent and each has one character). Falsifier: a rank above the bound means the points
  are not decomposable bivectors.
- P1b (orbit pairs). rank_1 = rank_2 (blocks 1 and 2 lie in one orbit of the index group, w13 RESULTS.md) and rank_17 =
  rank_18 (blocks 17 to 23 are one orbit, so block 18 is the partner of 17 and block 9 is not measured). Falsifier: a
  difference gives a counterexample witness (its first cause to test is a saturation shortfall: rank_1 at N = 6144
  against N = 8192).
- P1c (the fixed block). Block 16 is a fixed point of the index group; no equality between rank_16 and rank_17 is
  predicted, since the orbit of 16 is {16}. Ranks of 16 and 17 are recorded as measured.
- P1d (saturation). rank_1 at N = 6144 equals rank_1 at N = 8192.
- P1e (cost). One rank takes under 4 minutes with 2 threads and the process peaks under 3 GB; the record's meta entry
  holds the time of each rank and the peak, and a person reads them, since the validator leaves timing out. Falsifier:
  over 20 minutes for one rank (the block list of a later record is then shorter).
- P1f (controls on block 1). The sums of neighboring points, x_i + x_(i-1), are not decomposable, and their rank_1
  exceeds the bound of P1a. The rank_1 of 4096 points with the images of the other 4096 under the valid signed map
  equals the rank_1 of the 8192 points. A permuted bivector stays decomposable, so the images under the wrong maps of
  P0f obey the same bound: with them the rank is larger if rank_1 lies below the bound, and the wrong-map control is
  void if rank_1 meets it (finding rank_1_below_bound; the block then sees the Plucker quadrics alone, and P0f carries
  the index-map control). Falsifier: sums inside the bound, or a wrong map that keeps a rank below the bound (the
  producer refuses either record); a valid map that changes the rank is recorded as a finding.

Not tested here: any claim on rank_c at N above 8192, degree 3, the strata of S6 (the 672 nullity-44 points of S6 are
not sampled: a line meets a codimension-c stratum with probability O(p^-c)), and gororoba-open claims C-1342 and C-168
(Superseded, not cited).
