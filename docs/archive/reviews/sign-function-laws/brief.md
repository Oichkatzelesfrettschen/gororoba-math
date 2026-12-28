# Review brief: laws of the Cayley-Dickson sign function

Read-only review. Change no file. Material: the worktree (the reviewed worktree), `git diff origin/main...HEAD`. The Lean files build without
warnings and their axioms are in the allow list, so spend the read on what the statements say. For each claim give a verdict (confirmed,
falsified, unverified) with file and line, attack it with its falsifier, then list defects by consequence.

1. `SignTable.IsSignTable` says e_0 is a two-sided unit, e_i^2 = -1 and s(i, j) = -s(j, i) for distinct imaginary indices, with values
   in the ring; associativity is not assumed. Falsifier: a hypothesis that is stronger, or one that no table with n >= 1 meets.
2. The nilpotent statements cover every left power and every right power, over every field, characteristic 2 included.
   Falsifier: a characteristic or a bracketing the statement leaves out while a docstring claims it.
3. `SignTableCounts`: two tables of one size have equal squares, and the two counts follow over a finite field with 2 nonzero and
   n >= 2. Falsifier: a hypothesis on the table that the count needs and the statement hides.
4. `PythonSign` transcribes this Python loop faithfully, and proves it equal to the tower sign for i, j < 2^k at every k:

       56:def cd_sign(dim: int, p: int, q: int) -> int:
       57-    """Sign of e_p * e_q within a 2^k-dimensional Cayley-Dickson algebra."""
       58-    _dimension(dim)
       59-    p = _index(dim, p)
       60-    q = _index(dim, q)
       61-    sign = 1
       62-    half = dim >> 1
       63-    while half > 0:
       64-        p_hi = p >= half
       65-        q_hi = q >= half
       66-        if not p_hi and not q_hi:
       67-            pass
       68-        elif not p_hi and q_hi:
       69-            qh = q - half
       70-            q = p
       71-            p = qh
       72-        elif p_hi and not q_hi:
       73-            p -= half
       74-            if q != 0:
       75-                sign = -sign
       76-        else:
       77-            qh = q - half
       78-            ph = p - half
       79-            if qh == 0:
       80-                return -sign
       81-            p = qh
       82-            q = ph
       83-        half >>= 1
       84-    return sign
       85-
       86-
       87-def cd_multiply(dim: int, a: Sequence[float], b: Sequence[float]) -> list[float]:
       88-    """Binary64 product, with exactly dim coordinates per operand.
       89-
       90-    For finite normal intermediates, coordinate r has absolute forward error
       91-    bounded by gamma_(2*dim) sum_p |a[p] b[p XOR r]|, with
       92-    gamma_k=k*u/(1-k*u), u=2**-53 and k*u<1. Overflow, underflow and nonfinite
       93-    arithmetic fall outside that bound. Use cd_multiply_exact for certificates.
       94-    """
       95-    _dimension(dim)
       96-    _length(dim, a, "left operand")
       97-    _length(dim, b, "right operand")
       98-    out = [0.0] * dim
       99-    for p in range(dim):
       100-        ap = a[p]
       101-        if ap == 0.0:

   Falsifier: an input below 2^k where the transcription and the loop differ, or a recursion on fuel that stops early.
5. `SignParity`: `signTerm` summed over the bits is the sign, and the number of negative signs on (o + H) x (c + H) is even for every
   xor-closed H with more than two elements. Falsifier: an o, c or H the statement excludes, or a vacuous hypothesis.
6. `SplitRankRule`: with z = p + I q and z' = p - I q, nullity(p, q) + rank C_z + rank C_z' + 2[z not in im C_z'] + 2[z' not in im C_z]
   = 2^(k+1) for all pure p, q. Falsifier: swapped blocks in a border term, a definition of C_z that differs from the docstring, or
   a case (z = 0, z null, z = z') where the identity fails.
7. The rows A5-765, A5-767 and A5-770 of ci/claims/ledger.tsv claim no more than the cited declarations. Falsifier: a clause of a note without a
   theorem.
8. The docstrings and docs/literature-crosswalk.md claim no more than the theorems and the cited sources. Falsifier: a wider sentence.
