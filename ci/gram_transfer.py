"""Recompute all reachable signed transfers and the seven Gram moments.

Run python3 -B ci/gram_transfer.py. Every state, including a child of
net weight zero, contributes a separately checked row equation. The
full enumeration runs in Python. GramTransfer proves why the
local equations and potential bound suffice for convergence.
"""

import argparse
from collections import Counter
from collections.abc import Iterator
from fractions import Fraction
from functools import cache
from itertools import permutations
from math import factorial, lcm, prod
from pathlib import Path


def require(condition: bool, reason: str) -> None:
    if not condition:
        raise ValueError(reason)


def pairings(positions: tuple[int, ...]) -> Iterator[tuple[tuple[int, int], ...]]:
    if not positions:
        yield ()
        return
    for i in range(1, len(positions)):
        for rest in pairings(positions[1:i] + positions[i + 1 :]):
            yield ((positions[0], positions[i]), *rest)


def survivors(k: int) -> set[tuple[int, ...]]:
    """Evaluate the terminal sign on every bit row before using parity pruning."""
    n = 2 << k
    columns = [sum(1 << r for r in range(n) if r >> i & 1) for i in range(k + 1)]
    result = set()
    count = 0
    for matching in pairings(tuple(range(2 * k))):
        count += 1
        steps = [0] * (2 * k)
        for label, (i, j) in enumerate(matching):
            steps[i] = steps[j] = columns[label]
        vertex = columns[k]
        sign = 0
        for step in steps:
            sign ^= vertex | step
            vertex ^= step
        require(vertex == columns[k], "closure")
        if sign:
            require(sign.bit_count() * 2 == n, "nonzero terminal character")
            continue
        p = [-1] * k
        for i, j in matching:
            require(i % 2 != j % 2, "parity")
            even, odd = (i, j) if i % 2 == 0 else (j, i)
            p[odd // 2] = even // 2
        result.add(tuple(p))
    require(count == factorial(2 * k) // (2**k * factorial(k)), "incomplete matching count")
    return result


def coverage(observed: set[tuple[int, ...]], k: int) -> None:
    require(observed == set(permutations(range(k))), "missing or extra bijection")


def moment(value: Fraction, expected: str) -> None:
    require(value == Fraction(expected), "moment mismatch")


def core(perm: tuple[int, ...]) -> tuple[int, ...]:
    """Cancel neighboring isometries with a stack, then close the trace."""
    stack: list[int] = []
    for i, j in enumerate(perm):
        for x in (i, j):
            if stack and stack[-1] == x:
                stack.pop()
            else:
                stack.append(x)
    while stack and stack[0] == stack[-1]:
        stack = stack[1:-1]
    return tuple(stack.index(x) for x in stack)


def orbit(word: tuple[int, ...]) -> tuple[int, ...]:
    """Encode a chord by its directed cyclic distance to its partner."""
    if not word:
        return ()
    n = len(word)
    offsets = tuple(next(j for j in range(1, n) if word[(i + j) % n] == x) for i, x in enumerate(word))
    mirror = tuple(n - x for x in reversed(offsets))
    return min(seq[i:] + seq[:i] for seq in (offsets, mirror) for i in range(n))


def signature(word: tuple[int, ...], start: int) -> tuple[set[tuple[int, int]], int]:
    """Reduce a signed trace product modulo squares of its sign factors.

    Orient every symbolic edge toward its smaller endpoint. Reversing an
    edge costs the skew sign of its label, also valid for the identity
    label whose sign is positive. Track each skew exponent modulo two.
    """
    factors: set[tuple[int, int]] = set()
    skew = 0
    vertex = start
    for i, label in enumerate(word):
        step = 1 << label
        other = vertex ^ step
        right = vertex if i % 2 == 0 else other
        small = min(vertex, other)
        if right != small:
            skew ^= step
        factors.symmetric_difference_update({(label, small)})
        vertex = other
    require(vertex == start, "open signature")
    return factors, skew


def audit_core(perm: tuple[int, ...]) -> None:
    """Delete pairs in the opposite order and retain original label identities."""
    original = tuple(x for pair in enumerate(perm) for x in pair)
    reduced = list(original)
    start = 0
    while reduced:
        if reduced[0] == reduced[-1]:
            start ^= 1 << reduced[0]
            reduced = reduced[1:-1]
            continue
        for i in range(len(reduced) - 2, -1, -1):
            if reduced[i] == reduced[i + 1]:
                del reduced[i : i + 2]
                break
        else:
            break
    require(signature(original, 0) == signature(tuple(reduced), start), "adjacent cancellation")
    require(orbit(tuple(reduced)) == orbit(core(perm)), "core class")


def audit_orbit(word: tuple[int, ...]) -> None:
    expected = signature(word, 0)
    key = orbit(word)
    for seq in (word, word[::-1]):
        start = 0
        for i, label in enumerate(seq):
            turn = seq[i:] + seq[:i]
            require(signature(turn, start) == expected, "dihedral sign")
            require(orbit(turn) == key, "dihedral key")
            start ^= 1 << label


def equation(value: Fraction, rhs: Fraction, size: int, count: int, potential: int) -> None:
    require(abs(1 - value) <= 2 * count, "initial error")
    require(abs(value) <= 1, "trace bound")
    require(size * value == rhs, "signed row equation")
    require(2 * potential == size * count, "surviving form count")


def check_signs(raw: int, correction: int, columns: list[int]) -> None:
    """Compare every row before signs can cancel at a shared child."""
    while correction:
        bit = correction & -correction
        raw ^= columns[bit.bit_length() - 1]
        correction ^= bit
    require(raw == 0, "row sign")


def trace(chords: tuple[int, ...], records: dict[tuple[int, ...], Fraction] | None = None) -> tuple[Fraction, int]:
    """Solve by linear corrections, then replay with raw doubling signs."""
    n = len(chords)
    if not n:
        return Fraction(1), 1
    require(
        n % 2 == 0 and all(0 < x < n and x % 2 and chords[(i + x) % n] == n - x for i, x in enumerate(chords)),
        "invalid pairing",
    )
    size = 2 << (n // 2)
    labels: dict[int, int] = {}
    v = 1
    edges = []
    for i, x in enumerate(chords):
        a = labels.setdefault(min(i, (i + x) % n), 2 << len(labels))
        b = v if i % 2 == 0 else v ^ a
        edges.append((a, b, a ^ b))
        v ^= a
    require(v == 1 and len(labels) * 2 == n, "open trace")
    forms = sorted({x for edge in edges for x in edge})
    bits = {x: 1 << i for i, x in enumerate(forms)}
    masks = {x: sum(1 << r for r in range(size) if (x & r).bit_count() % 2) for x in forms}
    keep = [sum(bits[x] for x in forms if (x & r).bit_count() % 2 == 0) for r in range(size)]
    moves = [
        (a ^ b, b, bits[b], bits[a] | bits[c], masks[a] & masks[b], masks[a] & ~masks[b], masks[a] | masks[b])
        for a, b, c in edges
    ]

    columns = [masks[1 << i] for i in range(size.bit_length() - 1)]

    @cache
    def basis(state: int) -> tuple[int, ...]:
        pivots: dict[int, int] = {}
        while state:
            low = state & -state
            state ^= low
            x = forms[low.bit_length() - 1]
            while x:
                j = x.bit_length()
                if j not in pivots:
                    pivots[j] = x
                    break
                x ^= pivots[j]
        return tuple(pivots[j] for j in sorted(pivots, reverse=True))

    @cache
    def solve(state: int) -> Fraction:
        correction = raw = 0
        for ab, b, right, others, both, left, either in moves:
            if state & right:
                correction ^= ab
                raw ^= both
            elif state & others:
                correction ^= b
                raw ^= left
            else:
                raw ^= either
        check_signs(raw, correction, columns)
        grouped: Counter[int] = Counter()
        potential = 0
        for r, mask in enumerate(keep):
            child = state & mask
            potential += child.bit_count()
            grouped[child] += 1 - 2 * ((correction & r).bit_count() % 2)
        # Grouping forgets the row within a fiber. Elimination independently
        # predicts the fiber size and whether translation cancels every sign.
        pivots = basis(state)
        rank = len(pivots)
        residue = correction
        for pivot in pivots:
            residue = min(residue, residue ^ pivot)
        magnitude = 0 if residue else size >> rank
        require(len(grouped) == 1 << rank, "binary image size")
        require(all(abs(w) == magnitude for w in grouped.values()), "character fiber")
        stay = grouped.pop(state)
        require(stay == magnitude, "self-loop sign")
        require(all(len(basis(t)) < rank for t in grouped), "strict rank descent")
        if state:
            require(abs(stay) * 2 <= size, "self loop")
            value = sum((w * solve(t) for t, w in grouped.items()), Fraction()) / (size - stay)
        else:
            require(raw == 0, "terminal sign")
            value = Fraction(1)
        replay: Counter[int] = Counter()
        for r, mask in enumerate(keep):
            replay[state & mask] += 1 - 2 * ((raw >> r) & 1)
        require(
            grouped.keys() == replay.keys() - {state}
            and stay == replay[state]
            and all(replay[t] == w for t, w in grouped.items()),
            "doubling sign",
        )
        rhs = value * replay.pop(state)
        for t, w in replay.items():
            rhs += w * solve(t)
        equation(value, rhs, size, state.bit_count(), potential)
        divisor = prod((1 << j) - 1 for j in range(1, rank + 1))
        require(divisor % value.denominator == 0, "rank denominator")
        if records is not None:
            records[tuple(i for i in forms if state & bits[i])] = value
        return value

    result = solve(keep[0])
    states = solve.cache_info().currsize
    solve.cache_clear()
    basis.cache_clear()
    return result, states


def render(records: list[list[tuple[int, int, Fraction]]], values: tuple[str, ...]) -> str:
    lines = [
        "/- SPDX-License-Identifier: Apache-2.0 -/",
        "module",
        "",
        "public import Mathlib.Basic.Real.Basic",
        "public import Mathlib.Tactic.NormNum",
        "",
        "/-!",
        "# Exact aggregation of reduced paired traces",
        "",
        "The key encodes directed chord distances as hexadecimal digits, with zero",
        "for the empty word. Each hypothesis supplies one conditional orbit value.",
        "The coefficient counts its occurrences among the bijections before reduction.",
        "Generate with ci/gram_transfer.py --emit. The script checks the orbit inputs",
        "externally. Lean checks their weighted sum.",
        "-/",
        "",
        "@[expose] public section",
        "",
        "namespace GramLimit",
    ]
    for k, rows in enumerate(records):
        lines += ["", f"theorem orbitSum{k} (f : ℕ → ℝ)"]
        for j, (key, _, v) in enumerate(rows):
            lines.append(f"    (h{j} : f {key:#x} = {v.numerator} / {v.denominator})")
        lines.append("    : " + " +\n      ".join(f"{m} * f {key:#x}" for key, m, _ in rows))
        lines[-1] += " = " + values[k].replace("/", " / ") + " := by"
        for start in range(0, len(rows), 10):
            names = ", ".join(f"h{i}" for i in range(start, min(start + 10, len(rows))))
            lines.append(f"  rw [{names}]")
        lines.append("  norm_num")
    return "\n".join([*lines, "", "end GramLimit", ""])


def render_rocq(records: list[list[tuple[int, int, Fraction]]], values: tuple[str, ...]) -> str:
    lines = [
        "(** Instance bridge for GramLimit.orbitSum0 through GramLimit.orbitSum7",
        "    of lean/GororobaMath/CayleyDickson/GramOrbits.lean. Substitute the",
        "    displayed rational values for f at each hexadecimal chord key.",
        "    Read digits most significant first. The empty list encodes zero.",
        "    Each row gives distances, multiplicity, signed numerator, positive",
        "    denominator and signed value in units of the common denominator.",
        "    The equalities clear denominators. The row values remain external",
        "    transfer inputs. Generate with ci/gram_transfer.py --emit-rocq. *)",
        "",
        "From Stdlib Require Import Lists.List ZArith.BinIntDef.",
        "Require Import GramOrbitCount.",
        "Import ListNotations.",
    ]

    def z(n: int) -> str:
        return f"{n}%Z" if n >= 0 else f"(Z.opp {-n}%Z)"

    for k, rows in enumerate(records):
        scale = lcm(*(v.denominator for _, _, v in rows))
        lines += ["", f"Definition orbits{k} : list Orbit := ["]
        for key, m, v in rows:
            digits = ";".join(str(int(c, 16)) for c in f"{key:x}") if key else ""
            lines.append(f"  row [{digits}] {m} {z(v.numerator)} {z(v.denominator)} {z(int(v * scale))};")
        lines[-1] = lines[-1][:-1] + "]."
        target = Fraction(values[k])
        lines += [
            "",
            f"Theorem orbit_sum_{k} :",
            f"  accepted {z(scale)} {k} orbits{k} = true /\\",
            f"  Z.mul (weighted orbits{k}) {z(target.denominator)} = Z.mul {z(scale)} {z(target.numerator)}.",
            "Proof. split; vm_compute; reflexivity. Qed.",
        ]
    return "\n".join(lines) + "\n"


def render_triangle() -> str:
    """Export all reachable states of the six-edge crossing word."""
    records: dict[tuple[int, ...], Fraction] = {}
    value, count = trace((3,) * 6, records)
    require(count == len(records) == 50 and value == 0, "triangle state coverage")
    scale = lcm(*(x.denominator for x in records.values()))

    def key(s: tuple[int, ...]) -> str:
        return "{" + ", ".join(map(str, s)) + "}" if s else "∅"

    lines = [
        "/- SPDX-License-Identifier: Apache-2.0 -/",
        "module",
        "",
        "public import GororobaMath.CayleyDickson.GramCertificate",
        "",
        "/-!",
        "# Signed transition table for the word abcabc",
        "",
        "Generate with ci/gram_transfer.py --emit-triangle. Bit zero starts the walk.",
        "The three labels use bits one through three. Each row assigns those four bits.",
        "-/",
        "",
        "@[expose] public section",
        "",
        "open Filter Topology",
        "",
        "namespace CayleyDickson.Tower.Projection",
        "",
        "def triangle := edges false 1#4 [2, 4, 8, 2, 4, 8]",
        "",
        "def triangleRow (r : Fin 16) (a : BitVec 4) : Bool :=",
        "  (a[0] && r.val.testBit 0) ^^ (a[1] && r.val.testBit 1) ^^",
        "  (a[2] && r.val.testBit 2) ^^ (a[3] && r.val.testBit 3)",
        "",
        "def triangleStart := (triangle.flatMap fun (a,b,c) => [a,b,c]).toFinset",
        "",
        "def triangleTable : Table (BitVec 4) where",
        "  states := {" + ",\n    ".join(map(key, records)) + "}",
        f"  scale := {scale}",
        "  value s :=",
    ]
    for state, x in records.items():
        if x:
            lines.append(f"    if s = {key(state)} then {scale * x} else")
    lines += [
        "    0",
        "",
        "/-- The 50 states give 800 row checks. The initial kernel run took 11.93 seconds. -/",
        "theorem triangle_valid : accepts triangle triangleRow triangleTable = true ∧",
        "    triangleStart ∈ triangleTable.states ∧ triangleTable.value triangleStart = 0 := by",
        "  decide +kernel",
        "",
        "theorem triangle_limit : Tendsto (fun n : ℕ =>",
        "    ((averageStep triangle triangleRow)^[n] (fun _ => 1)) triangleStart) atTop (𝓝 0) := by",
        "  have h := certificate_limit triangle triangleRow triangleTable triangle_valid.1",
        "    triangleStart triangle_valid.2.1",
        "  simpa only [triangle_valid.2.2, Int.cast_zero, zero_div] using h",
        "",
        "end CayleyDickson.Tower.Projection",
    ]
    return "\n".join(lines) + "\n"


def render_rows(core_key: str | None = None, *, fifth: bool = False) -> str:
    """Export one canonical core, the two earlier cores, or the four new fifth cores."""

    def tree(entries: list[tuple[int, int]], indent: str) -> str:
        if not entries:
            return "empty"
        mid = len(entries) // 2
        state, scaled = entries[mid]
        more = indent + "  "
        left = tree(entries[:mid], more)
        right = tree(entries[mid + 1 :], more)
        return f"(branch\n{more}{left}\n{more}{state} ({scaled})%Z\n{more}{right})"

    lines = [
        "(** Generate with ci/gram_transfer.py --emit-rows or --emit-core KEY.",
        "    Keys give cyclic partner distances in GramOrbits.lean.",
        "    Each word initializes the row check of Projection.accepts in",
        "    lean/GororobaMath/CayleyDickson/GramCertificate.lean. *)",
        "",
        "From Stdlib Require Import Lists.List NArith.BinNatDef ZArith.BinIntDef.",
        "Require Import GramRows.",
        "Import ListNotations.",
        "Local Open Scope N_scope.",
        "",
    ]
    keys = [core_key] if core_key is not None else ["333333", "35353535"]
    if fifth:
        keys = ["".join(map(str, key)) for key in fifth_keys()]
        lines = [
            "(** Generate with ci/gram_transfer.py --emit-fifth-rows.",
            "    Sufficient integer checks for Projection.accepts and the initial membership",
            "    premise of Projection.certificate_limit in",
            "    lean/GororobaMath/CayleyDickson/GramCertificate.lean.",
            "    For the four new cores substitute A = BitVec 6, R = Fin 64, row = Fifth.dot,",
            "    w = Fifth.walk applied to word0 through word3 and the displayed mask trees and scales.",
            "    The initial state contains all edge forms. Each paired label",
            "    has the partner specified by the cyclic distances of its orbit.",
            "    The root fraction comes from GramOrbitSums.orbits5. *)",
            "",
            "From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool NArith.BinNatDef ZArith.BinIntDef.",
            "Require Import GramRows GramRowTables GramOrbitCount GramOrbitSums.",
            "Import ListNotations.",
            "",
            "Fixpoint fits (n : nat) (t : Tree) : bool :=",
            "  match t with",
            "  | empty => true",
            "  | branch l s _ r =>",
            "    N.eqb (N.shiftr s (N.of_nat n)) 0%N && fits n l && fits n r",
            "  end.",
            "",
            "Definition bound5 (o : Orbit) (n : nat) (w : list N) (t : Tree) (d : Z) : bool :=",
            "  let xs := distances o in",
            "  Nat.eqb (length xs) (length w) && fits n t &&",
            "  forallb (fun i => negb (Nat.eqb i (partner xs i)) &&",
            "    N.eqb (nth i w 0%N) (nth (partner xs i) w 0%N)) (seq 0 (length xs)) &&",
            "  accepts n w t d (num o) (den o).",
            "",
            "Local Open Scope N_scope.",
            "",
        ]
    instances = []
    for index, key in enumerate(keys):
        require(len(key) in range(6, 15, 2) and all(c in "3579bd" for c in key), "core key")
        chords = tuple(int(c, 16) for c in key)
        k = len(key) // 2
        names: dict[int, int] = {}
        labels = []
        for i, x in enumerate(chords):
            partner = (i + x) % len(key)
            labels.append(names.setdefault(min(i, partner), 2 << len(names)))
        require(len(names) == k and all(labels.count(a) == 2 for a in names.values()), "pairing")
        require(orbit(tuple(labels)) == chords, "canonical distances")
        lines.append(f"(** Chord key 0x{key}. *)")
        table: dict[tuple[int, ...], Fraction] = {}
        v, count = trace(chords, table)
        require(len(table) == count, "state coverage")
        scale = lcm(*(x.denominator for x in table.values()))
        entries = sorted((sum(1 << i for i in s), int(x * scale)) for s, x in table.items())
        word = "; ".join(map(str, labels))
        if fifth:
            name = f"states5_{index}"
            lines += [f"Definition {name} : Tree :=", "  " + tree(entries, "  ") + ".", ""]
            tests = "list_eq_dec Nat.eq_dec xs [" + ";".join(f"{x}%nat" for x in chords) + "]"
            instances.append((tests, f"bound5 o 64 [{word}] {name} {scale}%Z"))
            continue
        numerator = str(v.numerator) if v >= 0 else f"({v.numerator})"
        lines += [
            f"Definition states{k} : Tree :=",
            "  " + tree(entries, "  ") + ".",
            "",
            f"Theorem rows{k} : accepts {2 << k} [{word}] states{k}",
            f"    {scale}%Z {numerator}%Z {v.denominator}%Z = true.",
            "Proof. vm_compute. reflexivity. Qed.",
            "",
        ]
    if fifth:
        lines += [
            "Definition check5 (o : Orbit) : bool :=",
            "  let xs := distances o in",
            "  if list_eq_dec Nat.eq_dec xs [] then",
            "    Z.eqb (num o) (den o) && Z.ltb 0%Z (den o) else",
            "  if list_eq_dec Nat.eq_dec xs [3%nat;3%nat;3%nat;3%nat;3%nat;3%nat] then",
            "    bound5 o 16 [2;4;8;2;4;8] states3 21%Z else",
            "  if list_eq_dec Nat.eq_dec xs [3%nat;5%nat;3%nat;5%nat;3%nat;5%nat;3%nat;5%nat] then",
            "    bound5 o 32 [2;4;8;2;16;8;4;16] states4 3255%Z else",
        ]
        for tests, body in instances:
            lines += [f"  if {tests} then", f"    {body} else"]
        lines += [
            "  false.",
            "",
            "Example bad_fifth_inputs :",
            "  fits 64 (branch empty (N.shiftl 1 64) 0%Z empty) = false /\\",
            "  check5 (row [] 42 650%Z 651%Z 9750%Z) = false.",
            "Proof. split; reflexivity. Qed.",
            "",
            "Theorem fifth_rows : forallb check5 orbits5 = true.",
            "Proof. vm_compute. reflexivity. Qed.",
            "",
            "Theorem fifth_instance : forallb check5 orbits5 = true /\\",
            "  accepted 9765%Z 5 orbits5 = true /\\",
            "  Z.mul (weighted orbits5) 1953%Z = Z.mul 9765%Z 87970%Z.",
            "Proof. split. exact fifth_rows. exact orbit_sum_5. Qed.",
            "",
        ]
    return "\n".join(lines)


def render_fourth() -> str:
    """Pack the fourth core by form number, including zero-net children."""
    chords = (3, 5) * 4
    records: dict[tuple[int, ...], Fraction] = {}
    value, count = trace(chords, records)
    scale = lcm(*(x.denominator for x in records.values()))

    def scaled(v: Fraction) -> int:
        exact = v * scale
        require(exact.denominator == 1, "inexact fourth scale")
        return exact.numerator

    entries = sorted((sum(1 << a for a in s), scaled(v), len(s)) for s, v in records.items())
    root = max(entries)[0]
    labels: dict[int, int] = {}
    word = [labels.setdefault(min(i, (i + x) % len(chords)), 2 << len(labels)) for i, x in enumerate(chords)]
    size = 2 << len(labels)
    masks = [sum(1 << a for a in range(size) if (r & a).bit_count() % 2 == 0) for r in range(size)]

    def tree(lo: int, hi: int, indent: str) -> str:
        if lo == hi:
            return ".empty"
        mid = (lo + hi) // 2
        s, v, weight = entries[mid]
        pad = indent + "  "
        return f"(.node\n{pad}{tree(lo, mid, pad)}\n{pad}{s} ({v}) {weight}\n{pad}{tree(mid + 1, hi, pad)})"

    lines = [
        "/- SPDX-License-Identifier: Apache-2.0 -/",
        "module",
        "",
        "public import GororobaMath.CayleyDickson.GramMask",
        "",
        "/-!",
        "# Fourth-order transfer data for chord distances 35353535",
        "",
        "Generate with ci/gram_transfer.py --emit-fourth. Bit zero selects the starting vertex.",
        "-/",
        "",
        "@[expose] public section",
        "",
        "namespace CayleyDickson.Tower.Projection.Fourth",
        "",
        f"def word : List (BitVec {len(labels) + 1}) := {word}",
        f"def root : ℕ := {root}",
        f"def scale : ℤ := {scale}",
        f"def numerator : ℤ := {scaled(value)}",
        "",
        f"def keep (r : Fin {size}) : ℕ :=",
        "  [",
    ]
    for i in range(0, size, 4):
        lines.append("    " + ", ".join(map(str, masks[i : i + 4])) + ("," if i + 4 < size else ""))
    lines += [
        "  ][r.val]!",
        "",
        f"/-- {count} reachable states. -/",
        "def table : Mask.Tree :=",
        "  " + tree(0, count, "  "),
        "",
        "end CayleyDickson.Tower.Projection.Fourth",
        "",
    ]
    return "\n".join(lines)


def pack(fields: list[int], width: int) -> int:
    require(all(0 <= x < 1 << width for x in fields), "field overflow")
    return sum(x << (width * i) for i, x in enumerate(fields))


def fifth_keys() -> list[tuple[int, ...]]:
    observed = survivors(5)
    coverage(observed, 5)
    counts = Counter(orbit(core(p)) for p in observed)
    keys = sorted(key for key in counts if len(key) == 10)
    multiplicities = [counts[k] for k in sorted(counts, key=lambda k: (len(k), k))]
    require(multiplicities == [42, 45, 20, 5, 5, 2, 1], "fifth multiplicities")
    require(len(keys) == 4, "fifth cores")
    return keys


def render_fifth() -> str:
    """Refine by potential and the multiset of signed successor colors."""
    keys = fifth_keys()
    rows: dict[tuple[int, int], list[tuple[int, int]]] = {}
    values: dict[tuple[int, int], Fraction] = {}
    words = []
    masks = [sum(1 << x for x in range(64) if (x & r).bit_count() % 2 == 0) for r in range(64)]
    for i, key in enumerate(keys):
        records: dict[tuple[int, ...], Fraction] = {}
        value, count = trace(key, records)
        labels: dict[int, int] = {}
        word = []
        edges = []
        v = 1
        for j, delta in enumerate(key):
            label = labels.setdefault(min(j, (j + delta) % len(key)), len(labels) + 1)
            word.append(label)
            a = 1 << label
            b = v if j % 2 == 0 else v ^ a
            edges.append((1 << a, 1 << b, 1 << (a ^ b)))
            v ^= a
        root = sum({x for edge in edges for x in edge})
        words.append((word, root))
        for forms, val in records.items():
            s = sum(1 << x for x in forms)
            require(len(forms) == s.bit_count() and (i, s) not in values, "duplicate form or state")
            values[i, s] = val
            row = []
            for mask in masks:
                parity = 0
                for a, b, c in edges:
                    ra, rb = not (mask & a), not (mask & b)
                    parity ^= (ra and rb) if s & b else (ra and not rb) if s & (a | c) else (ra or rb)
                row.append((s & mask, parity))
            rows[i, s] = row
        require(values[i, root] == value and count == len(records), "fifth root")
        seen = {root}
        todo = [root]
        while todo:
            for child, _ in rows[i, todo.pop()]:
                if child not in seen:
                    seen.add(child)
                    todo.append(child)
        require(len(seen) == count, "unreachable state")
    colors = {k: k[1].bit_count() for k in rows}

    def moves(i: int, s: int) -> list[int]:
        return [2 * colors[i, u] + sign for u, sign in rows[i, s]]

    while True:
        names: dict[tuple[int, tuple[int, ...]], int] = {}
        updated = {}
        for k in sorted(rows):
            signature = colors[k], tuple(sorted(moves(*k)))
            updated[k] = names.setdefault(signature, len(names))
        if updated == colors:
            break
        colors = updated
    require(all(len(row) == 64 for row in rows.values()), "fifth raw row count")
    require(len(colors) == 2215 and len(names) == 168, "fifth partition")
    require(colors[2, words[2][1]] == colors[3, words[3][1]], "negative pair")
    scale = lcm(*(v.denominator for v in values.values()))
    blocks: dict[int, tuple[int, int, int]] = {}
    trees: list[list[tuple[int, int, int]]] = [[] for _ in words]
    for k, color in sorted(colors.items()):
        i, s = k
        codes = moves(i, s)
        order = sorted(range(64), key=codes.__getitem__)
        permutation = [order.index(r) for r in range(64)]
        v = scale * values[k]
        require(v.denominator == 1, "fifth scale")
        block = v.numerator, s.bit_count(), pack(sorted(codes), 9)
        require(blocks.setdefault(color, block) == block, "inconsistent class")
        trees[i].append((s, pack(permutation + order, 6), color))

    def chunks(n: int, pad: str) -> str:
        require(0 <= n < 1 << 768, "packed integer overflow")
        digits = [f"0x{(n >> j) & ((1 << 192) - 1):x}" for j in range(0, 768, 192)]
        return "(joinBits\n" + pad + ("\n" + pad).join(digits) + ")"

    def tree(entries: list[tuple[int, int, int]], pad: str, depth: int) -> str:
        if not entries:
            return ".empty"
        if depth == 3:
            name = f"branch{i}_{len(parts)}"
            parts.append(name)
            lines.extend([f"def {name} : Mask.Tree :=", "  " + tree(entries, "  ", depth + 1), ""])
            return name
        j = len(entries) // 2
        state, perm, color = entries[j]
        space = pad + "  "
        left = tree(entries[:j], space, depth + 1)
        right = tree(entries[j + 1 :], space, depth + 1)
        digits = chunks(perm, space + "  ")
        return f"(.node\n{space}{left}\n{space}{state}\n{space}(Int.ofNat {digits}) {color}\n{space}{right})"

    lines = [
        "/- SPDX-License-Identifier: Apache-2.0 -/",
        "module",
        "",
        "public import GororobaMath.CayleyDickson.GramQuotient",
        "",
        "/-!",
        "# Fifth-order signed row permutations",
        "",
        "Generate with ci/gram_transfer.py --emit-fifth.",
        "-/",
        "",
        "@[expose] public section",
        "",
        "namespace CayleyDickson.Tower.Projection.Fifth",
        "open CayleyDickson.Tower.Projection.Quotient",
        "",
        "def joinBits (a b c d : ℕ) := a + (b <<< 192) + (c <<< 384) + (d <<< 576)",
        "",
        f"def scale : ℤ := {scale}",
        "",
        "def keep (r : Row) : ℕ :=",
        "  [",
    ]
    lines.extend("    " + ", ".join(map(str, masks[i : i + 4])) + ("," if i < 60 else "") for i in range(0, 64, 4))
    lines += ["  ][r.val]!", "", "def blocks (i : Color) : Block :=", "  ["]
    for i in range(len(blocks)):
        v, weight, packed = blocks[i]
        lines.append(f"    ⟨{v}, {weight}, {chunks(packed, '      ')}⟩" + ("," if i + 1 < len(blocks) else ""))
    lines += ["  ][i.val]!", ""]
    parts: list[str] = []
    for i, (word, root) in enumerate(words):
        lines += [
            f"def word{i} : List (Fin 6) := {word}",
            f"def root{i} : ℕ := {root}",
            f"def table{i} : Mask.Tree :=",
            "  " + tree(trees[i], "  ", 0),
            "",
        ]
    return "\n".join(lines + ["end CayleyDickson.Tower.Projection.Fifth", ""])


def check() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", action="store_true", help="print the generated Lean file")
    parser.add_argument("--emit-rocq", action="store_true", help="print the generated Rocq file")
    parser.add_argument("--emit-triangle", action="store_true", help="print the order-three transfer")
    parser.add_argument("--emit-rows", action="store_true", help="print the Rocq transfer tables")
    parser.add_argument("--emit-core", metavar="KEY", help="print one Rocq table for a hex chord key")
    parser.add_argument("--emit-fourth", action="store_true", help="print the fourth binary table")
    parser.add_argument("--emit-fifth", action="store_true", help="print the fifth signed quotient")
    parser.add_argument("--emit-fifth-rows", action="store_true", help="print raw Rocq fifth tables")
    args = parser.parse_args()
    targets = (
        args.emit,
        args.emit_rocq,
        args.emit_triangle,
        args.emit_fourth,
        args.emit_fifth,
        args.emit_fifth_rows,
        args.emit_rows,
        args.emit_core is not None,
    )
    if sum(targets) > 1:
        parser.error("choose one target")
    if args.emit_rows or args.emit_core is not None:
        print(render_rows(args.emit_core), end="")
        return
    if args.emit_fifth_rows:
        print(render_rows(fifth=True), end="")
        return
    if args.emit_fifth:
        print(render_fifth(), end="")
        return
    if args.emit_fourth:
        print(render_fourth(), end="")
        return
    if args.emit_triangle:
        print(render_triangle(), end="")
        return
    emit = args.emit or args.emit_rocq
    records: list[list[tuple[int, int, Fraction]]] = []
    values = ("1", "1", "2", "5", "2216/155", "87970/1953", "63332348/413385", "5019681961/9035415")
    check_signs(0b0110, 3, [0b1010, 0b1100])
    for reason, mutation in (
        ("signed row equation", lambda: equation(Fraction(1), Fraction(1), 2, 1, 1)),
        ("surviving form count", lambda: equation(Fraction(1), Fraction(2), 2, 1, 0)),
        ("invalid pairing", lambda: trace((1, 1, 2, 2))),
        ("row sign", lambda: check_signs(0b0111, 3, [0b1010, 0b1100])),
        ("row sign", lambda: check_signs(0b0110, 1, [0b1010, 0b1100])),
        ("initial error", lambda: equation(Fraction(-1), Fraction(-2), 2, 0, 0)),
        ("missing or extra bijection", lambda: coverage({(0, 1)}, 2)),
        ("moment mismatch", lambda: moment(Fraction(5), "4")),
        ("signed row equation", lambda: equation(Fraction(-1), Fraction(2), 2, 1, 1)),
    ):
        try:
            mutation()
        except ValueError as exc:
            require(str(exc) == reason, f"expected {reason}, got {exc}")
            continue
        raise ValueError("accepted mutant")
    for k, expected in enumerate(values):
        observed = survivors(k)
        coverage(observed, k)
        for p in observed:
            audit_core(p)
        words = Counter(core(p) for p in sorted(observed))
        weights: Counter[tuple[int, ...]] = Counter()
        for w, m in words.items():
            audit_orbit(w)
            weights[orbit(w)] += m
        require(sum(weights.values()) == factorial(k), "missing word")
        if k == 7:
            require(len(words) == 676, "reduction count")
        records.append([])
        total = Fraction()
        states = 0
        for key, m in weights.items():
            v, visited = trace(key)
            code = sum(x << (4 * i) for i, x in enumerate(reversed(key)))
            records[k].append((code, m, v))
            total += m * v
            states += visited
        moment(total, expected)
        require(len({r[0] for r in records[k]}) == len(weights), "duplicate key")
        if not emit:
            print(k, len(words), len(weights), states, total, flush=True)
    text = render(records, values)
    rocq = render_rocq(records, values)
    if emit:
        print(rocq if args.emit_rocq else text, end="")
    else:
        module = Path(__file__).resolve().parents[1] / "lean/GororobaMath/CayleyDickson/GramOrbits.lean"
        other = Path(__file__).resolve().parents[1] / "rocq/quantum/GramOrbitSums.v"
        fourth = module.with_name("GramFourthData.lean")
        fifth = module.with_name("GramFifthData.lean")
        require(fifth.read_bytes() == render_fifth().encode(), "fifth module drift")
        require(fourth.read_bytes() == render_fourth().encode(), "fourth module drift")
        triangle = module.with_name("GramTriangle.lean")
        require(triangle.read_bytes() == render_triangle().encode(), "triangle module drift")
        raw = other.with_name("GramFifthRows.v")
        require(raw.read_bytes() == render_rows(fifth=True).encode(), "fifth Rocq drift")
        rows = other.with_name("GramRowTables.v")
        require(rows.read_bytes() == render_rows().encode(), "row table drift")
        require(other.read_bytes() == rocq.encode(), "Rocq module drift")
        require(module.read_bytes() == text.encode(), "orbit module drift")


if __name__ == "__main__":
    check()
