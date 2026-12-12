"""Recompute all reachable signed transfers and the seven Gram moments.

Run python3 -B ci/gram_transfer.py. Every state, including a child of
net weight zero, contributes a separately checked row equation. The
finite arithmetic is external to Lean. GramTransfer proves why the
local equations and potential bound suffice for convergence.
"""

import argparse
from collections import Counter
from collections.abc import Iterator
from fractions import Fraction
from functools import cache
from itertools import permutations
from math import factorial, lcm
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


def trace(chords: tuple[int, ...]) -> tuple[Fraction, int]:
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
        stay = grouped.pop(state)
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
        return value

    result = solve(keep[0])
    states = solve.cache_info().currsize
    solve.cache_clear()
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


def check() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", action="store_true", help="print the generated Lean file")
    parser.add_argument("--emit-rocq", action="store_true", help="print the generated Rocq file")
    args = parser.parse_args()
    if args.emit and args.emit_rocq:
        parser.error("choose one target")
    emit = args.emit or args.emit_rocq
    records: list[list[tuple[int, int, Fraction]]] = []
    values = ("1", "1", "2", "5", "2216/155", "87970/1953", "63332348/413385", "5019681961/9035415")
    check_signs(0b0110, 3, [0b1010, 0b1100])
    for mutation in (
        lambda: equation(Fraction(1), Fraction(1), 2, 1, 1),
        lambda: equation(Fraction(1), Fraction(2), 2, 1, 0),
        lambda: trace((1, 1, 2, 2)),
        lambda: check_signs(0b0111, 3, [0b1010, 0b1100]),
        lambda: check_signs(0b0110, 1, [0b1010, 0b1100]),
        lambda: equation(Fraction(-1), Fraction(-2), 2, 0, 0),
        lambda: coverage({(0, 1)}, 2),
        lambda: moment(Fraction(5), "4"),
        lambda: equation(Fraction(-1), Fraction(2), 2, 1, 1),
    ):
        try:
            mutation()
        except ValueError:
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
        require(other.read_bytes() == rocq.encode(), "Rocq module drift")
        require(module.read_bytes() == text.encode(), "orbit module drift")


if __name__ == "__main__":
    check()
