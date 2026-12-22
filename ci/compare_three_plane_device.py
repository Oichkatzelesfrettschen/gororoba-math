"""Device comparison of the three-plane product: Lean ThreePlane.mmEntry against DeviceArithmetic3.mm.

cases OUT writes the case list; compare SOURCE LEAN_OUTPUT CASES runs gororoba-quantum's DeviceArithmetic3.mm
from SOURCE on each case and compares every output entry with the Lean values, computed from the integer product of
each chunk and from the Lean recombination of its digit planes, whose value must lie in [0, p). A kernel and a Lean
recombination whose weight x * 128 is mutated to x * 129 must differ on at least one entry, and a Lean recombination
without its last reduction must leave [0, p) on at least one. The entry formulas match
those of the Lean dump in compare_three_plane_device.sh, so a difference in them fails the comparison.
"""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path

MODES = (0, 1, 2, 5)
PRIMES = (3, 251, 32009, 32507)
SMALL_K = (0, 1, 17, 300)
LARGE_K = (65536, 65537, 131073)
LARGE_PRIMES = (251, 32507)
M, N = 3, 2
WEIGHT = "x * 128"


def case_list() -> list[tuple[int, int, int, int, int, int, int]]:
    """(case, p, mode, m, k, n, pattern) rows: every small inner dimension, and the chunked ones on two primes."""
    rows = []
    for p in PRIMES:
        for k in SMALL_K + (LARGE_K if p in LARGE_PRIMES else ()):
            for pattern in (0, 1, 2) if k in SMALL_K else (0, 2):
                for mode in MODES:
                    rows.append((len(rows), p, mode, M, k, N, pattern))
    return rows


def operands(p: int, m: int, k: int, n: int, pattern: int):
    import numpy as np

    i = np.arange(m, dtype=np.int64)[:, None]
    t = np.arange(k, dtype=np.int64)
    j = np.arange(n, dtype=np.int64)[None, :]
    if pattern == 0:
        x = np.full((m, k), p - 1, dtype=np.int64)
        y = np.full((k, n), p - 1, dtype=np.int64)
    elif pattern == 1:
        x = np.where((i + t[None, :]) % 2 == 0, (p + 1) // 2, (p - 1) // 2)
        y = np.where((t[:, None] + j) % 2 == 0, (p - 1) // 2, (p + 1) // 2)
    else:
        x = (7919 * t[None, :] + 104729 * i + 1) % p
        y = (6007 * t[:, None] + 3 * j + 2) % p
    d0 = (31 * i + 17 * j + 5) % p
    x = np.broadcast_to(x, (m, k)).astype(np.int32)
    y = np.broadcast_to(y, (k, n)).astype(np.int32)
    return x, y, np.broadcast_to(d0, (m, n)).astype(np.int32)


def load(source: Path, mutate: bool):
    """DeviceArithmetic3 of a fresh copy of SOURCE, optionally with the mutated recombination weight."""
    text = source.read_text(encoding="utf-8")
    if mutate:
        if text.count(WEIGHT) != 1:
            raise SystemExit(f"compare_three_plane_device: {source} holds {text.count(WEIGHT)} copies of '{WEIGHT}'")
        text = text.replace(WEIGHT, "x * 129")
    sys.path.insert(0, str(source.parent))
    name = "three_plane_device_mutant" if mutate else "three_plane_device_reference"
    spec = importlib.util.spec_from_loader(name, loader=None)
    module = importlib.util.module_from_spec(spec)
    exec(compile(text, str(source), "exec"), module.__dict__)  # noqa: S102 - the module under comparison
    return module.DeviceArithmetic3


def device_values(cls, cases) -> dict[tuple[int, int, int], int]:
    import cupy as cp

    out = {}
    for c, p, mode, m, k, n, pattern in cases:
        x, y, d0 = operands(p, m, k, n, pattern)
        d = cp.asarray(d0)
        cls.get(p).mm(cp.asarray(x), cp.asarray(y), d, mode)
        values = cp.asnumpy(d)
        for i in range(m):
            for j in range(n):
                out[(c, i, j)] = int(values[i, j])
    return out


def main() -> int:
    if len(sys.argv) == 3 and sys.argv[1] == "cases":
        Path(sys.argv[2]).write_text("".join(" ".join(map(str, row)) + "\n" for row in case_list()), encoding="utf-8")
        return 0
    if len(sys.argv) != 5 or sys.argv[1] != "compare":
        print("usage: compare_three_plane_device.py cases OUT | compare SOURCE LEAN_OUTPUT CASES", file=sys.stderr)
        return 2
    source = Path(sys.argv[2])
    lean = {}
    planes = {}
    lean_mutant = {}
    out_of_range = unreduced_caught = 0
    for line in Path(sys.argv[3]).read_text(encoding="utf-8").splitlines():
        c, i, j, v, w, u, in_range, unreduced_in_range = (int(a) for a in line.split())
        lean[(c, i, j)] = v
        planes[(c, i, j)] = w
        lean_mutant[(c, i, j)] = u
        out_of_range += 1 - in_range
        unreduced_caught += 1 - unreduced_in_range
    cases = [tuple(int(a) for a in line.split()) for line in Path(sys.argv[4]).read_text(encoding="utf-8").splitlines()]
    reference = device_values(load(source, mutate=False), cases)
    if set(lean) != set(reference):
        print(
            f"compare_three_plane_device: Lean printed {len(lean)} entries, the device {len(reference)}",
            file=sys.stderr,
        )
        return 1
    differences = sorted(key for key in lean if lean[key] != reference[key])
    if differences:
        key = differences[0]
        print(
            f"compare_three_plane_device: {len(differences)} entries differ; first case {key}: Lean {lean[key]}, "
            f"device {reference[key]}",
            file=sys.stderr,
        )
        return 1
    plane_differences = sorted(key for key in planes if planes[key] != reference[key])
    if plane_differences:
        key = plane_differences[0]
        print(
            f"compare_three_plane_device: {len(plane_differences)} entries of the Lean recombination differ; first "
            f"case {key}: Lean combine {planes[key]}, device {reference[key]}",
            file=sys.stderr,
        )
        return 1
    if out_of_range:
        print(
            f"compare_three_plane_device: {out_of_range} entries hold a Lean recombination outside [0, p)",
            file=sys.stderr,
        )
        return 1
    if unreduced_caught == 0:
        print("compare_three_plane_device: the unreduced Lean recombination stays inside [0, p)", file=sys.stderr)
        return 1
    lean_caught = sum(1 for key in lean_mutant if lean_mutant[key] != reference[key])
    if lean_caught == 0:
        print("compare_three_plane_device: the mutated Lean recombination agrees with the device", file=sys.stderr)
        return 1
    mutant = device_values(load(source, mutate=True), cases)
    caught = sum(1 for key in lean if lean[key] != mutant[key])
    if caught == 0:
        print("compare_three_plane_device: the mutated kernel agrees with Lean", file=sys.stderr)
        return 1
    print(
        f"compare_three_plane_device: {len(lean)} entries of {len(cases)} cases agree (modes {list(MODES)}, "
        f"p in {list(PRIMES)}, k up to {max(LARGE_K)}), through the integer product and through the Lean "
        f"recombination of the three digit planes; the x * 129 kernel mutant differs on {caught} and the x * 129 "
        f"Lean recombination on {lean_caught}; the unreduced Lean recombination leaves [0, p) on {unreduced_caught}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
