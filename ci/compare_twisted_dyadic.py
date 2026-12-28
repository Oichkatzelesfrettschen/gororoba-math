"""Cases and comparison for ci/compare_twisted_dyadic.sh: the twisted-dyadic schedules.

Usage:

    "$PYTHON" -I -B ci/compare_twisted_dyadic.py cases ROCQ_FILE EXCHANGED_FILE STALE_FILE RUST_MAIN
    "$PYTHON" -I -B ci/compare_twisted_dyadic.py compare RUST_OUTPUT ROCQ_OUTPUT

A case is a dimension, three masks and two integer operands. Each side reports the multiplication
count and dim times every output coordinate. Exit status: 0 agreement, 1 a difference, 2 an
unreadable input.
"""

import random
import re
import sys
from pathlib import Path

Case = tuple[int, tuple[int, int, int], list[int], list[int]]

STORED = {16: (0xF297, 0x11C9, 0x55A1), 32: (0x6529D764, 0xA2847BA3, 0x4B36C843)}


def build_cases() -> list[Case]:
    rng = random.Random(0x7D)  # noqa: S311 - reproducible cases, not secrets
    cases = []
    for dim, (eps, delta, eta) in STORED.items():
        masks = [(eps, delta, eta), (eps ^ 1, delta, eta), (1, 0, 0)]
        masks += [(rng.getrandbits(dim), rng.getrandbits(dim), rng.getrandbits(dim)) for _ in range(4)]
        for mask in masks:
            for _ in range(2):
                a = [rng.randint(-8, 8) for _ in range(dim)]
                b = [rng.randint(-8, 8) for _ in range(dim)]
                cases.append((dim, mask, a, b))
    return cases


def rocq_source(cases: list[Case], mutant: str = "") -> str:
    lines = [
        "From Stdlib Require Import List NArith ZArith.",
        "From OpenGororobaVerified Require Import C1802_TwistedDyadicSchedules.",
        "Import ListNotations.",
        "Open Scope Z_scope.",
        "Set Printing Width 1000000.",
        "Definition run (n : nat) (listed tw : twist) (a b : list Z) : list Z :=",
        "  let cs := corrections n listed in",
        "  let m := productsZ n tw cs (fun i => nth i a 0) (fun i => nth i b 0) in",
        "  Z.of_nat (length m) :: map (recombineZ n tw cs m) (seq 0 (2 ^ n)).",
    ]
    for dim, (eps, delta, eta), a, b in cases:
        listed = (eps, delta, eta)
        if mutant == "exchanged":
            listed = (eps, eta, delta)
            delta, eta = eta, delta
        elif mutant == "stale":
            eps ^= 1
        left = "; ".join(f"({v})" for v in a)
        right = "; ".join(f"({v})" for v in b)
        lines.append(
            f"Eval vm_compute in run {dim.bit_length() - 1} (mkTwist {listed[0]}%N {listed[1]}%N {listed[2]}%N) "
            f"(mkTwist {eps}%N {delta}%N {eta}%N) [{left}] [{right}]."
        )
    return "\n".join(lines) + "\n"


def rust_source(cases: list[Case]) -> str:
    lines = [
        "use cd_kernel::cayley_dickson::twisted_dyadic::{",
        "    TwistedDyadicSchedule, SEDENION_TWIST_MASKS, TRIGINTADUONION_TWIST_MASKS,",
        "};",
        "",
        "fn run(dim: usize, masks: (u64, u64, u64), a: &[f64], b: &[f64]) {",
        "    let s = TwistedDyadicSchedule::from_masks(dim, masks.0, masks.1, masks.2);",
        '    print!("{}", s.multiplier_count());',
        "    for v in s.mul(a, b) {",
        '        print!(" {}", (v * dim as f64) as i64);',
        "    }",
        "    println!();",
        "}",
        "",
        "fn main() {",
    ]
    for dim, mask, a, b in cases:
        if mask == STORED[dim]:
            name = "SEDENION_TWIST_MASKS" if dim == 16 else "TRIGINTADUONION_TWIST_MASKS"
        else:
            name = f"({mask[0]}, {mask[1]}, {mask[2]})"
        left = ", ".join(f"{v}.0" for v in a)
        right = ", ".join(f"{v}.0" for v in b)
        lines.append(f"    run({dim}, {name}, &[{left}], &[{right}]);")
    lines.append("}")
    return "\n".join(lines) + "\n"


def read_rust(path: Path) -> list[list[int]]:
    return [[int(v) for v in line.split()] for line in path.read_text().splitlines() if line]


def read_rocq(path: Path) -> list[list[int]]:
    bodies = re.findall(r"= \[(.*?)\]", path.read_text(), flags=re.DOTALL)
    return [[int(v) for v in re.findall(r"-?\d+", body)] for body in bodies]


def main() -> int:
    cases = build_cases()
    if len(sys.argv) == 6 and sys.argv[1] == "cases":
        Path(sys.argv[2]).write_text(rocq_source(cases))
        Path(sys.argv[3]).write_text(rocq_source(cases, "exchanged"))
        Path(sys.argv[4]).write_text(rocq_source(cases, "stale"))
        Path(sys.argv[5]).write_text(rust_source(cases))
        return 0
    if len(sys.argv) != 4 or sys.argv[1] != "compare":
        print(__doc__, file=sys.stderr)
        return 2
    try:
        rust = read_rust(Path(sys.argv[2]))
        rocq = read_rocq(Path(sys.argv[3]))
    except (OSError, ValueError) as error:
        print(f"compare_twisted_dyadic: output unreadable: {error}", file=sys.stderr)
        return 2
    expected = [dim + 1 for dim, *_ in cases]
    if [len(row) for row in rust] != expected or [len(row) for row in rocq] != expected:
        print("compare_twisted_dyadic: an output does not hold one row per case", file=sys.stderr)
        return 2
    differing = [i for i, (x, y) in enumerate(zip(rust, rocq, strict=True)) if x != y]
    if differing:
        print(f"compare_twisted_dyadic: {len(differing)} cases differ, first {differing[0]}")
        return 1
    print(f"compare_twisted_dyadic: {len(cases)} cases agree on counts and outputs")
    return 0


if __name__ == "__main__":
    sys.exit(main())
