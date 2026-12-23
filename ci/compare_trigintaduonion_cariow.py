"""Cases for ci/compare_trigintaduonion_cariow.sh: the 32D product through four Cariow sedenion schedules.

Usage:

    "$PYTHON" -I -B ci/compare_trigintaduonion_cariow.py rust RUST_MAIN
    "$PYTHON" -I -B ci/compare_trigintaduonion_cariow.py rocq RUST_OUTPUT KIND ROCQ_FILE

A case is two integer operands with 32 coordinates in [-8, 8]. The Rust program prints its
multiplication count and, for each case, one row per KIND: product is Trigintaduonion::mul_optimized,
order replaces conj(d)*b by b*conj(d), and conjugate replaces b*conj(c) by b*c. The Rocq file states
that r32_cariow_mul has the coordinates of the rows of KIND. Exit status: 0 written, 2 an unreadable
input.
"""

import random
import sys
from pathlib import Path

DIM = 32
CASES = 3
KINDS = ("product", "order", "conjugate")


def build_cases() -> list[tuple[list[int], list[int]]]:
    rng = random.Random(0x32D)  # noqa: S311 - reproducible cases, not secrets
    return [tuple([rng.randint(-8, 8) for _ in range(DIM)] for _ in range(2)) for _ in range(CASES)]


def rust_source() -> str:
    lines = [
        "use cd_kernel::cayley_dickson::cariow_factorization::cariow2013_sedenion_mul as mul;",
        "use cd_kernel::cayley_dickson::trigintaduonion::{Trigintaduonion, TRIGINTADUONION_OPTIMIZED_MULTS};",
        "",
        "fn half(x: &[f64; 32], from: usize) -> [f64; 16] {",
        "    std::array::from_fn(|i| x[from + i])",
        "}",
        "",
        "fn conj(x: [f64; 16]) -> [f64; 16] {",
        "    std::array::from_fn(|i| if i == 0 { x[0] } else { -x[i] })",
        "}",
        "",
        "fn show(kind: &str, x: &[f64]) {",
        '    print!("{kind}");',
        "    for v in x {",
        "        assert_eq!(v.fract(), 0.0);",
        '        print!(" {}", *v as i64);',
        "    }",
        "    println!();",
        "}",
        "",
        "fn run(x: [f64; 32], y: [f64; 32]) {",
        '    show("product", &Trigintaduonion::new(x).mul_optimized(&Trigintaduonion::new(y)).data);',
        "    let (a, b, c, d) = (half(&x, 0), half(&x, 16), half(&y, 0), half(&y, 16));",
        "    let (ac, da) = (mul(&a, &c), mul(&d, &a));",
        "    let join = |s: [f64; 16], t: [f64; 16]| -> [f64; 32] {",
        "        std::array::from_fn(|i| if i < 16 { ac[i] - s[i] } else { da[i - 16] + t[i - 16] })",
        "    };",
        '    show("order", &join(mul(&b, &conj(d)), mul(&b, &conj(c))));',
        '    show("conjugate", &join(mul(&conj(d), &b), mul(&b, &c)));',
        "}",
        "",
        "fn main() {",
        '    println!("count {TRIGINTADUONION_OPTIMIZED_MULTS}");',
    ]
    for case in build_cases():
        operands = ", ".join("[" + ", ".join(f"{v}.0" for v in operand) + "]" for operand in case)
        lines.append(f"    run({operands});")
    lines.append("}")
    return "\n".join(lines) + "\n"


def read_rust(path: Path) -> tuple[int, dict[str, list[list[int]]]]:
    rows: dict[str, list[list[int]]] = {kind: [] for kind in KINDS}
    count = None
    for line in path.read_text().splitlines():
        label, *values = line.split()
        if label == "count":
            count = int(values[0])
        else:
            rows[label].append([int(v) for v in values])
    if count is None or any(len(rows[kind]) != CASES for kind in KINDS):
        raise ValueError("a row is missing")
    if any(len(row) != DIM for kind in KINDS for row in rows[kind]):
        raise ValueError("a row does not hold 32 coordinates")
    if any(rows[kind] == rows["product"] for kind in KINDS[1:]):
        raise ValueError("a mutant equals the product on every case")
    return count, rows


def rocq_source(count: int, rows: list[list[int]]) -> str:
    lines = [
        "From Stdlib Require Import List Reals Lra.",
        "From OpenGororobaVerified Require Import C1636_Cariow2013SedenionSchedule",
        "  C1636_ScheduleProgramCount C1636_TrigintaduonionDoubling.",
        "Import ListNotations.",
        "Open Scope R_scope.",
        "Ltac coordinates :=",
        "  cbv -[Rplus Rminus Rmult Ropp Rinv Rdiv IZR];",
        '  repeat (apply (f_equal2 cons); [first [lra | fail 2 "a coordinate differs"] |]); reflexivity.',
        f"Example count : mul_count trig_program = {count}%nat.",
        "Proof. vm_compute. reflexivity. Qed.",
    ]
    for i, (case, row) in enumerate(zip(build_cases(), rows, strict=True)):
        x, y, z = ("[" + "; ".join(f"({v})" for v in values) + "]" for values in (*case, row))
        lines += [
            f"Example case_{i} :",
            f"  r32_to_list (r32_cariow_mul (r32_of_list {x}) (r32_of_list {y})) = {z}.",
            "Proof. coordinates. Qed.",
        ]
    return "\n".join(lines) + "\n"


def main() -> int:
    if len(sys.argv) == 3 and sys.argv[1] == "rust":
        Path(sys.argv[2]).write_text(rust_source())
        return 0
    if len(sys.argv) != 5 or sys.argv[1] != "rocq" or sys.argv[3] not in KINDS:
        print(__doc__, file=sys.stderr)
        return 2
    try:
        count, rows = read_rust(Path(sys.argv[2]))
    except (OSError, ValueError, KeyError) as error:
        print(f"compare_trigintaduonion_cariow: output unreadable: {error}", file=sys.stderr)
        return 2
    Path(sys.argv[4]).write_text(rocq_source(count, rows[sys.argv[3]]))
    return 0


if __name__ == "__main__":
    sys.exit(main())
