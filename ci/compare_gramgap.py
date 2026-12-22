"""Cases and comparison for ci/compare_gramgap.sh: the Lean and Rocq orientation tables of GramGap.

Usage:

    "$PYTHON" -I -B ci/compare_gramgap.py cases LEAN_FILE ROCQ_FILE ROCQ_MUTANT_FILE
    "$PYTHON" -I ci/compare_gramgap.py closure TARGET.v < DEP_OUTPUT
    "$PYTHON" -I -B ci/compare_gramgap.py compare LEAN_OUTPUT ROCQ_OUTPUT

`cases` writes a Lean program that prints, for every orientation mask o below 128, the doubled sign
CayleyDickson.GramGap.Local.dbl o a b of lean/GororobaMath/CayleyDickson/GramGap.lean for every pair of
labels a, b below 16 (one "d o" row of 256 values), and the channel pair Local.channels (dbl o) t i j for
t in 1, 8 and 9 and every i, j below 16 (one "p o t" row each, the pair (x, y) written as 10 x + y, which
is one to one since |y| <= 4); a Rocq file that evaluates Orientation.dbl and Orientation.pair of
rocq/quantum/GramGap.v on the same rows with vm_compute, one Eval per row; and a mutated Rocq reference,
a copy of dbl whose cross-copy branch with a nonzero low label keeps the sign of old instead of negating it.
It also prints Local.localCheck o for every mask (Orientation.local_check in Rocq) and Local.zeroSum t and
Local.cubeTrace t for t below 16 (zero_sum and trace_cube, both at mask 68). Together the rows hold 32768
doubled signs, 98304 channel pairs, 128 local checks and 16 values of each sum; old and orient enter through
dbl. The two provers write row with the expected pair in different forms, and the local-check row compares
the decisions they reach.

`closure` reads the output of rocq dep on standard input and prints, in dependency order, the sources
of the directory that TARGET.v requires, TARGET.v last.

`compare` reads the rows each side printed (the Lean program prints one row per line; Rocq prints each
Eval as "= [v; ...]" with integers written as 1%Z or (-1)%Z, wrapped over lines, followed by ": list Z").
It exits 0 when both hold all 515 rows, agree, and carry the values that orientationCases and collision
prove (every local check true, zero sums true at t = 1 and 8, cubic traces -48 and 1680); 1 on the first
difference; and 2 when an output is unreadable or incomplete or the agreed rows miss those values."""

import os
import re
import sys
from pathlib import Path

MASKS = range(128)
CHANNELS = (1, 8, 9)
LABELS = 16
ROWS = [row for o in MASKS for row in [("d", o, 0)] + [("p", o, t) for t in CHANNELS]] + [
    ("l", 0, 0),
    ("z", 0, 0),
    ("c", 0, 0),
]
WIDTH = {"d": LABELS * LABELS, "p": LABELS * LABELS, "l": len(MASKS), "z": LABELS, "c": LABELS}
EVAL = re.compile(r"^\s*=(.*?):\s*list Z", re.MULTILINE | re.DOTALL)
INT = re.compile(r"-?\d+")


def write_cases(lean_file: Path, rocq_file: Path, mutant_file: Path) -> None:
    lean = [
        "import GororobaMath.CayleyDickson.GramGap",
        "",
        "open CayleyDickson.GramGap.Local",
        "",
        "def main : IO Unit := do",
        f"  for o in List.range {len(MASKS)} do",
        f"    let d := (List.range {LABELS * LABELS}).map fun n => toString (dbl o (n / {LABELS}) (n % {LABELS}))",
        '    IO.println s!"d {o} 0 {String.intercalate "," d}"',
        f"    for t in {list(CHANNELS)} do",
        f"      let p := (List.range {LABELS * LABELS}).map fun n =>",
        f"        let c := channels (dbl o) t (n / {LABELS}) (n % {LABELS})",
        "        toString (10 * c.1 + c.2)",
        '      IO.println s!"p {o} {t} {String.intercalate "," p}"',
        f'  let l := (List.range {len(MASKS)}).map fun o => if localCheck o then "1" else "0"',
        '  IO.println s!"l 0 0 {String.intercalate "," l}"',
        f'  let z := (List.range {LABELS}).map fun t => if zeroSum t then "1" else "0"',
        '  IO.println s!"z 0 0 {String.intercalate "," z}"',
        f"  let c := (List.range {LABELS}).map fun t => toString (cubeTrace t)",
        '  IO.println s!"c 0 0 {String.intercalate "," c}"',
    ]
    lean_file.write_text("\n".join(lean) + "\n", encoding="utf-8")
    head = [
        "From Stdlib Require Import List ZArith.",
        "Require Import GramGap.",
        "Import ListNotations.",
        "",
    ]
    mutated = [
        "Definition dbl_mutant (o a b : nat) : Z :=",
        "  let i := Nat.modulo a 8 in let j := Nat.modulo b 8 in",
        "  if Nat.ltb a 8 then (if Nat.ltb b 8 then Orientation.old o i j else Orientation.old o j i)",
        "  else if Nat.ltb b 8 then Orientation.old o i j",
        "  else if Nat.eqb j 0 then (-1)%Z else Orientation.old o j i.",
        "",
    ]
    for path, name, prefix in ((rocq_file, "Orientation.dbl", []), (mutant_file, "dbl_mutant", mutated)):
        lines = head + prefix
        span = f"(seq 0 {LABELS * LABELS})"
        split = f"(Nat.div n {LABELS}) (Nat.modulo n {LABELS})"
        for kind, o, t in ROWS:
            if kind == "l":
                lines.append(
                    "Eval vm_compute in map (fun o => if Orientation.local_check o then 1%Z else 0%Z)"
                    f" (seq 0 {len(MASKS)})."
                )
            elif kind == "z":
                lines.append(
                    f"Eval vm_compute in map (fun t => if Orientation.zero_sum t then 1%Z else 0%Z) (seq 0 {LABELS})."
                )
            elif kind == "c":
                lines.append(f"Eval vm_compute in map Orientation.trace_cube (seq 0 {LABELS}).")
            elif kind == "d":
                lines.append(f"Eval vm_compute in map (fun n => {name} {o} {split}) {span}.")
            else:
                lines.append(
                    f"Eval vm_compute in map (fun n => let c := Orientation.pair ({name} {o}) {t} {split} in"
                    f" (10 * fst c + snd c)%Z) {span}."
                )
        path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def closure(target: str, dep_output: str) -> list[str]:
    deps: dict[str, list[str]] = {}
    for line in dep_output.replace("\\\n", " ").splitlines():
        if ":" not in line:
            continue
        lhs, rhs = line.split(":", 1)
        objects = [t for t in lhs.split() if t.endswith(".vo")]
        if not objects:
            continue
        source = os.path.normpath(objects[0][:-3] + ".v")
        required = [os.path.normpath(t[:-3] + ".v") for t in rhs.split() if t.endswith(".vo")]
        deps[source] = [r for r in required if r != source]
    target = os.path.normpath(target)
    if target not in deps:
        raise ValueError(f"rocq dep lists no {target}")
    order: list[str] = []
    seen: set[str] = set()

    def visit(source: str) -> None:
        if source in seen:
            return
        seen.add(source)
        for dep in deps.get(source, []):
            visit(dep)
        order.append(source)

    visit(target)
    missing = [s for s in order if s not in deps]
    if missing:
        raise ValueError(f"the closure of {target} needs sources outside the directory: {missing}")
    return order


def read_lean(path: Path) -> list[tuple[str, int, int, list[int]]]:
    rows = []
    for line in path.read_text(encoding="utf-8").splitlines():
        kind, o, t, values = line.split()
        rows.append((kind, int(o), int(t), [int(v) for v in values.split(",")]))
    return rows


def read_rocq(path: Path) -> list[list[int]]:
    text = path.read_text(encoding="utf-8")
    return [[int(v) for v in INT.findall(m.group(1))] for m in EVAL.finditer(text)]


def compare(lean_path: Path, rocq_path: Path) -> int:
    try:
        lean = read_lean(lean_path)
        rocq = read_rocq(rocq_path)
    except (OSError, ValueError) as error:
        print(f"compare_gramgap: {error}", file=sys.stderr)
        return 2
    if len(lean) != len(ROWS) or len(rocq) != len(ROWS):
        print(
            f"compare_gramgap: expected {len(ROWS)} rows, Lean printed {len(lean)}, Rocq {len(rocq)}", file=sys.stderr
        )
        return 2
    for (kind, o, t), lean_row, rocq_row in zip(ROWS, lean, rocq, strict=True):
        if lean_row[:3] != (kind, o, t) or not len(lean_row[3]) == len(rocq_row) == WIDTH[kind]:
            print(f"compare_gramgap: the row {kind} {o} {t} is malformed or out of order", file=sys.stderr)
            return 2
        for n, (a, b) in enumerate(zip(lean_row[3], rocq_row, strict=True)):
            if a != b:
                print(f"compare_gramgap: row {kind} {o} {t} entry {n}: Lean {a}, Rocq {b}", file=sys.stderr)
                return 1
    anchors = {row[0]: row[3] for row in lean[-3:]}
    if (
        set(anchors["l"]) != {1}
        or anchors["z"][1] != 1
        or anchors["z"][8] != 1
        or anchors["c"][1] != -48
        or anchors["c"][8] != 1680
    ):
        print("compare_gramgap: the agreed rows miss the values orientationCases and collision prove", file=sys.stderr)
        return 2
    print(
        f"compare_gramgap: {len(MASKS) * LABELS * LABELS} doubled signs, "
        f"{len(MASKS) * len(CHANNELS) * LABELS * LABELS} channel pairs, {len(MASKS)} local checks and "
        f"{LABELS} zero-sum and cubic-trace values agree in Lean and Rocq"
    )
    return 0


def main() -> int:
    args = sys.argv[1:]
    if len(args) == 4 and args[0] == "cases":
        write_cases(Path(args[1]), Path(args[2]), Path(args[3]))
        return 0
    if len(args) == 2 and args[0] == "closure":
        try:
            print("\n".join(closure(args[1], sys.stdin.read())))
        except ValueError as error:
            print(f"compare_gramgap: {error}", file=sys.stderr)
            return 2
        return 0
    if len(args) == 3 and args[0] == "compare":
        return compare(Path(args[1]), Path(args[2]))
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main())
