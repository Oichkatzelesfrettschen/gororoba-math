"""Render the full-length seventh Gram tables for the Rocq raw row checker."""

import argparse
import sys
from fractions import Fraction
from itertools import permutations
from math import prod
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from gram_transfer import core, orbit, require, trace  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
TARGET = ROOT / "rocq/quantum/GramSeventhRows.v"
SCALE = prod(2**i - 1 for i in range(1, 9))


def encode(key: tuple[int, ...]) -> tuple[list[int], list[int]]:
    labels: dict[int, int] = {}
    word = [labels.setdefault(min(i, (i + d) % 14), 2 << len(labels)) for i, d in enumerate(key)]
    records: dict[tuple[int, ...], Fraction] = {}
    _, count = trace(key, records)
    forms = sorted(max(records, key=len))
    require(len(forms) <= 21 and len(records) == count, "state encoding")
    bits = {a: 1 << i for i, a in enumerate(forms)}
    packed = []
    for state, value in records.items():
        scaled = (1 + value) * SCALE
        require(scaled.denominator == 1 and 0 <= scaled <= 2 * SCALE < 2**36, "value range")
        packed.append((sum(bits[a] for a in state) << 36) + scaled.numerator)
    return word, sorted(packed)


def render() -> str:
    keys = sorted({orbit(core(p)) for p in permutations(range(7)) if len(core(p)) == 14})
    require(len(keys) == 43, "full orbit count")
    lines = [
        "(** Generate with ci/gram_seventh.py --write. Raw.accepts recomputes each child. *)",
        "From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool NArith.BinNatDef ZArith.BinIntDef.",
        "From Corelib Require Import PrimInt63 PrimArray.",
        "Require Import GramOrbitCount GramOrbitSums GramRaw.",
        "Local Open Scope uint63_scope.",
        "Record Table := tab { labels : list N; cells : array int; states : N }.",
        "",
    ]
    total = 0
    for i, key in enumerate(keys):
        word, entries = encode(key)
        total += len(entries)
        lines.append(f"Definition table{i} := [|")
        for start in range(0, len(entries), 6):
            end = ";" if start + 6 < len(entries) else " | 0 |]."
            lines.append("  " + "; ".join(map(str, entries[start : start + 6])) + end)
        ds = " :: ".join(f"{x}%nat" for x in key)
        w = " :: ".join(f"{x}%N" for x in word)
        lines.extend(
            [
                f"Definition key{i} := ({ds} :: nil).",
                f"Definition data{i} := tab ({w} :: nil) table{i} {len(entries)}%N.",
                "",
            ]
        )
    require(total == 277816, "full state count")
    lines.append("Definition select (o : Orbit) : option Table :=")
    for i in range(len(keys)):
        lines.append(f"  if list_eq_dec Nat.eq_dec (distances o) key{i} then Some data{i} else")
    lines.extend(
        [
            "  None.",
            "",
            "Definition full_test (o : Orbit) : bool :=",
            "  match select o with",
            "  | Some t => Raw.accepts o (labels t) (cells t) (states t)",
            "  | None => false",
            "  end.",
            "Definition count (o : Orbit) : N :=",
            "  match select o with Some t => states t | None => 0%N end.",
            "Definition reused (o : Orbit) : bool :=",
            "  existsb (fun p => if list_eq_dec Nat.eq_dec (distances p) (distances o)",
            "    then Z.eqb (num p) (num o) && Z.eqb (den p) (den o) else false) orbits6.",
            "",
            "Definition full_orbits := filter (fun o => Nat.eqb (List.length (distances o)) 14) orbits7.",
            "Definition shorter := filter (fun o => Nat.ltb (List.length (distances o)) 14) orbits7.",
            "Theorem seventh_coverage : List.length full_orbits = 43%nat /\\",
            "  List.length shorter = 16%nat /\\ forallb reused shorter = true /\\",
            "  N.mul 256 (fold_right N.add 0%N (map count full_orbits)) = 71120896%N.",
            "Proof. vm_compute. repeat split. Qed.",
            "",
            "Theorem seventh_rows : forallb full_test full_orbits = true.",
            "Proof. vm_compute. reflexivity. Qed.",
            "",
        ]
    )
    return "\n".join(lines)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    source = render()
    if args.write:
        TARGET.write_text(source, encoding="utf-8")
    else:
        require(TARGET.read_bytes() == source.encode(), "stale seventh Gram tables")


if __name__ == "__main__":
    main()
