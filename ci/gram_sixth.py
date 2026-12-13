"""Generate the sixth Gram certificate using every matching and every raw child."""

import argparse
import sys
from collections import Counter
from fractions import Fraction
from itertools import product
from math import lcm
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from gram_transfer import core, coverage, orbit, require, survivors, trace  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean/GororobaMath/CayleyDickson"
NS = "CayleyDickson.Tower.Projection.Sixth"


def header(module: str) -> list[str]:
    return [
        "/- SPDX-License-Identifier: Apache-2.0 -/",
        "module",
        "",
        f"public import GororobaMath.CayleyDickson.{module}",
        "",
        "/-! Generate with ci/gram_sixth.py --write. -/",
        "",
        "@[expose] public section",
        f"namespace {NS}",
        "",
    ]


def render_tree(index: int, entries: list[tuple[int, int]], scale: int) -> str:
    lines = header("GramSixthData")
    lines += [f"namespace Core{index}", ""]
    tests = []

    def tree(xs: list[tuple[int, int]], pad: str) -> str:
        if not xs:
            return ".empty"
        mid = len(xs) // 2
        s, v = xs[mid]
        more = pad + "  "
        left = tree(xs[:mid], more)
        right = tree(xs[mid + 1 :], more)
        return f"(.node\n{more}{left}\n{more}{s} ({v}) {s.bit_count()}\n{more}{right})"

    # Split the balanced tree at depth five and check the upper nodes separately.
    def split(xs: list[tuple[int, int]], depth: int) -> str:
        if depth == 5:
            name = f"part{len(tests)}"
            lines.extend([f"def {name} : Mask.Tree :=", "  " + tree(xs, "  "), ""])
            tests.append((name, "", ""))
            return name
        mid = len(xs) // 2
        s, v = xs[mid]
        left = split(xs[:mid], depth + 1)
        right = split(xs[mid + 1 :], depth + 1)
        name = f"part{len(tests)}"
        lines.extend(
            [
                f"def {name} : Mask.Tree :=",
                f"  .node {left} {s} ({v}) {s.bit_count()} {right}",
                "",
            ]
        )
        tests.append((name, left, right))
        return name

    top = split(entries, 0)
    lines += [
        f"def table := {top}",
        "",
        f"def check := Packed.test (walk word{index}) keep column table {scale}",
        "",
    ]
    for name, left, right in tests:
        lines += [
            "/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/",
            f"theorem ok{name} : {name}.all check = true := by",
        ]
        if left:
            lines.append(f"  exact fork (by decide +kernel) ok{left} ok{right}")
        else:
            lines.append("  decide +kernel")
        lines.append("")
    lines += [
        f"theorem checked : table.all check = true := ok{top}",
        "",
        f"end Core{index}",
        f"end {NS}",
        "",
    ]
    return "\n".join(lines)


def partition(values: dict[tuple[int, ...], Fraction], scale: int) -> dict[Path, str]:
    lines = header("GramSixthRoute")
    subtotals = []
    observed = Counter()
    for i, j, k in product(range(11), range(9), range(7)):
        total = Fraction()
        for fourth, m in product(range(5), range(3)):
            w = [6, 6]
            for x, pos in enumerate((m, fourth, k, j, i)):
                w.insert(pos, 5 - x)
                w.insert(0, 5 - x)
            if len(set(w[::2])) != 6:
                observed[None] += 1
                continue
            perm = tuple(w[::2].index(x) for x in w[1::2])
            key = orbit(core(perm))
            observed[key] += 1
            total += values[key]
        require((scale * total).denominator == 1, "subtotal denominator")
        subtotals.append(int(scale * total))
    require(
        observed.pop(None) == 9675
        and observed == Counter(orbit(core(p)) for p in survivors(6)),
        "partner tuples",
    )
    require(Fraction(sum(subtotals), scale) == Fraction(63332348, 413385), "sixth mean")
    lines += [
        "def subtotal (i : Fin 11) (j : Fin 9) (k : Fin 7) : ℤ :=",
        "  ∑ l, ∑ m, units (route (pairing i j k l m))",
        "",
        "def targets : Fin 11 → Fin 9 → Fin 7 → ℤ := ![",
    ]
    for i in range(11):
        lines.append("  ![")
        for j in range(9):
            start = (9 * i + j) * 7
            suffix = "," if j < 8 else "]," if i < 10 else "]]"
            lines.append("    !" + str(subtotals[start : start + 7]) + suffix)
    lines += [
        "",
        "abbrev slice (i : Fin 11) (j : Fin 9) (k : Fin 7) : Prop :=",
        "  (∀ l m, verified (pairing i j k l m) = true) ∧ subtotal i j k = targets i j k",
        "",
        f"end {NS}",
        "",
    ]
    out = {LEAN / "GramSixthTargets.lean": "\n".join(lines)}
    for i in range(11):
        lines = header("GramSixthTargets")
        for j in range(9):
            for k in range(7):
                lines += [
                    "/-- Fifteen partner tuples. The first group takes 6.34 s including imports. -/",
                    f"private theorem slice{i}_{j}_{k} : slice {i} {j} {k} := by decide +kernel",
                    "",
                ]
            lines += [
                f"private theorem row{i}_{j} (k : Fin 7) : slice {i} {j} k := by",
                "  fin_cases k",
            ]
            lines.extend(f"  · exact slice{i}_{j}_{k}" for k in range(7))
            lines.append("")
        lines += [
            f"theorem group{i} (j : Fin 9) : ∀ k, slice {i} j k := by",
            "  fin_cases j",
        ]
        lines.extend(f"  · exact row{i}_{j}" for j in range(9))
        lines += ["", f"end {NS}", ""]
        out[LEAN / f"GramSixthGroup{i}.lean"] = "\n".join(lines)
    lines = header("GramSixthGroup0")
    lines[4:4] = [
        f"public import GororobaMath.CayleyDickson.GramSixthGroup{i}"
        for i in range(1, 11)
    ]
    lines += [
        "private theorem slices (i : Fin 11) : ∀ j k, slice i j k := by",
        "  fin_cases i",
    ]
    lines.extend(f"  · exact group{i}" for i in range(11))
    lines += [
        "",
        "theorem coverage : ∀ i j k l m, verified (pairing i j k l m) = true :=",
        "  fun i j k => (slices i j k).1",
        "",
        "theorem numerator :",
        "    (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, units (route (pairing i j k l m))) =",
        f"      {sum(subtotals)} := by",
        "  change (∑ i, ∑ j, ∑ k, subtotal i j k) = _",
        "  have eq : subtotal = targets := funext fun i => funext fun j => funext fun k =>",
        "    (slices i j k).2",
        "  rw [eq]",
        "  decide",
        "",
        f"end {NS}",
        "",
    ]
    out[LEAN / "GramSixthPartition.lean"] = "\n".join(lines)
    return out


def rocq(keys, words, tables, scale):
    lines = [
        "(** Generate with ci/gram_sixth.py --write. Sufficient integer checks for",
        "    Projection.accepts and initial membership in Projection.certificate_limit",
        "    in lean/GororobaMath/CayleyDickson/GramCertificate.lean.",
        "    For the new words substitute BitVec 7, Fin 128, Sixth.dot,",
        "    Sixth.walk word0 through word8, the mask trees and scale below.",
        "    Check the fraction attached to each distance list in orbits6. *)",
        "",
        "From Stdlib Require Import Lists.List Arith.PeanoNat NArith.BinNatDef ZArith.BinIntDef.",
        "Require Import GramRows GramOrbitCount GramOrbitSums GramFifthRows.",
        "Import ListNotations.",
        "Local Open Scope N_scope.",
        "",
    ]

    def tree(xs, pad):
        if not xs:
            return "empty"
        j = len(xs) // 2
        s, v = xs[j]
        more = pad + "  "
        return f"(branch\n{more}{tree(xs[:j], more)}\n{more}{s} ({v})%Z\n{more}{tree(xs[j + 1 :], more)})"

    for i, t in enumerate(tables):
        entries = sorted((s, int(v * scale)) for s, v in t.items())
        lines += [
            f"Definition states6_{i} : Tree :=",
            "  " + tree(entries, "  ") + ".",
            "",
        ]
    lines += ["Definition check6 (o : Orbit) : bool :=", "  let xs := distances o in"]
    for i, (key, word) in enumerate(zip(keys, words, strict=True)):
        ds = ";".join(f"{x}%nat" for x in key)
        axes = ";".join(str(1 << a) for a in word)
        lines += [
            f"  if list_eq_dec Nat.eq_dec xs [{ds}] then",
            f"    bound5 o 128 [{axes}] states6_{i} {scale}%Z else",
        ]
    lines += [
        "  check5 o.",
        "",
        "Theorem sixth_rows : forallb check6 orbits6 = true.",
        "Proof. vm_compute. reflexivity. Qed.",
        "",
        "Theorem sixth_instance : forallb check6 orbits6 = true /\\",
        "  accepted 1240155%Z 6 orbits6 = true /\\",
        "  Z.mul (weighted orbits6) 413385%Z = Z.mul 1240155%Z 63332348%Z.",
        "Proof. split. exact sixth_rows. exact orbit_sum_6. Qed.",
        "",
    ]
    return "\n".join(lines)


def generate() -> dict[Path, str]:
    seen = survivors(6)
    coverage(seen, 6)
    counts = Counter(orbit(core(p)) for p in seen)
    keys = sorted(k for k in counts if len(k) == 12)
    require(len(keys) == 9 and len(counts) == 16, "sixth orbit count")
    tables = []
    values = {}
    words = []
    for key in sorted(counts):
        records = {}
        v, n = trace(key, records)
        values[key] = v
        if len(key) != 12:
            continue
        labels = {}
        word = [
            labels.setdefault(min(j, (j + x) % 12), len(labels) + 1)
            for j, x in enumerate(key)
        ]
        require(orbit(tuple(word)) == key and len(records) == n, "word or state count")
        words.append(word)
        tables.append(
            {sum(1 << x for x in forms): value for forms, value in records.items()}
        )
    scale = lcm(*(v.denominator for t in tables for v in t.values()))
    require(sum(map(len, tables)) == 16849, "sixth new state count")
    lines = header("GramPacked")
    lines += [
        "abbrev Word := List (Fin 7)",
        "",
        "def axes : Fin 7 → BitVec 7 := ![1,2,4,8,16,32,64]",
        "",
        "def walk (w : Word) := edges false 1#7 (w.map axes)",
        "",
        f"def scale : ℤ := {scale}",
        "",
    ]
    for name, arg in [("keep", "Fin 128"), ("column", "BitVec 7")]:
        lines += [f"def {name} (r : {arg}) : ℕ :=", "  ["]
        masks = [
            sum(
                1 << a
                for a in range(128)
                if (a & r).bit_count() % 2 == int(name == "column")
            )
            for r in range(128)
        ]
        lines += [
            "    " + str(x) + ("," if j < 127 else "") for j, x in enumerate(masks)
        ]
        lines += ["  ][r." + ("val" if name == "keep" else "toNat") + "]!", ""]
    for i, w in enumerate(words):
        lines += [f"def word{i} : Word := {w}"]
    lines += [
        "",
        "def reps : Fin 9 → Word := !["
        + ", ".join("word" + str(i) for i in range(9))
        + "]",
        "",
    ]
    for name, data, typ in [
        ("roots", [max(t) for t in tables], "ℕ"),
        ("amounts", [values[k] * scale for k in keys], "ℤ"),
    ]:
        lines += [
            f"def {name} : Fin 9 → {typ} := ![",
            "  " + ",\n  ".join(map(str, data)) + "]",
            "",
        ]
    lines += [
        "theorem fork {f : ℕ → Bool} {l r : Mask.Tree} {s w : ℕ} {z : ℤ}",
        "    (a : f s = true) (b : l.all f = true) (c : r.all f = true) :",
        "    (Mask.Tree.node l s z w r).all f = true := by",
        "  simp only [Mask.Tree.all, a, b, c, Bool.and_true]",
        "",
        f"end {NS}",
        "",
    ]
    out = {LEAN / "GramSixthData.lean": "\n".join(lines)}
    for i, t in enumerate(tables):
        entries = sorted((s, int(v * scale)) for s, v in t.items())
        out[LEAN / f"GramSixthRows{i}.lean"] = render_tree(i, entries, scale)
    out.update(partition(values, scale))
    out[ROOT / "rocq/quantum/GramSixthRows.v"] = rocq(keys, words, tables, scale)
    return out


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    for path, data in generate().items():
        if args.write:
            path.write_bytes(data.encode())
        else:
            require(path.read_bytes() == data.encode(), f"{path.name} drift")
