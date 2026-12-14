"""Generate and verify the seventh-order canonical reduction witnesses."""

import argparse
import sys
from fractions import Fraction
from itertools import permutations, product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "ci"))
from gram_seventh import SCALE  # noqa: E402
from gram_transfer import core, orbit, require, trace  # noqa: E402

NS = "CayleyDickson.Tower.Projection.Seventh"


def letters(key):
    first = {}
    return [first.setdefault(min(i, (i + d) % len(key)), len(first) + 1) for i, d in enumerate(key)]


def verify_image(basis, word, target):
    require(sorted(basis) == list(range(1, 8)), "nonbijective relabeling")
    require([basis[x - 1] for x in word] == target, "relabeling image")


def witness(code, full, seen):
    p = [7]
    for a, slot in enumerate(reversed(code)):
        p.insert(slot, 6 - a)
    perm = tuple(i - 1 for i in p)
    seen.add(perm)
    require(tuple([x for x in p if x >= a].index(a) for a in range(1, 7)) == code, "insertion inverse")
    key = orbit(core(perm))
    w = [v for i, j in enumerate(p, 1) for v in (i, j)]
    for rev in (False,) if len(key) < 14 else (False, True):
        a = w[::-1] if rev else w
        for k in range(14):
            rotated = a[k:] + a[:k]
            if len(key) < 14:
                if rotated[0] != rotated[1]:
                    continue
                basis = list(dict.fromkeys(rotated[2:])) + rotated[:1]
                reduced = [basis.index(x) + 1 for x in rotated[2:]]
                require(sorted(reduced) == sorted(list(range(1, 7)) * 2), "short labels")
                verify_image(basis, [7, 7, *reduced], rotated)
                return f".short {k} !{[0, *basis]} {reduced}", key
            basis = list(dict.fromkeys(rotated))
            if [basis.index(x) + 1 for x in rotated] == letters(key):
                verify_image(basis, letters(full[full.index(key)]), rotated)
                return f".full {str(rev).lower()} {k} !{[0, *basis]} {full.index(key)}", key
    raise ValueError(code)


def vector(xs, shape, pad):
    if not shape:
        return next(xs)
    sep = ",\n" + pad + "  "
    return "![" + sep.join(vector(xs, shape[1:], pad + "  ") for _ in range(shape[0])) + "]"


def render():
    source = ROOT / "lean/GororobaMath/CayleyDickson/GramSeventhReduction.lean"
    require(f"def commonScale : ℤ := {SCALE}" in source.read_text().splitlines(), "Lean scale")
    orders = set(permutations(range(7)))
    keys = sorted({orbit(core(p)) for p in orders})
    full = [k for k in keys if len(k) == 14]
    seen = set()
    vals = {key: trace(key)[0] for key in keys}
    require(len(keys) == 59 and len(full) == 43, "orbit coverage")
    require(all((v * SCALE).denominator == 1 for v in vals.values()), "orbit scale")
    lines = [
        "/- SPDX-License-Identifier: Apache-2.0 -/",
        "module",
        "",
        "public import GororobaMath.CayleyDickson.GramSeventhReduction",
        "",
        "/-! Generate with ci/gram_routes.py --write. -/",
        "",
        "@[expose] public section",
        f"namespace {NS}",
        "def representatives : Fin 43 → Word := " + vector(iter(str(letters(k)) for k in full), [43], ""),
        "def amounts : Fin 43 → ℤ := " + vector(iter(str(int(SCALE * vals[k])) for k in full), [43], ""),
        "",
        "def part (i : Fin 7) (j : Fin 6) (k : Fin 5)",
        "    (f : Fin 4 → Fin 3 → Fin 2 → Reduction) (z : ℤ) : Bool :=",
        "  decide ((∀ l m p, (f l m p).check representatives (ordered (i,j,k,l,m,p)) = true) ∧",
        "    (∑ l, ∑ m, ∑ p, (f l m p).weight amounts) = z)",
        "",
    ]
    total = 0
    names, subtotals = [], []
    for i, j, k in product(range(7), range(6), range(5)):
        entries = [
            witness((i, j, k, fourth, m, p), full, seen) for fourth, m, p in product(range(4), range(3), range(2))
        ]
        z = sum(vals[key] * SCALE for _, key in entries)
        require(z.denominator == 1, "scale")
        total += z
        name = f"r{i}{j}{k}"
        names.append(name)
        subtotals.append(str(z))
        lines.extend(
            [
                f"def {name} : Fin 4 → Fin 3 → Fin 2 → Reduction :=",
                "  " + vector(iter(w for w, _ in entries), [4, 3, 2], "  "),
                "",
                "/-- 24 routes and their subtotal. Lean 4.35.0 checks all 210 batches with the sum in 826 s. -/",
                f"theorem ok{i}{j}{k} : part {i} {j} {k} {name} ({z}) = true := by decide +kernel",
                "",
            ]
        )
    require(seen == orders, "ordering coverage")
    require(Fraction(total, SCALE) == Fraction(5019681961, 9035415), "total")
    lines.extend(
        [
            "def batches : Fin 7 → Fin 6 → Fin 5 → Fin 4 → Fin 3 → Fin 2 → Reduction :=",
            "  " + vector(iter(names), [7, 6, 5], "  "),
            "",
            "def totals : Fin 7 → Fin 6 → Fin 5 → ℤ :=",
            "  " + vector(iter(subtotals), [7, 6, 5], "  "),
            "",
            "def instructions : OrderCode → Reduction",
            "  | (i,j,k,l,m,p) => batches i j k l m p",
            "",
        ]
    )
    for i, j in product(range(7), range(6)):
        lines += [
            f"private theorem row{i}{j} (k : Fin 5) :",
            f"    part {i} {j} k (batches {i} {j} k) (totals {i} {j} k) = true := by",
            "  fin_cases k",
            *(f"  · exact ok{i}{j}{k}" for k in range(5)),
            "",
        ]
    for i in range(7):
        lines += [
            f"private theorem block{i} (j : Fin 6) (k : Fin 5) :",
            f"    part {i} j k (batches {i} j k) (totals {i} j k) = true := by",
            "  fin_cases j",
            *(f"  · exact row{i}{j} k" for j in range(6)),
            "",
        ]
    lines += [
        "theorem partition (i : Fin 7) (j : Fin 6) (k : Fin 5) :",
        "    part i j k (batches i j k) (totals i j k) = true := by",
        "  fin_cases i",
        *(f"  · exact block{i} j k" for i in range(7)),
        "",
        "/-- The sum checks 210 subtotals. The full module takes 826 s with Lean 4.35.0. -/",
        "theorem moment_of_full_limits (h : FullLimits representatives amounts) :",
        "    moment = 5019681961 / 9035415 := by",
        "  apply moment_of_reductions representatives amounts h instructions",
        "  · rintro ⟨i,j,k,l,m,p⟩",
        "    exact (of_decide_eq_true (partition i j k)).1 l m p",
        "  · simp only [Fintype.sum_prod_type, instructions]",
        "    have total : (∑ i, ∑ j, ∑ k, totals i j k) = 5019681961 * 2205 := by decide +kernel",
        "    rw [← total]",
        "    apply Finset.sum_congr rfl",
        "    intro i _",
        "    apply Finset.sum_congr rfl",
        "    intro j _",
        "    apply Finset.sum_congr rfl",
        "    intro k _",
        "    exact (of_decide_eq_true (partition i j k)).2",
        "",
        f"end {NS}",
        "",
    ]
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    target = ROOT / "lean/GororobaMath/CayleyDickson/GramSeventhPartition.lean"
    source = render()
    if args.write:
        target.write_text(source, encoding="utf-8")
    else:
        require(target.read_bytes() == source.encode(), "stale seventh partition")


if __name__ == "__main__":
    main()
