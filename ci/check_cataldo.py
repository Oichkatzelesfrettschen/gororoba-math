"""Validate the exterior application graph and reviewed row bindings."""

import argparse
import hashlib
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PLAN = ROOT / "docs/plans/cataldo-exterior.tsv"
SOURCES = ROOT / "lean/GororobaMath/Analysis"
HEADER = "id\tdepends\ttheorem\tobligation\tbinding_sha256"


def declaration(ref: str) -> str:
    if ref == "-":
        return ""
    if not re.fullmatch(r"[A-Za-z]+\.[a-z_]+", ref):
        raise ValueError(f"invalid source locator {ref}")
    module, name = ref.split(".")
    source = (SOURCES / f"Cataldo{module}.lean").read_text(encoding="utf-8")
    # The linked theorems use tactic proofs. The build also resolves each qualified name in Lean.
    headers = re.findall(rf"^theorem {name}\b(.*?)(?::= by\b)", source, re.MULTILINE | re.DOTALL)
    if len(headers) != 1 or "\ntheorem " in headers[0]:
        raise ValueError(f"expected a unique tactic theorem at {ref}")
    return " ".join(headers[0].split())


def check(lines: list[str], *, render: bool = False) -> tuple[list[str], list[str], list[str]]:
    if not lines or lines[0] != HEADER:
        raise ValueError("invalid exterior ledger header")
    linked: dict[str, str] = {}
    leaves = set()
    ready = []
    rows = [HEADER]
    for line in lines[1:]:
        key, parents, ref, goal, digest = line.split("\t")
        if not re.fullmatch("[a-z]+(?:-[a-z]+)*", key) or key in linked or not goal.strip():
            raise ValueError(f"invalid or duplicate obligation {key}")
        needs = [] if parents == "-" else parents.split(",")
        if len(needs) != len(set(needs)) or not set(needs) <= linked.keys():
            raise ValueError(f"{key} needs distinct earlier prerequisites")
        supplied = all(linked[parent] != "-" for parent in needs)
        if ref != "-" and (not supplied or ref in linked.values()):
            raise ValueError(f"{key} needs proved prerequisites and a distinct theorem")
        if ref == "-" and supplied:
            ready.append(key)
        prefix = "\t".join((key, parents, ref, goal))
        expected = hashlib.sha256(f"{prefix}\n{declaration(ref)}".encode()).hexdigest()
        if not render and digest != expected:
            raise ValueError(f"{key} differs from its reviewed binding")
        rows.append(f"{prefix}\t{expected}")
        linked[key] = ref
        leaves.difference_update(needs)
        leaves.add(key)
    if leaves != {"physical-width"}:
        raise ValueError("every obligation must lead to physical-width")
    return rows, [ref for ref in linked.values() if ref != "-"], ready


def calibrate() -> None:
    first = "input\t-\tPotential.translated_even\tEven input\t"
    last = "physical-width\tinput\t-\tApply the input\t"
    good, _, _ = check([HEADER, first, last], render=True)
    check(good)
    for bad, render in (
        (good[:-1], False),
        (good + [good[1]], False),
        (good + ["orphan\t-\t-\tx\t"], True),
        ([HEADER, last, first], True),
        ([HEADER, first, last.replace("\t-\t", "\tPotential.translated_even\t")], True),
        ([HEADER, "input\t-\t-\tx\t", "physical-width\tinput\tPotential.translated_even\tx\t"], True),
        ([HEADER, first.replace("translated_even", "missing"), last], True),
        ([HEADER, good[1].replace("translated_even", "translated_origin"), good[2]], False),
        ([HEADER, good[1], good[2].replace("input\t", "-\t")], False),
    ):
        try:
            check(bad, render=render)
        except ValueError:
            continue
        raise ValueError("a malformed exterior ledger passed")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--render", action="store_true", help="print reviewed rows with refreshed bindings")
    mode.add_argument("--lean", action="store_true", help="emit the Lean namespace checks")
    args = parser.parse_args()
    calibrate()
    rows, refs, ready = check(PLAN.read_text(encoding="utf-8").splitlines(), render=args.render)
    if args.render:
        print(*rows, sep="\n")
    elif args.lean:
        for ref in refs:
            module, name = ref.split(".")
            namespace = "Physical." if module in {"HalfPlane", "Matching"} else ""
            print(f"#check @GororobaMath.Cataldo.{namespace}{name}")
    else:
        print(f"exterior: {len(rows) - 1} obligations, {len(refs)} theorem references, ready: {', '.join(ready)}")


if __name__ == "__main__":
    main()
