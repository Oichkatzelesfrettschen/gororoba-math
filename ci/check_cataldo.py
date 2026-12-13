"""Check the exterior proof dependency order and source locators. Lean checks the proofs."""

import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PLAN = ROOT / "docs/plans/cataldo-exterior.tsv"
SOURCES = ROOT / "lean/GororobaMath/Analysis"


def check(lines: list[str], declarations: set[str]) -> dict[str, str]:
    if not lines or lines[0] != "id\tdepends\ttheorem\tobligation":
        raise ValueError("invalid exterior ledger header")
    refs: dict[str, str] = {}
    leaves = set()
    for line in lines[1:]:
        key, parents, ref, goal = line.split("\t")
        if not re.fullmatch("[a-z]+(?:-[a-z]+)*", key) or key in refs or not goal.strip():
            raise ValueError(f"invalid or duplicate obligation {key}")
        needs = [] if parents == "-" else parents.split(",")
        if len(needs) != len(set(needs)) or not set(needs) <= refs.keys():
            raise ValueError(f"{key} needs distinct earlier prerequisites")
        if ref != "-" and ref not in declarations:
            raise ValueError(f"{key} cites an unknown theorem {ref}")
        if ref != "-" and any(refs[parent] == "-" for parent in needs):
            raise ValueError(f"{key} cites a proof before its prerequisites")
        refs[key] = ref
        leaves.difference_update(needs)
        leaves.add(key)
    if leaves != {"physical-width"}:
        raise ValueError("every obligation must lead to physical-width")
    return refs


def main() -> None:
    declarations = {
        f"{path.stem.removeprefix('Cataldo')}.{name}"
        for path in SOURCES.glob("Cataldo*.lean")
        for name in re.findall(r"^theorem (\w+)\b", path.read_text(encoding="utf-8"), re.MULTILINE)
    }
    lines = PLAN.read_text(encoding="utf-8").splitlines()
    refs = check(lines, declarations)
    for bad in (lines[:-1], lines + [lines[1]], [lines[0], *lines[2:]], [*lines, "orphan\t-\t-\tx"]):
        try:
            check(bad, declarations)
        except ValueError:
            continue
        raise ValueError("a malformed dependency graph passed")
    try:
        check(lines, set())
    except ValueError:
        pass
    else:
        raise ValueError("the ledger passed without its proof sources")
    print(f"exterior: {len(refs)} obligations, {sum(ref != '-' for ref in refs.values())} theorem references")


if __name__ == "__main__":
    main()
