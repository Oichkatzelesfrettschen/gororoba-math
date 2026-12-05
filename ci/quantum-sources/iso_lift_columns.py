"""Render columns 2 to 17 of the Iso -> N- lift certificate over Q(i) into rocq/iso-lift-columns.

The modules are the renderings of load_certificate and render_column of iso_qi_column.py, which pins every input by
sha256 and checks each identity and its mutant over Q(i) before it renders; IsoLiftColumns.order lists the modules, one
name a line. Each module imports IsoLiftData of rocq/quantum, which iso_qi_column.py renders with column 1.

    GOROROBA_QUANTUM=PATH "$PYTHON" -B ci/quantum-sources/iso_lift_columns.py --check | --write

--write goes only to rocq/iso-lift-columns of this checkout: it refuses ISO_LIFT_COLUMNS_ROCQ, a directory that is a
link or lies outside the checkout, and a linked file there, with status 2 (quantum_checkout.py refuses every other
option in a write). --check compares the rendering with that directory, or with the existing directory
ISO_LIFT_COLUMNS_ROCQ names, and creates nothing: status 1 when a rendered file is missing or differs, or when the
directory holds a source or an order file that the rendering lacks. Needs python-flint and sympy (check_column.py).
"""

from __future__ import annotations

import argparse
import os
import sys
from pathlib import Path

import iso_qi_column
from quantum_checkout import MATH

TREE = MATH / "rocq" / "iso-lift-columns"
CHECK_DIR_VARIABLE = "ISO_LIFT_COLUMNS_ROCQ"
ORDER_FILE = "IsoLiftColumns.order"
TREE_COLUMNS = list(range(2, iso_qi_column.COLUMNS + 1))


def refuse(message: str) -> SystemExit:
    print(f"iso_lift_columns: {message}", file=sys.stderr)
    return SystemExit(2)


def render_all() -> dict[str, str]:
    """The file name and text of every output, the order file last."""
    cert = iso_qi_column.load_certificate(TREE_COLUMNS)
    files = {}
    for column in TREE_COLUMNS:
        text, summary = iso_qi_column.render_column(cert, column)
        files[f"IsoLiftColumn{column}.v"] = text
        print(f"iso_lift_columns: column {column}: {summary}")
    files[ORDER_FILE] = "".join(f"IsoLiftColumn{column}\n" for column in TREE_COLUMNS)
    return files


def tracked_tree() -> Path:
    """rocq/iso-lift-columns of this checkout, a plain directory with no symbolic or second hard link among its files,
    since a write truncates the inode a name points at."""
    if TREE.is_symlink() or not TREE.is_dir() or not TREE.resolve().is_relative_to(MATH.resolve()):
        raise refuse(f"{TREE} is no plain directory of this checkout")
    for entry in TREE.iterdir():
        if entry.is_symlink():
            raise refuse(f"{entry} is a symbolic link")
        if entry.is_file() and entry.stat().st_nlink > 1:
            raise refuse(f"{entry} is a file with a second hard link")
    return TREE.resolve()


def rendered_names(directory: Path) -> set[str]:
    """The names in the directory that the rendering owns: every .v file and the order file."""
    return {entry.name for entry in directory.iterdir() if entry.suffix == ".v" or entry.name == ORDER_FILE}


def fresh(path: Path, rendered: str) -> bool:
    return path.is_file() and path.read_text(encoding="utf-8") == rendered


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true", help="write the modules and the order file")
    mode.add_argument("--check", action="store_true", help="compare the rendering with the tracked tree")
    arguments = parser.parse_args()
    override = os.environ.get(CHECK_DIR_VARIABLE, "")
    if arguments.write:
        if override:
            raise refuse(f"a write goes to rocq/iso-lift-columns of this checkout only; refused: {CHECK_DIR_VARIABLE}")
        directory = tracked_tree()
    elif override:
        directory = Path(override)
        if not directory.is_dir():
            raise refuse(f"{CHECK_DIR_VARIABLE}={override} is no existing directory")
    else:
        directory = tracked_tree()
    files = render_all()
    if arguments.write:
        for name, text in files.items():
            (directory / name).write_text(text, encoding="utf-8")
    problems = [name for name, text in files.items() if not fresh(directory / name, text)]
    problems += sorted(f"{name} (not rendered)" for name in rendered_names(directory) - set(files))
    if problems:
        print(f"iso_lift_columns: {directory.name} differs from the rendering: {', '.join(problems)}", file=sys.stderr)
        return 1
    print(f"iso_lift_columns: {len(files) - 1} modules and {ORDER_FILE} {'written' if arguments.write else 'fresh'}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
