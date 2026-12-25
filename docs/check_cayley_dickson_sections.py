"""Check the sedenion incidence and the four-coordinate pathion section by integer arithmetic.

Run from the repository root. The recursive product comes from the index-plane census.
The interpolation argument and the signed blade convention are in cayley-dickson-sections.md.
"""

from collections import Counter
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path
from runpy import run_path

CENSUS = Path(__file__).parent / "archive/reviews/sedenion-index-plane-incidence/census.py"
multiply = run_path(str(CENSUS))["doubled_product"]
SUPPORT = (1, 10, 18, 25)
OFFSETS = (0, 11, 19, 24)
PERMUTATIONS = [
    ((-1) ** sum(order[i] > order[j] for i, j in combinations(range(4), 2)), order) for order in permutations(range(4))
]


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def columns(size: int, support: tuple[int, ...]) -> dict[tuple[int, int], list[int]]:
    basis = [[int(i == j) for j in range(size)] for i in range(size)]
    result = {}
    for i, j in product(support, range(size)):
        entry = multiply(basis[i], basis[j], False)
        require(sum(map(abs, entry)) == 1 and entry[i ^ j] != 0, "signed XOR support")
        result[i, j] = entry
    return result


def check_incidence() -> None:
    indices = range(16)
    table = columns(16, tuple(indices))
    blades = [(i, j, sign) for i, j in combinations(indices, 2) for sign in (-1, 1)]
    cells: Counter[tuple[int, int]] = Counter()
    edges: set[tuple[int, int]] = set()
    labels = range(9, 16)
    for (i, j, s), (k, last, t) in product(blades, repeat=2):
        terms = zip(table[i, k], table[i, last], table[j, k], table[j, last], strict=True)
        if any(a + t * b + s * c + s * t * d for a, b, c, d in terms):
            continue
        (normal,) = [u for u in labels if all((u & v).bit_count() % 2 == 0 for v in (i, j, k, last))]
        require(i ^ j == k ^ last, "common key")
        cells[normal, i ^ j] += 1
        edges.update(combinations(sorted((i, j, k, last)), 2))

    require(sum(cells.values()) == 336 and len(cells) == 28 and len(edges) == 84, "census")
    for u, key in product(labels, repeat=2):
        require(cells[u, key] == 12 * int((u & key).bit_count() % 2 == 0), "plane incidence")
    rows = [[int(cells[u, key] > 0) for key in labels] for u in labels]
    require(rows == list(map(list, zip(*rows, strict=True))), "symmetry")
    require(sum(rows[i][i] for i in range(7)) == 4, "trace")

    def matches(candidate: list[list[int]]) -> bool:
        for i, j in product(indices, repeat=2):
            edge = tuple(sorted((i, j))) in edges
            if edge != (i % 8 != 0 and j % 8 != 0 and i % 8 != j % 8):
                return False
            if i % 8 and j % 8:
                pair = zip(candidate[i % 8 - 1], candidate[j % 8 - 1], strict=True)
                if 2 * int(edge) + sum(a * b for a, b in pair) != 4:
                    return False
        return True

    require(matches(rows), "shared keys and participation")
    rows[0][0] ^= 1
    require(not matches(rows), "changed incidence accepted")


def determinant(matrix: list[list[int]]) -> int:
    return sum(sign * prod(matrix[i][order[i]] for i in range(4)) for sign, order in PERMUTATIONS)


def check_section() -> None:
    table = columns(32, SUPPORT)
    require({base ^ shift for base in range(8) for shift in OFFSETS} == set(range(32)), "block partition")

    def matches(values: tuple[int, ...], mutate: bool = False) -> bool:
        a, c, b, d = values
        norm = sum(entry**2 for entry in values)
        quadric = a * a + c * c - b * b - d * d
        forms = [a + s * c + t * (b - s * d) for s, t in product((-1, 1), repeat=2)]
        require(prod(forms) == quadric**2 - 4 * (a * c + b * d) ** 2, "quartic")
        for base in range(8):
            block = [
                [values[SUPPORT.index(1 ^ i ^ j)] * table[1 ^ i ^ j, base ^ j][base ^ 1 ^ i] for j in OFFSETS]
                for i in OFFSETS
            ]
            if mutate and base == 4:
                block[0][0] *= -1
            gram = [[sum(row[i] * row[j] for row in block) for j in range(4)] for i in range(4)]
            for z in range(5):
                expected = (
                    (z - norm) ** 2 * ((z - norm) ** 2 - norm**2 + quadric**2)
                    if base < 4
                    else prod(z - form**2 for form in forms)
                )
                if determinant([[int(i == j) * z - gram[i][j] for j in range(4)] for i in range(4)]) != expected:
                    return False
        return True

    simplex = [point for point in product(range(9), repeat=4) if sum(point) <= 8]
    require(len(simplex) == 495 and all(matches(point) for point in simplex), "block characteristic polynomials")
    require(not matches((1, 2, 3, 4), mutate=True), "changed multiplication sign accepted")


if __name__ == "__main__":
    check_incidence()
    check_section()
    print("PASS: 57,600 blade pairs, 256 adjacency entries, 19,800 determinants and both negative controls")
