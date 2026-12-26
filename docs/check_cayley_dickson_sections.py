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
census = run_path(str(CENSUS))
multiply = census["doubled_product"]
basis_sign = census["sign"]
SUPPORT = (1, 10, 18, 25)
OFFSETS = (0, 11, 19, 24)
PERMUTATIONS = [
    ((-1) ** sum(order[i] > order[j] for i, j in combinations(range(4), 2)), order) for order in permutations(range(4))
]


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def columns(size: int) -> dict[tuple[int, int], list[int]]:
    basis = [[int(i == j) for j in range(size)] for i in range(size)]
    result = {}
    for i, j in product(range(size), repeat=2):
        entry = multiply(basis[i], basis[j], False)
        result[i, j] = entry

    def agrees() -> bool:
        return all(
            sum(map(abs, entry)) == 1 and entry[i ^ j] == basis_sign(size, i, j) for (i, j), entry in result.items()
        )

    require(agrees(), "basis product convention")
    for i in range(size):
        require(result[0, i] == result[i, 0] == basis[i], "identity")
        require(result[i, i][0] == (1 if i == 0 else -1), "basis square")
    original = result[1, 2]
    result[1, 2] = multiply(basis[1], basis[2], True)
    require(not agrees(), "opposite product accepted")
    result[1, 2] = original
    return result


def check_incidence() -> None:
    indices = range(16)
    table = columns(16)
    blades = [(i, j, sign) for i, j in combinations(indices, 2) for sign in (-1, 1)]
    cells: Counter[tuple[int, int]] = Counter()
    edges: Counter[tuple[int, int]] = Counter()
    index_keys = [set() for _ in indices]
    labels = range(9, 16)
    for (i, j, s), (k, last, t) in product(blades, repeat=2):
        terms = zip(table[i, k], table[i, last], table[j, k], table[j, last], strict=True)
        if any(a + t * b + s * c + s * t * d for a, b, c, d in terms):
            continue
        (normal,) = [u for u in labels if all((u & v).bit_count() % 2 == 0 for v in (i, j, k, last))]
        require(i ^ j == k ^ last, "common key")
        cells[normal, i ^ j] += 1
        for index in (i, j, k, last):
            index_keys[index].add(i ^ j)
        edges.update(combinations(sorted((i, j, k, last)), 2))

    require(sum(cells.values()) == 336 and len(cells) == 28 and len(edges) == 84, "census")
    for i in indices:
        expected_keys = set(labels) - {8 + i % 8} if i % 8 else set()
        require(index_keys[i] == expected_keys, "basis index keys")
    for u, key in product(labels, repeat=2):
        require(cells[u, key] == 12 * int((u & key).bit_count() % 2 == 0), "plane incidence")
    rows = [[int(cells[u, key] > 0) for key in labels] for u in labels]
    require(rows == list(map(list, zip(*rows, strict=True))), "symmetry")
    require(sum(rows[i][i] for i in range(7)) == 4, "trace")

    def matches(candidate: list[list[int]]) -> bool:
        if any(candidate[u - 9][key - 9] != int(cells[u, key] > 0) for u, key in product(labels, repeat=2)):
            return False
        for i, j in product(indices, repeat=2):
            weight = edges[tuple(sorted((i, j)))]
            edge = weight > 0
            if edge != (bool(index_keys[i]) and bool(index_keys[j]) and index_keys[i] != index_keys[j]):
                return False
            if edge and weight != (16 if i // 8 == j // 8 else 32):
                return False
            if edge != (i % 8 != 0 and j % 8 != 0 and i % 8 != j % 8):
                return False
            if i % 8 and j % 8:
                pair = zip(candidate[i % 8 - 1], candidate[j % 8 - 1], strict=True)
                if 2 * int(edge) + sum(a * b for a, b in pair) != 4:
                    return False
        return True

    require(matches(rows), "shared keys and participation")
    require(not matches([rows[1], rows[0], *rows[2:]]), "swapped normals accepted")
    require(not matches([row[1:] + row[:1] for row in rows]), "shifted keys accepted")
    rows[0][0] ^= 1
    require(not matches(rows), "changed incidence accepted")


def determinant(matrix: list[list[int]]) -> int:
    return sum(sign * prod(matrix[i][order[i]] for i in range(4)) for sign, order in PERMUTATIONS)


def check_section() -> None:
    table = columns(32)
    require({base ^ shift for base in range(8) for shift in OFFSETS} == set(range(32)), "block partition")

    def matches(values: tuple[int, ...]) -> bool:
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
    table[1, 4][5] *= -1
    require(not matches((1, 2, 3, 4)), "changed multiplication sign accepted")


if __name__ == "__main__":
    check_incidence()
    check_section()
    print("PASS: 1,280 basis products, 57,600 blade pairs, 256 adjacency entries, 19,800 determinants and controls")
