"""Independent proper-distance expansion of the exterior trace."""

import sympy as sp


def proper_end(e, A, B, D, E, F):
    y = sp.Symbol("y", positive=True)
    p, q = sp.S.Half + e * D, -sp.Rational(1, 8) + e * (E - 2 * D) + F
    a, b = A + e * B, -A - 3 * e * B / 2
    r = 1 / y + p * y + q * y**3
    phi = a * y**2 + b * y**4

    def ds(expr):
        return -e * y**2 * sp.diff(expr, y)

    v, h = ds(r), ds(phi)
    terms = [
        2 * (1 - v**2) * r**2,
        -4 * ds(v) * r**3,
        -2 * (ds(h) + h**2) * r**4,
        -4 * h * v * r**3,
    ]

    def coeff(k):
        return sum(t.series(y, 0, 3).removeO().expand().coeff(y, k) for t in terms)

    return coeff(0), coeff(2)


def check():
    from exterior import (
        A,
        B,
        C,
        D,
        E,
        F,
        K,
        equations,
        expand_end,
        solve,
        throat_certificate,
    )

    shifts = {D: -B, E: (16 * A - 34) * B / 36}
    for e in (-1, 1):
        leading, second = proper_end(e, A, B, D, E, F)
        actual = expand_end(e, A, B, D, E, F)
        expected = {
            "r4R_x0": leading,
            "r4R_x1": 0,
            "r4R_x2": second,
            "r4boxR_x0": 0,
            "r4boxR_x1": 0,
            "r4boxR_x2": 12 * leading,
        }
        for key, target in expected.items():
            if sp.expand(actual[key] - target) != 0:
                raise ArithmeticError((e, key, actual[key], target))
        if sp.expand(leading.subs(shifts) + 2 + 4 * A) != 0:
            raise ArithmeticError("common leading trace")
        if sp.expand(second.subs(shifts) - 8 * A + 8 * A**2 - 6 * B**2 + 36 * F) != 0:
            raise ArithmeticError("common subleading trace")
    ends = equations()
    solution = solve(ends)
    if any(expr.subs(K, 0).has(C) for expr in solution.values()):
        raise ArithmeticError("zero leading trace retains the Laplacian coefficient")
    for k, c in [(-6, 0), (-6, -sp.Rational(1, 48)), (0, 7), (0, 0)]:
        data = {K: k, C: c, B: sp.S.Half}
        shape = {var: expr.subs(data) for var, expr in solution.items()}
        if any(v.subs(shape).subs(data) != 0 for row in ends.values() for v in row):
            raise ArithmeticError("source match")
        if k == -6 and c == 0:
            if shape != {
                A: 1,
                D: -sp.S.Half,
                E: -sp.Rational(1, 4),
                F: sp.Rational(1, 24),
            }:
                raise ArithmeticError("sample")
            if not throat_certificate(shape) > 0:
                raise ArithmeticError("throat bound")
            for var in (D, E, F):
                bad = {**shape, var: 0}
                if all(v.subs(bad).subs(data) == 0 for row in ends.values() for v in row):
                    raise ArithmeticError(f"missed deleted {var}")
            for var in (K, C):
                wrong = {**data, var: data[var] + 1}
                if all(v.subs(shape).subs(wrong) == 0 for row in ends.values() for v in row):
                    raise ArithmeticError("source mismatch")
    for bad in ({1: ends[1]}, {1: ends[1], -1: ends[1]}):
        try:
            solve(bad)
        except (KeyError, ArithmeticError):
            continue
        raise ArithmeticError("lost end")
    s = sp.Symbol("s", real=True)
    u = sp.sqrt(1 + s**2)
    v = s / u
    r = u + D * s**3 / u**4 + E * s**3 / u**6 + F * s**2 / u**5
    ratio = 1 + D * v * (3 - 4 * v**2) / u**2 + E * v * (3 - 6 * v**2) / u**4 + F * (2 - 5 * v**2) / u**4
    if sp.simplify(sp.diff(r, s) - v * ratio) != 0:
        raise ArithmeticError("area gradient")
    if sp.diff(r, s, 2).subs({s: 0, F: sp.Rational(1, 24)}) != sp.Rational(13, 12):
        raise ArithmeticError("throat flaring")
    print("Both expansions, source controls and throat bound pass.")


if __name__ == "__main__":
    check()
