"""Bounded asymptotic test for a static two-ended massless magnetic trace equation.

Scope:
    Exact SymPy truncated-series analysis at both asymptotic ends e in {+1, -1}
    (x = 1/u -> 0+) for the static metric -N^2 dt^2 + ds^2 + r^2 dOmega^2 with
    u = sqrt(1 + s^2), r = u + D*s^3/u^4 + E*s^3/u^6 + F*s^2/u^5, and log N = (A + B*s/u)/u^2.
    Tests right-left compatibility of R = K/r^4 + C*box(R) + O(r^-8) at x^0 and x^2
    and matches both common coefficients to independently supplied K and C.
    This module checks asymptotic trace compatibility only and does not claim a
    global equilibrium or interior solution.
"""

from __future__ import annotations

import json

import sympy as sp

SERIES_ORDER = 10


def poly_trunc(expr: sp.Expr, x: sp.Symbol, order: int = SERIES_ORDER) -> sp.Expr:
    """Truncate a polynomial expression in x to terms of degree < order."""
    poly = sp.Poly(sp.expand(expr), x)
    return sum(
        (coeff * x**deg for (deg,), coeff in poly.terms() if deg < order),
        sp.Integer(0),
    )


def poly_mul(a: sp.Expr, b: sp.Expr, x: sp.Symbol, order: int = SERIES_ORDER) -> sp.Expr:
    """Multiply two polynomials in x and truncate to degree < order."""
    return poly_trunc(sp.expand(a * b), x, order)


def poly_inv(g: sp.Expr, x: sp.Symbol, order: int = SERIES_ORDER) -> sp.Expr:
    """Invert a polynomial g(x) with g(0) == 1 modulo x**order."""
    if sp.simplify(g.subs(x, 0) - 1) != 0:
        raise ValueError("poly_inv requires constant term equal to 1")
    p = poly_trunc(g - 1, x, order)
    acc = sp.Integer(1)
    term = sp.Integer(1)
    for _ in range(1, order):
        term = poly_mul(-term, p, x, order)
        if term == 0:
            break
        acc = sp.expand(acc + term)
    return acc


def ds_deriv(expr: sp.Expr, v: sp.Expr, x: sp.Symbol, order: int = SERIES_ORDER) -> sp.Expr:
    """Apply d/ds = -v * x^2 * d/dx truncated to degree < order."""
    return poly_mul(-v * x**2, sp.diff(expr, x), x, order)


def v_series(end: int, x: sp.Symbol, order: int = SERIES_ORDER) -> sp.Expr:
    """Return truncated series for v = e * sqrt(1 - x^2) modulo x**order."""
    if end not in (-1, 1):
        raise ValueError("end must be +1 or -1")
    terms = [sp.binomial(sp.Rational(1, 2), k) * (-(x**2)) ** k for k in range(order // 2 + 1) if 2 * k < order]
    return sp.expand(end * sum(terms, sp.Integer(0)))


def expand_end(
    end: int,
    A: sp.Expr,
    B: sp.Expr,
    D: sp.Expr,
    E: sp.Expr,
    F: sp.Expr = sp.S.Zero,
    order: int = SERIES_ORDER,
) -> dict[str, sp.Expr]:
    """Compute truncated asymptotic coefficients of r^4*R and r^4*box(R) at one end."""
    if order < 8:
        raise ValueError("the subleading trace needs at least eight orders")
    x = sp.Symbol("x")
    v = v_series(end, x, order)
    v2 = poly_mul(v, v, x, order)
    v3 = poly_mul(v2, v, x, order)

    # r = x^-1 * g(x) where g(x) = 1 + D*v^3*x^2 + (E*v^3 + F*v^2)*x^4
    g = poly_trunc(1 + D * v3 * x**2 + (E * v3 + F * v2) * x**4, x, order)
    inv_g = poly_inv(g, x, order)
    inv_g2 = poly_mul(inv_g, inv_g, x, order)

    # r' = v * (g - x * dg/dx), r'' = ds_deriv(r')
    r1 = poly_mul(v, poly_trunc(g - x * sp.diff(g, x), x, order), x, order)
    r2 = ds_deriv(r1, v, x, order)

    log_n = poly_trunc((A + B * v) * x**2, x, order)
    h = ds_deriv(log_n, v, x, order)
    h1 = ds_deriv(h, v, x, order)
    h2 = poly_mul(h, h, x, order)

    # R = 2*(1 - r'^2)/r^2 - 4*r''/r - 2*(h' + h^2) - 4*h*r'/r
    term1 = poly_mul(
        2 * x**2 * poly_trunc(1 - poly_mul(r1, r1, x, order), x, order),
        inv_g2,
        x,
        order,
    )
    term2 = poly_mul(-4 * x * r2, inv_g, x, order)
    term3 = poly_trunc(-2 * (h1 + h2), x, order)
    term4 = poly_mul(-4 * x * poly_mul(h, r1, x, order), inv_g, x, order)
    R = poly_trunc(term1 + term2 + term3 + term4, x, order)

    # box(R) = R'' + (h + 2*r'/r) * R'
    R1 = ds_deriv(R, v, x, order)
    R2 = ds_deriv(R1, v, x, order)
    coeff_R1 = poly_trunc(h + poly_mul(2 * x * r1, inv_g, x, order), x, order)
    box_R = poly_trunc(R2 + poly_mul(coeff_R1, R1, x, order), x, order)

    R_poly = sp.Poly(R, x)
    box_poly = sp.Poly(box_R, x)
    for k in range(4):
        if sp.simplify(R_poly.nth(k)) != 0:
            raise AssertionError(f"Unexpected nonzero R x^{k} term at end {end}")
        if sp.simplify(box_poly.nth(k)) != 0:
            raise AssertionError(f"Unexpected nonzero box(R) x^{k} term at end {end}")

    g2 = poly_mul(g, g, x, order)
    g4 = poly_mul(g2, g2, x, order)
    R_shift = sp.expand(R / x**4)
    box_shift = sp.expand(box_R / x**4)

    r4R = poly_mul(g4, R_shift, x, 4)
    r4boxR = poly_mul(g4, box_shift, x, 4)

    r4R_poly = sp.Poly(r4R, x)
    r4boxR_poly = sp.Poly(r4boxR, x)
    return {
        "r4R_x0": sp.expand(r4R_poly.nth(0)),
        "r4R_x1": sp.expand(r4R_poly.nth(1)),
        "r4R_x3": r4R_poly.nth(3),
        "r4boxR_x3": r4boxR_poly.nth(3),
        "r4R_x2": sp.expand(r4R_poly.nth(2)),
        "r4boxR_x0": sp.expand(r4boxR_poly.nth(0)),
        "r4boxR_x1": sp.expand(r4boxR_poly.nth(1)),
        "r4boxR_x2": sp.expand(r4boxR_poly.nth(2)),
    }


A, B, D, E, F, K, C = sp.symbols("A B D E F K C", real=True)


def equations():
    """Return the two endpoint residual vectors for fixed source data."""
    ends = {}
    for side in (-1, 1):
        t = expand_end(side, A, B, D, E, F)
        ends[side] = tuple(sp.expand(t[f"r4R_x{i}"] - C * t[f"r4boxR_x{i}"] - (K if i == 0 else 0)) for i in range(4))
    return ends


def solve(ends):
    """Eliminate odd shape terms first and keep both source parameters fixed."""
    left, right = ends[-1], ends[1]
    values = {}
    for var, eq in [
        (D, right[0] - left[0]),
        (A, right[0] + left[0]),
        (E, right[2] - left[2]),
        (F, right[2] + left[2]),
    ]:
        poly = sp.Poly(eq.subs(values), var)
        if poly.degree() != 1 or poly.LC().is_zero is not False:
            raise ArithmeticError(f"noninvertible constraint for {var}")
        values[var] = sp.factor(-poly.TC() / poly.LC())
    for row in ends.values():
        if len(row) != 4 or any(sp.expand(v.subs(values)) != 0 for v in row):
            raise ArithmeticError("unmatched exterior coefficient")
    return values


def throat_certificate(values):
    """Give a sufficient strict lower bound for r'/v, v=s/u."""
    d, e, f = (values[k] for k in (D, E, F))
    return 1 - 2 / sp.sqrt(3) * (abs(d) + abs(e)) - 2 * abs(f)


if __name__ == "__main__":
    ends = equations()
    solution = solve(ends)
    print(
        json.dumps(
            {
                "scope": "Exterior trace through inverse sixth power only",
                "residuals": {str(k): list(map(str, row)) for k, row in ends.items()},
                "shape": {str(k): str(v) for k, v in solution.items()},
                "lower_bound": str(throat_certificate(solution)),
            },
            sort_keys=True,
            indent=2,
        )
    )
