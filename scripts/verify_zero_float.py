"""Zero-float exact symbolic verification for Exact Quadrature, Peano-Kernel,
and Ostrowski-Gruss-Euler-Maclaurin Deficit Geometry.

Every computation uses exact SymPy rationals and integers (zero float literals,
zero float() calls, zero sp.Float calls, zero .evalf() calls — audited via AST self-check).
"""

from __future__ import annotations

import ast
import pathlib
from typing import Dict, Any
import sympy as sp


def audit_ast_zero_float(filepath: pathlib.Path | None = None) -> Dict[str, Any]:
    """AST-audit this script for zero float literals, zero float()/Float() calls, zero evalf() calls."""
    target = pathlib.Path(__file__) if filepath is None else filepath
    tree = ast.parse(target.read_text(encoding="utf-8"))
    float_literals = 0
    float_calls = 0
    evalf_calls = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in ("float", "Float"):
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr == "Float":
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr in ("evalf", "n", "N"):
                evalf_calls += 1
    assert float_literals == 0, f"Found {float_literals} float literals"
    assert float_calls == 0, f"Found {float_calls} float/Float calls"
    assert evalf_calls == 0, f"Found {evalf_calls} evalf() calls"
    return {
        "status": "ZERO_FLOAT_AST_CLEAN",
        "float_literals": float_literals,
        "float_calls": float_calls,
        "evalf_calls": evalf_calls,
    }


def verify_section2_ostrowski_iyengar() -> Dict[str, Any]:
    """Verify Theorem 2.1: Six-threshold Ostrowski-Bullen-Simpson family, IBP identities, and Iyengar deficit."""
    theta, t = sp.symbols("theta t", real=True)
    # Order-1 Peano kernel: K_{1,theta}(t) = t - theta/2 on [0, 1/2], t - 1 + theta/2 on (1/2, 1]
    k1_left = t - theta / 2
    k1_right = t - 1 + theta / 2
    # Order-2 Peano kernel: K_{2,theta}(t) = t*(theta - t)/2 on [0, 1/2], (1-t)*(theta - 1 + t)/2 on (1/2, 1]
    k2_left = t * (theta - t) / 2
    k2_right = (1 - t) * (theta - 1 + t) / 2

    # Direct symbolic IBP verification on a generic degree-4 polynomial f(t) = sum c_j t^j
    c0, c1, c2, c3, c4 = sp.symbols("c0 c1 c2 c3 c4")
    f_gen = c0 + c1 * t + c2 * t**2 + c3 * t**3 + c4 * t**4
    q_theta_gen = (
        theta * (f_gen.subs(t, 0) + f_gen.subs(t, 1)) / 2
        + (1 - theta) * f_gen.subs(t, sp.Rational(1, 2))
        - sp.integrate(f_gen, (t, 0, 1))
    )
    ibp1 = sp.integrate(k1_left * sp.diff(f_gen, t), (t, 0, sp.Rational(1, 2))) + sp.integrate(
        k1_right * sp.diff(f_gen, t), (t, sp.Rational(1, 2), 1)
    )
    ibp2 = sp.integrate(k2_left * sp.diff(f_gen, t, 2), (t, 0, sp.Rational(1, 2))) + sp.integrate(
        k2_right * sp.diff(f_gen, t, 2), (t, sp.Rational(1, 2), 1)
    )
    assert sp.simplify(q_theta_gen - ibp1) == 0
    assert sp.simplify(q_theta_gen - ibp2) == 0

    # Order-1 L^1 norm for theta in [0, 1] and L^2 norm squared for all theta in R
    l1_k1 = sp.simplify(
        2 * (sp.integrate(-k1_left, (t, 0, theta / 2)) + sp.integrate(k1_left, (t, theta / 2, sp.Rational(1, 2))))
    )
    l1_k1_sos = sp.Rational(1, 8) + sp.Rational(1, 2) * (theta - sp.Rational(1, 2)) ** 2
    assert sp.simplify(l1_k1 - l1_k1_sos) == 0

    l2_k1_sq = sp.simplify(2 * sp.integrate(k1_left**2, (t, 0, sp.Rational(1, 2))))
    l2_k1_sq_sos = sp.Rational(1, 48) + sp.Rational(1, 4) * (theta - sp.Rational(1, 2)) ** 2
    assert sp.simplify(l2_k1_sq - l2_k1_sq_sos) == 0

    # Order-2 signed integral, L^1 norm on [0, 1/2], and L^2 norm squared on R
    signed_k2 = sp.simplify(2 * sp.integrate(k2_left, (t, 0, sp.Rational(1, 2))))
    assert sp.simplify(signed_k2 - (3 * theta - 1) / 24) == 0

    l1_k2_mid = sp.simplify(
        2 * (sp.integrate(k2_left, (t, 0, theta)) + sp.integrate(-k2_left, (t, theta, sp.Rational(1, 2))))
    )
    assert sp.simplify(l1_k2_mid - (8 * theta**3 - 3 * theta + 1) / 24) == 0
    dl1 = sp.diff(l1_k2_mid, theta)
    crit = [r for r in sp.solve(dl1, theta) if r > 0 and r < sp.Rational(1, 2)]
    assert crit == [sp.sqrt(2) / 4], f"Unexpected L1 critical point: {crit}"
    l1_opt = sp.simplify(l1_k2_mid.subs(theta, sp.sqrt(2) / 4))
    assert sp.simplify(l1_opt - (2 - sp.sqrt(2)) / 48) == 0

    l1_vals = {
        "l1_opt_sqrt2_4": l1_opt,
        "simpson_1_3": sp.simplify(l1_k2_mid.subs(theta, sp.Rational(1, 3))),
        "l2_opt_3_8": sp.simplify(l1_k2_mid.subs(theta, sp.Rational(3, 8))),
        "bullen_1_2": sp.simplify(l1_k2_mid.subs(theta, sp.Rational(1, 2))),
        "midpoint_0": sp.simplify(l1_k2_mid.subs(theta, 0)),
        "trapezoid_1": sp.simplify(2 * sp.integrate(k2_left.subs(theta, 1), (t, 0, sp.Rational(1, 2)))),
    }
    assert l1_vals["simpson_1_3"] == sp.Rational(1, 81)
    assert l1_vals["l2_opt_3_8"] == sp.Rational(19, 1536)
    assert l1_vals["bullen_1_2"] == sp.Rational(1, 48)
    assert l1_vals["midpoint_0"] == sp.Rational(1, 24)
    assert l1_vals["trapezoid_1"] == sp.Rational(1, 12)
    assert sp.simplify(l1_vals["simpson_1_3"] - l1_vals["l1_opt_sqrt2_4"]) > 0
    assert (
        l1_vals["simpson_1_3"]
        < l1_vals["l2_opt_3_8"]
        < l1_vals["bullen_1_2"]
        < l1_vals["midpoint_0"]
        < l1_vals["trapezoid_1"]
    )

    l2_k2_sq = sp.simplify(2 * sp.integrate(k2_left**2, (t, 0, sp.Rational(1, 2))))
    l2_k2_sq_sos = sp.Rational(1, 5120) + sp.Rational(1, 48) * (theta - sp.Rational(3, 8)) ** 2
    assert sp.simplify(l2_k2_sq - l2_k2_sq_sos) == 0
    assert sp.simplify(l2_k2_sq.subs(theta, sp.Rational(3, 8))) == sp.Rational(1, 5120)
    assert sp.simplify(l2_k2_sq.subs(theta, sp.Rational(1, 3))) == sp.Rational(1, 4320)
    assert sp.simplify(l2_k2_sq.subs(theta, sp.Rational(1, 2))) == sp.Rational(1, 1920)

    # Exact Iyengar (1938) integral deficit verification on a generic cubic f(t) = c0 + c1*t + c2*t^2 + c3*t^3
    L, M = sp.symbols("L M", positive=True)
    f_poly = c0 + c1 * t + c2 * t**2 + c3 * t**3
    df_poly = sp.diff(f_poly, t)
    fa, fb = f_poly.subs(t, 0), f_poly.subs(t, L)
    s_slope = (fb - fa) / (M * L)
    t_star = L / 2 + (fb - fa) / (2 * M)
    iyengar_lhs = M * L * (1 - s_slope**2) / 4 - (sp.integrate(f_poly, (t, 0, L)) / L - (fa + fb) / 2)
    iyengar_rhs = (
        sp.integrate((t_star - t) * (M - df_poly), (t, 0, t_star))
        + sp.integrate((t - t_star) * (M + df_poly), (t, t_star, L))
    ) / L
    assert sp.simplify(iyengar_lhs - iyengar_rhs) == 0

    return {
        "l1_k1_min": sp.simplify(l1_k1.subs(theta, sp.Rational(1, 2))),
        "l2_k1_sq_min": sp.simplify(l2_k1_sq.subs(theta, sp.Rational(1, 2))),
        "l1_k2_formula": str(sp.factor(l1_k2_mid)),
        "l1_k2_opt_theta": str(crit[0]),
        "l1_k2_opt_val": str(l1_opt),
        "l2_k2_sq_min": sp.simplify(l2_k2_sq.subs(theta, sp.Rational(3, 8))),
        "ibp_order1_order2_verified": True,
        "iyengar_deficit_zero": True,
    }


def _peano_kernel_on_segment(nodes, weights, deriv_nodes, deriv_weights, order, t_sym, seg_lo, seg_hi):
    """Exact Peano kernel K_r(t) = (1/(r-1)!) * R_x[(x - t)_+^{r-1}] on [seg_lo, seg_hi],
    with R(f) = Q(f) - int_0^1 f(x) dx and no quadrature node strictly inside (seg_lo, seg_hi)."""
    for xj in list(nodes) + list(deriv_nodes):
        assert not (seg_lo < xj < seg_hi), f"Interior node {xj} lies inside ({seg_lo}, {seg_hi})"
    r = order
    fact = sp.factorial(r - 1)
    expr = -((1 - t_sym) ** r) / sp.factorial(r)
    for xj, wj in zip(nodes, weights):
        if xj >= seg_hi:
            expr += wj * (xj - t_sym) ** (r - 1) / fact
    for xj, dj in zip(deriv_nodes, deriv_weights):
        if xj >= seg_hi:
            expr += dj * (r - 1) * (xj - t_sym) ** (r - 2) / fact
    return sp.simplify(expr)


def _homogeneous_bernstein(expr, t_sym, a, b, deg):
    """Express (x+y)^deg * expr(t = (a*x + b*y)/(x+y)) in the homogeneous barycentric basis x^{deg-j} y^j."""
    x, y = sp.symbols("x y")
    sub = sp.cancel(expr.subs(t_sym, (a * x + b * y) / (x + y)) * (x + y) ** deg)
    poly = sp.Poly(sub, x, y)
    return [sp.Rational(poly.nth(deg - j, j)) for j in range(deg + 1)]


def verify_section3_newton_cotes_hermite() -> Dict[str, Any]:
    """Verify Theorem 3.1: Bernstein-certified Newton-Cotes and Hermite-Corrected Simpson kernels & IBP."""
    t = sp.Symbol("t", real=True)

    # 1. Simpson (r=4)
    k4_simp = _peano_kernel_on_segment(
        [0, sp.Rational(1, 2), 1],
        [sp.Rational(1, 6), sp.Rational(2, 3), sp.Rational(1, 6)],
        [], [], 4, t, 0, sp.Rational(1, 2),
    )
    assert sp.simplify(k4_simp - t**3 * (2 - 3 * t) / 72) == 0
    int_simp = sp.simplify(2 * sp.integrate(k4_simp, (t, 0, sp.Rational(1, 2))))
    assert int_simp == sp.Rational(1, 2880)

    # 2. 3/8-Simpson (r=4) with sharp minimum 1/3888 on [1/3, 2/3]
    k4_38_a = _peano_kernel_on_segment(
        [0, sp.Rational(1, 3), sp.Rational(2, 3), 1],
        [sp.Rational(1, 8), sp.Rational(3, 8), sp.Rational(3, 8), sp.Rational(1, 8)],
        [], [], 4, t, 0, sp.Rational(1, 3),
    )
    k4_38_b = _peano_kernel_on_segment(
        [0, sp.Rational(1, 3), sp.Rational(2, 3), 1],
        [sp.Rational(1, 8), sp.Rational(3, 8), sp.Rational(3, 8), sp.Rational(1, 8)],
        [], [], 4, t, sp.Rational(1, 3), sp.Rational(2, 3),
    )
    assert sp.simplify(k4_38_a - t**3 * (1 - 2 * t) / 48) == 0
    u = sp.Symbol("u", real=True)
    assert sp.simplify(k4_38_b.subs(t, sp.Rational(1, 2) + u) - (1 - 12 * u**2) * (1 + 12 * u**2) / 3456) == 0
    min_38_mid = sp.simplify(k4_38_b.subs(t, sp.Rational(1, 3)))
    assert min_38_mid == sp.Rational(1, 3888)
    int_38 = sp.simplify(
        2 * sp.integrate(k4_38_a, (t, 0, sp.Rational(1, 3)))
        + sp.integrate(k4_38_b, (t, sp.Rational(1, 3), sp.Rational(2, 3)))
    )
    assert int_38 == sp.Rational(1, 6480)

    # 3. Milne open rule (r=4)
    k4_milne_a = _peano_kernel_on_segment(
        [sp.Rational(1, 4), sp.Rational(1, 2), sp.Rational(3, 4)],
        [sp.Rational(2, 3), sp.Rational(-1, 3), sp.Rational(2, 3)],
        [], [], 4, t, 0, sp.Rational(1, 4),
    )
    k4_milne_b = _peano_kernel_on_segment(
        [sp.Rational(1, 4), sp.Rational(1, 2), sp.Rational(3, 4)],
        [sp.Rational(2, 3), sp.Rational(-1, 3), sp.Rational(2, 3)],
        [], [], 4, t, sp.Rational(1, 4), sp.Rational(1, 2),
    )
    assert sp.simplify(k4_milne_a + t**4 / 24) == 0
    milne_bern = _homogeneous_bernstein(-k4_milne_b * 18432, t, sp.Rational(1, 4), sp.Rational(1, 2), 4)
    assert milne_bern == [3, 24, 72, 64, 16]
    assert all(c > 0 for c in milne_bern)
    int_milne = sp.simplify(
        2 * (sp.integrate(k4_milne_a, (t, 0, sp.Rational(1, 4))) + sp.integrate(k4_milne_b, (t, sp.Rational(1, 4), sp.Rational(1, 2))))
    )
    assert int_milne == sp.Rational(-7, 23040)

    # 4. Boole (r=6)
    boole_nodes = [0, sp.Rational(1, 4), sp.Rational(1, 2), sp.Rational(3, 4), 1]
    boole_w = [sp.Rational(7, 90), sp.Rational(32, 90), sp.Rational(12, 90), sp.Rational(32, 90), sp.Rational(7, 90)]
    k6_boole_a = _peano_kernel_on_segment(boole_nodes, boole_w, [], [], 6, t, 0, sp.Rational(1, 4))
    k6_boole_b = _peano_kernel_on_segment(boole_nodes, boole_w, [], [], 6, t, sp.Rational(1, 4), sp.Rational(1, 2))
    assert sp.simplify(k6_boole_a - t**5 * (7 - 15 * t) / 10800) == 0
    boole_bern = _homogeneous_bernstein(k6_boole_b * 44236800, t, sp.Rational(1, 4), sp.Rational(1, 2), 6)
    assert boole_bern == [13, 128, 500, 960, 880, 384, 64]
    assert all(c > 0 for c in boole_bern)
    int_boole = sp.simplify(
        2 * (sp.integrate(k6_boole_a, (t, 0, sp.Rational(1, 4))) + sp.integrate(k6_boole_b, (t, sp.Rational(1, 4), sp.Rational(1, 2))))
    )
    assert int_boole == sp.Rational(1, 1935360)

    # 5. Hermite-Corrected Simpson (r=6)
    k6_cs = _peano_kernel_on_segment(
        [0, sp.Rational(1, 2), 1],
        [sp.Rational(7, 30), sp.Rational(16, 30), sp.Rational(7, 30)],
        [0, 1],
        [sp.Rational(1, 60), sp.Rational(-1, 60)],
        6, t, 0, sp.Rational(1, 2),
    )
    assert sp.simplify(k6_cs + t**4 * ((10 * t - 7) ** 2 + 1) / 72000) == 0
    int_cs = sp.simplify(2 * sp.integrate(k6_cs, (t, 0, sp.Rational(1, 2))))
    assert int_cs == sp.Rational(-1, 604800)

    # Direct Peano integral representation verification on generic polynomials (degree 6 for r=4, degree 8 for r=6)
    cs = sp.symbols("a0:9")
    f6 = sum(cs[j] * t**j for j in range(7))
    f6_4 = sp.diff(f6, t, 4)
    # Simpson IBP
    q_simp = (f6.subs(t, 0) + 4 * f6.subs(t, sp.Rational(1, 2)) + f6.subs(t, 1)) / 6 - sp.integrate(f6, (t, 0, 1))
    ibp_simp = sp.integrate(k4_simp * f6_4, (t, 0, sp.Rational(1, 2))) + sp.integrate(
        k4_simp.subs(t, 1 - t) * f6_4, (t, sp.Rational(1, 2), 1)
    )
    assert sp.simplify(q_simp - ibp_simp) == 0
    # 3/8-Simpson IBP
    q_38 = (
        f6.subs(t, 0) + 3 * f6.subs(t, sp.Rational(1, 3)) + 3 * f6.subs(t, sp.Rational(2, 3)) + f6.subs(t, 1)
    ) / 8 - sp.integrate(f6, (t, 0, 1))
    ibp_38 = (
        sp.integrate(k4_38_a * f6_4, (t, 0, sp.Rational(1, 3)))
        + sp.integrate(k4_38_b * f6_4, (t, sp.Rational(1, 3), sp.Rational(2, 3)))
        + sp.integrate(k4_38_a.subs(t, 1 - t) * f6_4, (t, sp.Rational(2, 3), 1))
    )
    assert sp.simplify(q_38 - ibp_38) == 0
    # Milne IBP
    q_milne = (
        2 * f6.subs(t, sp.Rational(1, 4)) - f6.subs(t, sp.Rational(1, 2)) + 2 * f6.subs(t, sp.Rational(3, 4))
    ) / 3 - sp.integrate(f6, (t, 0, 1))
    ibp_milne = (
        sp.integrate(k4_milne_a * f6_4, (t, 0, sp.Rational(1, 4)))
        + sp.integrate(k4_milne_b * f6_4, (t, sp.Rational(1, 4), sp.Rational(1, 2)))
        + sp.integrate(k4_milne_b.subs(t, 1 - t) * f6_4, (t, sp.Rational(1, 2), sp.Rational(3, 4)))
        + sp.integrate(k4_milne_a.subs(t, 1 - t) * f6_4, (t, sp.Rational(3, 4), 1))
    )
    assert sp.simplify(q_milne - ibp_milne) == 0

    f8 = sum(cs[j] * t**j for j in range(9))
    f8_6 = sp.diff(f8, t, 6)
    # Boole IBP
    q_boole = sum(w * f8.subs(t, xj) for xj, w in zip(boole_nodes, boole_w)) - sp.integrate(f8, (t, 0, 1))
    ibp_boole = (
        sp.integrate(k6_boole_a * f8_6, (t, 0, sp.Rational(1, 4)))
        + sp.integrate(k6_boole_b * f8_6, (t, sp.Rational(1, 4), sp.Rational(1, 2)))
        + sp.integrate(k6_boole_b.subs(t, 1 - t) * f8_6, (t, sp.Rational(1, 2), sp.Rational(3, 4)))
        + sp.integrate(k6_boole_a.subs(t, 1 - t) * f8_6, (t, sp.Rational(3, 4), 1))
    )
    assert sp.simplify(q_boole - ibp_boole) == 0
    # Hermite-Corrected Simpson IBP
    df8 = sp.diff(f8, t)
    q_cs_gen = (
        (7 * f8.subs(t, 0) + 16 * f8.subs(t, sp.Rational(1, 2)) + 7 * f8.subs(t, 1)) / 30
        + (df8.subs(t, 0) - df8.subs(t, 1)) / 60
        - sp.integrate(f8, (t, 0, 1))
    )
    ibp_cs = sp.integrate(k6_cs * f8_6, (t, 0, sp.Rational(1, 2))) + sp.integrate(
        k6_cs.subs(t, 1 - t) * f8_6, (t, sp.Rational(1, 2), 1)
    )
    assert sp.simplify(q_cs_gen - ibp_cs) == 0

    return {
        "int_simpson": int_simp,
        "int_three_eighths": int_38,
        "min_three_eighths_mid": min_38_mid,
        "int_milne": int_milne,
        "int_boole": int_boole,
        "int_hermite_simpson": int_cs,
        "milne_bernstein_coeffs": [int(c) for c in milne_bern],
        "boole_bernstein_coeffs": [int(c) for c in boole_bern],
        "all_five_peano_ibp_verified": True,
    }


def verify_section4_popoviciu_gruss() -> Dict[str, Any]:
    """Verify Theorem 4.1: Exact finite-N Bhatia-Davis, Lagrange covariance, and sharp even/odd Popoviciu-Gruss."""
    checked_N = []
    for N in range(2, 6):
        xs = sp.symbols(f"x1:{N+1}")
        ys = sp.symbols(f"y1:{N+1}")
        m, M = sp.symbols("m M")
        Sx = sum(xs)
        Sy = sum(ys)
        mu = Sx / N
        var_x = sum((xi - mu) ** 2 for xi in xs) / N
        bd_lhs = (M - mu) * (mu - m) - var_x
        bd_rhs = sum((M - xi) * (xi - m) for xi in xs) / N
        assert sp.simplify(bd_lhs - bd_rhs) == 0

        uy = [yi - Sy / N for yi in ys]
        ux = [xi - mu for xi in xs]
        cov_xy = sum(ux[i] * uy[i] for i in range(N)) / N
        var_y = sum(u**2 for u in uy) / N
        lag_lhs = var_x * var_y - cov_xy**2
        lag_rhs = sum((ux[i] * uy[j] - ux[j] * uy[i]) ** 2 for i in range(N) for j in range(i + 1, N)) / N**2
        assert sp.simplify(lag_lhs - lag_rhs) == 0

        x_at_m = (m,) + xs[1:]
        x_at_M = (M,) + xs[1:]
        Vm = (N * sum(z**2 for z in x_at_m) - sum(x_at_m) ** 2) / N**2
        VM = (N * sum(z**2 for z in x_at_M) - sum(x_at_M) ** 2) / N**2
        vconv_lhs = ((M - xs[0]) * Vm + (xs[0] - m) * VM) / (M - m) - var_x
        vconv_rhs = sp.Rational(N - 1, N**2) * (M - xs[0]) * (xs[0] - m)
        assert sp.simplify(vconv_lhs - vconv_rhs) == 0

        cheb_lhs = cov_xy
        cheb_rhs = sum((xs[i] - xs[j]) * (ys[i] - ys[j]) for i in range(N) for j in range(i + 1, N)) / N**2
        assert sp.simplify(cheb_lhs - cheb_rhs) == 0
        checked_N.append(N)

    sharp_constants = {N: sp.Rational((N // 2) * ((N + 1) // 2), N**2) for N in range(1, 11)}
    assert sharp_constants[1] == 0
    assert sharp_constants[2] == sp.Rational(1, 4)
    assert sharp_constants[3] == sp.Rational(2, 9)
    assert sharp_constants[5] == sp.Rational(6, 25)
    assert sharp_constants[7] == sp.Rational(12, 49)

    return {
        "symbolic_N_verified": checked_N,
        "sharp_N3": sharp_constants[3],
        "sharp_N5": sharp_constants[5],
        "sharp_N7": sharp_constants[7],
    }


def verify_section5_euler_maclaurin() -> Dict[str, Any]:
    """Verify Theorem 5.1: Opposite-sign Euler-Maclaurin Bernoulli kernels and true shifted-midpoint IBP."""
    t, u, w = sp.symbols("t u w", real=True)
    trap_expected = {
        1: w,
        2: w**2,
        3: w**2 * (2 * w + 1) / 2,
        4: w**2 * (3 * w**2 + 4 * w + 2) / 3,
    }
    mid_expected = {
        1: (1 - 4 * w) / 4,
        2: (1 - 4 * w) * (4 * w + 1) / 16,
        3: (1 - 4 * w) * (16 * w**2 + 12 * w + 3) / 64,
        4: (1 - 4 * w) * (192 * w**3 + 304 * w**2 + 204 * w + 51) / 768,
    }
    max_amplitudes = {
        1: sp.Rational(1, 4),
        2: sp.Rational(1, 16),
        3: sp.Rational(3, 64),
        4: sp.Rational(17, 256),
    }
    ratios = {}
    for k in range(1, 6):
        B2k_u = sp.bernoulli(2 * k, u)
        B2k_0 = sp.bernoulli(2 * k)
        B2k_half = sp.bernoulli(2 * k, sp.Rational(1, 2))
        ratio = sp.simplify(B2k_half / B2k_0)
        expected_ratio = -(1 - sp.Rational(1, 2) ** (2 * k - 1))
        assert ratio == expected_ratio, f"Mismatch at k={k}: {ratio} vs {expected_ratio}"
        ratios[2 * k] = ratio
        if k <= 4:
            trap_k = sp.expand(((-1) ** k) * (B2k_u - B2k_0))
            mid_k = sp.expand(((-1) ** (k - 1)) * (B2k_u - B2k_half))
            assert sp.simplify(trap_k - trap_expected[k].subs(w, u * (1 - u))) == 0
            assert sp.simplify(mid_k - mid_expected[k].subs(w, u * (1 - u))) == 0
            # Verify complementary amplitude identity: trap_k(u) + mid_k(u) == max_amplitude
            assert sp.simplify(trap_k + mid_k - max_amplitudes[k]) == 0
            assert sp.simplify(sp.integrate(trap_k, (u, 0, 1)) - ((-1) ** (k - 1)) * B2k_0) == 0
            assert sp.simplify(sp.integrate(mid_k, (u, 0, 1)) - ((-1) ** k) * B2k_half) == 0

            # Direct symbolic IBP verification of BOTH trapezoid and half-period shifted midpoint EM formulas
            # on non-constant f^{(2k)} polynomials t^{2k}, t^{2k+1}, t^{2k+2}, t^{2k+3}:
            for deg in (2 * k, 2 * k + 1, 2 * k + 2, 2 * k + 3):
                f = t**deg
                f2k = sp.diff(f, t, 2 * k)
                lhs_trap = (f.subs(t, 0) + f.subs(t, 1)) / 2 - sp.integrate(f, (t, 0, 1))
                lhs_mid = f.subs(t, sp.Rational(1, 2)) - sp.integrate(f, (t, 0, 1))
                for j in range(1, k):
                    df_jump = sp.diff(f, t, 2 * j - 1).subs(t, 1) - sp.diff(f, t, 2 * j - 1).subs(t, 0)
                    lhs_trap -= sp.bernoulli(2 * j) / sp.factorial(2 * j) * df_jump
                    lhs_mid -= sp.bernoulli(2 * j, sp.Rational(1, 2)) / sp.factorial(2 * j) * df_jump
                rhs_trap = -sp.integrate((sp.bernoulli(2 * k, t) - B2k_0) * f2k, (t, 0, 1)) / sp.factorial(2 * k)
                rhs_mid = -(
                    sp.integrate((sp.bernoulli(2 * k, t + sp.Rational(1, 2)) - B2k_half) * f2k, (t, 0, sp.Rational(1, 2)))
                    + sp.integrate((sp.bernoulli(2 * k, t - sp.Rational(1, 2)) - B2k_half) * f2k, (t, sp.Rational(1, 2), 1))
                ) / sp.factorial(2 * k)
                assert sp.simplify(lhs_trap - rhs_trap) == 0, f"Trap EM failed at k={k}, deg={deg}"
                assert sp.simplify(lhs_mid - rhs_mid) == 0, f"Shifted Mid EM failed at k={k}, deg={deg}"

    return {
        "midpoint_to_trapezoid_ratios": {str(k): str(v) for k, v in ratios.items()},
        "trapezoid_w_verified_up_to": 8,
        "midpoint_w_verified_up_to": 8,
        "shifted_midpoint_ibp_verified_up_to_deg11": True,
    }


def verify_section6_fejer_bullen_chains() -> Dict[str, Any]:
    """Verify Theorem 6.1: Weighted Hermite-Hadamard-Fejer-Bullen Bernstein certificates & IBP for Beta(2,2), Beta(3,3)."""
    t, s = sp.symbols("t s", real=True)

    # Beta(2,2): w(t) = 6 t(1-t)
    w22 = 6 * t * (1 - t)
    assert sp.integrate(w22, (t, 0, 1)) == 1
    W2_22 = sp.simplify(sp.integrate((t - s) * w22.subs(t, s), (s, 0, t)))
    assert sp.simplify(W2_22 - (t**3 - t**4 / 2)) == 0
    bern22 = _homogeneous_bernstein(32 * (t / 4 - W2_22), t, 0, sp.Rational(1, 2), 4)
    assert bern22 == [0, 4, 12, 8, 1]
    assert all(c >= 0 for c in bern22)

    # Beta(3,3): w(t) = 30 t^2(1-t)^2
    w33 = 30 * t**2 * (1 - t) ** 2
    assert sp.integrate(w33, (t, 0, 1)) == 1
    W2_33 = sp.simplify(sp.integrate((t - s) * w33.subs(t, s), (s, 0, t)))
    assert sp.simplify(W2_33 - (sp.Rational(5, 2) * t**4 - 3 * t**5 + t**6)) == 0
    assert sp.simplify(W2_33 - t**4 * ((2 * t - 3) ** 2 + 1) / 4) == 0
    bern33 = _homogeneous_bernstein(64 * (t / 4 - W2_33), t, 0, sp.Rational(1, 2), 6)
    assert bern33 == [0, 8, 40, 80, 70, 26, 3]
    assert all(c >= 0 for c in bern33)

    # Direct Peano IBP verification for BOTH Beta(2,2) and Beta(3,3) on a generic degree-4 polynomial
    c0, c1, c2, c3, c4 = sp.symbols("c0 c1 c2 c3 c4")
    f_gen = c0 + c1 * t + c2 * t**2 + c3 * t**3 + c4 * t**4
    f_dd = sp.diff(f_gen, t, 2)
    M_g = f_gen.subs(t, sp.Rational(1, 2))
    T_g = (f_gen.subs(t, 0) + f_gen.subs(t, 1)) / 2
    B_g = (M_g + T_g) / 2
    for w_fn, W2_fn in ((w22, W2_22), (w33, W2_33)):
        Iw = sp.integrate(w_fn * f_gen, (t, 0, 1))
        assert sp.simplify((Iw - M_g) - sp.integrate(W2_fn * (f_dd + f_dd.subs(t, 1 - t)), (t, 0, sp.Rational(1, 2)))) == 0
        assert sp.simplify((B_g - Iw) - sp.integrate((t / 4 - W2_fn) * (f_dd + f_dd.subs(t, 1 - t)), (t, 0, sp.Rational(1, 2)))) == 0
        assert sp.simplify((T_g - Iw) - sp.integrate((t / 2 - W2_fn) * (f_dd + f_dd.subs(t, 1 - t)), (t, 0, sp.Rational(1, 2)))) == 0

    # Verify 4-point chain M <= I <= S <= B <= T on t^4 (4-convex and 2-convex)
    f4 = t**4
    M4 = f4.subs(t, sp.Rational(1, 2))
    T4 = (f4.subs(t, 0) + f4.subs(t, 1)) / 2
    B4 = (M4 + T4) / 2
    I_unif = sp.integrate(f4, (t, 0, 1))
    S4 = (2 * M4 + T4) / 3
    assert M4 < I_unif < S4 < B4 < T4
    assert sp.simplify((B4 - S4) - (T4 - M4) / 6) == 0
    assert sp.simplify((T4 - B4) - (T4 - M4) / 2) == 0

    return {
        "beta22_bernstein": [int(c) for c in bern22],
        "beta33_bernstein": [int(c) for c in bern33],
        "beta22_W2_half": W2_22.subs(t, sp.Rational(1, 2)),
        "beta33_W2_half": W2_33.subs(t, sp.Rational(1, 2)),
        "beta22_beta33_generic_ibp_verified": True,
        "chain_t4_strict": True,
    }


def run_all() -> Dict[str, Any]:
    """Execute full zero-float verification pipeline and return dynamically computed witnesses."""
    return {
        "ast_audit": audit_ast_zero_float(),
        "section2_ostrowski_iyengar": verify_section2_ostrowski_iyengar(),
        "section3_newton_cotes_hermite": verify_section3_newton_cotes_hermite(),
        "section4_popoviciu_gruss": verify_section4_popoviciu_gruss(),
        "section5_euler_maclaurin": verify_section5_euler_maclaurin(),
        "section6_fejer_bullen_chains": verify_section6_fejer_bullen_chains(),
    }


if __name__ == "__main__":
    results = run_all()
    for section, data in results.items():
        print(f"[PASS] {section}: {data}")
    print("ALL_ZERO_FLOAT_CHECKS_PASSED")
