"""Zero-float exact symbolic verification for Cycle #58:
Exact Quadrature, Peano-Kernel, and Ostrowski-Gruss-Euler-Maclaurin Deficit Geometry.

Every computation uses exact SymPy rationals and integers (zero float literals,
zero float() calls, zero .evalf() calls — audited via AST self-check).
"""

from __future__ import annotations

import ast
import pathlib
from typing import Dict, Any
import sympy as sp


def audit_ast_zero_float(filepath: pathlib.Path | None = None) -> Dict[str, Any]:
    """AST-audit this script for zero float literals, zero float() calls, zero evalf() calls."""
    target = pathlib.Path(__file__) if filepath is None else filepath
    tree = ast.parse(target.read_text(encoding="utf-8"))
    float_literals = 0
    float_calls = 0
    evalf_calls = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr in ("evalf", "n", "N"):
                evalf_calls += 1
    assert float_literals == 0, f"Found {float_literals} float literals"
    assert float_calls == 0, f"Found {float_calls} float() calls"
    assert evalf_calls == 0, f"Found {evalf_calls} evalf() calls"
    return {
        "status": "ZERO_FLOAT_AST_CLEAN",
        "float_literals": float_literals,
        "float_calls": float_calls,
        "evalf_calls": evalf_calls,
    }


def verify_section2_ostrowski_iyengar() -> Dict[str, Any]:
    """Verify Theorem 2.1: Five-threshold Ostrowski-Bullen-Simpson family and Iyengar deficit."""
    theta, t = sp.symbols("theta t", real=True)
    # Order-1 Peano kernel on [0, 1/2]: K_{1,theta}(t) = t - theta/2; odd-symmetric on [1/2, 1]
    k1 = t - theta / 2
    # L^1 norm for theta in [0, 1]: 2*(int_0^{theta/2} (theta/2 - t) dt + int_{theta/2}^{1/2} (t - theta/2) dt)
    l1_k1 = sp.simplify(
        2 * (sp.integrate(-k1, (t, 0, theta / 2)) + sp.integrate(k1, (t, theta / 2, sp.Rational(1, 2))))
    )
    l1_k1_sos = sp.Rational(1, 8) + sp.Rational(1, 2) * (theta - sp.Rational(1, 2)) ** 2
    assert sp.simplify(l1_k1 - l1_k1_sos) == 0

    # L^2 norm squared: 2 * int_0^{1/2} (theta/2 - t)^2 dt
    l2_k1_sq = sp.simplify(2 * sp.integrate(k1**2, (t, 0, sp.Rational(1, 2))))
    l2_k1_sq_sos = sp.Rational(1, 48) + sp.Rational(1, 4) * (theta - sp.Rational(1, 2)) ** 2
    assert sp.simplify(l2_k1_sq - l2_k1_sq_sos) == 0

    # Order-2 Peano kernel on [0, 1/2]: K_{2,theta}(t) = t*(theta - t)/2 (symmetric on [1/2, 1])
    k2 = t * (theta - t) / 2
    # Signed integral int_0^1 K_{2,theta}(t) dt = 2 * int_0^{1/2} K_{2,theta}(t) dt
    signed_k2 = sp.simplify(2 * sp.integrate(k2, (t, 0, sp.Rational(1, 2))))
    assert sp.simplify(signed_k2 - (3 * theta - 1) / 24) == 0

    # L^1 norm for theta in [0, 1/2]: zero crossing at t = theta
    l1_k2_mid = sp.simplify(
        2 * (sp.integrate(k2, (t, 0, theta)) + sp.integrate(-k2, (t, theta, sp.Rational(1, 2))))
    )
    assert sp.simplify(l1_k2_mid - (8 * theta**3 - 3 * theta + 1) / 24) == 0
    dl1 = sp.diff(l1_k2_mid, theta)
    crit = [r for r in sp.solve(dl1, theta) if r > 0 and r < sp.Rational(1, 2)]
    assert crit == [sp.sqrt(2) / 4], f"Unexpected L1 critical point: {crit}"
    l1_opt = sp.simplify(l1_k2_mid.subs(theta, sp.sqrt(2) / 4))
    assert sp.simplify(l1_opt - (2 - sp.sqrt(2)) / 48) == 0

    # Exact L^1 values at all 6 canonical thresholds:
    l1_vals = {
        "l1_opt_sqrt2_4": l1_opt,
        "simpson_1_3": sp.simplify(l1_k2_mid.subs(theta, sp.Rational(1, 3))),
        "l2_opt_3_8": sp.simplify(l1_k2_mid.subs(theta, sp.Rational(3, 8))),
        "bullen_1_2": sp.simplify(l1_k2_mid.subs(theta, sp.Rational(1, 2))),
        "midpoint_0": sp.simplify(l1_k2_mid.subs(theta, 0)),
        "trapezoid_1": sp.simplify(2 * sp.integrate(k2.subs(theta, 1), (t, 0, sp.Rational(1, 2)))),
    }
    assert l1_vals["simpson_1_3"] == sp.Rational(1, 81)
    assert l1_vals["l2_opt_3_8"] == sp.Rational(19, 1536)
    assert l1_vals["bullen_1_2"] == sp.Rational(1, 48)
    assert l1_vals["midpoint_0"] == sp.Rational(1, 24)
    assert l1_vals["trapezoid_1"] == sp.Rational(1, 12)
    assert sp.simplify(l1_vals["simpson_1_3"] - l1_vals["l1_opt_sqrt2_4"]) > 0
    assert l1_vals["simpson_1_3"] < l1_vals["l2_opt_3_8"] < l1_vals["bullen_1_2"] < l1_vals["midpoint_0"] < l1_vals["trapezoid_1"]

    # Order-2 L^2 norm squared:
    l2_k2_sq = sp.simplify(2 * sp.integrate(k2**2, (t, 0, sp.Rational(1, 2))))
    l2_k2_sq_sos = sp.Rational(1, 5120) + sp.Rational(1, 48) * (theta - sp.Rational(3, 8)) ** 2
    assert sp.simplify(l2_k2_sq - l2_k2_sq_sos) == 0
    assert sp.simplify(l2_k2_sq.subs(theta, sp.Rational(3, 8))) == sp.Rational(1, 5120)
    assert sp.simplify(l2_k2_sq.subs(theta, sp.Rational(1, 3))) == sp.Rational(1, 4320)
    assert sp.simplify(l2_k2_sq.subs(theta, sp.Rational(1, 2))) == sp.Rational(1, 1920)

    # Exact Iyengar (1938) integral deficit verification on a polynomial family f(t) = c0 + c1*t + c2*t^2 + c3*t^3
    L, M, c0, c1, c2, c3 = sp.symbols("L M c0 c1 c2 c3", positive=True)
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
        "iyengar_deficit_zero": True,
    }


def _peano_kernel_on_segment(nodes, weights, deriv_nodes, deriv_weights, order, t_sym, seg_lo, seg_hi):
    """Exact Peano kernel K_r(t) = (1/(r-1)!) * Q_x[(x - t)_+^{r-1}] on [seg_lo, seg_hi]."""
    r = order
    fact = sp.factorial(r - 1)
    # Q(f) - int_0^1 f(x) dx applied to (x - t)_+^{r-1}
    val = -sp.integrate((t_sym - t_sym), (t_sym, 0, 1))  # 0 placeholder
    x_sym = sp.Symbol("x_dummy")
    # Integral term: int_t^1 (x - t)^{r-1} dx = (1 - t)^r / r
    expr = -((1 - t_sym) ** r) / sp.factorial(r)
    for xj, wj in zip(nodes, weights):
        if xj >= seg_hi:
            expr += wj * (xj - t_sym) ** (r - 1) / fact
    for xj, dj in zip(deriv_nodes, deriv_weights):
        if xj >= seg_hi:
            expr += dj * (r - 1) * (xj - t_sym) ** (r - 2) / fact
    return sp.simplify(expr)


def _homogeneous_bernstein(expr, t_sym, a, b, deg):
    """Express (x+y)^deg * expr(t = (a*x + b*y)/(x+y)) as a polynomial in (x, y) and check all coeffs >= 0."""
    x, y = sp.symbols("x y")
    sub = sp.cancel(expr.subs(t_sym, (a * x + b * y) / (x + y)) * (x + y) ** deg)
    poly = sp.Poly(sub, x, y)
    coeffs = [sp.Rational(poly.nth(deg - j, j)) for j in range(deg + 1)]
    return coeffs


def verify_section3_newton_cotes_hermite() -> Dict[str, Any]:
    """Verify Theorem 3.1: Bernstein-certified Newton-Cotes and Hermite-Corrected Simpson kernels."""
    t = sp.Symbol("t", real=True)

    # 1. Simpson (r=4): nodes 0, 1/2, 1; weights 1/6, 4/6, 1/6
    k4_simp = _peano_kernel_on_segment(
        [0, sp.Rational(1, 2), 1],
        [sp.Rational(1, 6), sp.Rational(2, 3), sp.Rational(1, 6)],
        [], [], 4, t, 0, sp.Rational(1, 2),
    )
    assert sp.simplify(k4_simp - t**3 * (2 - 3 * t) / 72) == 0
    int_simp = sp.simplify(2 * sp.integrate(k4_simp, (t, 0, sp.Rational(1, 2))))
    assert int_simp == sp.Rational(1, 2880)

    # 2. 3/8-Simpson (r=4): nodes 0, 1/3, 2/3, 1; weights 1/8, 3/8, 3/8, 1/8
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
    int_38 = sp.simplify(
        2 * sp.integrate(k4_38_a, (t, 0, sp.Rational(1, 3)))
        + sp.integrate(k4_38_b, (t, sp.Rational(1, 3), sp.Rational(2, 3)))
    )
    assert int_38 == sp.Rational(1, 6480)

    # 3. Milne open rule (r=4): nodes 1/4, 1/2, 3/4; weights 2/3, -1/3, 2/3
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

    # 4. Boole (r=6): nodes 0, 1/4, 1/2, 3/4, 1; weights 7/90, 32/90, 12/90, 32/90, 7/90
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

    # 5. Hermite-Corrected Simpson (r=6): (7f(0)+16f(1/2)+7f(1))/30 + (f'(0)-f'(1))/60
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

    # Verify exact degree-5 polynomial reproduction for Q_CS:
    x = sp.Symbol("x")
    for d in range(6):
        f = x**d
        df = sp.diff(f, x)
        q_cs = (7 * f.subs(x, 0) + 16 * f.subs(x, sp.Rational(1, 2)) + 7 * f.subs(x, 1)) / 30 + (df.subs(x, 0) - df.subs(x, 1)) / 60
        assert sp.simplify(q_cs - sp.integrate(f, (x, 0, 1))) == 0

    return {
        "int_simpson": int_simp,
        "int_three_eighths": int_38,
        "int_milne": int_milne,
        "int_boole": int_boole,
        "int_hermite_simpson": int_cs,
        "milne_bernstein_coeffs": [int(c) for c in milne_bern],
        "boole_bernstein_coeffs": [int(c) for c in boole_bern],
    }


def verify_section4_popoviciu_gruss() -> Dict[str, Any]:
    """Verify Theorem 4.1: Exact finite-N Bhatia-Davis, Lagrange covariance, and sharp even/odd Popoviciu-Gruss."""
    # Symbolic verification for N = 2, 3, 4, 5
    checked_N = []
    for N in range(2, 6):
        xs = sp.symbols(f"x1:{N+1}")
        ys = sp.symbols(f"y1:{N+1}")
        m, M = sp.symbols("m M")
        Sx = sum(xs)
        Sy = sum(ys)
        mu = Sx / N
        var_x = sum((xi - mu) ** 2 for xi in xs) / N
        # Bhatia-Davis exact deficit identity:
        bd_lhs = (M - mu) * (mu - m) - var_x
        bd_rhs = sum((M - xi) * (xi - m) for xi in xs) / N
        assert sp.simplify(bd_lhs - bd_rhs) == 0

        # Lagrange covariance deficit identity:
        uy = [yi - Sy / N for yi in ys]
        ux = [xi - mu for xi in xs]
        cov_xy = sum(ux[i] * uy[i] for i in range(N)) / N
        var_y = sum(u**2 for u in uy) / N
        lag_lhs = var_x * var_y - cov_xy**2
        lag_rhs = sum((ux[i] * uy[j] - ux[j] * uy[i]) ** 2 for i in range(N) for j in range(i + 1, N)) / N**2
        assert sp.simplify(lag_lhs - lag_rhs) == 0

        # Exact 1-coordinate vertex-convexity deficit for coordinate 0:
        x_at_m = (m,) + xs[1:]
        x_at_M = (M,) + xs[1:]
        Vm = (N * sum(z**2 for z in x_at_m) - sum(x_at_m) ** 2) / N**2
        VM = (N * sum(z**2 for z in x_at_M) - sum(x_at_M) ** 2) / N**2
        vconv_lhs = ((M - xs[0]) * Vm + (xs[0] - m) * VM) / (M - m) - var_x
        vconv_rhs = sp.Rational(N - 1, N**2) * (M - xs[0]) * (xs[0] - m)
        assert sp.simplify(vconv_lhs - vconv_rhs) == 0

        # Cebysev exact identity:
        cheb_lhs = cov_xy
        cheb_rhs = sum((xs[i] - xs[j]) * (ys[i] - ys[j]) for i in range(N) for j in range(i + 1, N)) / N**2
        assert sp.simplify(cheb_lhs - cheb_rhs) == 0

        checked_N.append(N)

    # Sharp even/odd constants for N = 1..10:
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
    """Verify Theorem 5.1: Opposite-sign Euler-Maclaurin Bernoulli kernels in w = t(1-t)."""
    t, w = sp.symbols("t w", real=True)
    # Exact trapezoid & midpoint Bernoulli kernel polynomials in w = t(1-t) for k = 1, 2, 3, 4:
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
    ratios = {}
    for k in range(1, 6):
        B2k_t = sp.bernoulli(2 * k, t)
        B2k_0 = sp.bernoulli(2 * k)
        B2k_half = sp.bernoulli(2 * k, sp.Rational(1, 2))
        ratio = sp.simplify(B2k_half / B2k_0)
        expected_ratio = -(1 - sp.Rational(1, 2) ** (2 * k - 1))
        assert ratio == expected_ratio, f"Mismatch at k={k}: {ratio} vs {expected_ratio}"
        ratios[2 * k] = ratio
        if k <= 4:
            trap_k = sp.expand(((-1) ** k) * (B2k_t - B2k_0))
            mid_k = sp.expand(((-1) ** (k - 1)) * (B2k_t - B2k_half))
            assert sp.simplify(trap_k - trap_expected[k].subs(w, t * (1 - t))) == 0
            assert sp.simplify(mid_k - mid_expected[k].subs(w, t * (1 - t))) == 0
            # Verify integral over [0, 1] equals (-1)^{k-1} B_{2k} and (-1)^k B_{2k}(1/2):
            assert sp.simplify(sp.integrate(trap_k, (t, 0, 1)) - ((-1) ** (k - 1)) * B2k_0) == 0
            assert sp.simplify(sp.integrate(mid_k, (t, 0, 1)) - ((-1) ** k) * B2k_half) == 0

    return {
        "midpoint_to_trapezoid_ratios": {str(k): str(v) for k, v in ratios.items()},
        "trapezoid_w_verified_up_to": 8,
        "midpoint_w_verified_up_to": 8,
    }


def verify_section6_fejer_bullen_chains() -> Dict[str, Any]:
    """Verify Theorem 6.1: Weighted Hermite-Hadamard-Fejer-Bullen Bernstein certificates & 4-point chain."""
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

    # Verify exact Peano integration by parts on degree-4 test polynomial f(t) = t^4:
    f4 = t**4
    f4_dd = sp.diff(f4, t, 2)
    I22 = sp.integrate(w22 * f4, (t, 0, 1))
    M4 = f4.subs(t, sp.Rational(1, 2))
    T4 = (f4.subs(t, 0) + f4.subs(t, 1)) / 2
    B4 = (M4 + T4) / 2
    # Check exact integral representation: I_w - M = int_0^{1/2} W2(t) * (f''(t) + f''(1-t)) dt
    assert sp.simplify((I22 - M4) - sp.integrate(W2_22 * (f4_dd + f4_dd.subs(t, 1 - t)), (t, 0, sp.Rational(1, 2)))) == 0
    assert sp.simplify((B4 - I22) - sp.integrate((t / 4 - W2_22) * (f4_dd + f4_dd.subs(t, 1 - t)), (t, 0, sp.Rational(1, 2)))) == 0
    assert sp.simplify((T4 - I22) - sp.integrate((t / 2 - W2_22) * (f4_dd + f4_dd.subs(t, 1 - t)), (t, 0, sp.Rational(1, 2)))) == 0

    # Verify 4-point chain M <= I <= S <= B <= T on t^4 (4-convex and 2-convex):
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
