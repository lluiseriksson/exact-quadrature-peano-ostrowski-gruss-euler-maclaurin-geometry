"""Pytest suite for Exact Quadrature, Peano-Kernel, and Ostrowski-Gruss-Euler-Maclaurin Deficit Geometry."""

from __future__ import annotations

import itertools
import pathlib
import sys
import sympy as sp

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

import verify_zero_float as vzf  # noqa: E402


def test_ast_zero_float_clean():
    res = vzf.audit_ast_zero_float()
    assert res["status"] == "ZERO_FLOAT_AST_CLEAN"
    assert res["float_literals"] == 0
    assert res["float_calls"] == 0
    assert res["evalf_calls"] == 0


def test_section2_ostrowski_iyengar_thresholds():
    res = vzf.verify_section2_ostrowski_iyengar()
    assert res["l1_k1_min"] == sp.Rational(1, 8)
    assert res["l2_k1_sq_min"] == sp.Rational(1, 48)
    assert res["l2_k2_sq_min"] == sp.Rational(1, 5120)
    assert res["ibp_order1_order2_verified"] is True
    assert res["iyengar_deficit_zero"] is True


def test_section3_newton_cotes_and_hermite_simpson():
    res = vzf.verify_section3_newton_cotes_hermite()
    assert res["int_simpson"] == sp.Rational(1, 2880)
    assert res["int_three_eighths"] == sp.Rational(1, 6480)
    assert res["min_three_eighths_mid"] == sp.Rational(1, 3888)
    assert res["int_milne"] == sp.Rational(-7, 23040)
    assert res["int_boole"] == sp.Rational(1, 1935360)
    assert res["int_hermite_simpson"] == sp.Rational(-1, 604800)
    assert res["milne_bernstein_coeffs"] == [3, 24, 72, 64, 16]
    assert res["boole_bernstein_coeffs"] == [13, 128, 500, 960, 880, 384, 64]
    assert res["all_five_peano_ibp_verified"] is True


def test_section4_popoviciu_gruss_exact_and_exhaustive():
    res = vzf.verify_section4_popoviciu_gruss()
    assert res["symbolic_N_verified"] == [2, 3, 4, 5]
    assert res["sharp_N3"] == sp.Rational(2, 9)
    assert res["sharp_N5"] == sp.Rational(6, 25)
    assert res["sharp_N7"] == sp.Rational(12, 49)

    # Exhaustive exact rational check for Popoviciu variance over {0, 1, 2}^N (N = 2, 3, 4, 5)
    for N in (2, 3, 4, 5):
        bound = sp.Rational((N // 2) * ((N + 1) // 2), N**2) * 4
        max_var = sp.Integer(0)
        for xs in itertools.product((0, 1, 2), repeat=N):
            S = sum(xs)
            v = sp.Rational(N * sum(x * x for x in xs) - S * S, N * N)
            assert v <= bound
            if v > max_var:
                max_var = v
        assert max_var == bound

    # Exhaustive exact rational check for Gruss covariance over {0, 1, 2}^N x {0, 1, 2}^N (N = 2, 3)
    for N in (2, 3):
        bound = sp.Rational((N // 2) * ((N + 1) // 2), N**2) * 4
        max_abs_cov = sp.Integer(0)
        vecs = list(itertools.product((0, 1, 2), repeat=N))
        for xs in vecs:
            Sx = sum(xs)
            for ys in vecs:
                Sy = sum(ys)
                cov = sp.Rational(N * sum(a * b for a, b in zip(xs, ys)) - Sx * Sy, N * N)
                assert abs(cov) <= bound
                if abs(cov) > max_abs_cov:
                    max_abs_cov = abs(cov)
        assert max_abs_cov == bound


def test_section5_euler_maclaurin_opposite_sign():
    res = vzf.verify_section5_euler_maclaurin()
    assert res["midpoint_to_trapezoid_ratios"] == {
        "2": "-1/2",
        "4": "-7/8",
        "6": "-31/32",
        "8": "-127/128",
        "10": "-511/512",
    }
    assert res["trapezoid_w_verified_up_to"] == 8
    assert res["midpoint_w_verified_up_to"] == 8
    assert res["shifted_midpoint_ibp_verified_up_to_deg11"] is True


def test_section6_fejer_bullen_and_discrete_convex_chain():
    res = vzf.verify_section6_fejer_bullen_chains()
    assert res["beta22_bernstein"] == [0, 4, 12, 8, 1]
    assert res["beta33_bernstein"] == [0, 8, 40, 80, 70, 26, 3]
    assert res["beta22_beta33_generic_ibp_verified"] is True
    assert res["chain_t4_strict"] is True

    # Verify discrete convex Hermite-Hadamard-Bullen chain on 3 convex families for n = 1..8
    for n in range(1, 9):
        for f in (
            lambda k, n=n: abs(k - n),
            lambda k, n=n: (k - n) ** 2,
            lambda k: k**3,
        ):
            vals = [f(k) for k in range(2 * n + 1)]
            for k in range(2 * n - 1):
                assert vals[k + 2] - 2 * vals[k + 1] + vals[k] >= 0
            disc_trap = vals[0] + 2 * sum(vals[1 : 2 * n]) + vals[2 * n]
            assert 4 * n * vals[n] <= disc_trap
            assert disc_trap <= n * (vals[0] + 2 * vals[n] + vals[2 * n])
            assert n * (vals[0] + 2 * vals[n] + vals[2 * n]) <= 2 * n * (vals[0] + vals[2 * n])
