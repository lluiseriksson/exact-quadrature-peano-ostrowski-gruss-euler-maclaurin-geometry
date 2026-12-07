"""30-digit mpmath coordinate generator for Figure 1 (Panels A and B) of
Exact Quadrature, Peano-Kernel, and Ostrowski-Gruss-Euler-Maclaurin Deficit Geometry."""

from __future__ import annotations

import mpmath as mp

mp.mp.dps = 30


def l1_k2(theta: mp.mpf) -> mp.mpf:
    """Exact L^1 norm of K_{2,theta} on [0, 1] for theta in [0, 1]."""
    if theta <= mp.mpf("0.5"):
        return (8 * theta**3 - 3 * theta + 1) / 24
    return (3 * theta - 1) / 24


def l2_k2(theta: mp.mpf) -> mp.mpf:
    """Exact L^2 norm sqrt(int_0^1 K_{2,theta}^2 dt) on [0, 1]."""
    return mp.sqrt((20 * theta**2 - 15 * theta + 3) / 960)


def main() -> None:
    thetas = [mp.mpf(k) / 40 for k in range(41)]
    extra = [mp.mpf(1) / 3, mp.sqrt(2) / 4, mp.mpf(3) / 8]
    thetas = sorted(set(thetas + extra))

    print("=== PANEL A: L1(K_{2,theta}) ===")
    for th in thetas:
        print(f"({mp.nstr(th, 6)}, {mp.nstr(l1_k2(th), 6)})")

    print("=== PANEL A: L2(K_{2,theta}) ===")
    for th in thetas:
        print(f"({mp.nstr(th, 6)}, {mp.nstr(l2_k2(th), 6)})")

    # Panel B: Normalized opposite-sign Euler-Maclaurin Peano kernels on t in [0, 1]
    # Trapezoid: T_{2k}(t) = (-1)^k (B_{2k}(t) - B_{2k}) / max_amp in [0, 1]
    # True half-period shifted Midpoint: bar{M}_{2k}(t) = -(-1)^{k-1} (bar{B}_{2k}(t - 1/2) - B_{2k}(1/2)) / max_amp in [-1, 0]
    # where u = {t + 1/2}, w_u = u(1-u) = 1/4 - r^2, 1 - 4*w_u = 4*r^2 with r = min(t, 1 - t) in [0, 1/2].
    ts = [mp.mpf(k) / 20 for k in range(21)]
    print("=== PANEL B: T4_norm(t) = 16*w^2 ===")
    print(" ".join(f"({mp.nstr(t, 6)},{mp.nstr(16 * (t * (1 - t)) ** 2, 6)})" for t in ts))

    print("=== PANEL B: T6_norm(t) = (32/3)*w^2*(2w+1) ===")
    print(" ".join(f"({mp.nstr(t, 6)},{mp.nstr(mp.mpf(32) / 3 * (t * (1 - t)) ** 2 * (2 * t * (1 - t) + 1), 6)})" for t in ts))

    print("=== PANEL B: M4_shifted_norm(t) = -(1-4w_u)(4w_u+1) ===")
    coords_m4 = []
    coords_m6 = []
    for t in ts:
        r = t if t <= mp.mpf("0.5") else 1 - t
        wu = mp.mpf("0.25") - r**2
        m4 = -(1 - 4 * wu) * (4 * wu + 1)
        m6 = -(1 - 4 * wu) * (16 * wu**2 + 12 * wu + 3) / 3
        coords_m4.append(f"({mp.nstr(t, 6)},{mp.nstr(m4, 6)})")
        coords_m6.append(f"({mp.nstr(t, 6)},{mp.nstr(m6, 6)})")
    print(" ".join(coords_m4))
    print("=== PANEL B: M6_shifted_norm(t) = -(1-4w_u)(16w_u^2+12w_u+3)/3 ===")
    print(" ".join(coords_m6))


if __name__ == "__main__":
    main()
