"""30-digit mpmath coordinate generator for Figure 1 (Panels A and B) of Cycle #58."""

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
    # Panel A: Order-2 L^1(K_{2,theta}) and L^2(K_{2,theta}) across theta in [0, 1]
    thetas = [mp.mpf(k) / 40 for k in range(41)]
    # Add exact canonical thresholds
    extra = [mp.mpf(1) / 3, mp.sqrt(2) / 4, mp.mpf(3) / 8]
    thetas = sorted(set(thetas + extra))

    print("=== PANEL A: L1(K_{2,theta}) ===")
    for th in thetas:
        print(f"({mp.nstr(th, 6)}, {mp.nstr(l1_k2(th), 6)})")

    print("=== PANEL A: L2(K_{2,theta}) ===")
    for th in thetas:
        print(f"({mp.nstr(th, 6)}, {mp.nstr(l2_k2(th), 6)})")

    print("=== PANEL A: CANONICAL THRESHOLDS ===")
    for name, th in [
        ("Midpoint 0", mp.mpf(0)),
        ("Simpson 1/3", mp.mpf(1) / 3),
        ("L1-opt sqrt(2)/4", mp.sqrt(2) / 4),
        ("L2-opt 3/8", mp.mpf(3) / 8),
        ("Bullen 1/2", mp.mpf("0.5")),
        ("Trapezoid 1", mp.mpf(1)),
    ]:
        print(f"{name}: theta={mp.nstr(th, 8)} L1={mp.nstr(l1_k2(th), 8)} L2={mp.nstr(l2_k2(th), 8)}")

    # Panel B: Opposite-sign normalized Euler-Maclaurin Bernoulli kernels on t in [0, 1]
    # Plot scaled kernels:
    # 1) Trapezoid k=2: 16*(B_4(t) - B_4) = 16*w^2 in [0, 1]
    # 2) Midpoint  k=2: -16*(B_4(t) - B_4(1/2)) = (1-4w)(4w+1) in [0, 1] (plotted with negative sign to show opposite-sign bracket!)
    # 3) Trapezoid k=3: -(64/3)*(B_6(t) - B_6) = (32/3)*w^2*(2w+1) in [0, 1]
    # 4) Midpoint  k=3: (64/3)*(B_6(t) - B_6(1/2)) = (1-4w)(16w^2+12w+3)/3 in [0, 1] (plotted negated)
    ts = [mp.mpf(k) / 40 for k in range(41)]
    print("=== PANEL B: T4_norm(t) = 16*w^2 ===")
    for t in ts:
        w = t * (1 - t)
        print(f"({mp.nstr(t, 6)}, {mp.nstr(16 * w**2, 6)})")

    print("=== PANEL B: M4_norm(t) = -(1-4w)(4w+1) ===")
    for t in ts:
        w = t * (1 - t)
        print(f"({mp.nstr(t, 6)}, {mp.nstr(-(1 - 4 * w) * (4 * w + 1), 6)})")

    print("=== PANEL B: T6_norm(t) = (32/3)*w^2*(2w+1) ===")
    for t in ts:
        w = t * (1 - t)
        print(f"({mp.nstr(t, 6)}, {mp.nstr(mp.mpf(32) / 3 * w**2 * (2 * w + 1), 6)})")

    print("=== PANEL B: M6_norm(t) = -(1-4w)(16w^2+12w+3)/3 ===")
    for t in ts:
        w = t * (1 - t)
        print(f"({mp.nstr(t, 6)}, {mp.nstr(-(1 - 4 * w) * (16 * w**2 + 12 * w + 3) / 3, 6)})")


if __name__ == "__main__":
    main()
