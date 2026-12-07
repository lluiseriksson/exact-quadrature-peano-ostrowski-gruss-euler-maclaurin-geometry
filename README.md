# Exact Quadrature, Peano-Kernel, and Ostrowski–Grüss–Euler–Maclaurin Deficit Geometry

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden · `editor@airr.science`)  
**Version:** `1.0.2` (December 2026)  
**Licenses:** Manuscript `CC-BY-4.0` · Code & Lean 4 formalization `MIT`

---

## Overview

This repository contains the manuscript, standalone zero-Mathlib **Lean 4.36.0** formalization (26 substantive theorems, `0 sorry`, `-DwarningAsError=true`, core axioms only), AST-audited zero-float **SymPy** symbolic verifier, and **pytest** verification suite for:

> *Exact Quadrature, Peano-Kernel, and Ostrowski–Grüss–Euler–Maclaurin Deficit Geometry: Six-Threshold Ostrowski–Bullen–Simpson Families, Bernstein-Certified Newton–Cotes and Hermite–Simpson Kernels, Sharp Even/Odd Discrete Popoviciu–Grüss Laws, Opposite-Sign Euler–Maclaurin Bernoulli Brackets, and Weighted Fejér–Bullen Refinement Chains*

### Five Main Theorems

1. **Theorem 2.1 (Six-Threshold Ostrowski–Bullen–Simpson Peano Family & Iyengar Exact Deficit):**
   For the symmetric one-parameter quadrature family $Q_\theta(f) = \theta\frac{f(0)+f(1)}{2} + (1-\theta)f(\frac{1}{2}) - \int_0^1 f(t)\,dt$, both order-1 Peano norms $\|K_{1,\theta}\|_1 = \frac{1}{8} + \frac{1}{2}(\theta-\frac{1}{2})^2$ and $\|K_{1,\theta}\|_2^2 = \frac{1}{48} + \frac{1}{4}(\theta-\frac{1}{2})^2$ are uniquely minimized at Bullen's rule ($\theta = \frac{1}{2}$). At order 2, six canonical thresholds satisfy the strict ordering
   $$0\ (\text{Midpoint}) < \tfrac{1}{3}\ (\text{Simpson}) < \tfrac{\sqrt{2}}{4}\ (L^1\text{-opt}) < \tfrac{3}{8}\ (L^2\text{-opt}) < \tfrac{1}{2}\ (\text{Bullen}) < 1\ (\text{Trapezoid}),$$
   with exact $L^1$ hierarchy $\frac{2-\sqrt{2}}{48} < \frac{1}{81} < \frac{19}{1536} < \frac{1}{48} < \frac{1}{24} < \frac{1}{12}$ and exact $L^2$ SOS decomposition $\|K_{2,\theta}\|_2^2 = \frac{1}{5120} + \frac{1}{48}(\theta - \frac{3}{8})^2$. Paired with Iyengar's (1938) exact nonnegative integral deficit identity yielding quadratic shrinkage $(1 - s^2)$ over the trapezoid Lipschitz bound.
2. **Theorem 3.1 (Bernstein-Certified Newton–Cotes & Hermite–Corrected Simpson Peano Hierarchy):**
   Exact sign-definite Peano kernels for Simpson ($K_4^{\mathrm{Simp}} \ge 0$, $\int = +\frac{1}{2880}$), $3/8$-Simpson ($K_4^{3/8} \ge 0$, $\int = +\frac{1}{6480}$), Milne's open rule ($K_4^{\mathrm{Milne}} \le 0$, $\int = -\frac{7}{23040}$, certified by all-positive degree-4 Bernstein coefficients $(3,24,72,64,16)$), Boole's rule ($K_6^{\mathrm{Boole}} \ge 0$, $\int = +\frac{1}{1935360}$, certified by all-positive degree-6 Bernstein coefficients $(13,128,500,960,880,384,64)$), and Hermite-Corrected Simpson $Q_{\mathrm{CS}}(f) = \frac{7f(0)+16f(1/2)+7f(1)}{30} + \frac{f'(0)-f'(1)}{60}$ ($K_6^{\mathrm{CS}}(t) = -\frac{t^4((10t-7)^2+1)}{72000} < 0$ on $(0, 1/2]$, $\int = -\frac{1}{604800}$), producing exact two-sided $O(h^5)$ and $O(h^7)$ quadrature brackets.
3. **Theorem 4.1 (Exact Finite-$N$ Bhatia–Davis, Lagrange Covariance, Čebyšev, & Sharp Even/Odd Discrete Popoviciu–Grüss Laws):**
   Exact finite-$N$ algebraic deficit identities for Bhatia–Davis, Lagrange–Cauchy–Schwarz, Čebyšev, and 1-coordinate variance vertex-convexity, yielding a complete induction proof for **all $N \ge 1$ (even and odd)** of the sharp finite-$N$ laws
   $$\operatorname{Var}(x) \le \frac{\lfloor N/2\rfloor\lceil N/2\rceil}{N^2}(M - m)^2, \qquad |\operatorname{Cov}(x, y)| \le \frac{\lfloor N/2\rfloor\lceil N/2\rceil}{N^2}(M_1 - m_1)(M_2 - m_2).$$
4. **Theorem 5.1 (Opposite-Sign Euler–Maclaurin Bernoulli-Kernel Brackets):**
   Through order $2k = 8$, both the trapezoid kernels $(-1)^k(B_{2k}(t) - B_{2k})$ (in $w = t(1-t) \in [0, 1/4]$) and the half-period shifted periodic midpoint kernels $(-1)^{k-1}(\bar{B}_{2k}(t - 1/2) - B_{2k}(1/2)) = (-1)^{k-1}(B_{2k}(u) - B_{2k}(1/2))$ (in $u = \{t + 1/2\}$, $w_u = u(1-u) = \frac{1}{4} - \min(t, 1-t)^2 \in [0, 1/4]$ and $1 - 4w_u = 4\min(t, 1-t)^2 \ge 0$) factor into all-positive polynomials with complementary sharp amplitudes $\frac{1}{4}, \frac{1}{16}, \frac{3}{64}, \frac{17}{256}$ and exact opposite-sign contraction ratio $B_{2k}(1/2)/B_{2k} = -(1 - 2^{1-2k})$ ($-\frac{1}{2}, -\frac{7}{8}, -\frac{31}{32}, -\frac{127}{128}, -\frac{511}{512}$).
5. **Theorem 6.1 (Weighted Hermite–Hadamard–Fejér–Bullen & 4-Point Refinement Chains):**
   Exact Bernstein positivity certificates for symmetric $\mathrm{Beta}(2,2)$ and $\mathrm{Beta}(3,3)$ weighted Fejér–Bullen Peano kernels, exact $1{:}3$ partition $M \le \int_0^1 f \le S \le B \le T$, and a full structural induction proof of the discrete convex Hermite–Hadamard–Bullen chain for all $n \ge 1$.

---

## Reproducibility

### 1. Standalone Zero-Mathlib Lean 4.36.0 Formalization (26 Theorems)
```bash
cd lean
lake build
lake env lean AuditAxioms.lean
```

### 2. Zero-Float SymPy Verifier & Pytest Suite
```bash
python scripts/verify_zero_float.py
pytest -v
```

### 3. Figure 1 Coordinates (30-Digit `mpmath`)
```bash
python scripts/compute_fig1_coords.py
```

---

## Repository Layout

- `lean/QuadraturePeanoGrussEuler.lean` — 26 standalone zero-Mathlib Lean 4.36.0 theorems (`0 sorry`, `-DwarningAsError=true`).
- `lean/AuditAxioms.lean` — 1:1 `#print axioms` audit of all 26 public theorems.
- `scripts/verify_zero_float.py` — AST-audited zero-float SymPy symbolic verification across all 5 theorems.
- `scripts/compute_fig1_coords.py` — 30-digit `mpmath` coordinate generator for Figure 1.
- `tests/test_quadrature_geometry.py` — 6-test `pytest` verification suite.
- `paper/main.tex` — Publication-grade A4 LaTeX manuscript (zero warnings).
