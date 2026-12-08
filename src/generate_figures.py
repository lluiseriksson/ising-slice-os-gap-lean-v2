#!/usr/bin/env python3
"""Generate 2 publication-grade vector PDF figures for ARR-2026-1PEAQQ7JWA8X19W4 (v2).

Figure 1: Dobrushin window phase diagram and volume-uniform contraction rates
          comparing exact finite-L subleading ratios (L = 1, 2, 3, 4), sharp
          Dobrushin spectral bound r_* = 2 tanh|beta| / (1 - 2 tanh|gamma|),
          and naive Dobrushin ceiling alpha = 2 tanh|beta| + 2 tanh|gamma|.
Figure 2: (a) Odd-N vs even-N spectral correction sign flip at beta < 0 vs the
          N-uniform positive-cone floor f = c^2; (b) exponential convergence of
          doubly-extended finite-slab bulk Gibbs expectations to E_pi[f P^N g]
          versus Theorem 27's explicit quantitative envelope.

Record: ARR-2026-1PEAQQ7JWA8X19W4 (v2)
License: MIT
"""
from __future__ import annotations

import pathlib
import numpy as np
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt


def build_numeric_S(L: int, beta: float, gamma: float) -> tuple[np.ndarray, np.ndarray]:
    """Build exact 2^L x 2^L symmetrized transfer matrix S and sqrt(w) vector."""
    m = 1 << L
    spins = np.array([[(1 if (idx >> bit) & 1 == 0 else -1) for bit in range(L)] for idx in range(m)], dtype=float)
    if L >= 2:
        en = np.sum(spins[:, :-1] * spins[:, 1:], axis=1)
    else:
        en = np.zeros(m, dtype=float)
    sw = np.exp(0.5 * gamma * en)
    overlap = spins @ spins.T
    K = np.exp(beta * overlap)
    S = (sw[:, None] * K) * sw[None, :]
    return S, sw


def subleading_ratio(L: int, beta: float, gamma: float) -> float:
    S, _ = build_numeric_S(L, beta, gamma)
    eigs = np.linalg.eigvalsh(S)
    lam1 = eigs[-1]
    sub = np.max(np.abs(eigs[:-1]))
    return float(sub / lam1)


def make_figure_1(out_path: pathlib.Path) -> None:
    plt.rcParams.update(
        {
            "font.family": "serif",
            "font.size": 10,
            "axes.labelsize": 10.5,
            "axes.titlesize": 11,
            "legend.fontsize": 8.5,
        }
    )
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.2), constrained_layout=True)

    # Panel A: Dobrushin window & OS reflection-positivity boundary in (beta, gamma)
    b_grid = np.linspace(-0.55, 0.55, 400)
    g_grid = np.linspace(-0.55, 0.55, 400)
    B, G = np.meshgrid(b_grid, g_grid)
    A_val = 2.0 * np.tanh(np.abs(B)) + 2.0 * np.tanh(np.abs(G))

    # Shade algebraic Dobrushin window (beta < 0) vs full OS-RP window (beta >= 0)
    os_mask = (A_val < 1.0) & (B >= 0.0)
    alg_mask = (A_val < 1.0) & (B < 0.0)
    ax1.contourf(B, G, os_mask.astype(float), levels=[0.5, 1.5], colors=["#cde8d5"], alpha=0.85)
    ax1.contourf(B, G, alg_mask.astype(float), levels=[0.5, 1.5], colors=["#f7d9c4"], alpha=0.85)
    ax1.contour(B, G, A_val, levels=[0.5, 1.0], colors=["#2b5c8f", "#222222"], linestyles=["--", "-"], linewidths=[1.2, 1.6])
    ax1.axvline(0.0, color="#8b1e3f", linestyle="-", linewidth=1.6, label=r"OS RP boundary $\beta = 0$")
    ax1.scatter([0.1], [0.1], color="#0b5345", s=55, zorder=5, label=r"Witness $(\frac{1}{10}, \frac{1}{10})$")
    ax1.annotate(
        r"OS RP + Uniform Gap" + "\n" + r"($\beta \geq 0,\; \alpha < 1$)",
        xy=(0.22, 0.22),
        xytext=(0.13, 0.34),
        fontsize=8.5,
        color="#145a32",
        ha="center",
    )
    ax1.annotate(
        r"Algebraic Gap Only" + "\n" + r"(RP fails, $\beta < 0$)",
        xy=(-0.22, 0.22),
        xytext=(-0.27, 0.34),
        fontsize=8.5,
        color="#78281f",
        ha="center",
    )
    ax1.set_xlabel(r"Temporal coupling $\beta$")
    ax1.set_ylabel(r"Spatial coupling $\gamma$")
    ax1.set_title(r"(a) Dobrushin Window vs.\ OS Positivity ($\beta \geq 0$)")
    ax1.set_xlim(-0.55, 0.55)
    ax1.set_ylim(-0.55, 0.55)
    ax1.grid(True, alpha=0.25, linestyle=":")
    ax1.legend(loc="lower right", frameon=True, framealpha=0.92)

    # Panel B: Contraction rate along diagonal beta = gamma in (0, 0.24]
    ts = np.linspace(0.01, 0.24, 60)
    alpha_curve = 4.0 * np.tanh(ts)
    r_star_curve = (2.0 * np.tanh(ts)) / (1.0 - 2.0 * np.tanh(ts))
    rho_L1 = [subleading_ratio(1, t, t) for t in ts]
    rho_L2 = [subleading_ratio(2, t, t) for t in ts]
    rho_L4 = [subleading_ratio(4, t, t) for t in ts]
    rho_L6 = [subleading_ratio(6, t, t) for t in ts]

    ax2.plot(ts, alpha_curve, color="#666666", linestyle="--", linewidth=1.6, label=r"Naive Dobrushin $\alpha = 4\tanh\beta$")
    ax2.plot(ts, r_star_curve, color="#1f4e79", linestyle="-", linewidth=2.1, label=r"Sharp bound $r_* = \frac{2\tanh\beta}{1-2\tanh\beta}$")
    ax2.plot(ts, rho_L6, color="#c0392b", linestyle="-", linewidth=1.6, label=r"Exact $|\lambda_2/\lambda_1|$ ($L=6$)")
    ax2.plot(ts, rho_L4, color="#e67e22", linestyle="-.", linewidth=1.3, label=r"Exact $|\lambda_2/\lambda_1|$ ($L=4$)")
    ax2.plot(ts, rho_L2, color="#2e8b57", linestyle=":", linewidth=1.4, label=r"Exact $|\lambda_2/\lambda_1|$ ($L=2$)")
    ax2.plot(ts, rho_L1, color="#7d3c98", linestyle=":", linewidth=1.2, label=r"Exact $\tanh\beta$ ($L=1$)")
    ax2.scatter([0.1], [2.0 / 7.0], color="#1f4e79", s=45, zorder=5)
    ax2.annotate(r"$r_* \leq \frac{2}{7}$ at $\beta=\gamma=\frac{1}{10}$", xy=(0.1, 2.0 / 7.0), xytext=(0.125, 0.05),
                 arrowprops=dict(arrowstyle="->", color="#1f4e79", lw=1.0), fontsize=8.5, color="#1f4e79")
    ax2.set_xlabel(r"Symmetric coupling $\beta = \gamma$")
    ax2.set_ylabel(r"Contraction rate $\|\widehat{T}_L^\perp\|_{\mathrm{op}}$")
    ax2.set_title(r"(b) Exact Subleading Ratios vs.\ Volume-Uniform Bounds")
    ax2.set_xlim(0.0, 0.245)
    ax2.set_ylim(0.0, 1.02)
    ax2.grid(True, alpha=0.25, linestyle=":")
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92)

    fig.savefig(out_path, format="pdf")
    plt.close(fig)


def make_figure_2(out_path: pathlib.Path) -> None:
    plt.rcParams.update(
        {
            "font.family": "serif",
            "font.size": 10,
            "axes.labelsize": 10.5,
            "axes.titlesize": 11,
            "legend.fontsize": 8.5,
        }
    )
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.2), constrained_layout=True)

    # Panel A: Odd-N negative spectral correction at beta < 0 vs N-uniform positive-cone floor
    beta_neg = np.log(10.0 / 11.0)
    gamma_pos = np.log(441.0 / 400.0)
    S, sw = build_numeric_S(2, beta_neg, gamma_pos)
    evals, evecs = np.linalg.eigh(S)
    lam1 = evals[-1]
    om = evecs[:, -1]
    if om[0] < 0:
        om = -om
    T_hat = S / lam1
    S_perp = T_hat - np.outer(om, om)

    v = np.array([3.0, 1.0, 1.0, 1.0])
    c = float(np.min(v / om))
    cone_floor = c * c
    a_proj = float(np.dot(om, v))
    v_perp = v - a_proj * om

    Ns = np.arange(0, 8)
    den_vals = [float(v @ np.linalg.matrix_power(T_hat, n) @ v) for n in Ns]
    spec_corrs = [float(v_perp @ np.linalg.matrix_power(S_perp, n) @ v_perp) for n in Ns]

    ax1.plot(Ns, den_vals, "o-", color="#1f4e79", linewidth=1.8, markersize=5, label=r"$\langle v, \widehat{T}^N v\rangle$")
    ax1.axhline(a_proj ** 2, color="#555555", linestyle="--", linewidth=1.2, label=r"Asymptotic limit $\langle \Omega, v\rangle^2$")
    ax1.axhline(cone_floor, color="#1e8449", linestyle="-.", linewidth=1.6, label=r"Positive-cone floor $c^2$ (all $N$)")
    ax1.bar(Ns, spec_corrs, width=0.35, color=["#c0392b" if x < 0 else "#7fb3d5" for x in spec_corrs],
            alpha=0.7, label=r"Spectral term $\langle v_\perp, S_\perp^N v_\perp\rangle$")
    ax1.axhline(0.0, color="#000000", linewidth=0.8)
    ax1.set_xlabel(r"Time depth $N$")
    ax1.set_ylabel(r"Inner product / spectral correction")
    ax1.set_title(r"(a) Odd-$N$ Negative Spectral Term vs.\ Cone Floor ($\beta < 0$)")
    ax1.set_xticks(Ns)
    ax1.grid(True, alpha=0.25, linestyle=":")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92)

    # Panel B: Bulk Gibbs convergence |E_bulk(M, N, M) - E_pi[f P^N g]| vs Theorem 27 bound
    beta_p = np.log(11.0 / 10.0)
    gamma_p = np.log(441.0 / 400.0)
    S2, sw2 = build_numeric_S(2, beta_p, gamma_p)
    ev2, evec2 = np.linalg.eigh(S2)
    lam2 = ev2[-1]
    om2 = evec2[:, -1]
    if om2[0] < 0:
        om2 = -om2
    T2 = S2 / lam2
    q1 = sw2.copy()
    c2 = float(np.min(q1 / om2))
    d2 = c2 * c2
    n1_sq = float(np.dot(q1, q1))
    r_star = 4962734.0 / 21033233.0

    # Observables f = sigma_1, g = sigma_2 on L=2
    f = np.array([1.0, 1.0, -1.0, -1.0])
    g = np.array([1.0, -1.0, 1.0, -1.0])
    N_sep = 1
    E_stat = float((om2 * f) @ np.linalg.matrix_power(T2, N_sep) @ (om2 * g))

    Ms = np.arange(0, 9)
    errs = []
    bounds = []
    for M_ext in Ms:
        vM = np.linalg.matrix_power(T2, M_ext) @ q1
        num = float(vM @ (f * (np.linalg.matrix_power(T2, N_sep) @ (g * vM))))
        den = float(q1 @ np.linalg.matrix_power(T2, 2 * M_ext + N_sep) @ q1)
        errs.append(max(abs(num / den - E_stat), 1e-16))
        bounds.append((n1_sq / d2) * (2.0 * (r_star ** M_ext) + (r_star ** (2 * M_ext)) + (r_star ** (2 * M_ext + N_sep))))

    ax2.semilogy(Ms, bounds, "s--", color="#c0392b", linewidth=1.7, markersize=5, label=r"Theorem 27 certified envelope ($r_* = \frac{4962734}{21033233}$)")
    ax2.semilogy(Ms, errs, "o-", color="#1f4e79", linewidth=1.8, markersize=5, label=r"Exact $|\mathbb{E}_{\mathrm{bulk}}^{(M)}[f g_N] - \mathbb{E}_\pi[f P^N g]|$")
    ax2.set_xlabel(r"Symmetric slab extension $M_1 = M_2 = M$")
    ax2.set_ylabel(r"Absolute error (log scale)")
    ax2.set_title(r"(b) Doubly-Extended Bulk Gibbs $\to$ Stationary Limit ($L=2$)")
    ax2.set_xticks(Ms)
    ax2.grid(True, which="both", alpha=0.25, linestyle=":")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92)

    fig.savefig(out_path, format="pdf")
    plt.close(fig)


def main() -> int:
    root = pathlib.Path(__file__).resolve().parent.parent
    fig_dir = root / "figures"
    fig_dir.mkdir(parents=True, exist_ok=True)
    f1 = fig_dir / "fig1_dobrushin_gap_comparison.pdf"
    f2 = fig_dir / "fig2_cone_floor_and_bulk_convergence.pdf"
    make_figure_1(f1)
    make_figure_2(f2)
    print(f"Generated vector PDF figures:\n  {f1}\n  {f2}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
