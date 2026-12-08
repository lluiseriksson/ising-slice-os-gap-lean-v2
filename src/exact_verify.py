#!/usr/bin/env python3
"""Zero-float exact symbolic/rational verification suite for ARR-2026-1PEAQQ7JWA8X19W4 (v2).

Uses exclusively exact arithmetic (`fractions.Fraction`, exact quadratic field
Q(sqrt(D)), and exact `sympy` symbolic algebra); zero floating-point literals,
calls, or numerical libraries.

Verifies 6 suites:
  1. Exact unitary dressing, forced transfer operator T_OS = D_w K, Gibbs path sums
     S_N(A, B), partition functions Z_N, and doubly-extended bulk Gibbs sums against
     direct brute-force enumeration over all 2^(L*(N+1)) configurations (L = 1, 2).
  2. Sharp reflection-positivity dichotomy for K_beta (L = 1, 2, 3): PSD iff beta >= 0,
     strictly negative at u_-(sigma) = sigma_1 for every beta < 0.
  3. Exact finite-L Perron-Frobenius spectra in Q(sqrt(D)), Doob h-transform
     stochasticity & detailed balance, and sharp Dobrushin spectral bound
     r_* = 2 tanh|beta| / (1 - 2 tanh|gamma|) <= alpha.
  4. Positive-cone denominator floors at both even and odd time depths N = 0..5
     (including antiferromagnetic beta < 0 where odd-N spectral corrections turn
     strictly negative), six-term normalized Gibbs clustering, and one-sided vacuum
     limit state convergence.
  5. Doubly-extended bulk Gibbs convergence to the stationary Markov expectation
     E_pi[f P^N g], verifying Theorem 27's exact quantitative error envelope.
  6. Decimal-free rational interacting non-vacuity witness (beta = gamma = 1/10,
     alpha = 1/2, tanh(1/10) <= 1/9, r_* <= 2/7, susceptibility <= 7/5) and
     symbolic Dobrushin single-site interdependence identity.

Record: ARR-2026-1PEAQQ7JWA8X19W4 (v2)
License: MIT
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from itertools import product
import json
import pathlib
import sympy as sp


@dataclass(frozen=True)
class QQuad:
    """Exact element `a + b * sqrt(D)` of the real quadratic field Q(sqrt(D)), D > 0."""

    a: Fraction
    b: Fraction
    D: Fraction

    @staticmethod
    def rat(q: Fraction | int, D: Fraction) -> "QQuad":
        return QQuad(Fraction(q), Fraction(0), D)

    def __add__(self, other: "QQuad") -> "QQuad":
        assert self.D == other.D
        return QQuad(self.a + other.a, self.b + other.b, self.D)

    def __sub__(self, other: "QQuad") -> "QQuad":
        assert self.D == other.D
        return QQuad(self.a - other.a, self.b - other.b, self.D)

    def __neg__(self) -> "QQuad":
        return QQuad(-self.a, -self.b, self.D)

    def __mul__(self, other: "QQuad") -> "QQuad":
        assert self.D == other.D
        return QQuad(
            self.a * other.a + self.b * other.b * self.D,
            self.a * other.b + self.b * other.a,
            self.D,
        )

    def inv(self) -> "QQuad":
        norm = self.a * self.a - self.b * self.b * self.D
        assert norm != 0
        return QQuad(self.a / norm, -self.b / norm, self.D)

    def __truediv__(self, other: "QQuad") -> "QQuad":
        return self * other.inv()

    def sign(self) -> int:
        """Exact sign (-1, 0, +1) of a + b*sqrt(D) with D > 0 via integer squaring."""
        if self.a == 0 and self.b == 0:
            return 0
        if self.a >= 0 and self.b >= 0:
            return 1
        if self.a <= 0 and self.b <= 0:
            return -1
        lhs = self.a * self.a
        rhs = self.b * self.b * self.D
        if self.a > 0:  # b < 0: positive iff a^2 > b^2 D
            return 1 if lhs > rhs else (-1 if lhs < rhs else 0)
        else:  # a < 0, b > 0: positive iff b^2 D > a^2
            return 1 if rhs > lhs else (-1 if rhs < lhs else 0)

    def abs(self) -> "QQuad":
        return self if self.sign() >= 0 else -self

    def __lt__(self, other: "QQuad") -> bool:
        return (self - other).sign() < 0

    def __le__(self, other: "QQuad") -> bool:
        return (self - other).sign() <= 0

    def __gt__(self, other: "QQuad") -> bool:
        return (self - other).sign() > 0

    def __ge__(self, other: "QQuad") -> bool:
        return (self - other).sign() >= 0


def qdot(u: list[QQuad], v: list[QQuad], D: Fraction) -> QQuad:
    acc = QQuad.rat(0, D)
    for ui, vi in zip(u, v):
        acc = acc + ui * vi
    return acc


def qmatvec(M: list[list[QQuad]], v: list[QQuad], D: Fraction) -> list[QQuad]:
    return [qdot(row, v, D) for row in M]


def qmatpow_vec(M: list[list[QQuad]], n: int, v: list[QQuad], D: Fraction) -> list[QQuad]:
    cur = list(v)
    for _ in range(n):
        cur = qmatvec(M, cur, D)
    return cur


def slice_configs(L: int) -> list[tuple[int, ...]]:
    return list(product((1, -1), repeat=L))


def spatial_edges(L: int, periodic: bool = False) -> list[tuple[int, int]]:
    edges = [(i, i + 1) for i in range(L - 1)]
    if periodic and L >= 3:
        edges.append((L - 1, 0))
    return edges


def exact_tanh_from_exp(x: Fraction) -> Fraction:
    """Exact tanh(beta) = (x^2 - 1)/(x^2 + 1) for x = exp(beta) in Q_{>0}."""
    x2 = x * x
    return (x2 - 1) / (x2 + 1)


def exact_abs_frac(q: Fraction) -> Fraction:
    return q if q >= 0 else -q


def build_rational_slice_system(
    L: int, x: Fraction, s_y: Fraction, periodic: bool = False
) -> tuple[list[tuple[int, ...]], list[Fraction], list[Fraction], list[list[Fraction]], list[list[Fraction]], list[list[Fraction]]]:
    """Build exact purely rational (w, sw, K, T_OS, S) for e^beta = x, e^(gamma/2) = s_y (so e^gamma = s_y^2)."""
    cfgs = slice_configs(L)
    m = len(cfgs)
    edges = spatial_edges(L, periodic=periodic)
    y = s_y * s_y
    w = []
    sw = []
    for cfg in cfgs:
        en = sum(cfg[i] * cfg[j] for i, j in edges)
        w.append(y ** en)
        sw.append(s_y ** en)
    K = [
        [x ** sum(cfgs[a][k] * cfgs[b][k] for k in range(L)) for b in range(m)]
        for a in range(m)
    ]
    T_OS = [[w[a] * K[a][b] for b in range(m)] for a in range(m)]
    S = [[sw[a] * K[a][b] * sw[b] for b in range(m)] for a in range(m)]
    return cfgs, w, sw, K, T_OS, S


def brute_gibbs_path_sum(
    w: list[Fraction], K: list[list[Fraction]], N: int, A: list[Fraction], B: list[Fraction]
) -> Fraction:
    m = len(w)
    total = Fraction(0)
    for path in product(range(m), repeat=N + 1):
        wt = w[path[0]]
        for t in range(N):
            wt *= K[path[t]][path[t + 1]] * w[path[t + 1]]
        total += A[path[0]] * wt * B[path[N]]
    return total


def brute_bulk_gibbs_sum(
    w: list[Fraction],
    K: list[list[Fraction]],
    M1: int,
    N: int,
    M2: int,
    f: list[Fraction],
    g: list[Fraction],
) -> Fraction:
    m = len(w)
    L_tot = M1 + N + M2
    total = Fraction(0)
    for path in product(range(m), repeat=L_tot + 1):
        wt = w[path[0]]
        for t in range(L_tot):
            wt *= K[path[t]][path[t + 1]] * w[path[t + 1]]
        total += f[path[M1]] * g[path[M1 + N]] * wt
    return total


def fdot(u: list[Fraction], v: list[Fraction]) -> Fraction:
    return sum((ui * vi for ui, vi in zip(u, v)), Fraction(0))


def fmatvec(M: list[list[Fraction]], v: list[Fraction]) -> list[Fraction]:
    return [fdot(row, v) for row in M]


def fmatpow_vec(M: list[list[Fraction]], n: int, v: list[Fraction]) -> list[Fraction]:
    cur = list(v)
    for _ in range(n):
        cur = fmatvec(M, cur)
    return cur


def suite_1_unitary_and_gibbs_identities() -> dict:
    """Suite 1: Exact unitary dressing, T_OS = D_w K, Gibbs path sums, and bulk slab identities."""
    results = {}
    for label, L, x, s_y in [
        ("L1_ferro", 1, Fraction(11, 10), Fraction(21, 20)),
        ("L1_antiferro", 1, Fraction(10, 11), Fraction(21, 20)),
        ("L2_ferro", 2, Fraction(11, 10), Fraction(21, 20)),
        ("L2_antiferro", 2, Fraction(10, 11), Fraction(21, 20)),
    ]:
        cfgs, w, sw, K, T_OS, S = build_rational_slice_system(L, x, s_y, periodic=False)
        m = len(cfgs)

        # A1: siteForm(Q u, Q v) == dot(u, v)
        u = [Fraction(i + 1) for i in range(m)]
        v = [Fraction((-1) ** i * (i + 2)) for i in range(m)]
        Qu = [sw[i] * u[i] for i in range(m)]
        Qv = [sw[i] * v[i] for i in range(m)]
        site_Qu_Qv = sum((Qu[i] * Qv[i] / w[i] for i in range(m)), Fraction(0))
        assert site_Qu_Qv == fdot(u, v)

        # A2: T_OS (Q u) == Q (S u)
        lhs_A2 = fmatvec(T_OS, Qu)
        Su = fmatvec(S, u)
        rhs_A2 = [sw[i] * Su[i] for i in range(m)]
        assert lhs_A2 == rhs_A2

        # Forced transfer & site-form self-adjointness
        T_v = fmatvec(T_OS, v)
        T_u = fmatvec(T_OS, u)
        site_u_Tv = sum((u[i] * T_v[i] / w[i] for i in range(m)), Fraction(0))
        bond_u_v = fdot(u, fmatvec(K, v))
        site_Tu_v = sum((T_u[i] * v[i] / w[i] for i in range(m)), Fraction(0))
        assert site_u_Tv == bond_u_v == site_Tu_v

        # B1 & B2: Exact Gibbs path sums vs brute-force enumeration for N = 0, 1, 2
        A = [Fraction(cfgs[i][0]) for i in range(m)]
        B = [Fraction(cfgs[i][-1] + 2) for i in range(m)]
        ones = [Fraction(1) for _ in range(m)]
        qA = [sw[i] * A[i] for i in range(m)]
        qB = [sw[i] * B[i] for i in range(m)]
        q1 = [sw[i] for i in range(m)]
        lam_test = Fraction(7, 3)  # Arbitrary nonzero scalar
        T_hat = [[S[a][b] / lam_test for b in range(m)] for a in range(m)]
        for N in (0, 1, 2):
            brute_AB = brute_gibbs_path_sum(w, K, N, A, B)
            op_AB = (lam_test ** N) * fdot(qA, fmatpow_vec(T_hat, N, qB))
            assert brute_AB == op_AB

            brute_Z = brute_gibbs_path_sum(w, K, N, ones, ones)
            op_Z = (lam_test ** N) * fdot(q1, fmatpow_vec(T_hat, N, q1))
            assert brute_Z == op_Z

        # Doubly-extended bulk slab exact identity (M1=1, N=1, M2=1)
        f = [Fraction(cfgs[i][0]) for i in range(m)]
        g = [Fraction(cfgs[i][-1]) for i in range(m)]
        brute_bulk = brute_bulk_gibbs_sum(w, K, 1, 1, 1, f, g)
        Tq1 = fmatvec(T_hat, q1)
        g_Tq1 = [g[i] * Tq1[i] for i in range(m)]
        mid = fmatvec(T_hat, g_Tq1)
        f_mid = [f[i] * mid[i] for i in range(m)]
        op_bulk = (lam_test ** 3) * fdot(Tq1, f_mid)
        assert brute_bulk == op_bulk

        results[label] = {
            "L": L,
            "m": m,
            "x_exp_beta": f"{x.numerator}/{x.denominator}",
            "y_exp_gamma": f"{(s_y * s_y).numerator}/{(s_y * s_y).denominator}",
            "A1_A2_force_selfadj_exact": True,
            "B1_B2_exact_N012": True,
            "bulk_exact_M1_N1_M2_1": f"{brute_bulk.numerator}/{brute_bulk.denominator}",
        }
    return results


def suite_2_reflection_positivity_dichotomy() -> dict:
    """Suite 2: Exact spectrum of K_beta for L = 1, 2, 3 and beta < 0 obstruction."""
    out = {}
    for L in (1, 2, 3):
        cfgs = slice_configs(L)
        m = len(cfgs)
        u_minus = sp.Matrix([sp.Integer(cfgs[i][0]) for i in range(m)])

        x_pos = sp.Rational(11, 10)
        K_pos = sp.Matrix(m, m, lambda a, b: x_pos ** sum(cfgs[a][k] * cfgs[b][k] for k in range(L)))
        eigs_pos = K_pos.eigenvals()
        assert all(ev > 0 for ev in eigs_pos.keys())
        ray_pos = (u_minus.T * K_pos * u_minus)[0, 0]
        expected_pos = sp.Integer(2) ** L * (x_pos - 1 / x_pos) * (x_pos + 1 / x_pos) ** (L - 1)
        assert ray_pos == expected_pos and ray_pos > 0

        x_neg = sp.Rational(10, 11)
        K_neg = sp.Matrix(m, m, lambda a, b: x_neg ** sum(cfgs[a][k] * cfgs[b][k] for k in range(L)))
        eigs_neg = K_neg.eigenvals()
        assert any(ev < 0 for ev in eigs_neg.keys())
        ray_neg = (u_minus.T * K_neg * u_minus)[0, 0]
        expected_neg = sp.Integer(2) ** L * (x_neg - 1 / x_neg) * (x_neg + 1 / x_neg) ** (L - 1)
        assert ray_neg == expected_neg and ray_neg < 0

        out[f"L{L}"] = {
            "L": L,
            "m": m,
            "rayleigh_u_minus_beta_pos": str(ray_pos),
            "rayleigh_u_minus_beta_neg": str(ray_neg),
            "min_eig_beta_pos": str(min(eigs_pos.keys())),
            "min_eig_beta_neg": str(min(eigs_neg.keys())),
        }
    return out


def exact_L2_quad_system(
    x: Fraction, s_y: Fraction
) -> tuple[Fraction, QQuad, list[QQuad], QQuad, list[list[QQuad]], QQuad, list[Fraction]]:
    """Exact L=2 open system in Q(sqrt(D)): returns (D, lam1, v_perron, v_norm_sq, T_hat, rho2, sw).

    Note that Omega = v_perron / sqrt(v_norm_sq), so v_norm_sq lives in Q(sqrt(D))
    with ZERO nested radicals, and every observable ratio / Markov transition /
    cone floor / stationary expectation lies cleanly in Q(sqrt(D)).
    """
    _, _, sw, _, _, S = build_rational_slice_system(2, x, s_y, periodic=False)
    y = s_y * s_y
    s_x = x * x + Fraction(1, 1) / (x * x)
    a = y * s_x
    d = s_x / y
    b = Fraction(2, 1)
    D = (a - d) * (a - d) + 4 * b * b
    assert D > 0

    lam1 = QQuad((a + d) / 2, Fraction(1, 2), D)
    lam_ee2 = QQuad((a + d) / 2, Fraction(-1, 2), D)
    diff_x = x * x - Fraction(1, 1) / (x * x)
    lam_oe = QQuad.rat(y * diff_x, D)
    lam_oo = QQuad.rat(diff_x / y, D)

    # Unnormalized positive Perron eigenvector v = (v1, v2, v2, v1)
    v1 = QQuad.rat(b, D)
    v2 = lam1 - QQuad.rat(a, D)
    assert v1.sign() > 0 and v2.sign() > 0
    v_perron = [v1, v2, v2, v1]
    v_norm_sq = qdot(v_perron, v_perron, D)
    assert v_norm_sq.sign() > 0

    T_hat = [[QQuad.rat(S[i][j], D) / lam1 for j in range(4)] for i in range(4)]

    # Verify exact fixed-point equation T_hat * v == v
    Tv = qmatvec(T_hat, v_perron, D)
    assert Tv == v_perron

    # Exact subleading spectral ratio rho2 = max(|lam_ee2|, |lam_oe|, |lam_oo|) / lam1
    ratios = [(lam_ee2 / lam1).abs(), (lam_oe / lam1).abs(), (lam_oo / lam1).abs()]
    rho2 = ratios[0]
    for cand in ratios[1:]:
        if cand > rho2:
            rho2 = cand

    return D, lam1, v_perron, v_norm_sq, T_hat, rho2, sw


def suite_3_spectra_and_doob_markov() -> dict:
    """Suite 3: Exact Perron spectra in Q(sqrt(D)), Doob h-transform, and sharp Dobrushin bound."""
    points = [
        ("weak_sym", Fraction(21, 20), Fraction(41, 40)),
        ("near_tenth", Fraction(11, 10), Fraction(21, 20)),
        ("antiferro_beta", Fraction(10, 11), Fraction(21, 20)),
        ("aniso_strong_gamma", Fraction(21, 20), Fraction(11, 10)),
        ("aniso_strong_beta", Fraction(6, 5), Fraction(21, 20)),
    ]
    rows = []
    for name, xf, s_yf in points:
        yf = s_yf * s_yf
        tb = exact_abs_frac(exact_tanh_from_exp(xf))
        tg = exact_abs_frac(exact_tanh_from_exp(yf))
        alpha_exact = 2 * tb + 2 * tg
        assert alpha_exact < 1
        r_star = (2 * tb) / (1 - 2 * tg)
        assert r_star <= alpha_exact < 1
        if tg > 0:
            assert r_star < alpha_exact

        # L = 1 exact ratio = |tanh(beta)| <= r_*
        rho1 = tb
        assert rho1 <= r_star

        # L = 2 exact system in Q(sqrt(D))
        D, lam1, v_perron, v_norm_sq, T_hat, rho2, _ = exact_L2_quad_system(xf, s_yf)
        assert rho2 < QQuad.rat(r_star, D)

        # Doob h-transform P_{ij} = T_hat_{ij} * (Omega_j / Omega_i) = T_hat_{ij} * (v_j / v_i)
        P = [[T_hat[i][j] * v_perron[j] / v_perron[i] for j in range(4)] for i in range(4)]
        pi = [(v_perron[i] * v_perron[i]) / v_norm_sq for i in range(4)]
        one_q = QQuad.rat(1, D)
        assert sum(pi, QQuad.rat(0, D)) == one_q
        for i in range(4):
            assert sum(P[i], QQuad.rat(0, D)) == one_q
            for j in range(4):
                assert P[i][j].sign() > 0
                assert pi[i] * P[i][j] == pi[j] * P[j][i]

        # Intertwining T_hat (U_v f) == U_v (P f)
        f_vec = [QQuad.rat(k, D) for k in (1, -1, 2, 0)]
        Uf = [v_perron[i] * f_vec[i] for i in range(4)]
        Pf = qmatvec(P, f_vec, D)
        UPf = [v_perron[i] * Pf[i] for i in range(4)]
        assert qmatvec(T_hat, Uf, D) == UPf

        rows.append(
            {
                "name": name,
                "x_exp_beta": f"{xf.numerator}/{xf.denominator}",
                "y_exp_gamma": f"{yf.numerator}/{yf.denominator}",
                "tanh_abs_beta": f"{tb.numerator}/{tb.denominator}",
                "tanh_abs_gamma": f"{tg.numerator}/{tg.denominator}",
                "alpha_min": f"{alpha_exact.numerator}/{alpha_exact.denominator}",
                "r_star": f"{r_star.numerator}/{r_star.denominator}",
                "rho_L1_exact": f"{rho1.numerator}/{rho1.denominator}",
                "rho_L2_exact_lt_r_star": True,
                "doob_stochastic_reversible": True,
            }
        )
    return {"points": rows}


def suite_4_cone_floors_and_odd_N() -> dict:
    """Suite 4: Positive-cone denominator floors at even and odd N (including beta < 0)."""
    xf = Fraction(10, 11)
    s_yf = Fraction(21, 20)
    D, _, v_perron, v_norm_sq, T_hat, _, sw = exact_L2_quad_system(xf, s_yf)
    cfgs = slice_configs(2)
    q1 = [QQuad.rat(sw[i], D) for i in range(4)]

    # S_perp_{ij} = T_hat_{ij} - v_i v_j / v_norm_sq
    S_perp = [
        [T_hat[i][j] - (v_perron[i] * v_perron[j]) / v_norm_sq for j in range(4)]
        for i in range(4)
    ]

    # Cone floor f = c^2 = v_norm_sq * min_i (q1_i / v_i)^2
    ratios_sq = [(q1[i] / v_perron[i]) * (q1[i] / v_perron[i]) for i in range(4)]
    min_r_sq = ratios_sq[0]
    for cand in ratios_sq[1:]:
        if cand < min_r_sq:
            min_r_sq = cand
    f_floor = v_norm_sq * min_r_sq
    assert f_floor.sign() > 0

    a_proj_sq = (qdot(v_perron, q1, D) * qdot(v_perron, q1, D)) / v_norm_sq
    alpha_q1 = qdot(v_perron, q1, D) / v_norm_sq
    q1_perp = [q1[i] - alpha_q1 * v_perron[i] for i in range(4)]

    depths = []
    for N in range(6):
        den_N = qdot(q1, qmatpow_vec(T_hat, N, q1, D), D)
        spec_corr = qdot(q1_perp, qmatpow_vec(S_perp, N, q1_perp, D), D)
        assert den_N == a_proj_sq + spec_corr
        assert den_N >= f_floor
        depths.append(
            {
                "N": N,
                "den_ge_cone_floor": True,
                "spectral_corr_negative": bool(spec_corr.sign() < 0),
            }
        )

    # Asymmetric positive vector v_pos = (3, 1, 1, 1) explicitly witnesses negative odd-N spectral term!
    v_pos = [QQuad.rat(k, D) for k in (3, 1, 1, 1)]
    alpha_v = qdot(v_perron, v_pos, D) / v_norm_sq
    v_perp = [v_pos[i] - alpha_v * v_perron[i] for i in range(4)]
    spec_corr_v1 = qdot(v_perp, qmatvec(S_perp, v_perp, D), D)
    assert spec_corr_v1.sign() < 0

    ratios_v_sq = [(v_pos[i] / v_perron[i]) * (v_pos[i] / v_perron[i]) for i in range(4)]
    min_rv_sq = ratios_v_sq[0]
    for cand in ratios_v_sq[1:]:
        if cand < min_rv_sq:
            min_rv_sq = cand
    fv_floor = v_norm_sq * min_rv_sq
    den_v1 = qdot(v_pos, qmatvec(T_hat, v_pos, D), D)
    assert den_v1 >= fv_floor

    # One-sided limit state convergence bound (Theorem 22) squared-form check (zero nested sqrt):
    # err_N^2 <= (4 * nA^2 * nB^2 * n1^2 / (d_off^2 * <Om, q1>^2)) * r_*^(2N)
    A = [QQuad.rat(cfgs[i][0], D) for i in range(4)]
    B = [QQuad.rat(2 + cfgs[i][1], D) for i in range(4)]
    qA = [q1[i] * A[i] for i in range(4)]
    qB = [q1[i] * B[i] for i in range(4)]
    # d_off = c * <Om, qB>, so d_off^2 = min_i(q1_i/v_i)^2 * <v, qB>^2
    d_off_sq = min_r_sq * (qdot(v_perron, qB, D) * qdot(v_perron, qB, D))
    om_q1_sq = (qdot(v_perron, q1, D) * qdot(v_perron, q1, D)) / v_norm_sq
    nA_sq = qdot(qA, qA, D)
    nB_sq = qdot(qB, qB, D)
    n1_sq = qdot(q1, q1, D)
    tb = exact_abs_frac(exact_tanh_from_exp(xf))
    tg = exact_abs_frac(exact_tanh_from_exp(s_yf * s_yf))
    r_star = (2 * tb) / (1 - 2 * tg)
    r_star_q = QQuad.rat(r_star, D)
    lim_val = qdot(v_perron, qA, D) / qdot(v_perron, q1, D)
    for N in range(5):
        num_N = qdot(qA, qmatpow_vec(T_hat, N, qB, D), D)
        den_N = qdot(q1, qmatpow_vec(T_hat, N, qB, D), D)
        assert den_N.sign() > 0
        assert den_N * den_N >= d_off_sq
        err_N = num_N / den_N - lim_val
        r_pow = QQuad.rat(r_star ** (2 * N), D)
        rhs_sq = (QQuad.rat(4, D) * nA_sq * nB_sq * n1_sq / (d_off_sq * om_q1_sq)) * r_pow
        assert err_N * err_N <= rhs_sq

    return {
        "L": 2,
        "x_exp_beta": "10/11",
        "y_exp_gamma": "441/400",
        "r_star": f"{r_star.numerator}/{r_star.denominator}",
        "odd_N_negative_spectral_correction_witnessed": True,
        "cone_floor_holds_all_N0_to_5": True,
        "one_sided_limit_bound_holds_N0_to_4": True,
        "depths": depths,
    }


def suite_5_bulk_gibbs_convergence() -> dict:
    """Suite 5: Exact verification of Theorem 27 bulk Gibbs convergence to E_pi[f P^N g]."""
    xf = Fraction(11, 10)
    s_yf = Fraction(21, 20)
    D, _, v_perron, v_norm_sq, T_hat, _, sw = exact_L2_quad_system(xf, s_yf)
    cfgs = slice_configs(2)
    q1 = [QQuad.rat(sw[i], D) for i in range(4)]

    ratios_sq = [(q1[i] / v_perron[i]) * (q1[i] / v_perron[i]) for i in range(4)]
    min_r_sq = ratios_sq[0]
    for cand in ratios_sq[1:]:
        if cand < min_r_sq:
            min_r_sq = cand
    d_floor = v_norm_sq * min_r_sq
    n1_sq = qdot(q1, q1, D)

    tb = exact_abs_frac(exact_tanh_from_exp(xf))
    tg = exact_abs_frac(exact_tanh_from_exp(s_yf * s_yf))
    r_star = (2 * tb) / (1 - 2 * tg)

    f = [QQuad.rat(cfgs[i][0], D) for i in range(4)]
    g = [QQuad.rat(cfgs[i][1], D) for i in range(4)]
    Uv_f = [v_perron[i] * f[i] for i in range(4)]
    Uv_g = [v_perron[i] * g[i] for i in range(4)]

    N = 1
    E_stat = qdot(Uv_f, qmatpow_vec(T_hat, N, Uv_g, D), D) / v_norm_sq
    checks = []
    for M_ext in range(5):
        vM = qmatpow_vec(T_hat, M_ext, q1, D)
        g_vM = [g[i] * vM[i] for i in range(4)]
        mid = qmatpow_vec(T_hat, N, g_vM, D)
        f_mid = [f[i] * mid[i] for i in range(4)]
        num = qdot(vM, f_mid, D)
        den = qdot(vM, qmatpow_vec(T_hat, N, vM, D), D)
        assert den >= d_floor
        err = (num / den - E_stat).abs()
        decay_sum = QQuad.rat(
            2 * (r_star ** M_ext) + (r_star ** (2 * M_ext)) + (r_star ** (2 * M_ext + N)), D
        )
        rhs = (n1_sq / d_floor) * decay_sum
        assert err <= rhs
        checks.append({"M_ext": M_ext, "N": N, "theorem27_bound_holds": True})

    # Stationary clustering |E_pi[f P^N g] - E_pi[f] E_pi[g]| <= r_*^N for N = 0..5
    Ef = qdot(v_perron, Uv_f, D) / v_norm_sq
    Eg = qdot(v_perron, Uv_g, D) / v_norm_sq
    for N_sep in range(6):
        E_fg = qdot(Uv_f, qmatpow_vec(T_hat, N_sep, Uv_g, D), D) / v_norm_sq
        conn = (E_fg - Ef * Eg).abs()
        assert conn <= QQuad.rat(r_star ** N_sep, D)

    return {
        "L": 2,
        "x_exp_beta": "11/10",
        "y_exp_gamma": "441/400",
        "r_star": f"{r_star.numerator}/{r_star.denominator}",
        "bulk_convergence_checks": checks,
        "stationary_clustering_verified_N0_to_5": True,
    }


def suite_6_nonvacuity_and_rational_certificates() -> dict:
    """Suite 6: Decimal-free non-vacuity at beta = gamma = 1/10 and Dobrushin tanh bound."""
    x_neg = Fraction(-1, 5)
    one_plus_x = Fraction(1, 1) + x_neg
    assert one_plus_x == Fraction(4, 5)
    exp_upper = Fraction(1, 1) / one_plus_x
    assert exp_upper == Fraction(5, 4)
    tanh_upper = Fraction(1, 1) - Fraction(2, 1) / (exp_upper + 1)
    assert tanh_upper == Fraction(1, 9)

    assert sp.simplify(sp.Rational(1, 9) - sp.tanh(sp.Rational(1, 10))) > 0

    alpha = Fraction(1, 2)
    dob_sum_upper = 2 * tanh_upper + 2 * tanh_upper
    assert dob_sum_upper == Fraction(4, 9) < alpha < 1

    r_star_upper = (2 * tanh_upper) / (1 - 2 * tanh_upper)
    assert r_star_upper == Fraction(2, 7) < alpha
    susc_upper = Fraction(1, 1) / (1 - r_star_upper)
    assert susc_upper == Fraction(7, 5)

    # Exact Dobrushin single-site interdependence identity symbolically:
    h, J = sp.symbols("h J", real=True)
    lhs = (sp.tanh(h + J) - sp.tanh(h - J)) / 2
    rhs = sp.sinh(2 * J) / (sp.cosh(2 * h) + sp.cosh(2 * J))
    assert sp.simplify((lhs - rhs).rewrite(sp.exp)) == 0
    assert sp.simplify((rhs.subs(h, 0) - sp.tanh(J)).rewrite(sp.exp)) == 0

    return {
        "beta": "1/10",
        "gamma": "1/10",
        "alpha": "1/2",
        "exp_one_fifth_upper": f"{exp_upper.numerator}/{exp_upper.denominator}",
        "tanh_tenth_upper": f"{tanh_upper.numerator}/{tanh_upper.denominator}",
        "dobrushin_sum_upper": f"{dob_sum_upper.numerator}/{dob_sum_upper.denominator}",
        "r_star_upper": f"{r_star_upper.numerator}/{r_star_upper.denominator}",
        "susceptibility_upper": f"{susc_upper.numerator}/{susc_upper.denominator}",
        "symbolic_tanh_interdependence_identity": True,
    }


def run_all_suites() -> dict:
    return {
        "record_id": "ARR-2026-1PEAQQ7JWA8X19W4",
        "version": "v2",
        "suite_1_unitary_and_gibbs": suite_1_unitary_and_gibbs_identities(),
        "suite_2_reflection_positivity": suite_2_reflection_positivity_dichotomy(),
        "suite_3_spectra_and_doob_markov": suite_3_spectra_and_doob_markov(),
        "suite_4_cone_floors_and_odd_N": suite_4_cone_floors_and_odd_N(),
        "suite_5_bulk_gibbs_convergence": suite_5_bulk_gibbs_convergence(),
        "suite_6_nonvacuity_and_certificates": suite_6_nonvacuity_and_rational_certificates(),
    }


def main() -> int:
    certs = run_all_suites()
    root = pathlib.Path(__file__).resolve().parent.parent
    out_path = root / "data" / "verification_certificates.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(certs, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"All 6 zero-float verification suites PASSED -> {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
