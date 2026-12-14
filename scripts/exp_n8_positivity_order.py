#!/usr/bin/env python3
"""Experiment N8: order barriers and order-p constructions for positive Chernoff functions.

Paper: "Identification of differential operators from Chernoff approximations:
stability, numbers of test functions and the Duhamel bias",
appendix "Numerical experiments", row N8 ("mixtures of splittings, Euler-type mixtures, word
coefficients, 14 checks"); the numbers are quoted in the subsection on the positivity order
barrier (third-order word identities cross-checked to 1e-13, part P1) and in the numerical
observation following Theorem "positivity barrier" (local slopes 2.96 / 2.02 / 3.01, orders 1..4
for the Gauss-Christoffel family, Gaussian Hankel determinant 12 rather than 24).

Parts
  P1  Free-algebra check of the quadrature form: word coefficients c(AB), c(AAB), c(ABB) of
      random compositions; staircase identity thirdDefect = sum of stair integrals >= sum b^3/12
      >= 1/(12 m^2); for order-2 mixtures the tau^3 error is the Lie element
      g[A,[A,B]] + d[B,[B,A]] with g + d = (1/2) <thirdDefect> > 0.
  P2  LP: 0 is not in the convex hull of third-order residual vectors of compositions with
      forward B-steps (b >= 0); it is in the hull once b may be negative.
  P3  Operator level, L = d^2 + sin x on T^1: the convex mixture of the two Strang splittings has
      local error O(tau^3) (global order 2); Yoshida (negative heat step) reaches O(tau^5) but its
      backward heat factor is not positive.
  P4  Euler-type transport mixtures for L = sin(x) d/dx: positive mixtures have local slope 2
      (order 1), Richardson (signed weights) local slope 3 (order 2).
  P5  Jet-dependent positive shift Chernoff functions of order p (Gauss-Christoffel nodes from the
      truncated Feynman-Kac moments): weights > 0, global rates n^{-p}, p = 1..4.
  P6  Gaussian Hankel determinants: det H^(m) = prod_{k<m} k! (12 for m = 4); the pairwise
      product prod_{i<j<m} (j-i)! (24 for m = 4) is not the correct value for m >= 4.
  P7  Degenerate diffusion (sigma = sin x): the truncated moment Hankel matrix loses positive
      definiteness near the zeros of sigma (the Golub-Welsch step is undefined there).

Prints the measured quantities with the paper values and 14 PASS/FAIL lines.
Usage: python3 exp_n8_positivity_order.py   (a few seconds).
"""
import os
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ.setdefault(_v, "1")
import itertools
import math
import sys
import time
from fractions import Fraction

import numpy as np
from scipy.linalg import expm
from scipy.optimize import linprog

T0 = time.time()
res = {"blocks": {}}
gates = {}
rng = np.random.default_rng(20261211)

# =============================================================== P1 free algebra, degree <= 3
WORDS = [w for d in range(4) for w in itertools.product("AB", repeat=d)]


def mul(x, y):
    z = {}
    for u, cu in x.items():
        for v, cv in y.items():
            if len(u) + len(v) <= 3:
                z[u + v] = z.get(u + v, 0.0) + cu * cv
    return z


def expl(letter, s):
    return {(): 1.0, (letter,): s, (letter, letter): s * s / 2, (letter,) * 3: s ** 3 / 6}


def composition(a, b):
    z = {(): 1.0}
    for ai, bi in zip(a, b):
        z = mul(mul(z, expl("A", ai)), expl("B", bi))
    return z


def comb(*pairs):
    z = {}
    for c, x in pairs:
        for k, v in x.items():
            z[k] = z.get(k, 0.0) + c * v
    return z


def quad_form(a, b):
    a, b = np.asarray(a), np.asarray(b)
    c = np.cumsum(a)
    Y = np.concatenate([[0.0], np.cumsum(b)[:-1]])
    s1 = np.sum(b * c)
    s2 = np.sum(b * c ** 2)
    s3 = np.sum(a * (1 - Y) ** 2)
    stair = ((Y + b - c) ** 3 - (Y - c) ** 3) / 3
    return s1, s2, s3, stair


def random_comp(m, signed_b=False):
    a = rng.uniform(-1.5, 2.0, m)
    a = a / a.sum() if abs(a.sum()) > 0.2 else np.full(m, 1 / m)
    b = rng.uniform(-1.0, 2.0, m) if signed_b else rng.uniform(0, 1, m)
    if abs(b.sum()) < 0.2:
        b = np.full(m, 1 / m)
    b = b / b.sum()
    return a, b


p1_maxerr, p1_minslack, p1_minbound = 0.0, np.inf, np.inf
for trial in range(300):
    m = int(rng.integers(1, 6))
    a, b = random_comp(m)
    z = composition(a, b)
    s1, s2, s3, stair = quad_form(a, b)
    p1_maxerr = max(p1_maxerr, abs(z[("A", "B")] - s1), abs(z[("A", "A", "B")] - s2 / 2),
                    abs(z[("A", "B", "B")] - s3 / 2))
    td = s2 + s3 - 2 * s1 + 1 / 3
    p1_maxerr = max(p1_maxerr, abs(td - stair.sum()))
    p1_minslack = min(p1_minslack, td - np.sum(b ** 3) / 12)
    p1_minbound = min(p1_minbound, td - 1 / (12 * m * m))

# order-2 mixtures from palindromic compositions with b >= 0; Lie element check
LIE_AAB = {("A", "A", "B"): 1, ("A", "B", "A"): -2, ("B", "A", "A"): 1}
LIE_BBA = {("B", "B", "A"): 1, ("B", "A", "B"): -2, ("A", "B", "B"): 1}
exact = {w: 1 / math.factorial(len(w)) for w in WORDS}
p1_lie_err, p1_gd = 0.0, []
for trial in range(100):
    K = int(rng.integers(1, 4))
    wts = rng.uniform(0.1, 1, K)
    wts /= wts.sum()
    series, tdm = {}, 0.0
    for k in range(K):
        h = int(rng.integers(1, 4))
        a, b = random_comp(h)
        # palindrome e^{a0 A/2}...: symmetric composition a/2,b/2 then reversed
        # build palindromic word sequence explicitly: e^{a1/2 A}e^{b1/2 B}...e^{b1/2 B}e^{a1/2 A}
        seq = []
        for ai, bi in zip(a / 2, b / 2):
            seq += [("A", ai), ("B", bi)]
        seq = seq + seq[::-1]
        z = {(): 1.0}
        for L_, s in seq:
            z = mul(z, expl(L_, s))
        series = comb((1.0, series), (wts[k], z))
        # quadrature form of the same composition: alternate A,B pairs
        # merge into pairs (A then B): sequence is A,B,A,B,...,B,A,B,A -> pad
        ga, gb = [], []
        cur = None
        for L_, s in seq:
            if L_ == "A":
                if cur is not None and cur[1] is None:
                    cur[0] += s
                else:
                    if cur is not None:
                        ga.append(cur[0]); gb.append(cur[1])
                    cur = [s, None]
            else:
                if cur is None:
                    cur = [0.0, s]
                elif cur[1] is None:
                    cur[1] = s
                else:
                    cur[1] += s
        ga.append(cur[0]); gb.append(cur[1] if cur[1] is not None else 0.0)
        s1, s2, s3, _ = quad_form(ga, gb)
        tdm += wts[k] * (s2 + s3 - 2 * s1 + 1 / 3)
    err2 = max(abs(series.get(w, 0) - exact[w]) for w in WORDS if len(w) <= 2)
    E3 = {w: series.get(w, 0) - exact[w] for w in WORDS if len(w) == 3}
    g, d = E3[("A", "A", "B")], E3[("A", "B", "B")]
    lie = {w: g * LIE_AAB.get(w, 0) + d * LIE_BBA.get(w, 0) for w in E3}
    p1_lie_err = max(p1_lie_err, err2, max(abs(E3[w] - lie[w]) for w in E3),
                     abs((g + d) - tdm / 2))
    p1_gd.append(g + d)
strang_A = composition([0.5, 0.5], [1.0, 0.0])
gd_strang = (strang_A[("A", "A", "B")] - 1 / 6) + (strang_A[("A", "B", "B")] - 1 / 6)
res["blocks"]["P1"] = {"max_formula_err": p1_maxerr, "min_slack_sum_b3_over_12": p1_minslack,
                       "min_slack_1_over_12m2": p1_minbound, "lie_element_err": p1_lie_err,
                       "min_gamma_plus_delta_order2_mixtures": float(min(p1_gd)),
                       "strang_gamma_plus_delta": gd_strang}
gates["P1_quadrature_form"] = p1_maxerr < 1e-12
gates["P1_lower_bounds"] = p1_minslack > -1e-12 and p1_minbound > -1e-12
gates["P1_lie_identity"] = p1_lie_err < 1e-12 and min(p1_gd) > 0
gates["P1_strang_sharp"] = abs(gd_strang - 1 / 24) < 1e-14

# =============================================================== P2 LP convex hull
def residual_vectors(n, signed_b):
    V = []
    for _ in range(n):
        m = int(rng.integers(1, 6))
        a, b = random_comp(m, signed_b)
        s1, s2, s3, _ = quad_form(a, b)
        V.append([s1 - 0.5, s2 - 1 / 3, s3 - 1 / 3])
    return np.array(V)


def hull_feasible(V):
    n = len(V)
    A_eq = np.vstack([V.T, np.ones((1, n))])
    b_eq = np.array([0, 0, 0, 1.0])
    r = linprog(np.zeros(n), A_eq=A_eq, b_eq=b_eq, bounds=[(0, None)] * n, method="highs")
    return r.status == 0


Vpos = residual_vectors(4000, False)
Vsgn = residual_vectors(4000, True)
phi_pos = Vpos[:, 1] + Vpos[:, 2] - 2 * Vpos[:, 0]
feas_pos, feas_sgn = hull_feasible(Vpos), hull_feasible(Vsgn)
res["blocks"]["P2"] = {"forward_b_feasible": feas_pos, "signed_b_feasible": feas_sgn,
                       "min_functional_forward": float(phi_pos.min())}
gates["P2_lp"] = (not feas_pos) and feas_sgn and phi_pos.min() > 0

# =============================================================== spectral grid
N = 41
xg = 2 * np.pi * np.arange(N) / N
kk = np.fft.fftfreq(N) * N
Fm = np.exp(-1j * np.outer(kk, xg))
D1 = np.real(np.linalg.solve(Fm, np.diag(1j * kk) @ Fm))
D2 = D1 @ D1


def evalmat(y):
    return np.real(np.exp(1j * np.outer(y, kk)) @ Fm) / N


# =============================================================== P3 L = d^2 + sin x
N3 = 21
x3 = 2 * np.pi * np.arange(N3) / N3
k3 = np.fft.fftfreq(N3) * N3
F3 = np.exp(-1j * np.outer(k3, x3))
D3 = np.real(np.linalg.solve(F3, np.diag(1j * k3) @ F3))
Aop = np.diag(np.sin(x3))
Bop = D3 @ D3
Lop = Aop + Bop
u3 = np.exp(np.cos(x3))
u0 = np.exp(np.cos(xg))


def strang(t, outerA):
    if outerA:
        return expm(t / 2 * Aop) @ expm(t * Bop) @ expm(t / 2 * Aop)
    return expm(t / 2 * Bop) @ expm(t * Aop) @ expm(t / 2 * Bop)


def yoshida(t):
    w1 = 1 / (2 - 2 ** (1 / 3))
    w0 = -2 ** (1 / 3) * w1
    return strang(w1 * t, True) @ strang(w0 * t, True) @ strang(w1 * t, True)


taus = np.array([0.04, 0.02, 0.01, 0.005])
eloc_mix, eloc_yos = [], []
for t in taus:
    ex = expm(t * Lop) @ u3
    eloc_mix.append(np.max(np.abs(0.5 * (strang(t, True) + strang(t, False)) @ u3 - ex)))
    eloc_yos.append(np.max(np.abs(yoshida(t) @ u3 - ex)))
sl_mix = np.polyfit(np.log(taus), np.log(eloc_mix), 1)[0]
sl_yos = np.polyfit(np.log(taus), np.log(eloc_yos), 1)[0]
w0y = -2 ** (1 / 3) / (2 - 2 ** (1 / 3))
back = expm(w0y * 0.1 * Bop)
res["blocks"]["P3"] = {"taus": taus, "err_mix": eloc_mix, "err_yoshida": eloc_yos,
                       "slope_positive_mixture": sl_mix, "slope_yoshida": sl_yos,
                       "yoshida_backward_heat_min_entry": float(back.min()),
                       "yoshida_backward_heat_norm_tau0.1": float(np.linalg.norm(back, np.inf))}
gates["P3_positive_mixture_order2"] = 2.8 < sl_mix < 3.3
gates["P3_negative_step_order4"] = 4.6 < sl_yos < 5.4 and back.min() < 0

# =============================================================== P4 Euler mixtures, L = sin x d/dx
x0 = 0.7


def flow(x, t):
    return 2 * np.arctan(np.tan(x / 2) * np.exp(t))


def euler_comp(x, t, lams):
    for l_ in lams:
        x = x + l_ * t * np.sin(x)
    return x


f = np.cos
tt = np.array([0.04, 0.02, 0.01, 0.005])
e_pos, e_rich = [], []
for t in tt:
    ex = f(flow(x0, t))
    pos = 0.3 * f(euler_comp(x0, t, [1.0])) + 0.7 * f(euler_comp(x0, t, [0.25] * 4))
    rich = 2 * f(euler_comp(x0, t, [0.5, 0.5])) - f(euler_comp(x0, t, [1.0]))
    e_pos.append(abs(pos - ex))
    e_rich.append(abs(rich - ex))
sl_pos = np.polyfit(np.log(tt), np.log(e_pos), 1)[0]
sl_rich = np.polyfit(np.log(tt), np.log(e_rich), 1)[0]
res["blocks"]["P4"] = {"local_slope_positive_mixture": sl_pos, "local_slope_richardson": sl_rich}
gates["P4_euler"] = 1.8 < sl_pos < 2.2 and 2.8 < sl_rich < 3.3

# =============================================================== P5 Gauss-Christoffel order p
SIG = (1.0, 0.25)            # sigma = 1 + 0.25 cos x
# trig-polynomial coefficients as lists (amplitude, k, phase): f = sum amp*cos(k x + phase)
a_tp = [(0.5 * (1 + 0.25 ** 2 / 2), 0, 0.0), (0.25, 1, 0.0), (0.25 ** 2 / 4, 2, 0.0)]  # sigma^2/2
b_tp = [(0.35, 1, -np.pi / 2)]                                                       # 0.35 sin x
c_tp = [(-0.2, 0, 0.0), (0.25, 2, 0.0)]


def jets(tp, xs, D):
    """Taylor coefficients f^{(n)}(x)/n!, n = 0..D, shape (len(xs), D+1)."""
    J = np.zeros((len(xs), D + 1))
    for amp, k, ph in tp:
        for n in range(D + 1):
            J[:, n] += amp * k ** n * np.cos(k * xs + ph + n * np.pi / 2) / math.factorial(n) \
                if (k != 0 or n == 0) else 0.0
    return J


def pmul(P, Q, D):
    R = np.zeros_like(P)
    for i in range(D + 1):
        R[:, i:] += P[:, [i]] * Q[:, :D + 1 - i]
    return R


def pder(P):
    R = np.zeros_like(P)
    n = P.shape[1]
    R[:, :n - 1] = P[:, 1:] * np.arange(1, n)
    return R


def moments(xs, tau, p, rmax, tps=(a_tp, b_tp, c_tp)):
    D = rmax + 2 * p + 2
    Ja, Jb, Jc = (jets(tp, xs, D) for tp in tps)
    M = np.zeros((len(xs), rmax + 1))
    for r in range(rmax + 1):
        g = np.zeros((len(xs), D + 1))
        g[:, r] = 1.0
        for kpow in range(p + 1):
            M[:, r] += tau ** kpow / math.factorial(kpow) * g[:, 0]
            g = pmul(Ja, pder(pder(g)), D) + pmul(Jb, pder(g), D) + pmul(Jc, g, D)
    return M


def gauss_nodes(mom_hat, m):
    """Golub-Welsch from normalized moments mom_hat[0..2m-1] (mom_hat[0] = 1)."""
    H = np.array([[mom_hat[i + j] for j in range(m)] for i in range(m)])
    H1 = np.array([[mom_hat[i + j + 1] for j in range(m)] for i in range(m)])
    ev = np.linalg.eigvalsh(H)
    R = np.linalg.cholesky(H)
    Ri = np.linalg.inv(R)
    J = Ri @ H1 @ Ri.T
    J = (J + J.T) / 2
    nodes, V = np.linalg.eigh(J)
    w = V[0, :] ** 2
    return nodes, w, ev.min()


def gc_operator(tau, p):
    m = p + 1
    M = moments(xg, tau, max(p, m), 2 * m - 1)   # Taylor degree k_max = max(p, m) (as in the jet-based Gauss-Christoffel construction)
    M0 = M[:, 0]
    F = np.zeros((N, N))
    wmin, hmin = np.inf, np.inf
    for i in range(N):
        mh = M[i] / M0[i] / np.sqrt(tau) ** np.arange(2 * m)
        nodes, w, he = gauss_nodes(mh, m)
        wmin, hmin = min(wmin, w.min()), min(hmin, he)
        F[i] = M0[i] * (w @ evalmat(xg[i] + np.sqrt(tau) * nodes))
    return F, wmin, hmin


aX = 0.5 * (SIG[0] + SIG[1] * np.cos(xg)) ** 2
Lgc = np.diag(aX) @ D2 + np.diag(0.35 * np.sin(xg)) @ D1 + np.diag(-0.2 + 0.25 * np.cos(2 * xg))
tfin = 1.0
uref = expm(tfin * Lgc) @ u0
p5 = {}
for p, ns in [(1, [8, 16, 32, 64]), (2, [8, 16, 32, 64]), (3, [8, 16, 32, 64]), (4, [8, 16, 32, 64])]:
    errs, wmins, hmins = [], [], []
    for n in ns:
        F, wmin, hmin = gc_operator(tfin / n, p)
        errs.append(float(np.max(np.abs(np.linalg.matrix_power(F, n) @ u0 - uref))))
        wmins.append(float(wmin)); hmins.append(float(hmin))
    sl = -np.polyfit(np.log(ns), np.log(errs), 1)[0]
    sl_last = float(np.log2(errs[-2] / errs[-1]))
    p5[f"p{p}"] = {"n": ns, "err": errs, "slope": float(sl), "slope_last_pair": sl_last, "min_weight_per_n": wmins,
                   "min_hankel_eig_per_n": hmins, "min_weight": min(wmins),
                   "min_hankel_eig": min(hmins)}
    gates[f"P5_order_{p}"] = (p - 0.35 < sl_last < p + 0.6) and min(wmins) > 0
res["blocks"]["P5"] = p5

# =============================================================== P6 Hankel determinants (exact)
def gauss_mom(r):
    return 0 if r % 2 else math.prod(range(r - 1, 0, -2)) if r > 0 else 1


def det_frac(Mx):
    Mx = [[Fraction(v) for v in row] for row in Mx]
    n, det = len(Mx), Fraction(1)
    for c in range(n):
        piv = next(r for r in range(c, n) if Mx[r][c] != 0)
        if piv != c:
            Mx[c], Mx[piv] = Mx[piv], Mx[c]; det = -det
        det *= Mx[c][c]
        for r in range(c + 1, n):
            fct = Mx[r][c] / Mx[c][c]
            Mx[r] = [Mx[r][j] - fct * Mx[c][j] for j in range(n)]
    return det


p6 = {}
for m in range(1, 7):
    dt = det_frac([[gauss_mom(i + j) for j in range(m)] for i in range(m)])
    p6[m] = {"det": int(dt), "prod_k_factorial": math.prod(math.factorial(k) for k in range(m)),
             "pairwise_formula": math.prod(math.factorial(j - i) for i in range(m)
                                           for j in range(i + 1, m))}
res["blocks"]["P6"] = p6
gates["P6_det_formula"] = all(v["det"] == v["prod_k_factorial"] for v in p6.values()) and \
    p6[4]["pairwise_formula"] == 24 and p6[4]["det"] == 12

# =============================================================== P7 degenerate diffusion
a_deg = [(0.25, 0, 0.0), (-0.25, 2, 0.0)]          # sin^2 x / 2
b_deg = [(0.35, 1, 0.0)]                              # 0.35 cos x (nonzero at the zeros of a)
c_deg = [(0.0, 0, 0.0)]
xs = np.linspace(-0.3, 0.3, 61)
bad = 0
for tau in [0.05, 0.02, 0.01]:
    M = moments(xs, tau, 3, 7, (a_deg, b_deg, c_deg))
    for i in range(len(xs)):
        mh = M[i] / M[i, 0]
        H = np.array([[mh[i2 + j] for j in range(4)] for i2 in range(4)])
        s = np.sqrt(np.diag(H))
        ev = np.linalg.eigvalsh(H / np.outer(s, s)) if np.all(np.diag(H) > 0) else [-1.0]
        bad += int(np.min(ev) <= 0)
res["blocks"]["P7"] = {"hankel_not_pd_count": bad, "points_tested": 3 * len(xs)}
gates["P7_degenerate_failure_detected"] = bad > 0

# =============================================================== output
B = res["blocks"]
print(f"P1 word-coefficient / quadrature-form max error = {B['P1']['max_formula_err']:.1e}"
      f"   (paper: agreement to 1e-13)")
print(f"P1 Strang gamma+delta = {B['P1']['strang_gamma_plus_delta']:.6f} (exact 1/24)")
print(f"P2 0 in hull: forward b -> {B['P2']['forward_b_feasible']}, signed b -> {B['P2']['signed_b_feasible']}")
print(f"P3 local slope, convex Strang mixture = {B['P3']['slope_positive_mixture']:.2f}   (paper: 2.96)")
print(f"P3 local slope, Yoshida = {B['P3']['slope_yoshida']:.2f}; backward heat factor min entry "
      f"{B['P3']['yoshida_backward_heat_min_entry']:.2e}")
print(f"P4 local slope, positive Euler mixture = {B['P4']['local_slope_positive_mixture']:.2f}   (paper: 2.02)")
print(f"P4 local slope, Richardson mixture = {B['P4']['local_slope_richardson']:.2f}   (paper: 3.01)")
for p in range(1, 5):
    q = B["P5"][f"p{p}"]
    print(f"P5 p={p}: errors {', '.join(f'{e:.2e}' for e in q['err'])} at n={q['n']}; "
          f"last-pair order {q['slope_last_pair']:.2f}; min weight {q['min_weight']:.3f}")
print(f"P6 det H^(4) = {B['P6'][4]['det']}   (paper: 12 = prod k!); pairwise formula gives "
      f"{B['P6'][4]['pairwise_formula']}   (paper: 24)")
print(f"P7 non-positive-definite Hankel matrices: {B['P7']['hankel_not_pd_count']} of "
      f"{B['P7']['points_tested']} points")
gates["paper_slopes_rounded"] = (round(B["P3"]["slope_positive_mixture"], 2) == 2.96
                                 and round(B["P4"]["local_slope_positive_mixture"], 2) == 2.02
                                 and round(B["P4"]["local_slope_richardson"], 2) == 3.01)
for k, v in gates.items():
    print(f"[{'PASS' if v else 'FAIL'}] {k}")
all_passed = bool(all(gates.values()))
print(f"runtime {time.time() - T0:.1f} s")
print(f"all checks passed: {all_passed}")
sys.exit(0 if all_passed else 1)
