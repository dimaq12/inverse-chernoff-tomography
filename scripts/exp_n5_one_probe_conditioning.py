#!/usr/bin/env python3
"""Experiment N5: conditioning of identification from one trajectory (one test function).

Reproduces Experiment N5 of the paper "Identification of differential operators from Chernoff approximations:
stability, numbers of test functions and the Duhamel bias": the observation
"Singular-value scaling and a delta^3 saturation law" after the theorem "Short-window
conditioning upper bounds", and the rank statement "generator data rank 4, trajectory rank 6"
(Experiment N5, part C1).

Setting. Spectral collocation on T^1 (N = 40 grid points), L(theta) = a d^2 + b d + c with
coefficients expanded in Fourier modes 0..M (p = 3(2M+1) real parameters); one test function
u = cos x.  Data: trajectory y(t) = e^{tL}u on the window [0, delta], time-mean L^2 norm (Gauss-
Legendre).  Jacobian column for the parameter direction G: d/de e^{t(L+eG)}u at e = 0 (exact
Frechet derivative of the matrix exponential).
  C1  six-parameter family: generator-data rank 4, trajectory rank 6.
  C2  moment ranks r_j = rank[c_1; ...; c_j] of the first variations c_k(G) = sum L^i G L^{k-1-i} u.
      Prediction: exactly r_j - r_{j-1} singular values of the window Jacobian scale like delta^j.
  C3  short-window exponents: fitted slopes of log sigma_i against log delta, compared with C2.
  C4  conditioning bound: for a direction v with c_1(Gv) = ... = c_m(Gv) = 0 the measured
      sensitivity ||J v(t)|| is below |t|^{m+1} R^m/m! e^{|t|R} ||Gv|| ||u||, R = ||L|| + ||Gv||.
  C5  decay of sigma_min/sigma_max with the number of parameters p at fixed delta.
Prints the key numbers next to the values reported in the paper, PASS/FAIL lines, and exits with
status 0 iff all checks pass.

Usage:  python3 exp_n5_one_probe_conditioning.py        (a few seconds)
"""
import os
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ.setdefault(_v, "1")
import math
import sys
import time

import numpy as np
from scipy.linalg import expm_frechet

T0 = time.time()
N = 40
x = 2 * np.pi * np.arange(N) / N
kk = np.fft.fftfreq(N) * N
Fm = np.exp(-1j * np.outer(kk, x))
D = np.real(np.linalg.solve(Fm, np.diag(1j * kk) @ Fm))
D2 = D @ D
u = np.cos(x)
NU = np.linalg.norm(u)
DELTAS = np.geomspace(2e-3, 0.3, 12)
NT = 10
GL_X, GL_W = np.polynomial.legendre.leggauss(NT)


def basis(M):
    fs = [np.ones(N)]
    for j in range(1, M + 1):
        fs += [np.cos(j * x), np.sin(j * x)]
    return fs


def family(M):
    """Generators G_j for the p = 3(2M+1) parameters (a-modes, b-modes, c-modes)."""
    fs = basis(M)
    return [np.diag(f) @ D2 for f in fs] + [np.diag(f) @ D for f in fs] + [np.diag(f) for f in fs]


L0 = (np.diag(0.5 + 0.2 * np.cos(x)) @ D2 + np.diag(0.1 + 0.3 * np.sin(x)) @ D
      + np.diag(-0.2 + 0.1 * np.cos(x)))


def window_jac(L, Gs, delta):
    """Rows: sqrt(w_i / 2) * d/de e^{t_i(L+eG)}u, t_i Gauss nodes on [0, delta] (time-mean L^2)."""
    ts = delta * (GL_X + 1) / 2
    blocks = []
    for t, w in zip(ts, GL_W):
        cols = [expm_frechet(t * L, t * G, compute_expm=False) @ u for G in Gs]
        blocks.append(math.sqrt(w / 2) * np.stack(cols, 1))
    return np.vstack(blocks)


def moment_variations(L, Gs, jmax):
    """c_k(G) for k = 1..jmax via c_{k+1} = L c_k + G L^k u; returns list of N x p matrices."""
    p = len(Gs)
    c = np.zeros((N, p))
    Lk = u.copy()
    out = []
    for _ in range(jmax):
        c = L @ c + np.stack([G @ Lk for G in Gs], 1)
        Lk = L @ Lk
        out.append(c.copy())
    return out


def ranks(cs, tol=1e-9):
    rs = []
    for j in range(1, len(cs) + 1):
        A = np.vstack([cj / np.linalg.norm(cj) for cj in cs[:j]])
        s = np.linalg.svd(A, compute_uv=False)
        rs.append(int((s > tol * s[0]).sum()))
    return rs


def run_M(M):
    Gs = family(M)
    p = len(Gs)
    cs = moment_variations(L0, Gs, 8)
    rs = ranks(cs)
    pred = []
    prev = 0
    for j, r in enumerate(rs, 1):
        pred += [j] * (r - prev)
        prev = r
    sv = np.array([np.linalg.svd(window_jac(L0, Gs, d), compute_uv=False) for d in DELTAS])
    # slopes on the three smallest windows, only where sigma_i is above the round-off floor
    lo = slice(0, 3)
    slopes = []
    for i in range(p):
        y = sv[lo, i]
        if np.all(y > 1e-12 * sv[lo, 0]):
            slopes.append(float(np.polyfit(np.log(DELTAS[lo]), np.log(y), 1)[0]))
        else:
            slopes.append(None)
    return {"M": M, "p": p, "moment_ranks": rs, "predicted_exponents": pred,
            "fitted_slopes": slopes, "sigma": sv.tolist()}


def kernel_direction_check():
    """C4: a direction annihilating c_1..c_m (M = 3 family: r_1 = 9, r_2 = 20 < p = 21)."""
    Gs = family(3)
    cs = moment_variations(L0, Gs, 3)
    res = []
    for m in (1, 2):
        A = np.vstack(cs[:m])
        _, s, Vt = np.linalg.svd(A)
        v = Vt[-1]
        resid = float(np.linalg.norm(A @ v) / s[0])
        Gv = sum(vi * G for vi, G in zip(v, Gs))
        R = np.linalg.norm(L0, 2) + np.linalg.norm(Gv, 2)
        for t in (1e-3, 1e-2):
            meas = float(np.linalg.norm(expm_frechet(t * L0, t * Gv, compute_expm=False) @ u))
            bound = (t ** (m + 1) * R ** m / math.factorial(m) * math.exp(t * R)
                     * np.linalg.norm(Gv, 2) * NU)
            res.append({"m": m, "t": t, "kernel_residual": resid, "measured": meas,
                        "bound": float(bound)})
    return res


def six_parameter_ranks():
    """C1: six-parameter family (a0, a1 cos, b0, b1 sin, c0, c1 cos) of Experiment N1, one test function."""
    Gs = [D2, np.diag(np.cos(x)) @ D2, D, np.diag(np.sin(x)) @ D, np.eye(N), np.diag(np.cos(x))]
    gen = np.stack([G @ u for G in Gs], 1)
    sg = np.linalg.svd(gen, compute_uv=False)
    st = np.linalg.svd(window_jac(L0, Gs, 0.2), compute_uv=False)
    return {"generator_rank": int((sg > 1e-9 * sg[0]).sum()),
            "trajectory_rank": int((st > 1e-9 * st[0]).sum()),
            "trajectory_sv": st.tolist()}


if __name__ == "__main__":
    MS = [0, 1, 2, 3, 4, 5, 6]
    runs = [run_M(M) for M in MS]
    c1 = six_parameter_ranks()
    c4 = kernel_direction_check()
    checks = {}
    checks["C1_generator_rank_4"] = c1["generator_rank"] == 4
    checks["C1_trajectory_rank_6"] = c1["trajectory_rank"] == 6
    match = []
    for r in runs:
        fitted = [s for s in r["fitted_slopes"] if s is not None]
        pred = sorted(r["predicted_exponents"])[:len(fitted)]
        ok = len(r["predicted_exponents"]) == r["p"] and all(
            abs(f - q) < 0.15 for f, q in zip(sorted(fitted), pred))
        match.append({"M": r["M"], "p": r["p"], "n_fitted": len(fitted),
                      "fitted_sorted": [round(f, 3) for f in sorted(fitted)],
                      "predicted": sorted(r["predicted_exponents"]), "match": ok})
        checks[f"C3_exponents_match_moment_ranks_M{r['M']}"] = ok
    checks["C4_bound_holds"] = all(e["measured"] <= e["bound"] for e in c4)
    checks["C4_kernel_exact"] = all(e["kernel_residual"] < 1e-10 for e in c4)
    c4_orders = {}
    for m in (1, 2):
        a, b = [e["measured"] for e in c4 if e["m"] == m]
        c4_orders[m] = math.log10(b / a)
    checks["C4_measured_order_is_m_plus_1"] = all(abs(v - (m + 1)) < 0.1
                                                  for m, v in c4_orders.items())
    c5 = {}
    for di in (5, 11):
        ps = np.array([r["p"] for r in runs], float)
        smin = np.array([r["sigma"][di][-1] / r["sigma"][di][0] for r in runs])
        lin = np.polyfit(ps, np.log(smin), 1)
        c5[f"delta={DELTAS[di]:.4g}"] = {"p": ps.tolist(), "sigma_min_rel": smin.tolist(),
                                         "fit_linear_slope": float(lin[0])}
    checks["C5_sigma_min_decreasing_in_p"] = all(
        np.all(np.diff(v["sigma_min_rel"]) < 0) for v in c5.values())

    print(f"Experiment N5 (inverse Chernoff identification): grid N = {N}, test function u = cos x")
    print(f"  C1 generator-data rank {c1['generator_rank']} (paper 4), trajectory rank on [0, 0.2]"
          f" {c1['trajectory_rank']} (paper 6)")
    print("  C2/C3  M  p  moment ranks r_1..r_8 / predicted exponents / fitted slopes (sorted)")
    for r, mt in zip(runs, match):
        print(f"     M={r['M']} p={r['p']:2d}  r={r['moment_ranks']}")
        print(f"          predicted {mt['predicted']}")
        print(f"          fitted    {mt['fitted_sorted']}")
    m3 = match[3]
    counts = {e: sum(1 for q in m3["predicted"] if q == e) for e in (1, 2, 3)}
    print(f"  M = 3: {counts[1]} slopes ~1, {counts[2]} slopes ~2, {counts[3]} slope ~3 (paper: nine, eleven, one)")
    smallest = [mt["fitted_sorted"][-1] for mt in match if mt["M"] >= 3]
    print(f"  smallest singular value exponent for M >= 3: {min(smallest):.3f} .. {max(smallest):.3f}"
          f" (paper 2.996 .. 2.999)")
    k = "delta=0.01951"
    sr = c5[k]["sigma_min_rel"]
    print(f"  sigma_min/sigma_max at delta = 0.0195: p=3 {sr[0]:.1e} (paper 1.6e-3), p=39 {sr[-1]:.1e} (paper 7.0e-8)")
    for kk_, v in c5.items():
        print(f"  C5 {kk_}: " + ", ".join(f"p={int(p)}: {s:.2e}" for p, s in zip(v["p"], v["sigma_min_rel"]))
              + f"; log-linear slope {v['fit_linear_slope']:.3f} per parameter")
    print(f"  C4 measured order in t along exact null vectors: m=1 {c4_orders[1]:.3f} (paper 1.996),"
          f" m=2 {c4_orders[2]:.3f} (paper 2.996)")
    print("  C4 bound: " + "; ".join(
        f"m={e['m']}, t={e['t']:g}: {e['measured']:.2e} <= {e['bound']:.2e}" for e in c4))
    print()
    for kk_, v in checks.items():
        print(f"[{'PASS' if v else 'FAIL'}] {kk_}")
    ok = all(bool(v) for v in checks.values())
    print(f"runtime {time.time() - T0:.1f} s")
    print(f"all checks passed: {ok}")
    sys.exit(0 if ok else 1)
