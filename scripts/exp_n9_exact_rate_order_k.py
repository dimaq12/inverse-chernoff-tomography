#!/usr/bin/env python3
"""Experiment N9: exact leading term of Chernoff powers of tangency order k.

Paper: "Identification of differential operators from Chernoff approximations:
stability, numbers of test functions and the Duhamel bias",
appendix "Numerical experiments", row N9 ("order-k expansion, exact rate, order-k Richardson,
quaternion example, 20 checks"), and the numerical observation after the quaternion example
(the order-k Duhamel expansion, the exact constant ||B_k||, O(n^{-k-1}) after order-k Richardson
extrapolation, superconvergence at t = pi).

Model: F(tau) = expm(tau L) + tau^{k+1} E with bounded, non-commuting random L, E (4x4, t = 0.7).
Checks: (1) n^k ||F(t/n)^n - e^{tL}|| -> ||B_k||, B_k = t^k int_0^t e^{(t-s)L} E e^{sL} ds
(Gauss-Legendre quadrature); (2) ||P_n - S - n^{-k} B_k|| n^{k+1} bounded; (3) observed order
log2 ratio -> k; (4) Richardson (2^k P_2n - P_n)/(2^k-1) has order k+1; (5) small t:
||B_k/t^{k+1} - E|| = O(t); (6) quaternion example L = i, E = j (as 2x2 complex matrices):
B_k(pi) = 0 and the error at t = pi is O(n^{-k-1}), while B_k(0.5) != 0.
The paper reports these checks qualitatively (no specific numbers).

Prints ||B_k||, scaled errors, observed orders and 20 PASS/FAIL lines.
Usage: python3 exp_n9_exact_rate_order_k.py   (under a second).
"""
import sys
import time

import numpy as np
from scipy.linalg import expm

T0 = time.time()
rng = np.random.default_rng(120)


def gauss_legendre_B(L, E, t, k, m=64):
    x, w = np.polynomial.legendre.leggauss(m)
    s = 0.5 * t * (x + 1.0)
    acc = np.zeros_like(E)
    for si, wi in zip(s, w):
        acc += wi * expm((t - si) * L) @ E @ expm(si * L)
    return t ** k * 0.5 * t * acc


def power(F, n):
    return np.linalg.matrix_power(F, n)


def run_case(L, E, t, k, ns):
    S = expm(t * L)
    B = gauss_legendre_B(L, E, t, k)
    rows = []
    for n in ns:
        tau = t / n
        F = expm(tau * L) + tau ** (k + 1) * E
        P = power(F, n)
        err = np.linalg.norm(P - S, 2)
        rem = np.linalg.norm(P - S - B / n ** k, 2)
        rows.append(dict(n=n, scaled_err=n ** k * err, rem_scaled=rem * n ** (k + 1), P=P))
    normB = np.linalg.norm(B, 2)
    # observed order from two-resolution defects
    Pd = {r["n"]: r["P"] for r in rows}
    n0 = ns[-3]
    ratio = np.linalg.norm(Pd[n0] - Pd[2 * n0], 2) / np.linalg.norm(Pd[2 * n0] - Pd[4 * n0], 2)
    # Richardson
    rich = []
    for n in ns[:-1]:
        if 2 * n in Pd:
            R = (2 ** k * Pd[2 * n] - Pd[n]) / (2 ** k - 1)
            rich.append((n, np.linalg.norm(R - S, 2)))
    rich_order = np.log2(rich[-2][1] / rich[-1][1]) if len(rich) >= 2 else float("nan")
    for r in rows:
        r.pop("P")
    return dict(normB=normB, rows=rows, observed_order=float(np.log2(ratio)),
                richardson_order=float(rich_order), rich=rich)


checks = {}
results = {}
d = 4
L = rng.standard_normal((d, d)) / 2
E = rng.standard_normal((d, d))
assert np.linalg.norm(L @ E - E @ L) > 1e-3
t = 0.7
ns = [16, 32, 64, 128, 256, 512]
for k in (1, 2, 3):
    res = run_case(L, E, t, k, ns)
    results[f"k{k}"] = res
    last = res["rows"][-1]
    checks[f"k{k}_scaled_error_to_normB"] = abs(last["scaled_err"] - res["normB"]) / res["normB"] < 0.02
    checks[f"k{k}_remainder_bounded"] = max(r["rem_scaled"] for r in res["rows"]) < 50 * (1 + res["normB"]) * max(1.0, t) ** (2 * k + 2)
    checks[f"k{k}_observed_order"] = abs(res["observed_order"] - k) < 0.05
    checks[f"k{k}_richardson_order"] = res["richardson_order"] > k + 0.8

# small-t asymptotics B_k / t^{k+1} -> E
small = []
for tt in (0.4, 0.2, 0.1, 0.05):
    B = gauss_legendre_B(L, E, tt, 2)
    small.append((tt, float(np.linalg.norm(B / tt ** 3 - E, 2))))
slopes = [small[i][1] / small[i + 1][1] for i in range(len(small) - 1)]
results["small_t"] = small
checks["small_t_linear_decay"] = all(1.7 < s < 2.3 for s in slopes)

# quaternion example (as complex 2x2): i -> diag(i,-i), j -> [[0,1],[-1,0]]
qi = np.array([[1j, 0], [0, -1j]])
qj = np.array([[0, 1], [-1, 0]], dtype=complex)
quat = {}
for k in (1, 2):
    Bpi = gauss_legendre_B(qi, qj, np.pi, k)
    S = expm(np.pi * qi)
    errs = []
    for n in (32, 64, 128, 256):
        tau = np.pi / n
        F = expm(tau * qi) + tau ** (k + 1) * qj
        errs.append(float(np.linalg.norm(power(F, n) - S, 2)))
    order = float(np.log2(errs[-2] / errs[-1]))
    quat[f"k{k}"] = dict(normB_pi=float(np.linalg.norm(Bpi, 2)), errs=errs, order=order)
    checks[f"quat_k{k}_B_pi_zero"] = np.linalg.norm(Bpi, 2) < 1e-10
    checks[f"quat_k{k}_faster_order"] = order > k + 0.8
    # at small t the rate is exactly k
    t2 = 0.5
    Bs = gauss_legendre_B(qi, qj, t2, k)
    checks[f"quat_k{k}_B_small_t_nonzero"] = np.linalg.norm(Bs, 2) > 1e-3
results["quaternion"] = quat

runtime = time.time() - T0
checks["runtime_lt_45s"] = runtime < 45
for k in (1, 2, 3):
    r = results[f"k{k}"]
    print(f"k={k}: ||B_k|| = {r['normB']:.6g}, n^k*err at n=512: {r['rows'][-1]['scaled_err']:.6g}, "
          f"observed order {r['observed_order']:.4f}, Richardson order {r['richardson_order']:.4f}")
print("small t, ||B_2/t^3 - E||: " + ", ".join(f"t={a}: {b:.4f}" for a, b in small))
for k in (1, 2):
    q = quat[f"k{k}"]
    print(f"quaternion k={k}: ||B_k(pi)|| = {q['normB_pi']:.1e}, errors at n=32..256: "
          f"{', '.join(f'{e:.2e}' for e in q['errs'])}, observed order {q['order']:.3f}")
for k, v in checks.items():
    print(f"[{'PASS' if v else 'FAIL'}] {k}")
all_passed = bool(all(checks.values()))
print(f"number of checks: {len(checks)}   (paper: 20)")
print(f"runtime {runtime:.2f} s")
print(f"all checks passed: {all_passed}")
sys.exit(0 if all_passed else 1)
