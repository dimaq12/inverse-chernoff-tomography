#!/usr/bin/env python3
r"""Experiment N10: zeros of the Duhamel coefficient B, single-time aliasing, and the
unbounded-power example.

Paper: "Identification of differential operators from Chernoff approximations:
stability, numbers of test functions and the Duhamel bias",
appendix "Numerical experiments", row N10 ("zeros of B, aliasing, strip criterion, two-time
separation, the l^2 example, 18 checks"), and the numerical observation before the subsection
"The uniform power bound is necessary". The paper reports these checks qualitatively.

(1) B = t int_0^t e^{(t-s)L} E e^{sL} ds for diagonalizable L = P diag(d) P^{-1} (Gauss-Legendre
    quadrature with expm, independently of the closed form):
    - entries in the eigenbasis equal t E'_{ij} phi_t(d_i, d_j), E' = P^{-1} E P;
    - E' supported on aliased pairs (d_i - d_j in (2 pi i/t) Z \ {0}) gives B = 0 to machine
      precision; an entry off the aliased pairs gives B != 0;
    - the t = pi example L = diag(i, -i) (quaternion unit) with off-diagonal E gives B = 0.
(2) Aliasing: e^{tL1} = e^{tL2} for eigenvalue shifts in (2 pi i/t) Z and for L + (2 pi i/t) I;
    in the strip |Im lambda| < pi/t the principal logarithm recovers L from e^{tL}; a second time
    t' with t/t' irrational separates aliased generators.
(3) Three-cycle example on l^2 (coordinates 0, 1, m(tau) = ceil(1/tau) + 2):
    F(tau)^3 = I exactly (rational arithmetic), ||F(tau)|| >= 3/tau^2, tangency defect
    <= tau^2 ||v|| on finitely supported v, orbit bound, F(t/n)^n = I for 3 | n, and
    F(t/n)^n e0 -> e0 (exact rational arithmetic).

Prints a summary of measured quantities and 18 PASS/FAIL lines.
Usage: python3 exp_n10_aliasing_zeros.py   (a few seconds).
"""
import math
import os
import sys
import time
from fractions import Fraction

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")

import numpy as np
from scipy.linalg import expm, logm

T0 = time.time()
rng = np.random.default_rng(122)
checks = {}
info = {}


def bias_quad(L, E, t, m=96):
    x, w = np.polynomial.legendre.leggauss(m)
    s = 0.5 * t * (x + 1.0)
    acc = np.zeros_like(E, dtype=complex)
    for si, wi in zip(s, w):
        acc += wi * expm((t - si) * L) @ E @ expm(si * L)
    return t * 0.5 * t * acc


def phi(t, a, b):
    if a == b:
        return t * np.exp(t * a)
    return (np.exp(t * a) - np.exp(t * b)) / (a - b)


def rand_c(*shape):
    return rng.standard_normal(shape) + 1j * rng.standard_normal(shape)


# ---------------------------------------------------------------- (1) zeros of B
t = 1.0
w = 2 * np.pi / t
d = np.array([0.3 + 0.2j, 0.3 + 0.2j + 1j * w, -0.5 + 0.1j, -0.5 + 0.1j - 2j * w, 0.7 - 0.4j, 0.7 - 0.4j])
nd = len(d)
aliased = np.zeros((nd, nd), dtype=bool)
for i in range(nd):
    for j in range(nd):
        diff = (d[i] - d[j]) / (1j * w)
        k = np.round(diff.real)
        aliased[i, j] = (abs(d[i] - d[j]) > 1e-12) and abs(diff - k) < 1e-12 and k != 0
info["aliased_pairs"] = [[int(i), int(j)] for i, j in zip(*np.nonzero(aliased))]

closed_form_err = 0.0
zero_cases = []
nonzero_cases = []
for trial in range(6):
    P = rand_c(nd, nd)
    Pinv = np.linalg.inv(P)
    L = P @ np.diag(d) @ Pinv
    # closed form check on a random E
    Ep = rand_c(nd, nd)
    E = P @ Ep @ Pinv
    B = bias_quad(L, E, t)
    Beig = Pinv @ B @ P
    Bcf = np.array([[t * Ep[i, j] * phi(t, d[i], d[j]) for j in range(nd)] for i in range(nd)])
    closed_form_err = max(closed_form_err, np.abs(Beig - Bcf).max() / np.abs(Bcf).max())
    # E' supported on aliased pairs -> B = 0
    Ez = np.where(aliased, rand_c(nd, nd), 0)
    Bz = bias_quad(L, P @ Ez @ Pinv, t)
    zero_cases.append(np.linalg.norm(Bz) / (np.linalg.norm(P @ Ez @ Pinv) * t * t))
    # a single non-aliased entry -> B != 0, with the predicted size
    i, j = rng.integers(nd), rng.integers(nd)
    while aliased[i, j]:
        i, j = rng.integers(nd), rng.integers(nd)
    En = np.zeros((nd, nd), dtype=complex)
    En[i, j] = 1.0
    En = En + Ez
    Bn = Pinv @ bias_quad(L, P @ En @ Pinv, t) @ P
    nonzero_cases.append(abs(Bn[i, j]) / abs(t * phi(t, d[i], d[j])))
info["closed_form_rel_err"] = float(closed_form_err)
info["aliased_E_rel_B_max"] = float(max(zero_cases))
info["nonaliased_entry_ratio"] = [float(r) for r in nonzero_cases]
checks["B_closed_form_eigenbasis"] = closed_form_err < 1e-10
checks["B_zero_for_aliased_support"] = max(zero_cases) < 1e-11
checks["B_nonzero_off_aliased_support"] = all(abs(r - 1) < 1e-8 for r in nonzero_cases)

# no aliasing (spectrum in the strip): random E gives B != 0, min over trials
strip_min = np.inf
for trial in range(20):
    ds = rand_c(4) * 0.8
    ds = ds.real + 1j * np.clip(ds.imag, -0.99 * np.pi / t, 0.99 * np.pi / t)
    P = rand_c(4, 4)
    Pinv = np.linalg.inv(P)
    E = rand_c(4, 4)
    B = bias_quad(P @ np.diag(ds) @ Pinv, E, t)
    strip_min = min(strip_min, np.linalg.norm(B) / np.linalg.norm(E))
info["strip_min_relB"] = float(strip_min)
checks["B_nonzero_in_strip"] = strip_min > 1e-3

# quaternion unit at t = pi
Lq = np.diag([1j, -1j])
Eq = np.array([[0, 1.3 - 0.2j], [0.7 + 0.5j, 0]])
Bq = bias_quad(Lq, Eq, np.pi)
info["quaternion_B_pi"] = float(np.linalg.norm(Bq))
checks["quaternion_B_pi_zero"] = np.linalg.norm(Bq) < 1e-11
Bq2 = bias_quad(Lq, Eq, 2.0)
checks["quaternion_B_t2_nonzero"] = np.linalg.norm(Bq2) > 1e-2
# real 2x2 form: L = [[0,-1],[1,0]] (eigenvalues +-i), E anticommuting with L
Lr = np.array([[0.0, -1.0], [1.0, 0.0]])
Er = np.array([[1.0, 0.0], [0.0, -1.0]])
checks["quaternion_real_form_B_pi_zero"] = np.linalg.norm(bias_quad(Lr, Er, np.pi)) < 1e-11

# ---------------------------------------------------------------- (2) aliasing
alias_err = 0.0
strip_rec_err = 0.0
two_time_sep = np.inf
for trial in range(10):
    n = 5
    P = rand_c(n, n)
    Pinv = np.linalg.inv(P)
    a = rng.standard_normal(n) * 0.5 + 1j * rng.uniform(-0.95, 0.95, n) * np.pi / t
    ks = rng.integers(-2, 3, n)
    ks[0] = 1 if ks[0] == 0 else ks[0]
    b = a + 1j * w * ks
    L1 = P @ np.diag(a) @ Pinv
    L2 = P @ np.diag(b) @ Pinv
    G1, G2 = expm(t * L1), expm(t * L2)
    alias_err = max(alias_err, np.linalg.norm(G1 - G2) / np.linalg.norm(G1))
    L3 = L1 + 1j * w * np.eye(n)
    alias_err = max(alias_err, np.linalg.norm(expm(t * L3) - G1) / np.linalg.norm(G1))
    # strip: principal log recovers L1
    Lrec = logm(G1) / t
    strip_rec_err = max(strip_rec_err, np.linalg.norm(Lrec - L1) / np.linalg.norm(L1))
    # second time with irrational ratio separates L1 and L2
    tp = t * math.sqrt(2)
    two_time_sep = min(two_time_sep, np.linalg.norm(expm(tp * L1) - expm(tp * L2)) / np.linalg.norm(expm(tp * L1)))
    # permuted eigenbasis: Q = P Pi, b' = Pi^T b ; exp equal and intertwiner R = Q^{-1} P = Pi^T
perm = rng.permutation(5)
Pi = np.eye(5)[:, perm]
Q = P @ Pi
bq = b[perm]
alias_perm = np.linalg.norm(expm(t * Q @ np.diag(bq) @ np.linalg.inv(Q)) - G1) / np.linalg.norm(G1)
info["alias_rel_err"] = float(max(alias_err, alias_perm))
info["strip_log_recovery_rel_err"] = float(strip_rec_err)
info["two_time_min_separation"] = float(two_time_sep)
checks["aliasing_same_snapshot"] = max(alias_err, alias_perm) < 1e-10
checks["strip_principal_log_recovers_L"] = strip_rec_err < 1e-8
checks["two_times_separate"] = two_time_sep > 1e-3

# scalar strip injectivity & two-time lemma on a grid
zs = rng.standard_normal(2000) + 1j * rng.uniform(-0.999, 0.999, 2000) * np.pi / t
ez = np.exp(t * zs)
checks["strip_injective_scalar"] = np.allclose(np.log(ez) / t, zs, atol=1e-12)

# ---------------------------------------------------------------- (3) three-cycle example


def idx(tau):
    return math.ceil(1 / tau) + 2


def F_block(tau):
    """Action of F(tau) on the invariant coordinates (0, 1, m): exact Fractions."""
    return [[Fraction(1), 0, 0], [tau, Fraction(1), Fraction(-3) / tau ** 2], [0, tau ** 2, Fraction(-2)]]


def matmul3(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]


def matvec3(A, v):
    return [sum(A[i][k] * v[k] for k in range(3)) for i in range(3)]


cube_ok = True
for q in [Fraction(1, 2), Fraction(1, 7), Fraction(3, 100), Fraction(1, 1000)]:
    A = F_block(q)
    A3 = matmul3(A, matmul3(A, A))
    cube_ok &= A3 == [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
checks["three_cycle_cube_identity_exact"] = bool(cube_ok)


def F_full(tau, N):
    m = idx(tau)
    assert m < N
    F = np.eye(N)
    F[1, 0] += tau
    F[1, m] += -3 / tau ** 2
    F[m, 1] += tau ** 2
    F[m, m] += -3
    return F


norm_rows = []
growth_ok = True
for tau in [0.5, 0.2, 0.1, 0.05, 0.02]:
    N = idx(tau) + 5
    nF = np.linalg.norm(F_full(tau, N), 2)
    norm_rows.append([tau, float(nF), 3 / tau ** 2])
    growth_ok &= nF >= 3 / tau ** 2 * (1 - 1e-12)
info["norm_F_vs_3_over_tau2"] = norm_rows
checks["no_uniform_power_bound"] = bool(growth_ok)

# tangency on finitely supported vectors, orbit bound
K = 10
tang_ok = True
orbit_ok = True
for trial in range(20):
    for tau in [0.08, 0.05, 0.02, 0.01]:
        N = idx(tau) + 5
        v = np.zeros(N)
        v[:K] = rng.standard_normal(K)
        F = F_full(tau, N)
        Lv = np.zeros(N)
        Lv[1] = v[0]
        defect = F @ v - v - tau * Lv
        tang_ok &= np.linalg.norm(defect) <= tau ** 2 * np.linalg.norm(v) * (1 + 1e-12) + 1e-15
        orbit_ok &= np.linalg.norm(F @ Lv - Lv) <= tau * np.linalg.norm(v) + 1e-15
checks["tangency_O_tau2_on_core"] = bool(tang_ok)
checks["orbit_bound"] = bool(orbit_ok)

# exact Chernoff data: F(t/n)^n = I for 3 | n, and F(t/n)^n e0 -> e0 along all n
data_ok = True
lim_rows = []
for n in [3, 6, 30, 99, 300]:
    tau = Fraction(1, n)
    A = F_block(tau)
    An = [[Fraction(int(i == j)) for j in range(3)] for i in range(3)]
    for _ in range(n):
        An = matmul3(A, An)
    data_ok &= An == [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
checks["chernoff_data_identity_3n_exact"] = bool(data_ok)
for n in [10, 31, 101, 302, 1000, 3001]:
    tau = Fraction(1, n)
    A = F_block(tau)
    v = [Fraction(1), Fraction(0), Fraction(0)]
    for _ in range(n % 3):
        v = matvec3(A, v)
    err = math.sqrt(float((v[0] - 1) ** 2 + v[1] ** 2 + v[2] ** 2))
    lim_rows.append([n, err, float(2 * tau + tau ** 3)])
info["limit_e0_rows"] = lim_rows
checks["chernoff_limit_e0"] = all(r[1] <= r[2] + 1e-15 for r in lim_rows) and lim_rows[-1][1] < 1e-3

runtime = time.time() - T0
checks["runtime_lt_45s"] = runtime < 45
print(f"eigenbasis closed form B_ij = t E'_ij phi_t(d_i,d_j): max rel. error {info['closed_form_rel_err']:.2e}")
print(f"E' supported on aliased pairs {info['aliased_pairs']}: max ||B||/(t^2||E||) = {info['aliased_E_rel_B_max']:.2e}")
print(f"spectrum in the strip |Im| < pi/t: min ||B||/||E|| over 20 cases = {info['strip_min_relB']:.3e}")
print(f"quaternion unit diag(i,-i), off-diagonal E, t = pi: ||B|| = {info['quaternion_B_pi']:.2e}")
print(f"aliased generators share e^(tL) to {info['alias_rel_err']:.2e}; principal log recovers strip "
      f"generators to {info['strip_log_recovery_rel_err']:.2e}; at t' = sqrt(2) t the minimal relative "
      f"gap is {info['two_time_min_separation']:.3f}")
print("three-cycle example, ||F(tau)|| vs 3/tau^2: "
      + ", ".join(f"tau={r[0]}: {r[1]:.4g} >= {r[2]:.4g}" for r in info["norm_F_vs_3_over_tau2"]))
print("F(t/n)^n e0 - e0 (exact): "
      + ", ".join(f"n={r[0]}: {r[1]:.2e}" for r in info["limit_e0_rows"]))
all_passed = True
for k, v in checks.items():
    all_passed &= bool(v)
    print(f"[{'PASS' if v else 'FAIL'}] {k}")
print(f"number of checks: {len(checks)}   (paper: 18)")
print(f"runtime {runtime:.2f} s")
print(f"all checks passed: {all_passed}")
sys.exit(0 if all_passed else 1)
