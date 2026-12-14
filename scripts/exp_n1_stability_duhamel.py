#!/usr/bin/env python3
"""Experiment N1: stability, inversion, gauge, Duhamel coefficient, alpha-collapse and ranks.

Reproduces Experiment N1 of the paper "Identification of differential operators from Chernoff approximations:
stability, numbers of test functions and the Duhamel bias", namely the numerical
observations cited as Experiment N1, parts V1-V5:
  V1  stability inequality ||L1-L2|| <= ||F1(t/n)^n - F2(t/n)^n||/t + t Q (400 random bounded pairs,
      no violation), empirical order of the estimator (F(t/n)^n - I)/t, single-time aliasing
      (observation after Theorem "stability").
  V2  closed-form inversion (a, b, c) of L = a d^2 + b d + c on T^1 from the test functions 1, cos, sin:
      machine precision from exact generator actions, order 1 from Remizov shift Chernoff data.
  V2b cross-product gauge for two test functions; trajectories separate at order t^2.
  V3  leading 1/n coefficient B of S(T/n)^n versus the Duhamel formula and versus the commuting
      shortcut T^2 e^{TL} E2; bias c1 of the least-squares estimator.
  V4  empirical order alpha_n = log2(||P_n - P_2n|| / ||P_2n - P_4n||) -> 1, one-step tangency slope 3.
  V5  one test function: generator data rank 4, trajectory data rank 6 (six-parameter family).
Setting: 25-point Fourier collocation grid on T^1, a = a0 + a1 cos x, b = b0 + b1 sin x,
c = c0 + c1 cos x.  Prints each key number next to the value reported in the paper, PASS/FAIL lines
for the internal checks, and exits with status 0 iff all checks pass.

Usage:  python3 exp_n1_stability_duhamel.py        (about 1 s)
"""
import os
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ.setdefault(_v, "1")
import sys
import time

import numpy as np
from scipy.linalg import expm
from scipy.optimize import least_squares

T0 = time.time()
res = {"blocks": {}}
gates = {}

# ---------------------------------------------------------------- spectral grid on T^1
N = 25
x = 2 * np.pi * np.arange(N) / N
k = np.fft.fftfreq(N) * N
Fm = np.exp(-1j * np.outer(k, x))            # forward DFT (unnormalised)
D = np.real(np.linalg.solve(Fm, np.diag(1j * k) @ Fm))
D2, D4 = D @ D, D @ D @ D @ D
I = np.eye(N)


def evalmat(y):
    """Row i evaluates the trigonometric interpolant at the point y[i]."""
    return np.real(np.exp(1j * np.outer(y, k)) @ Fm) / N


def coeffs(th):
    a0, a1, b0, b1, c0, c1 = th
    return a0 + a1 * np.cos(x), b0 + b1 * np.sin(x), c0 + c1 * np.cos(x)


def Lmat(a, b, c):
    return np.diag(a) @ D2 + np.diag(b) @ D + np.diag(c)


def Mmat(a, b):
    return np.diag(a ** 2) @ D4 / 3 + np.diag(b ** 2) @ D2


def Smat(a, b, c, tau):
    """Remizov shift Chernoff function:
    S f(x) = 1/4 f(x+2sqrt(a tau)) + 1/4 f(x-2sqrt(a tau)) + 1/2 f(x+2 b tau) + tau c f(x)."""
    h = 2 * np.sqrt(a * tau)
    return (0.25 * evalmat(x + h) + 0.25 * evalmat(x - h) + 0.5 * evalmat(x + 2 * b * tau)
            + tau * np.diag(c))


probes = np.stack([np.ones(N), np.cos(x), np.sin(x)])
TH = np.array([0.5, 0.2, 0.1, 0.3, -0.2, 0.1])
a, b, c = coeffs(TH)
L = Lmat(a, b, c)
M = Mmat(a, b)
E2 = M - L @ L / 2
Tf = 0.2

# tangency sanity: ||S(tau) - I - tau L - tau^2 M|| u = O(tau^3)
tang = []
for tau in [1e-3, 5e-4, 2.5e-4]:
    r = (Smat(a, b, c, tau) - I - tau * L - tau ** 2 * M) @ probes.T
    tang.append(float(np.linalg.norm(r)))
tang_order = float(np.log2(tang[0] / tang[1])), float(np.log2(tang[1] / tang[2]))
res["tangency"] = {"remainders": tang, "observed_orders": tang_order}
gates["tangency_order_3"] = abs(tang_order[1] - 3) < 0.3

# ---------------------------------------------------------------- V1 bounded case
rng = np.random.default_rng(112)
d = 6
viol, checks, est_err = 0, 0, []
for trial in range(20):
    L1 = rng.standard_normal((d, d)) / np.sqrt(d)
    L2 = L1 + 0.1 * rng.standard_normal((d, d)) / np.sqrt(d)
    M1 = rng.standard_normal((d, d)) / np.sqrt(d)
    M2 = rng.standard_normal((d, d)) / np.sqrt(d)
    C = max(np.linalg.norm(M1, 2), np.linalg.norm(M2, 2))
    for t in [0.4, 0.2, 0.1, 0.05]:
        for n in [1, 2, 5, 20, 100]:
            tau = t / n
            F1 = np.eye(d) + tau * L1 + tau ** 2 * M1
            F2 = np.eye(d) + tau * L2 + tau ** 2 * M2
            pw1 = [np.linalg.matrix_power(F1, j) for j in range(n + 1)]
            pw2 = [np.linalg.matrix_power(F2, j) for j in range(n + 1)]
            Mb = max(max(np.linalg.norm(p, 2) for p in pw1[:n]),
                     max(np.linalg.norm(p, 2) for p in pw2[:n]))
            n1, n2 = np.linalg.norm(L1, 2), np.linalg.norm(L2, 2)
            Q = Mb * (n1 + C * tau) ** 2 / 2 + Mb * (n2 + C * tau) ** 2 / 2 + 2 * C / n
            lhs = np.linalg.norm(L1 - L2, 2)
            rhs = np.linalg.norm(pw1[n] - pw2[n], 2) / t + t * Q
            checks += 1
            viol += int(lhs > rhs * (1 + 1e-12))
            if trial == 0 and n == 100:
                est_err.append((t, float(np.linalg.norm((pw1[n] - np.eye(d)) / t - L1, 2))))
rate = [float(np.log2(est_err[i][1] / est_err[i + 1][1])) for i in range(len(est_err) - 1)]
alias = max(abs(np.exp(2j * np.pi / n) ** n - 1) for n in range(1, 200))
res["blocks"]["V1"] = {"stability_checks": checks, "violations": viol,
                       "estimator_error_vs_t": est_err, "estimator_rate": rate,
                       "aliasing_max_defect": float(alias)}
gates["V1_no_violation"] = viol == 0
gates["V1_rate_1"] = abs(rate[-1] - 1) < 0.15
gates["V1_aliasing"] = alias < 1e-10

# ---------------------------------------------------------------- V2 reconstruction from data
Lp = probes @ L.T            # exact generator action, rows = probes
cx, sx = np.cos(x), np.sin(x)


def invert(g):
    g1, g2, g3 = g
    return g1 - g2 * cx - g3 * sx, g3 * cx - g2 * sx, g1


ra, rb, rc = invert(Lp)
exact_inv_err = float(max(np.abs(ra - a).max(), np.abs(rb - b).max(), np.abs(rc - c).max()))
rec = []
for t in [4e-3, 2e-3, 1e-3, 5e-4]:
    n = 4096
    V = probes @ np.linalg.matrix_power(Smat(a, b, c, t / n), n).T
    ga = (V - probes) / t
    ea, eb, ec = invert(ga)
    rec.append((t, float(max(np.abs(ea - a).max(), np.abs(eb - b).max(), np.abs(ec - c).max()))))
rrate = [float(np.log2(rec[i][1] / rec[i + 1][1])) for i in range(len(rec) - 1)]
res["blocks"]["V2"] = {"exact_inversion_error": exact_inv_err, "reconstruction_error_vs_t": rec,
                       "observed_rate": rrate}
gates["V2_exact_inversion"] = exact_inv_err < 1e-9
gates["V2_rate_1"] = abs(rrate[-1] - 1) < 0.2

# ---------------------------------------------------------------- V2b gauge for two probes
Jc = np.stack([-cx, -sx, cx], 1)      # jets (u'', u', u) of cos
Js = np.stack([-sx, cx, sx], 1)
w = np.cross(Jc, Js)                  # = (-1, 0, -1) at every x
eps = 0.05
a2, b2, c2 = a + eps * w[:, 0], b + eps * w[:, 1], c + eps * w[:, 2]
L2m = Lmat(a2, b2, c2)
gen_diff = [float(np.abs((L2m - L) @ probes[m]).max()) for m in range(3)]
traj = []
for t in [0.04, 0.02, 0.01]:
    traj.append((t, float(np.abs(expm(t * L2m) @ cx - expm(t * L) @ cx).max())))
trate = [float(np.log2(traj[i][1] / traj[i + 1][1])) for i in range(len(traj) - 1)]
res["blocks"]["V2b"] = {"gauge_field_w": w[0].tolist(), "generator_diff_per_probe": gen_diff,
                        "trajectory_diff_cos_vs_t": traj, "trajectory_order": trate}
gates["V2b_gauge_invisible_on_2_probes"] = max(gen_diff[1:]) < 1e-9 and gen_diff[0] > 1e-3
gates["V2b_trajectory_sees_order_2"] = abs(trate[-1] - 2) < 0.2

# ---------------------------------------------------------------- V3 leading coefficient and bias
ET = expm(Tf * L)
blk = np.block([[L, E2], [np.zeros_like(L), L]])
duh = expm(Tf * blk)[:N, N:]
B_duh = Tf * duh
B_comm = Tf ** 2 * ET @ E2
ns = [2 ** j for j in range(10, 15)]
Bn = []
for n in ns:
    P = np.linalg.matrix_power(Smat(a, b, c, Tf / n), n) @ probes.T
    Bn.append(n * (P - ET @ probes.T))
B_rich = 2 * Bn[-1] - Bn[-2]
Bd = B_duh @ probes.T
Bc = B_comm @ probes.T
rel_duh = float(np.linalg.norm(B_rich - Bd) / np.linalg.norm(B_rich))
rel_comm = float(np.linalg.norm(B_rich - Bc) / np.linalg.norm(B_rich))
comm_norm = float(np.linalg.norm(L @ E2 - E2 @ L) / np.linalg.norm(L @ E2))


def model(th, n):
    aa, bb, cc = coeffs(th)
    return (np.linalg.matrix_power(Smat(aa, bb, cc, Tf / n), n) @ probes.T).ravel()


def exact(th):
    aa, bb, cc = coeffs(th)
    return (expm(Tf * Lmat(aa, bb, cc)) @ probes.T).ravel()


y = exact(TH)
hstep = 1e-6
J = np.stack([(exact(TH + hstep * e) - exact(TH - hstep * e)) / (2 * hstep)
              for e in np.eye(6)], 1)
c1_duh = -np.linalg.solve(J.T @ J, J.T @ Bd.ravel())
c1_comm = -np.linalg.solve(J.T @ J, J.T @ Bc.ravel())
bias = []
for n in [256, 512, 1024, 2048]:
    sol = least_squares(lambda th: model(th, n) - y, TH, xtol=1e-15, ftol=1e-15, gtol=1e-15,
                        method="lm")
    bias.append(n * (sol.x - TH))
bias_rich = 2 * bias[-1] - bias[-2]
err_c1_duh = float(np.linalg.norm(bias_rich - c1_duh) / np.linalg.norm(bias_rich))
err_c1_comm = float(np.linalg.norm(bias_rich - c1_comm) / np.linalg.norm(bias_rich))
res["blocks"]["V3"] = {
    "T": Tf, "relative_commutator_[L,E2]": comm_norm,
    "B_rel_err_duhamel": rel_duh, "B_rel_err_commuting_shortcut": rel_comm,
    "c1_duhamel": c1_duh.tolist(), "c1_commuting": c1_comm.tolist(),
    "n_times_bias_richardson": bias_rich.tolist(),
    "n_times_bias_raw": [bb.tolist() for bb in bias],
    "c1_rel_err_duhamel": err_c1_duh, "c1_rel_err_commuting": err_c1_comm,
    "sigma_min_J": float(np.linalg.svd(J, compute_uv=False).min())}
gates["V3_B_duhamel"] = rel_duh < 1e-2
gates["V3_c1_duhamel"] = err_c1_duh < 2e-2

# ---------------------------------------------------------------- V4 alpha collapse
u = probes[1]
Pn = {n: np.linalg.matrix_power(Smat(a, b, c, Tf / n), n) @ u for n in [2 ** j for j in range(6, 15)]}
alph = []
for j in range(6, 13):
    n = 2 ** j
    r = np.linalg.norm(Pn[n] - Pn[2 * n]) / np.linalg.norm(Pn[2 * n] - Pn[4 * n])
    alph.append((n, float(np.log2(r))))
res["blocks"]["V4"] = {"alpha_n": alph}
gates["V4_alpha_to_1"] = abs(alph[-1][1] - 1) < 0.02

# ---------------------------------------------------------------- V5 rank: generator vs trajectory
def gen_data(th):
    aa, bb, cc = coeffs(th)
    return Lmat(aa, bb, cc) @ cx


def traj_data(th):
    aa, bb, cc = coeffs(th)
    Lt = Lmat(aa, bb, cc)
    return np.concatenate([expm(t * Lt) @ cx for t in (0.05, 0.1, 0.15, 0.2)])


def jac(f):
    return np.stack([(f(TH + hstep * e) - f(TH - hstep * e)) / (2 * hstep) for e in np.eye(6)], 1)


sg = np.linalg.svd(jac(gen_data), compute_uv=False)
st = np.linalg.svd(jac(traj_data), compute_uv=False)
res["blocks"]["V5"] = {"generator_data_one_probe_singular_values": sg.tolist(),
                       "trajectory_data_one_probe_singular_values": st.tolist(),
                       "generator_rank": int((sg > 1e-8 * sg[0]).sum()),
                       "trajectory_rank": int((st > 1e-8 * st[0]).sum())}
gates["V5_generator_rank_deficient"] = res["blocks"]["V5"]["generator_rank"] < 6
gates["V5_trajectory_full_rank"] = res["blocks"]["V5"]["trajectory_rank"] == 6

# ---------------------------------------------------------------- output
B = res["blocks"]


def show(label, value, paper):
    print(f"  {label:<58s} computed {value:<12s} paper {paper}")


print("Experiment N1 (inverse Chernoff identification)")
show("one-step tangency remainder slope", f"{tang_order[1]:.2f}", "3.00")
show("V1 stability checks / violations", f"{checks}/{viol}", "400/0")
show("V1 empirical order of (F(t/n)^n - I)/t", f"{rate[-1]:.3f}", "1.007")
show("V1 single-time aliasing defect", f"{alias:.1e}", "1.1e-14")
show("V2 inversion error from exact generator actions", f"{exact_inv_err:.1e}", "2.5e-13")
show("V2 order of reconstruction from Chernoff data", f"{rrate[-1]:.2f}", "1.00")
show("V2b generator difference on 1 (eps = 0.05)", f"{gen_diff[0]:.2e}", "0.05")
show("V2b generator difference on cos, sin", f"{max(gen_diff[1:]):.1e}", "1e-14")
show("V2b trajectory separation exponent", f"{trate[-1]:.2f}", "1.98")
show("V3 relative commutator ||[L,E2]||/||L E2||", f"{comm_norm:.3f}", "0.024")
show("V3 B: relative error of the Duhamel formula", f"{rel_duh:.2e}", "4.5e-5")
show("V3 B: relative error of t^2 e^{tL} E2", f"{rel_comm:.2e}", "7.7e-2")
show("V3 c1: relative error (Duhamel)", f"{err_c1_duh:.2e}", "2.8e-5")
show("V3 c1: relative error (commuting)", f"{err_c1_comm:.2e}", "8.5e-2")
show("V4 alpha_n at n = 64", f"{alph[0][1]:.4f}", "1.0019")
show("V4 alpha_n at n = 4096", f"{alph[-1][1]:.4f}", "1.0000")
show("V5 generator-data rank (one test function cos)", str(B["V5"]["generator_rank"]), "4")
show("V5 trajectory-data rank on [0, 0.2]", str(B["V5"]["trajectory_rank"]), "6")
print()
for g, v in gates.items():
    print(f"[{'PASS' if v else 'FAIL'}] {g}")
ok = all(bool(v) for v in gates.values())
print(f"runtime {time.time() - T0:.2f} s")
print(f"all checks passed: {ok}")
sys.exit(0 if ok else 1)
