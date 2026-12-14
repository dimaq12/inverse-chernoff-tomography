#!/usr/bin/env python3
"""Experiment N4: inverse problems for nonlinear Chernoff schemes (Cole-Hopf and porous medium).

Reproduces Experiment N4 of the paper "Identification of differential operators from Chernoff approximations:
stability, numbers of test functions and the Duhamel bias", Section "Nonlinear schemes",
observation after the porous-medium theorem.  Parts:
  A  Cole-Hopf transfer: the nonlinear scheme u -> -nu log F(tau) e^{-u/nu} (F = shift Chernoff
     function of L = a d^2 + b d + c on T^1), iterated n times, gives data V with
     exp(-V/nu) = F^n e^{-u/nu} up to round-off.
  B  viscosity and coefficients from nonlinear data: test functions 0, +-s cos, +-s sin; generator
     N(u) ~ (V(t) - u)/t (first order, then one Richardson step in t); explicit formulas give
     a, b, a/nu, nu c, hence nu and c.
  C  stability: exp-Lipschitz transfer |W1 - W2| <= e^{R/nu} eps/nu; inverse stability
     |L1 w - L2 w| <= e^{R/nu} eps/(nu t) + t (Q1 + Q2); amplitude trade-off (noise in a/nu is
     bounded by 4 (eps/t)/s^2 and scales like s^{-2}).
  D  gauges: grid-exact transport-reaction scheme F w = e^{c tau} w(x + h): the nonlinear data of
     (nu, c) and (nu', nu c/nu') coincide; pure transport data are independent of nu.
  E  porous medium N_m(u) = a(x) (u^m)'' with explicit Euler Chernoff steps: exponent m from the
     two-amplitude formula m = log(N(k u)/N(u))/log k, then a(x); constant states are blind.
Setting: 33-point Fourier collocation grid on T^1.  Prints the key numbers next to the values
reported in the paper, PASS/FAIL lines, and exits with status 0 iff all checks pass.

Usage:  python3 exp_n4_nonlinear_cole_hopf.py        (well under 1 s)
"""
import os
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ.setdefault(_v, "1")
import sys
import time

import numpy as np

T0 = time.time()
res = {"blocks": {}}
gates = {}
rng = np.random.default_rng(115)

# ---------------------------------------------------------------- spectral grid on T^1
N = 33
x = 2 * np.pi * np.arange(N) / N
k = np.fft.fftfreq(N) * N
Fm = np.exp(-1j * np.outer(k, x))
D = np.real(np.linalg.solve(Fm, np.diag(1j * k) @ Fm))
D2 = D @ D
I = np.eye(N)


def evalmat(y):
    """Row i evaluates the trigonometric interpolant at the point y[i]."""
    return np.real(np.exp(1j * np.outer(y, k)) @ Fm) / N


def shift_chernoff(a, b, c, tau):
    """F(tau) w (x) = e^{c tau} [w(x + b tau + s) + w(x + b tau - s)]/2, s = sqrt(2 a tau)."""
    s = np.sqrt(2 * np.maximum(a, 0) * tau)
    return np.diag(np.exp(c * tau)) @ (0.5 * evalmat(x + b * tau + s) + 0.5 * evalmat(x + b * tau - s))


def Lmat(a, b, c):
    return np.diag(a) @ D2 + np.diag(b) @ D + np.diag(c)


def ch_step(F, nu, u):
    return -nu * np.log(F @ np.exp(-u / nu))


def ch_data(a, b, c, nu, u, t, n):
    F = shift_chernoff(a, b, c, t / n)
    v = u.copy()
    for _ in range(n):
        v = ch_step(F, nu, v)
    return v, F


a_true = 0.3 + 0.1 * np.sin(x)
b_true = 0.2 * np.cos(2 * x)
c_true = -0.1 * (1 + 0.5 * np.cos(x))
nu_true = 0.5
NSTEP = 8

# ---------------------------------------------------------------- A transfer exactness
u0 = 0.7 * np.cos(x) + 0.3 * np.sin(2 * x)
V, F = ch_data(a_true, b_true, c_true, nu_true, u0, 0.05, NSTEP)
lin = np.linalg.matrix_power(F, NSTEP) @ np.exp(-u0 / nu_true)
transfer_err = float(np.max(np.abs(np.exp(-V / nu_true) - lin)) / np.max(np.abs(lin)))
res["blocks"]["A"] = {"relative_transfer_error": transfer_err}
gates["A_transfer_exact"] = transfer_err < 1e-12


# ---------------------------------------------------------------- B viscosity reconstruction
def probes(s):
    return [0 * x, s * np.cos(x), -s * np.cos(x), s * np.sin(x), -s * np.sin(x)]


def gen_est(a, b, c, nu, s, t, richardson=True):
    out = []
    for u in probes(s):
        g1 = (ch_data(a, b, c, nu, u, t, NSTEP)[0] - u) / t
        if richardson:
            g2 = (ch_data(a, b, c, nu, u, t / 2, NSTEP)[0] - u) / (t / 2)
            out.append(2 * g2 - g1)
        else:
            out.append(g1)
    return out


def reconstruct(Nv, s):
    N0, Np, Nm, Sp, Sm = Nv
    Dc = (Np - Nm) / (2 * s)
    Ds = (Sp - Sm) / (2 * s)
    a = -(Dc * np.cos(x) + Ds * np.sin(x))
    b = Ds * np.cos(x) - Dc * np.sin(x)
    q = (2 * N0 - (Np + Nm + Sp + Sm) / 2) / s ** 2      # a / nu
    nuc = -N0                                             # nu * c
    nu = float(np.sum(a * q) / np.sum(q * q))
    return a, b, q, nuc, nu, nuc / nu


# exact generator check: N(u) = a u'' + b u' - (a/nu) u'^2 - nu c vs -nu L(e^{-u/nu})/e^{-u/nu}
Lt = Lmat(a_true, b_true, c_true)
u1 = np.cos(x)
w1 = np.exp(-u1 / nu_true)
lhs = -nu_true * (Lt @ w1) / w1
rhs = a_true * (D2 @ u1) + b_true * (D @ u1) - a_true / nu_true * (D @ u1) ** 2 - nu_true * c_true
gen_formula_err = float(np.max(np.abs(lhs - rhs)))
exact_rec = reconstruct([-nu_true * (Lt @ np.exp(-u / nu_true)) / np.exp(-u / nu_true)
                         for u in probes(1.0)], 1.0)
exact_nu_err = abs(exact_rec[4] - nu_true)

rows = []
for t in [0.04, 0.02, 0.01]:
    ah, bh, qh, nch, nuh, ch = reconstruct(gen_est(a_true, b_true, c_true, nu_true, 1.0, t, False), 1.0)
    rows.append((t, float(np.max(np.abs(ah - a_true))), abs(nuh - nu_true)))
rate_a = [np.log2(rows[i][1] / rows[i + 1][1]) for i in range(len(rows) - 1)]
ah, bh, qh, nch, nuh, ch = reconstruct(gen_est(a_true, b_true, c_true, nu_true, 1.0, 0.01), 1.0)
rich = {"a": float(np.max(np.abs(ah - a_true))), "b": float(np.max(np.abs(bh - b_true))),
        "c": float(np.max(np.abs(ch - c_true))), "nu": abs(nuh - nu_true), "nu_hat": nuh}
res["blocks"]["B"] = {"generator_formula_error": gen_formula_err, "exact_data_nu_error": exact_nu_err,
                       "first_order_rows_t_aerr_nuerr": rows, "rate_a": rate_a,
                       "richardson_t0.01_errors": rich}
gates["B_generator_formula"] = gen_formula_err < 1e-9
gates["B_exact_inversion"] = exact_nu_err < 1e-10
gates["B_first_order_rate"] = rate_a[-1] > 0.8
gates["B_richardson_recovery"] = rich["a"] < 2e-3 and rich["b"] < 2e-3 and rich["c"] < 5e-3 \
    and rich["nu"] < 5e-3

# ---------------------------------------------------------------- C stability
# (i) exp-Lipschitz transfer of noise
eps = 1e-4
u = np.cos(x)
t = 0.02
V1, F1 = ch_data(a_true, b_true, c_true, nu_true, u, t, NSTEP)
V2 = V1 + eps * (2 * rng.random(N) - 1)
R = float(max(-V1.min(), -V2.min()))
W1, W2 = np.exp(-V1 / nu_true), np.exp(-V2 / nu_true)
lhs_i = float(np.max(np.abs(W1 - W2)))
bound_i = float(np.exp(R / nu_true) * eps / nu_true)
# (ii) two schemes, inverse stability inequality at the probe w = e^{-u/nu}
a2 = a_true + 0.01 * np.sin(2 * x)
ratios = []
for t in [0.08, 0.04, 0.02, 0.01]:
    Va, Fa = ch_data(a_true, b_true, c_true, nu_true, u, t, NSTEP)
    Vb, Fb = ch_data(a2, b_true, c_true, nu_true, u, t, NSTEP)
    w = np.exp(-u / nu_true)
    Ga, Gb = np.linalg.matrix_power(Fa, NSTEP), np.linalg.matrix_power(Fb, NSTEP)
    La, Lb = Lmat(a_true, b_true, c_true), Lmat(a2, b_true, c_true)
    Qa = np.max(np.abs(Ga @ w - w - t * La @ w)) / t ** 2
    Qb = np.max(np.abs(Gb @ w - w - t * Lb @ w)) / t ** 2
    Rr = max(-Va.min(), -Vb.min())
    epsd = np.max(np.abs(Va - Vb))
    lhs_ii = np.max(np.abs(La @ w - Lb @ w))
    bound_ii = np.exp(Rr / nu_true) * epsd / (nu_true * t) + t * (Qa + Qb)
    ratios.append(float(lhs_ii / bound_ii))
# (iii) amplitude trade-off for the a/nu estimate
t = 0.02
eps = 1e-6
amp = []
for s in [0.1, 0.2, 0.4, 0.8]:
    clean = [ch_data(a_true, b_true, c_true, nu_true, uu, t, NSTEP)[0] for uu in probes(s)]
    noisy = [v + eps * (2 * rng.random(N) - 1) for v in clean]
    qc = reconstruct([(v - uu) / t for v, uu in zip(clean, probes(s))], s)[2]
    qn = reconstruct([(v - uu) / t for v, uu in zip(noisy, probes(s))], s)[2]
    err = float(np.max(np.abs(qn - qc)))
    amp.append((s, err, 4 * (eps / t) / s ** 2))
slope = float(np.polyfit(np.log([r[0] for r in amp]), np.log([r[1] for r in amp]), 1)[0])
res["blocks"]["C"] = {"exp_lipschitz": {"lhs": lhs_i, "bound": bound_i},
                       "inverse_stability_ratio_lhs_over_bound": ratios,
                       "amplitude_rows_s_err_bound": amp, "amplitude_slope": slope}
gates["C_exp_lipschitz"] = lhs_i <= bound_i
gates["C_inverse_stability_bound"] = max(ratios) <= 1.0
gates["C_amplitude_bound"] = all(r[1] <= r[2] for r in amp)
gates["C_amplitude_slope_minus2"] = abs(slope + 2) < 0.4


# ---------------------------------------------------------------- D gauges
def transport_data(c, nu, u, n, tau=0.25):
    """Grid-exact transport: one cell per step (F w = e^{c tau} w(x + h)), i.e. a left shift by one grid cell."""
    F = np.diag(np.exp(c * tau)) @ np.roll(I, 1, axis=1)
    v = u.copy()
    for _ in range(n):
        v = ch_step(F, nu, v)
    return v


u = 0.5 * np.cos(x) + 0.2 * np.sin(3 * x)
gA = transport_data(c_true, 0.3, u, NSTEP)
gB = transport_data(c_true * 0.3 / 0.9, 0.9, u, NSTEP)
gauge_reaction = float(np.max(np.abs(gA - gB)))
pA = transport_data(0 * x, 0.3, u, NSTEP)
pB = transport_data(0 * x, 2.0, u, NSTEP)
gauge_transport = float(np.max(np.abs(pA - pB)))
# contrast: with diffusion the same viscosity change is visible
dA = ch_data(a_true, b_true, 0 * x, 0.3, u, 0.1, NSTEP)[0]
dB = ch_data(a_true, b_true, 0 * x, 2.0, u, 0.1, NSTEP)[0]
visible = float(np.max(np.abs(dA - dB)))
res["blocks"]["D"] = {"reaction_gauge_defect": gauge_reaction, "transport_nu_defect": gauge_transport,
                       "diffusive_nu_difference": visible}
gates["D_reaction_gauge"] = gauge_reaction < 1e-10
gates["D_transport_blind"] = gauge_transport < 1e-10
gates["D_diffusion_sees_nu"] = visible > 1e-3

# ---------------------------------------------------------------- E porous medium exponent
a_pm = 0.4 + 0.1 * np.cos(x)


def porous_data(m, u, t, n):
    tau = t / n
    v = u.copy()
    for _ in range(n):
        v = v + tau * a_pm * (D2 @ (v ** m))
    return v


def porous_gen(m, u, t, n=20):
    g1 = (porous_data(m, u, t, n) - u) / t
    g2 = (porous_data(m, u, t / 2, n) - u) / (t / 2)
    return 2 * g2 - g1


up = 1.0 + 0.3 * np.cos(x)
kap = 1.5
pm_rows = []
for m in [1.5, 2.0, 3.0]:
    A = porous_gen(m, up, 2e-3)
    B = porous_gen(m, kap * up, 2e-3)
    mask = np.abs(A) > 0.3 * np.max(np.abs(A))
    m_hat = float(np.median(np.log(B[mask] / A[mask]) / np.log(kap)))
    d2 = D2 @ (up ** m_hat)
    mk = np.abs(d2) > 0.3 * np.max(np.abs(d2))
    a_err = float(np.max(np.abs(A[mk] / d2[mk] - a_pm[mk])))
    exact_m = float(np.median(np.log((a_pm * D2 @ ((kap * up) ** m))[mask] /
                                     (a_pm * D2 @ (up ** m))[mask]) / np.log(kap)))
    pm_rows.append({"m": m, "m_hat": m_hat, "m_err": abs(m_hat - m), "a_err": a_err,
                    "exact_formula_m_err": abs(exact_m - m)})
const_blind = max(float(np.max(np.abs(porous_data(m, 0 * x + 1.3, 2e-3, 20) - 1.3)))
                  for m in [1.5, 2.0, 3.0])
res["blocks"]["E"] = {"rows": pm_rows, "constant_probe_defect": const_blind}
gates["E_exact_formula"] = all(r["exact_formula_m_err"] < 1e-10 for r in pm_rows)
gates["E_exponent_recovery"] = all(r["m_err"] < 1e-3 for r in pm_rows)
gates["E_coefficient_recovery"] = all(r["a_err"] < 5e-3 for r in pm_rows)
gates["E_constant_probe_blind"] = const_blind < 1e-12

# ---------------------------------------------------------------- output
print("Experiment N4 (inverse Chernoff identification): nonlinear schemes")
print(f"  A  relative Cole-Hopf transfer error      {transfer_err:.1e}   (paper 8.3e-16)")
print(f"  B  generator formula error {gen_formula_err:.1e}; exact-data nu error {exact_nu_err:.1e}")
print("  B  first order (t, |a err|, |nu err|): " + ", ".join(f"({r[0]:g}, {r[1]:.2e}, {r[2]:.2e})" for r in rows))
print(f"  B  a error at t = 0.01                    {rows[-1][1]:.1e}   (paper 5.4e-3)")
print(f"  B  nu error at t = 0.01                   {rows[-1][2]:.1e}   (paper 4.1e-3)")
print(f"  B  empirical order in t                   {rate_a[-1]:.2f}      (paper 0.98)")
print(f"  B  Richardson nu_hat at t = 0.01          {rich['nu_hat']:.5f}   (paper 0.50002, true 0.5);"
      f" a {rich['a']:.1e}, b {rich['b']:.1e}, c {rich['c']:.1e}")
print(f"  C  exp-Lipschitz {lhs_i:.2e} <= {bound_i:.2e}; inverse-stability lhs/bound "
      + ", ".join(f"{r:.3f}" for r in ratios))
print("  C  amplitude rows (s, err, 4(eps/t)/s^2): " + ", ".join(f"({r[0]}, {r[1]:.2e}, {r[2]:.2e})" for r in amp))
print(f"  C  amplitude error slope for a/nu         {slope:.2f}     (paper -2.02)")
print(f"  D  reaction gauge defect {gauge_reaction:.1e}; transport nu-defect {gauge_transport:.1e};"
      f" with diffusion the nu-change is visible: {visible:.2e}")
for r in pm_rows:
    print(f"  E  porous exponent m = {r['m']}: m_hat = {r['m_hat']:.6f} (error {r['m_err']:.1e};"
          f" paper: 2.4e-7, 1.5e-6, 1.1e-4 for m = 1.5, 2, 3), a error {r['a_err']:.1e}")
print(f"  E  constant state defect {const_blind:.1e}")
print()
for g, v in gates.items():
    print(f"[{'PASS' if v else 'FAIL'}] {g}")
ok = all(bool(v) for v in gates.values())
print(f"runtime {time.time() - T0:.2f} s")
print(f"all checks passed: {ok}")
sys.exit(0 if ok else 1)
