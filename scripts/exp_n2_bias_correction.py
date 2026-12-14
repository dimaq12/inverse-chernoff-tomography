#!/usr/bin/env python3
"""Experiment N2: bias correction, Richardson and Romberg extrapolation for coefficient identification.

Reproduces Experiment N2 of the paper "Identification of differential operators from Chernoff approximations:
stability, numbers of test functions and the Duhamel bias", Subsection "Numerical
application": Table "parameter recovery error versus step count n" (Remizov shift scheme, with the
Lie-Trotter and Strang counterparts quoted in its caption), the agreement n ||theta_n - theta*|| ->
||c1|| and n^2 * Richardson error ~ ||c2||/2, Table "minimum step number n required to reach a
prescribed parameter tolerance" (targets 1e-4 and 1e-6 by default; 1e-8 with --full), and the
noise-versus-bias paragraph (crossover noise level, noise amplification, sufficient condition of
the noise proposition on 40 noisy fits).

Model.   u_t = a(x) u_xx + b(x) u_x + c(x) u on the ring T^1,
         a = a0 + a1 cos x,  b = b0 + b1 sin x,  c = c0 + c1 cos x,  theta = (a0,a1,b0,b1,c0,c1).
Data.    final-time profiles y = e^{T L(theta*)} u_m (T = 0.2) of the three initial states
         u_m = 1, cos x, sin x on a 25-point spectral grid (the same spatial discretisation is used
         in the forward model, so only the time-discretisation bias is studied).
Forward  F(T/n)^n u_m with F one of
models.  remizov : Remizov shift scheme (first order),
         lie     : Lie-Trotter splitting e^{tau(a d^2 + b d)} e^{tau c} (first order),
         strang  : Strang splitting (second order; negative control, c1 = 0).
Estimators (theta_hat_n = least-squares fit with n steps):
         raw          theta_hat_n
         richardson   2 theta_hat_{2n} - theta_hat_n
         romberg      (8 theta_hat_{4n} - 6 theta_hat_{2n} + theta_hat_n)/3
         oracle       theta_hat_n - c1(theta*)/n                    (c1 by the Duhamel formula)
         plugin       theta_hat_n - c1(theta_hat_n)/n              (Duhamel at the estimate)
         frozen       theta_hat_n - c1_hat/n with c1_hat = 2 n0 (theta_hat_{n0} - theta_hat_{2n0}),
                      n0 = 8 fixed (does not give O(n^-2); negative control)
Norm: max-abs over the six parameters.  Wall times are machine dependent; only step counts and
errors are compared with the paper.

Usage:  python3 exp_n2_bias_correction.py           (targets 1e-4, 1e-6; a few seconds)
        python3 exp_n2_bias_correction.py --full    (adds the target 1e-8; several minutes)
Exit status 0 iff all internal checks pass.
"""
import os
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ.setdefault(_v, "1")
import sys
import time

import numpy as np
from scipy.linalg import expm
from scipy.optimize import least_squares

FULL = "--full" in sys.argv
T0 = time.time()
res = {"blocks": {}}
gates = {}

# ---------------------------------------------------------------- spectral grid on T^1
N = 25
x = 2 * np.pi * np.arange(N) / N
kk = np.fft.fftfreq(N) * N
Fm = np.exp(-1j * np.outer(kk, x))
D = np.real(np.linalg.solve(Fm, np.diag(1j * kk) @ Fm))
D2, D4 = D @ D, D @ D @ D @ D
I = np.eye(N)


def evalmat(y):
    return np.real(np.exp(1j * np.outer(y, kk)) @ Fm) / N


def coeffs(th):
    a0, a1, b0, b1, c0, c1 = th
    return a0 + a1 * np.cos(x), b0 + b1 * np.sin(x), c0 + c1 * np.cos(x)


def Lmat(th):
    a, b, c = coeffs(th)
    return np.diag(a) @ D2 + np.diag(b) @ D + np.diag(c)


def S_remizov(th, tau):
    a, b, c = coeffs(th)
    h = 2 * np.sqrt(a * tau)
    return (0.25 * evalmat(x + h) + 0.25 * evalmat(x - h) + 0.5 * evalmat(x + 2 * b * tau)
            + tau * np.diag(c))


def S_lie(th, tau):
    a, b, c = coeffs(th)
    return expm(tau * (np.diag(a) @ D2 + np.diag(b) @ D)) @ np.diag(np.exp(tau * c))


def S_strang(th, tau):
    a, b, c = coeffs(th)
    E = np.diag(np.exp(tau * c / 2))
    return E @ expm(tau * (np.diag(a) @ D2 + np.diag(b) @ D)) @ E


def E2_remizov(th):
    a, b, c = coeffs(th)
    L = Lmat(th)
    return np.diag(a ** 2) @ D4 / 3 + np.diag(b ** 2) @ D2 - L @ L / 2


def E2_lie(th):
    a, b, c = coeffs(th)
    A = np.diag(a) @ D2 + np.diag(b) @ D
    C = np.diag(c)
    return (A @ C - C @ A) / 2


SCHEMES = {"remizov": (S_remizov, E2_remizov), "lie": (S_lie, E2_lie), "strang": (S_strang, None)}
probes = np.stack([np.ones(N), np.cos(x), np.sin(x)])
TH = np.array([0.5, 0.2, 0.1, 0.3, -0.2, 0.1])
TH0 = TH + 0.02 * np.array([1, -1, 1, -1, 1, -1])       # common initial guess
Tf = 0.2


def nrm(v):
    return float(np.max(np.abs(v)))


def exact(th):
    return (expm(Tf * Lmat(th)) @ probes.T).ravel()


y_exact = exact(TH)


def jac_exact(th, h=1e-6):
    return np.stack([(exact(th + h * e) - exact(th - h * e)) / (2 * h) for e in np.eye(6)], 1)


def c1_duhamel(th, E2f):
    """Leading bias c1 = -(J^T J)^{-1} J^T B u, B = T int_0^T e^{(T-s)L} E2 e^{sL} ds."""
    L = Lmat(th)
    blk = np.block([[L, E2f(th)], [np.zeros_like(L), L]])
    B = Tf * expm(Tf * blk)[:N, N:]
    J = jac_exact(th)
    return -np.linalg.solve(J.T @ J, J.T @ (B @ probes.T).ravel())


def fit_precise(S, n, y, th0):
    f = lambda th: (np.linalg.matrix_power(S(th, Tf / n), n) @ probes.T).ravel() - y
    return least_squares(f, th0, xtol=1e-15, ftol=1e-15, gtol=1e-15, method="lm").x


# ---------------------------------------------------------------- A. accuracy scan
NS = [2 ** j for j in range(2, 17)]
scan = {}
thhat = {}
for name, (S, E2f) in SCHEMES.items():
    th = {}
    prev = TH0
    for n in NS + [2 * NS[-1], 4 * NS[-1]]:
        th[n] = fit_precise(S, n, y_exact, prev)
        prev = th[n]
    thhat[name] = th
    c1_or = c1_duhamel(TH, E2f) if E2f else np.zeros(6)
    n0 = 8
    c1_frozen = 2 * n0 * (th[n0] - th[2 * n0])
    rows = []
    for n in NS:
        row = {"n": n,
               "raw": nrm(th[n] - TH),
               "richardson": nrm(2 * th[2 * n] - th[n] - TH),
               "romberg": nrm((8 * th[4 * n] - 6 * th[2 * n] + th[n]) / 3 - TH),
               "frozen": nrm(th[n] - c1_frozen / n - TH)}
        if E2f:
            row["oracle"] = nrm(th[n] - c1_or / n - TH)
        rows.append(row)
    if E2f:  # plug-in c1 at the estimate, a subset of n (each needs a block expm + Jacobian)
        for row in rows:
            if row["n"] in (4, 16, 64, 256, 1024, 4096, 16384, 65536):
                row["plugin"] = nrm(th[row["n"]] - c1_duhamel(th[row["n"]], E2f) / row["n"] - TH)
    # second-order coefficients from the scan
    nb = NS[-3]
    c1_rich = None
    scan[name] = {"rows": rows, "c1_duhamel_at_theta_star": c1_or.tolist(),
                  "c1_frozen_n0_8": c1_frozen.tolist(),
                  "n_times_bias_largest_n": (NS[-1] * (th[NS[-1]] - TH)).tolist()}


def order(rows, key, n1, n2):
    r = {r_["n"]: r_[key] for r_ in rows if key in r_}
    return float(np.log(r[n1] / r[n2]) / np.log(n2 / n1))


for name in SCHEMES:
    rows = scan[name]["rows"]
    # windows chosen above the optimisation/round-off floor (~1e-10 in parameter error)
    o = {"raw": order(rows, "raw", 1024, 4096),
         "richardson": order(rows, "richardson", 16, 64),
         "romberg": order(rows, "romberg", 4, 16),
         "frozen": order(rows, "frozen", 1024, 4096)}
    if name != "strang":
        o["oracle"] = order(rows, "oracle", 16, 64)
        o["plugin"] = order(rows, "plugin", 16, 64)
    scan[name]["observed_orders"] = o
    th = thhat[name]
    # n * raw -> ||c1||  (tendsto_mul_raw_error); c2 estimate and Richardson next term
    c1 = np.array(scan[name]["c1_duhamel_at_theta_star"])
    if name != "strang":
        lim = NS[-1] * nrm(th[NS[-1]] - TH)
        scan[name]["n_raw_err_at_65536"] = lim
        scan[name]["norm_c1_duhamel"] = nrm(c1)
        gates[f"A_{name}_n_raw_to_norm_c1"] = abs(lim / nrm(c1) - 1) < 1e-2
        g = lambda m: m ** 2 * (th[m] - TH - c1 / m)
        c2 = 2 * g(128) - g(64)          # extrapolated second-order coefficient
        nr = 64
        rich = 2 * th[2 * nr] - th[nr] - TH
        scan[name]["c2_estimate"] = c2.tolist()
        scan[name]["n2_richardson_err_at_64_vs_norm_c2_over_2"] = [nr ** 2 * nrm(rich), nrm(c2) / 2]
        scan[name]["richardson_next_term_rel_err"] = nrm(rich + c2 / (2 * nr ** 2)) / nrm(rich)
        gates[f"A_{name}_raw_order_1"] = abs(o["raw"] - 1) < 0.05
        gates[f"A_{name}_richardson_order_2"] = abs(o["richardson"] - 2) < 0.1
        # Romberg reaches the ~1e-10 floor already at n = 16 for lie; gate the order for remizov
        # only, and for both schemes that it improves on Richardson at n = 4 and 16
        if name == "remizov":
            gates[f"A_{name}_romberg_order_3"] = abs(o["romberg"] - 3) < 0.25
        rr = {r_["n"]: r_ for r_ in rows}
        gates[f"A_{name}_romberg_better_than_richardson_small_n"] = all(
            rr[m]["romberg"] < rr[m]["richardson"] / 10 for m in (4, 16))
        gates[f"A_{name}_oracle_order_2"] = abs(o["oracle"] - 2) < 0.1
        gates[f"A_{name}_plugin_order_2"] = abs(o["plugin"] - 2) < 0.15
        gates[f"A_{name}_frozen_no_order_gain"] = abs(o["frozen"] - 1) < 0.1
        gates[f"A_{name}_richardson_next_term_-c2/2n^2"] = scan[name]["richardson_next_term_rel_err"] < 0.05
        # constants of the Richardson error bound (pointwise): K_n = max of n^2||r_n||, (2n)^2||r_2n||
        Kn = {n: max(n ** 2 * nrm(th[n] - TH - c1 / n), (2 * n) ** 2 * nrm(th[2 * n] - TH - c1 / (2 * n)))
              for n in NS}
        ratio_b = {n: nrm(2 * th[2 * n] - th[n] - TH) / (1.5 * Kn[n] / n ** 2) for n in NS}
        viol = sum(r_ > 1 + 1e-9 for r_ in ratio_b.values())
        scan[name]["K_n"] = {str(n): v for n, v in Kn.items()}
        scan[name]["richardson_err_over_bound_3Kn_over_2n2"] = {str(n): v for n, v in ratio_b.items()}
        scan[name]["K_hat"] = Kn[256]
        scan[name]["richardson_bound_3K_over_2n2_violations"] = int(viol)
        gates[f"A_{name}_richardson_bound_3K_over_2n2"] = viol == 0
    else:
        r = {r_["n"]: r_ for r_ in rows}
        ratio = r[256]["raw"] / r[256]["richardson"]
        scan[name]["raw_over_richardson_at_256"] = ratio
        gates["A_strang_raw_order_2"] = abs(o["raw"] - 2) < 0.1
        gates["A_strang_first_order_richardson_gains_only_factor_2"] = 1.5 < ratio < 2.5
res["blocks"]["A_accuracy_scan"] = scan

# ---------------------------------------------------------------- B. steps needed + wall time
def min_n(err_of_n, tol, n_hi_guess):
    """Smallest n with err(n) <= tol (bisection; assumes monotone decay, verified at the end)."""
    lo, hi = 1, max(2, n_hi_guess)
    while err_of_n(hi) > tol:
        lo, hi = hi, hi * 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if err_of_n(mid) <= tol:
            hi = mid
        else:
            lo = mid
    return hi


def forward_batch(S, thetas, n):
    Ss = np.stack([S(t, Tf / n) for t in thetas])
    U = np.broadcast_to(probes.T, (len(thetas), N, 3)).copy()
    for _ in range(n):
        U = Ss @ U
    return U.reshape(len(thetas), -1)


def gn_timed(S, n, y, th0, tol=1e-10, hfd=1e-6, maxit=30, reps=1):
    """Gauss-Newton with a forward-difference Jacobian; the forward model is applied step by
    step (cost proportional to n), as in a time-stepping PDE code."""
    best = np.inf
    for _ in range(reps):
        th = th0.copy()
        t0 = time.perf_counter()
        it, prev = 0, np.inf
        for it in range(1, maxit + 1):
            Y = forward_batch(S, [th] + [th + hfd * e for e in np.eye(6)], n)
            r = Y[0] - y
            J = ((Y[1:] - Y[0]) / hfd).T
            step = np.linalg.lstsq(J, -r, rcond=None)[0]
            th = th + step
            if nrm(step) < tol:
                break
            # stagnation at the round-off level of the n-step forward model (same rule for all
            # estimators): stop once the step no longer halves
            if it >= 3 and nrm(step) > 0.5 * prev:
                break
            prev = nrm(step)
        best = min(best, time.perf_counter() - t0)
    return th, best, it


TARGETS = [1e-4, 1e-6] + ([1e-8] if FULL else [])
fit_memo = {name: {} for name in SCHEMES}


def th_n(name, n):
    if n not in fit_memo[name]:
        near = min(thhat[name], key=lambda m: abs(np.log(m / n)))
        fit_memo[name][n] = fit_precise(SCHEMES[name][0], n, y_exact, thhat[name][near])
    return fit_memo[name][n]


timing = []
for name, (S, E2f) in SCHEMES.items():
    for tol in TARGETS:
        methods = {"raw": lambda n: nrm(th_n(name, n) - TH),
                   "richardson": lambda n: nrm(2 * th_n(name, 2 * n) - th_n(name, n) - TH)}
        if E2f:
            methods["plugin"] = lambda n: nrm(th_n(name, n) - c1_duhamel(th_n(name, n), E2f) / n - TH)
        entry = {"scheme": name, "target": tol}
        for m, ef in methods.items():
            n_need = min_n(ef, tol, 4)
            # verify monotone tail: also below target at 1.5 n and 2 n
            ok_tail = ef(int(1.5 * n_need)) <= tol and ef(2 * n_need) <= tol
            # timed calibration with the step-by-step forward model
            gtol = max(1e-3 * tol, 1e-10)
            rp = 1 if n_need > 20000 else 3          # best of 3 for short runs
            if m == "raw":
                th1, t1, it1 = gn_timed(S, n_need, y_exact, TH0, gtol, reps=rp)
                est, wall, its = th1, t1, [it1]
            elif m == "richardson":
                th1, t1, it1 = gn_timed(S, n_need, y_exact, TH0, gtol, reps=rp)
                th2, t2, it2 = gn_timed(S, 2 * n_need, y_exact, th1, gtol, reps=rp)  # warm start
                est, wall, its = 2 * th2 - th1, t1 + t2, [it1, it2]
            else:
                th1, t1, it1 = gn_timed(S, n_need, y_exact, TH0, gtol, reps=rp)
                tcs = []
                for _ in range(rp):
                    tc = time.perf_counter()
                    est = th1 - c1_duhamel(th1, E2f) / n_need
                    tcs.append(time.perf_counter() - tc)
                wall, its = t1 + min(tcs), [it1]
            entry[m] = {"n": int(n_need), "total_steps_per_forward": int(n_need * (3 if m == "richardson" else 1)),
                        "wall_s": wall, "gn_iterations": its, "achieved_error": nrm(est - TH),
                        "monotone_tail_ok": bool(ok_tail)}
        for m in methods:
            if m != "raw":
                entry[m]["speedup_vs_raw"] = entry["raw"]["wall_s"] / entry[m]["wall_s"]
                entry[m]["step_ratio_vs_raw"] = entry["raw"]["n"] / entry[m]["n"]
        timing.append(entry)
res["blocks"]["B_steps_and_walltime"] = timing
for e in timing:
    if e["scheme"] != "strang" and e["target"] == 1e-6:
        gates[f"B_{e['scheme']}_richardson_fewer_steps_1e-6"] = e["richardson"]["n"] < e["raw"]["n"]
        gates[f"B_{e['scheme']}_timed_runs_meet_target_1e-6"] = all(
            e[m]["achieved_error"] <= 1.1 * e["target"] for m in ("raw", "richardson", "plugin"))

# ---------------------------------------------------------------- C. noise vs bias (remizov)
S = S_remizov
rng = np.random.default_rng(113)
noise = {}


def jac_model(th, n, h=1e-7):
    f = lambda t: (np.linalg.matrix_power(S(t, Tf / n), n) @ probes.T).ravel()
    return np.stack([(f(th + h * e) - f(th - h * e)) / (2 * h) for e in np.eye(6)], 1)


sigmas = [10.0 ** e for e in range(-9, -1)]
MC = 4000
for n in (16, 256):
    Ginv_n = np.linalg.pinv(jac_model(thhat["remizov"][n], n))
    Ginv_2n = np.linalg.pinv(jac_model(thhat["remizov"][2 * n], 2 * n))
    bias_raw = thhat["remizov"][n] - TH
    bias_rich = 2 * thhat["remizov"][2 * n] - thhat["remizov"][n] - TH
    Xi = rng.standard_normal((MC, 3 * N))
    Xi2 = rng.standard_normal((MC, 3 * N))
    rows = []
    for s in sigmas:
        e_raw = bias_raw + s * Xi @ Ginv_n.T
        e_rs = bias_rich + s * (2 * Xi @ Ginv_2n.T - Xi @ Ginv_n.T)            # same data at n and 2n
        e_ri = bias_rich + s * (2 * Xi2 @ Ginv_2n.T - Xi @ Ginv_n.T)           # independent data sets
        med = lambda E: float(np.median(np.max(np.abs(E), 1)))
        rows.append({"sigma": s, "median_err_raw": med(e_raw),
                     "median_err_richardson_same_data": med(e_rs),
                     "median_err_richardson_independent_data": med(e_ri)})
    noise_std_raw = float(np.max(np.sqrt(np.sum(Ginv_n ** 2, 1))))
    amp_same = float(np.max(np.sqrt(np.sum((2 * Ginv_2n - Ginv_n) ** 2, 1))) / noise_std_raw)
    amp_ind = float(np.max(np.sqrt(np.sum(4 * Ginv_2n ** 2 + Ginv_n ** 2, 1))) / noise_std_raw)
    noise[f"n={n}"] = {"rows": rows, "bias_raw": nrm(bias_raw), "bias_richardson": nrm(bias_rich),
                       "max_param_noise_std_per_unit_sigma": noise_std_raw,
                       "noise_amplification_richardson_same_data": amp_same,
                       "noise_amplification_richardson_independent_data": amp_ind,
                       "sigma_where_raw_bias_equals_noise_std": nrm(bias_raw) / noise_std_raw}
    gates[f"C_n{n}_same_data_amplification_near_1"] = abs(amp_same - 1) < 0.2
    better = [r["median_err_richardson_same_data"] < r["median_err_raw"] for r in rows]
    noise[f"n={n}"]["richardson_better_by_sigma"] = better
    gates[f"C_n{n}_richardson_helps_small_noise"] = better[0]
    gates[f"C_n{n}_no_help_large_noise"] = (rows[-1]["median_err_richardson_same_data"]
                                           >= 0.8 * rows[-1]["median_err_raw"])

# validate the linearisation with real noisy fits and check the sufficient condition of the
# proposition on noisy data (Richardson better than raw)
n = 256
viol, applicable, emp = 0, 0, []
Khat = scan["remizov"]["K_n"][str(n)]
c1 = np.array(scan["remizov"]["c1_duhamel_at_theta_star"])
Ginv_n = np.linalg.pinv(jac_model(thhat["remizov"][n], n))
for s in (1e-7, 1e-6, 1e-5, 1e-4):
    lin_e, true_e = [], []
    for rep in range(10):
        xi = rng.standard_normal(3 * N)
        yy = y_exact + s * xi
        t1 = fit_precise(S, n, yy, thhat["remizov"][n])
        t2 = fit_precise(S, 2 * n, yy, thhat["remizov"][2 * n])
        e1, e2 = t1 - thhat["remizov"][n], t2 - thhat["remizov"][2 * n]
        dlt, eps = nrm(e1), nrm(e2 - e1)
        crit = 5 * Khat / (2 * n ** 2) + 2 * dlt + 2 * eps < nrm(c1) / n
        applicable += int(crit)
        if crit and not nrm(2 * t2 - t1 - TH) < nrm(t1 - TH):
            viol += 1
        lin_e.append(s * Ginv_n @ xi)
        true_e.append(e1)
    emp.append({"sigma": s, "rel_dev_linearisation": float(np.linalg.norm(np.array(lin_e) - np.array(true_e))
                                                          / np.linalg.norm(np.array(true_e)))})
noise["linearisation_check_n256"] = emp
noise["noise_criterion_richardson_better_than_raw"] = {"applicable": applicable, "violations": viol}
res["blocks"]["C_noise_vs_bias"] = noise
gates["C_linearisation_valid"] = max(e["rel_dev_linearisation"] for e in emp) < 0.05
gates["C_noise_condition_no_violation"] = viol == 0 and applicable > 0

gates = {g: bool(v) for g, v in gates.items()}
res["all_pass"] = all(gates.values())
res["runtime_s"] = round(time.time() - T0, 2)
md = ["Experiment N2 (inverse Chernoff identification)" + (" [--full]" if FULL else ""), "",
      "Application: identify (a0,a1,b0,b1,c0,c1) of u_t = a u_xx + b u_x + c u on the ring from",
      "final-time profiles (T = 0.2) of three initial states, with a Chernoff/splitting forward model.",
      "", "## A. Error vs n (max-abs parameter error, exact data)", ""]
for name in SCHEMES:
    rows = scan[name]["rows"]
    keys = [k for k in ("raw", "richardson", "romberg", "oracle", "plugin", "frozen") if k in rows[0] or k == "plugin"]
    md += [f"### {name}", "", "| n | " + " | ".join(keys) + " |", "|---" * (len(keys) + 1) + "|"]
    for r in rows:
        if r["n"] in (4, 16, 64, 256, 1024, 4096, 16384, 65536):
            md.append(f"| {r['n']} | " + " | ".join(f"{r[k]:.2e}" if k in r else "-" for k in keys) + " |")
    md += ["", "observed orders: " + ", ".join(f"{k} {v:.3f}" for k, v in scan[name]["observed_orders"].items()), ""]
    if name != "strang":
        md += [f"n*raw error at n=65536: {scan[name]['n_raw_err_at_65536']:.5f}; ||c1|| (Duhamel): "
               f"{scan[name]['norm_c1_duhamel']:.5f}. n^2*Richardson error at n=64 vs ||c2||/2: "
               + ", ".join(f"{v:.4e}" for v in scan[name]["n2_richardson_err_at_64_vs_norm_c2_over_2"])
               + f" (next-term rel. err {scan[name]['richardson_next_term_rel_err']:.2e}); K_256 = {scan[name]['K_hat']:.3e}; "
               f"Richardson error / bound 3K_n/(2n^2) at n=16,256,4096: "
               + ", ".join(f"{scan[name]['richardson_err_over_bound_3Kn_over_2n2'][str(m)]:.2f}" for m in (16, 256, 4096))
               + "; violations over the scan: "
               f"{scan[name]['richardson_bound_3K_over_2n2_violations']}.", ""]
    else:
        md += [f"Strang (c1 = 0): raw/Richardson error ratio at n=256: {scan[name]['raw_over_richardson_at_256']:.3f}"
               " (first-order Richardson only halves the O(n^-2) error, at 3x the steps).", ""]
md += ["## B. Steps n needed for a target accuracy, and measured wall time", "",
       "Wall time = Gauss-Newton calibration with the step-by-step forward model (cost ~ n),",
       "stopped at step < max(1e-3 target, 1e-10) or at stagnation (step no longer halves),",
       "from the same initial guess; Richardson = fits at n and 2n (the 2n fit warm-started); plugin =",
       "fit at n plus one Duhamel evaluation of c1 at the estimate (cheap here only because N = 25 allows",
       "dense matrix exponentials).", "",
       "| scheme | target | method | n | GN its | wall s | achieved err | step ratio | wall speedup |",
       "|---|---|---|---|---|---|---|---|---|"]
for e in timing:
    for m in ("raw", "richardson", "plugin"):
        if m in e:
            d = e[m]
            md.append(f"| {e['scheme']} | {e['target']:.0e} | {m} | {d['n']} | {d['gn_iterations']} | "
                      f"{d['wall_s']:.3f} | {d['achieved_error']:.2e} | "
                      f"{d.get('step_ratio_vs_raw', 1):.1f} | {d.get('speedup_vs_raw', 1):.2f} |")
md += ["", "## C. Data noise vs discretisation bias (remizov)", ""]
for key in ("n=16", "n=256"):
    d = noise[key]
    md += [f"### {key}: bias raw {d['bias_raw']:.2e}, bias Richardson {d['bias_richardson']:.2e}; "
           f"noise std per unit sigma {d['max_param_noise_std_per_unit_sigma']:.2f}; crossover sigma "
           f"{d['sigma_where_raw_bias_equals_noise_std']:.1e}; Richardson noise amplification: same data "
           f"{d['noise_amplification_richardson_same_data']:.3f}, independent data "
           f"{d['noise_amplification_richardson_independent_data']:.3f}", "",
           "| sigma | median err raw | Richardson (same data) | Richardson (independent data) |",
           "|---|---|---|---|"]
    for r in d["rows"]:
        md.append(f"| {r['sigma']:.0e} | {r['median_err_raw']:.2e} | {r['median_err_richardson_same_data']:.2e} | "
                  f"{r['median_err_richardson_independent_data']:.2e} |")
    md.append("")
md += [f"Linearisation check (n=256, real noisy fits): {noise['linearisation_check_n256']}.",
       f"Sufficient condition 5K/(2n^2)+2delta+2eps < ||c1||/n of the noise proposition: applicable in "
       f"{noise['noise_criterion_richardson_better_than_raw']['applicable']} of 40 noisy fits (n=256, sigma 1e-7..1e-4), violations "
       f"{noise['noise_criterion_richardson_better_than_raw']['violations']}.", "",
       ]
print("\n".join(md))

# ---------------------------------------------------------------- comparison with the paper
print("Comparison with the values reported in the paper")
PAPER_REMIZOV = {4: (1.11e-2, 1.04e-4, 7.21e-7, 2.12e-4, 5.64e-4, 5.11e-5),
                 16: (2.83e-3, 6.73e-6, 1.07e-8, 1.35e-5, 3.61e-5, 2.66e-5),
                 64: (7.09e-4, 4.24e-7, 6.75e-10, 8.48e-7, 2.27e-6, 9.19e-6),
                 256: (1.77e-4, 2.63e-8, 1.95e-9, 5.32e-8, 1.42e-7, 2.46e-6),
                 1024: (4.44e-5, 1.77e-9, 1.26e-9, 3.11e-9, 9.09e-9, 6.24e-7)}
KEYS = ("raw", "richardson", "romberg", "oracle", "plugin", "frozen")
rr = {r_["n"]: r_ for r_ in scan["remizov"]["rows"]}
print("  Remizov table (computed / paper):")
for n, pv in PAPER_REMIZOV.items():
    print(f"    n={n:5d} " + "  ".join(f"{k} {rr[n][k]:.2e}/{p:.2e}" for k, p in zip(KEYS, pv)))
# the Romberg column sits on the optimiser/round-off floor for n >= 64 and is not compared there
table_ok = all(abs(np.log10(rr[n][k] / p)) < 0.05 for n, pv in PAPER_REMIZOV.items()
               for k, p in zip(KEYS, pv) if not (k == "romberg" and n >= 64))
gates["paper_remizov_table_within_12_percent"] = table_ok
po = {"remizov": (1.000, 1.994, 3.036, 1.996, 1.996, 0.995), "lie": (1.000, 2.004, 2.996, 2.002, 2.002, 0.996)}
for name, pv in po.items():
    o = scan[name]["observed_orders"]
    print(f"  {name} orders (computed / paper): " + ", ".join(f"{k} {o[k]:.3f}/{p:.3f}" for k, p in zip(KEYS, pv)))
o = scan["strang"]["observed_orders"]
print(f"  strang orders (computed / paper 2.000): raw {o['raw']:.3f}, richardson {o['richardson']:.3f}")
for name, p, q in (("remizov", 0.04544, "0.05%"), ("lie", 0.00993, "0.13%")):
    print(f"  {name}: n*raw error at n=65536 {scan[name]['n_raw_err_at_65536']:.5f}, ||c1|| {scan[name]['norm_c1_duhamel']:.5f} (paper: ||c1|| = {p:.5f})")
    a_, b_ = scan[name]["n2_richardson_err_at_64_vs_norm_c2_over_2"]
    print(f"  {name}: n^2 * Richardson error at n=64 / (||c2||/2) = {a_ / b_:.4f} (paper: within {q})")
rat = [v for name in ("remizov", "lie") for v in scan[name]["richardson_err_over_bound_3Kn_over_2n2"].values()]
print("  ratio by n:", {nm: {m_: round(v, 2) for m_, v in scan[nm]["richardson_err_over_bound_3Kn_over_2n2"].items()} for nm in ("remizov", "lie")})
rat4 = [v for name in ("remizov", "lie") for m_, v in scan[name]["richardson_err_over_bound_3Kn_over_2n2"].items() if int(m_) <= 256]
print(f"  Richardson error / bound 3K_n/(2n^2): range over n <= 256 [{min(rat4):.2f}, {max(rat4):.2f}],"
      f" over the whole scan [{min(rat):.2f}, {max(rat):.2f}] (paper [0.32, 0.34] for n <= 256 and [0.16, 0.82] over the scan; for n >= 512 the"
      f" Richardson error is at the round-off floor and the ratio is platform dependent)")
PAPER_STEPS = {("remizov", 1e-4): (455, 5, 10), ("remizov", 1e-6): (45449, 42, 97),
               ("remizov", 1e-8): (4128768, 414, 967), ("lie", 1e-4): (100, 2, 2),
               ("lie", 1e-6): (9934, 13, 20), ("lie", 1e-8): (993268, 120, 194),
               ("strang", 1e-4): (2, 2, None), ("strang", 1e-6): (20, 14, None),
               ("strang", 1e-8): (192, 136, None)}
steps_ok = True
for e in timing:
    pv = PAPER_STEPS[(e["scheme"], e["target"])]
    got = (e["raw"]["n"], e["richardson"]["n"], e["plugin"]["n"] if "plugin" in e else None)
    # step counts sit on a flat error curve; allow 1 % deviation at the targets 1e-4 and 1e-6.
    # At 1e-8 the raw error approaches the round-off floor near n ~ 5e6, so the raw step count
    # is platform dependent and is reported for information only.
    if e["target"] < 1e-7:
        print(f"  steps {e['scheme']:7s} target {e['target']:.0e}: raw/richardson/plugin n = {got} (paper {pv}; not gated)")
        continue
    steps_ok &= all((g_ is None and q_ is None) or abs(g_ - q_) <= max(0, 0.01 * q_) for g_, q_ in zip(got, pv))
    print(f"  steps {e['scheme']:7s} target {e['target']:.0e}: raw/richardson/plugin n = {got} (paper {pv})")
gates["paper_step_counts_within_1_percent"] = steps_ok
for key, p in (("n=16", 1.2e-3), ("n=256", 7.7e-5)):
    print(f"  crossover sigma at {key}: {noise[key]['sigma_where_raw_bias_equals_noise_std']:.1e} (paper {p:.1e})")
    print(f"  noise std per unit sigma at {key}: {noise[key]['max_param_noise_std_per_unit_sigma']:.2f} (paper: errors settle near 2.3 sigma);"
          f" independent-data amplification {noise[key]['noise_amplification_richardson_independent_data']:.3f} (paper about sqrt5 = 2.236)")
lc = noise["noise_criterion_richardson_better_than_raw"]
print(f"  sufficient condition applicable in {lc['applicable']} of 40 noisy fits, violations {lc['violations']} (paper 30 of 40, 0)")
print(f"  linearisation relative error, largest over sigma = 1e-7..1e-4: "
      f"{max(e['rel_dev_linearisation'] for e in noise['linearisation_check_n256']):.1e} (paper 2.3e-3)")
print()
for g, v in gates.items():
    print(f"[{'PASS' if v else 'FAIL'}] {g}")
ok = all(gates.values())
print(f"runtime {time.time() - T0:.1f} s")
print(f"all checks passed: {ok}")
sys.exit(0 if ok else 1)
