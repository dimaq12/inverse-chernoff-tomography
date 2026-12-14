#!/usr/bin/env python3
"""Experiment N7: first-order and second-order test-function families (probe numbers).

Paper: "Identification of differential operators from Chernoff approximations:
stability, numbers of test functions and the Duhamel bias",
appendix "Numerical experiments", row N7 ("first-order families of test functions, radial
projection, a frame of ten test functions on T^3, 7 checks"). The numbers are quoted after the
proposition on first-order test-function numbers of T^2 and T^3, in the remark following it
(sign changes for random triples on T^2), and in the observation "Numerical certificate for
P_2(T^3) = 10".

P_r(X) = minimal K such that there are smooth f_1..f_K on X whose r-jets span J^r_x at every x.
Parts:
 A  T^2, 4 first-order functions 1, (2+cos b)cos a, (2+cos b)sin a, sin b: smallest singular
    value of the 4x3 jet matrix on a 201^2 grid (paper: >= 0.447); analytic jets vs finite
    differences.
 B  T^3, the 5 first-order functions of the paper: same on a 41^3 grid (paper: >= 0.164).
 C  T^d, d=2..6: constant + iterated-torus embedding T^d -> R^{d+1}: d+2 functions span 1-jets.
 D  S^d, d=2..5: the d+1 coordinate functions: 1-jets span (singular values = 1).
 E  radial projection: F, dF independent <=> d(F/|F|) injective; derivative formula vs FD.
 F  T^2 with 3 first-order functions: det(F, F_a, F_b) changes sign for all 300 random
    trigonometric triples (paper: 300 triples, all change sign).
 G  T^3, r=2, ten twisted trigonometric functions: full 10x10 jet determinant equals
    -4 q_A(t) q_B(t); min q_A ~ 0.389 (paper), min q_B = 4 - 1/2 - 2 sqrt 2 = 0.6716 (paper);
    determinant checked on a 33^3 grid.

Prints the quantities above with paper values and PASS/FAIL lines.
Usage: python3 exp_n7_probe_number_bounds.py   (about 15 s).
"""
import os
import sys
import time

for v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[v] = "1"
import numpy as np

t0 = time.time()
rng = np.random.default_rng(118)
checks, data = {}, {}


def smin(M):
    return np.linalg.svd(M, compute_uv=False)[..., -1]


def fd_jet1(f, x, h=1e-5):
    d = len(x)
    g = [(f(x + h * e) - f(x - h * e)) / (2 * h) for e in np.eye(d)]
    return np.stack([f(x)] + g, axis=-1)


# ---------- A: T^2 ----------
def t2(x):
    a, b = x[..., 0], x[..., 1]
    return np.stack([np.ones_like(a), (2 + np.cos(b)) * np.cos(a), (2 + np.cos(b)) * np.sin(a),
                     np.sin(b)], -1)


def t2_jet(x):
    a, b = x[..., 0], x[..., 1]
    F = t2(x)
    Fa = np.stack([0 * a, -(2 + np.cos(b)) * np.sin(a), (2 + np.cos(b)) * np.cos(a), 0 * a], -1)
    Fb = np.stack([0 * a, -np.sin(b) * np.cos(a), -np.sin(b) * np.sin(a), np.cos(b)], -1)
    return np.stack([F, Fa, Fb], -1)  # ... x 4 x 3


g = np.linspace(0, 2 * np.pi, 201)
A, B = np.meshgrid(g, g, indexing="ij")
X2 = np.stack([A, B], -1).reshape(-1, 2)
s2 = smin(t2_jet(X2))
fd_err2 = max(np.abs(fd_jet1(t2, x) - t2_jet(x)).max() for x in rng.uniform(0, 7, (50, 2)))
data["A_T2_sigma_min"] = float(s2.min()); data["A_T2_fd_err"] = float(fd_err2)
checks["A_T2_four_probes_span"] = bool(s2.min() > 0.3 and fd_err2 < 1e-8)


# ---------- B: T^3 ----------
def t3(x):
    a, b, c = x[..., 0], x[..., 1], x[..., 2]
    R = 4 + (2 + np.cos(c)) * np.cos(b)
    return np.stack([np.ones_like(a), R * np.cos(a), R * np.sin(a), (2 + np.cos(c)) * np.sin(b),
                     np.sin(c)], -1)


def t3_jet(x):
    a, b, c = x[..., 0], x[..., 1], x[..., 2]
    r = 2 + np.cos(c); R = 4 + r * np.cos(b); z = 0 * a
    Fa = np.stack([z, -R * np.sin(a), R * np.cos(a), z, z], -1)
    Fb = np.stack([z, -r * np.sin(b) * np.cos(a), -r * np.sin(b) * np.sin(a), r * np.cos(b), z], -1)
    Fc = np.stack([z, -np.sin(c) * np.cos(b) * np.cos(a), -np.sin(c) * np.cos(b) * np.sin(a),
                   -np.sin(c) * np.sin(b), np.cos(c)], -1)
    return np.stack([t3(x), Fa, Fb, Fc], -1)


g3 = np.linspace(0, 2 * np.pi, 41)
X3 = np.stack(np.meshgrid(g3, g3, g3, indexing="ij"), -1).reshape(-1, 3)
s3 = smin(t3_jet(X3))
fd_err3 = max(np.abs(fd_jet1(t3, x) - t3_jet(x)).max() for x in rng.uniform(0, 7, (50, 3)))
data["B_T3_sigma_min"] = float(s3.min()); data["B_T3_fd_err"] = float(fd_err3)
checks["B_T3_five_probes_span"] = bool(s3.min() > 0.1 and fd_err3 < 1e-8)


# ---------- C: T^d iterated torus ----------
def iter_torus(x):
    """Embedding T^d -> R^{d+1}: v_1 = (cos x_d? ...) built recursively with radii 2^k."""
    d = x.shape[-1]
    # start with the circle in the plane of the last coordinate
    P = np.stack([2 + np.cos(x[..., d - 1]), np.sin(x[..., d - 1])], -1)  # first coord > 0
    for k in range(d - 2, -1, -1):
        rad = P[..., 0] + 2.0 ** (d - k)  # positive radius
        P = np.concatenate([np.stack([rad * np.cos(x[..., k]), rad * np.sin(x[..., k])], -1),
                            P[..., 1:]], -1)
    return P


resC = {}
okC = True
for d in range(2, 7):
    f = lambda x: np.concatenate([np.ones(x.shape[:-1] + (1,)), iter_torus(x)], -1)
    pts = rng.uniform(0, 2 * np.pi, (3000 if d < 5 else 1500, d))
    sm = min(smin(fd_jet1(f, p)) for p in pts)
    resC[d] = float(sm)
    okC &= sm > 1e-3
data["C_Td_sigma_min_random_points"] = resC
checks["C_Td_d_plus_2_probes"] = bool(okC)

# ---------- D: S^d coordinates ----------
okD = True; resD = {}
for d in range(2, 6):
    worst = np.inf
    for _ in range(300):
        p = rng.normal(size=d + 1); p /= np.linalg.norm(p)
        Q, _ = np.linalg.qr(np.column_stack([p, rng.normal(size=(d + 1, d))]))
        T = Q[:, 1:]  # orthonormal tangent frame; jets of coordinate functions: rows (p_k, T_k.)
        J = np.column_stack([p, T])  # (d+1) x (d+1) jet matrix
        worst = min(worst, smin(J))
    resD[d] = float(worst); okD &= abs(worst - 1) < 1e-10
data["D_Sd_sigma_min"] = resD
checks["D_Sd_coordinates_span"] = bool(okD)

# ---------- E: radial projection ----------
okE = True; errE = 0.0
for _ in range(200):
    K, d = rng.integers(3, 7), rng.integers(1, 4)
    W = rng.normal(size=(K, d)); V = rng.normal(size=K)
    F = lambda x: V + np.sin(W @ x) + 0.3 * np.cos((W ** 2) @ x)
    Gm = lambda x: F(x) / np.linalg.norm(F(x))
    x = rng.normal(size=d)
    J = fd_jet1(F, x)
    Fx, D = J[:, 0], J[:, 1:]
    P = D - np.outer(Fx, Fx @ D) / (Fx @ Fx)
    dG_formula = P / np.linalg.norm(Fx)
    dG_fd = fd_jet1(Gm, x)[:, 1:]
    errE = max(errE, np.abs(dG_formula - dG_fd).max())
    okE &= np.linalg.matrix_rank(J, 1e-9) == 1 + np.linalg.matrix_rank(dG_formula, 1e-9)
data["E_radial_projection_fd_err"] = float(errE)
checks["E_radial_projection_rank_identity"] = bool(okE and errE < 1e-6)

# ---------- F: T^2, K = 3 always degenerate ----------
ga = np.linspace(0, 2 * np.pi, 120, endpoint=False)
AA, BB = np.meshgrid(ga, ga, indexing="ij")
freqs = [(m, n) for m in range(-2, 3) for n in range(-2, 3)]
deg_all = True
for trial in range(300):
    C = rng.normal(size=(3, len(freqs), 2))
    F = np.zeros((3,) + AA.shape); Fa = np.zeros_like(F); Fb = np.zeros_like(F)
    for k, (m, n) in enumerate(freqs):
        ph = m * AA + n * BB
        for i in range(3):
            F[i] += C[i, k, 0] * np.cos(ph) + C[i, k, 1] * np.sin(ph)
            Fa[i] += m * (-C[i, k, 0] * np.sin(ph) + C[i, k, 1] * np.cos(ph))
            Fb[i] += n * (-C[i, k, 0] * np.sin(ph) + C[i, k, 1] * np.cos(ph))
    det = np.einsum("ixy,ixy->xy", F, np.cross(Fa, Fb, axis=0))
    deg_all &= bool(det.min() < 0 < det.max())
checks["F_T2_three_probes_degenerate_random"] = bool(deg_all)
data["F_trials"] = 300

# ---------- G: T^3, r = 2, K = 10 twisted family ----------
al = np.array([1., 1, 1, 0]); be = np.array([-1., 0, 1, 1])


def g_fun(t):
    c, s = np.cos(t), np.sin(t)
    g = np.stack([1 + 2 * s, -1 + 2 * c, 2 * c, -s], -1)
    g1 = np.stack([2 * c, -2 * s, -2 * s, -c], -1)
    g2 = np.stack([-2 * s, -2 * c, -2 * c, s], -1)
    h, h1, h2 = -2 * c + s, 2 * s + c, 2 * c - s
    return g, g1, g2, h, h1, h2


def probes10(x):
    """10 probes on T^3 at points x (..., 3): 1, g_j(t) cos/sin(al_j x + be_j y), h(t)."""
    X, Y, Tt = x[..., 0], x[..., 1], x[..., 2]
    g, _, _, h, _, _ = g_fun(Tt)
    out = [np.ones_like(X)]
    for j in range(4):
        th = al[j] * X + be[j] * Y
        out += [g[..., j] * np.cos(th), g[..., j] * np.sin(th)]
    out.append(h)
    return np.stack(out, -1)


def jet2_fd(f, x, h=1e-4):
    """2-jet (value, 3 first, 6 second derivatives) by central differences."""
    E = np.eye(3)
    v = f(x); cols = [v]
    for i in range(3):
        cols.append((f(x + h * E[i]) - f(x - h * E[i])) / (2 * h))
    for i in range(3):
        for j in range(i, 3):
            if i == j:
                cols.append((f(x + h * E[i]) - 2 * v + f(x - h * E[i])) / h ** 2)
            else:
                cols.append((f(x + h * E[i] + h * E[j]) - f(x + h * E[i] - h * E[j])
                             - f(x - h * E[i] + h * E[j]) + f(x - h * E[i] - h * E[j])) / (4 * h * h))
    return np.stack(cols, -1)


def jet2_exact(x):
    X, Y, Tt = x[..., 0], x[..., 1], x[..., 2]
    g, g1, g2, h, h1, h2 = g_fun(Tt)
    rows = [np.stack([np.ones_like(X)] + [0 * X] * 9, -1)]
    for j in range(4):
        th = al[j] * X + be[j] * Y; a, b = al[j], be[j]
        for (f, fp) in ((np.cos(th), -np.sin(th)), (np.sin(th), np.cos(th))):
            # derivatives of G(t) * f(theta): d/dx -> a f', d/dy -> b f', f'' = -f
            G, G1, G2 = g[..., j], g1[..., j], g2[..., j]
            rows.append(np.stack([G * f, a * G * fp, b * G * fp, G1 * f,
                                  -a * a * G * f, -a * b * G * f, a * G1 * fp,
                                  -b * b * G * f, b * G1 * fp, G2 * f], -1))
    rows.append(np.stack([h, 0 * X, 0 * X, h1, 0 * X, 0 * X, 0 * X, 0 * X, 0 * X, h2], -1))
    return np.stack(rows, -2)  # ... x 10 x 10


xs = rng.uniform(0, 2 * np.pi, (40, 3))
fd_errG = max(np.abs(jet2_fd(probes10, x) - jet2_exact(x)).max() for x in xs)
gG = np.linspace(0, 2 * np.pi, 33)
XG = np.stack(np.meshgrid(gG, gG, gG, indexing="ij"), -1).reshape(-1, 3)
detG = np.linalg.det(jet2_exact(XG))
tt = np.linspace(0, 2 * np.pi, 4001)
c, s = np.cos(tt), np.sin(tt)
qB = c * s - 2 * c + 2 * s + 4
qA = -4 * c ** 3 + 8 * c ** 2 * s + 6 * c ** 2 - 2 * c * s + s + 2
# the full determinant equals +- (det of the 4x4 odd block)(det of the 5x5 even block) = +-4 qA qB
Tsub = XG[:, 2]
cT, sT = np.cos(Tsub), np.sin(Tsub)
ratio = detG / (4 * (-4 * cT ** 3 + 8 * cT ** 2 * sT + 6 * cT ** 2 - 2 * cT * sT + sT + 2)
                * (cT * sT - 2 * cT + 2 * sT + 4))
data["G_T3_r2_fd_err"] = float(fd_errG)
data["G_T3_r2_min_abs_det_grid"] = float(np.abs(detG).min())
data["G_T3_r2_min_qA_qB_fine"] = [float(qA.min()), float(qB.min())]
data["G_T3_r2_det_over_4qAqB_range"] = [float(ratio.min()), float(ratio.max())]
checks["G_T3_r2_ten_probes_frame"] = bool(fd_errG < 1e-4 and qA.min() > 0.3 and qB.min() > 0.3
                                          and np.all(np.sign(detG) == np.sign(detG[0]))
                                          and np.abs(np.abs(ratio) - 1).max() < 1e-2)

runtime = time.time() - t0
print(f"A  T^2 sigma_min = {data['A_T2_sigma_min']:.4f}   (paper: 0.447); FD err {data['A_T2_fd_err']:.1e}")
print(f"B  T^3 sigma_min = {data['B_T3_sigma_min']:.4f}   (paper: 0.164); FD err {data['B_T3_fd_err']:.1e}")
print("C  T^d sigma_min at random points: "
      + ", ".join(f"d={d}: {v:.4f}" for d, v in data["C_Td_sigma_min_random_points"].items()))
print("D  S^d sigma_min: " + ", ".join(f"d={d}: {v:.12f}" for d, v in data["D_Sd_sigma_min"].items()))
print(f"E  radial projection derivative, max FD err = {data['E_radial_projection_fd_err']:.1e}")
print(f"F  {data['F_trials']} random triples on T^2, all with a sign change of det(F,F_a,F_b): "
      f"{checks['F_T2_three_probes_degenerate_random']}   (paper: all 300)")
qa, qb = data["G_T3_r2_min_qA_qB_fine"]
print(f"G  min q_A = {qa:.4f} (paper: 0.389), min q_B = {qb:.4f} "
      f"(paper: 4 - 1/2 - 2 sqrt2 = {3.5 - 2 * np.sqrt(2):.4f}); "
      f"det/(4 q_A q_B) in [{data['G_T3_r2_det_over_4qAqB_range'][0]:.6f}, "
      f"{data['G_T3_r2_det_over_4qAqB_range'][1]:.6f}]; min |det| on 33^3 grid = "
      f"{data['G_T3_r2_min_abs_det_grid']:.4f}; FD err {data['G_T3_r2_fd_err']:.1e}")
checks["G_qA_qB_paper_values"] = bool(abs(qa - 0.389) < 5e-4 and abs(qb - (3.5 - 2 * np.sqrt(2))) < 1e-6)
checks["A_B_paper_values"] = bool(abs(data["A_T2_sigma_min"] - 0.447) < 5e-4
                                  and abs(data["B_T3_sigma_min"] - 0.164) < 1e-3)
checks["runtime_under_60s"] = bool(runtime < 60)
for k, v in checks.items():
    print(f"[{'PASS' if v else 'FAIL'}] {k}")
all_passed = all(checks.values())
print(f"runtime {runtime:.1f} s")
print(f"all checks passed: {all_passed}")
sys.exit(0 if all_passed else 1)
