#!/usr/bin/env python3
"""Experiment N3: jet frames (test-function families whose 2-jets span) on T^2 and S^d.

Reproduces Experiment N3 of the paper "Identification of differential operators from Chernoff approximations:
stability, numbers of test functions and the Duhamel bias"; see the proposition
"Second-order test-function numbers on T^2 and S^2" and the proposition on the failure of
linear T^d-equivariant families.  Checks (all numerical):
  1. T^2, De Leo's family (1, R(x) v(y)): the 2-jet determinant equals 6 + 2 cos 2y + sin 2y on a
     400 x 400 grid and is >= 6 - sqrt5 > 3.
  2. S^2, quadratic forms 1, x^2, y^2, xy, xz, yz: the 2-jet determinant in the chart
     (sin a, cos a sin b, cos a cos b) equals -4 cos^4 a.
  3. S^d, d = 2..5: the (d+1)(d+2)/2 quadratic forms restricted to S^d have an invertible 2-jet
     matrix at random points, with the same smallest singular value in an orthonormal frame
     (O(d+1)-invariance).
  4. Torus characters: three symmetric pairs of characters always give a singular 2-jet matrix.
  5. Projections of the nine products (1, cos a, sin a) x (1, cos b, sin b) to six test functions:
     a smoothed max-min optimisation of the jet determinant finds no robust frame (relative
     margin ~ 0).  Evidence only.
  6. S^2, r = 3: the ten cubic forms restricted to S^2 span J^3 at the north pole (rank 10).
Prints the key numbers next to the values stated in the paper, PASS/FAIL lines, and exits with
status 0 iff all checks pass.

Usage:  python3 exp_n3_jet_frames.py        (a few seconds)
"""
import os
os.environ.setdefault("OMP_NUM_THREADS", "1")
import math
import sys
import time

import numpy as np
from scipy.optimize import minimize

T0 = time.time()
rng = np.random.default_rng(114)
checks, data = {}, {}

# ---------- 1. torus ----------
def torus_jets(a, b):
    """rows: probes; cols: (u, u_a, u_b, u_aa, u_ab, u_bb)."""
    ca, sa, c2, s2 = np.cos(a), np.sin(a), np.cos(2 * a), np.sin(2 * a)
    C, S = np.cos(b), np.sin(b)
    z = np.zeros_like(a)
    def sep(p, q, r, s):  # p,q,r,s = (f,f1,f2) triples
        return np.stack([p[0]*q[0]+r[0]*s[0], p[1]*q[0]+r[1]*s[0], p[0]*q[1]+r[0]*s[1],
                         p[2]*q[0]+r[2]*s[0], p[1]*q[1]+r[1]*s[1], p[0]*q[2]+r[0]*s[2]], -1)
    one = (z + 1, z, z); zero = (z, z, z)
    cosm = lambda n: (np.cos(n*a), -n*np.sin(n*a), -n*n*np.cos(n*a))
    sinm = lambda n: (np.sin(n*a), n*np.cos(n*a), -n*n*np.sin(n*a))
    aff = lambda al, be, ga: (al + be*C + ga*S, -be*S + ga*C, -be*C - ga*S)
    const = lambda c: (z + c, z, z)
    rows = [sep(one, one, zero, zero),
            sep(cosm(1), aff(1, 0, 1), sinm(1), const(-1)),
            sep(sinm(1), aff(1, 0, 1), cosm(1), const(1)),
            sep(cosm(2), aff(-2, 0, -1), sinm(2), aff(-1, -1, -1)),
            sep(sinm(2), aff(-2, 0, -1), cosm(2), aff(1, 1, 1)),
            sep(one, aff(0, 1, -3), zero, zero)]
    return np.stack(rows, -2)

n = 400
g = np.linspace(0, 2 * np.pi, n, endpoint=False)
A, B = np.meshgrid(g, g, indexing="ij")
D = np.linalg.det(torus_jets(A, B))
err = np.abs(D - (6 + 2 * np.cos(2 * B) + np.sin(2 * B))).max()
data["torus_det_formula_maxerr"] = float(err)
data["torus_det_min"] = float(D.min())
checks["torus_det_formula"] = bool(err < 1e-9)
checks["torus_det_positive"] = bool(D.min() >= 6 - np.sqrt(5) - 1e-9)

# ---------- 2. sphere chart ----------
def sphere_jets(a, b):
    sa, ca, S, C = np.sin(a), np.cos(a), np.sin(b), np.cos(b)
    # probes 1, X^2, Y^2, XY, XZ, YZ with X=sin a, Y=cos a sin b, Z=cos a cos b
    def prod(f, g):  # f(a)-triple times g(b)-triple -> jet
        return np.stack([f[0]*g[0], f[1]*g[0], f[0]*g[1], f[2]*g[0], f[1]*g[1], f[0]*g[2]], -1)
    one_a = (np.ones_like(a), 0*a, 0*a); one_b = (np.ones_like(b), 0*b, 0*b)
    s2 = (sa**2, 2*sa*ca, 2*(ca**2 - sa**2)); c2 = (ca**2, -2*sa*ca, -2*(ca**2 - sa**2))
    sc = (sa*ca, ca**2 - sa**2, -4*sa*ca)
    S2 = (S**2, 2*S*C, 2*(C**2 - S**2)); SC = (S*C, C**2 - S**2, -4*S*C)
    Sb = (S, C, -S); Cb = (C, -S, -C)
    rows = [prod(one_a, one_b), prod(s2, one_b), prod(c2, S2), prod(sc, Sb), prod(sc, Cb), prod(c2, SC)]
    return np.stack(rows, -2)

aa = rng.uniform(-np.pi, np.pi, 2000); bb = rng.uniform(-np.pi, np.pi, 2000)
Ds = np.linalg.det(sphere_jets(aa, bb))
errs = np.abs(Ds + 4 * np.cos(aa) ** 4).max()
data["sphere_chart_det_maxerr"] = float(errs)
checks["sphere_chart_det_formula"] = bool(errs < 1e-9)

# ---------- 3. S^d intrinsic jets of quadratic forms ----------
def sphere_quadratic_sigma(d, npts):
    """Smallest singular value of the N(d) x N(d) jet matrix of the basis of quadratic forms
    on R^{d+1}, restricted to S^d, in geodesic normal coordinates with an orthonormal frame:
    value p^T A p, gradient 2 e_i^T A p, Hessian 2 (e_i^T A e_j - delta_ij p^T A p)."""
    D1 = d + 1
    basis = []
    for i in range(D1):
        for j in range(i, D1):
            E = np.zeros((D1, D1)); E[i, j] = E[j, i] = (1.0 if i == j else 1/np.sqrt(2))
            basis.append(E)
    sig = []
    for _ in range(npts):
        Q, _r = np.linalg.qr(rng.standard_normal((D1, D1)))
        p, frame = Q[:, 0], Q[:, 1:]
        rows = []
        for A in basis:
            val = p @ A @ p
            grad = 2 * frame.T @ A @ p
            H = 2 * (frame.T @ A @ frame - val * np.eye(d))
            iu = np.triu_indices(d); w = np.where(iu[0] == iu[1], 1.0, np.sqrt(2))
            rows.append(np.concatenate([[val], grad, w * H[iu]]))
        M = np.array(rows)
        sig.append(np.linalg.svd(M, compute_uv=False).min())
    return np.array(sig)

for d in range(2, 6):
    s = sphere_quadratic_sigma(d, 200)
    data[f"S{d}_sigma_min_range"] = [float(s.min()), float(s.max())]
    checks[f"S{d}_quadratic_frame"] = bool(s.min() > 1e-3 and s.max() - s.min() < 1e-9)

# ---------- 4. characters ----------
bad = 0.0
for _ in range(500):
    m = rng.integers(-4, 5, 3).astype(float); nn = rng.integers(-4, 5, 3).astype(float)
    th = rng.uniform(0, 2*np.pi, 3)
    rows = []
    for k in range(3):
        c, s = np.cos(th[k]), np.sin(th[k])
        rows.append([c, -m[k]*s, -nn[k]*s, -m[k]**2*c, -m[k]*nn[k]*c, -nn[k]**2*c])
        rows.append([s, m[k]*c, nn[k]*c, -m[k]**2*s, -m[k]*nn[k]*s, -nn[k]**2*s])
    M = np.array(rows)
    bad = max(bad, abs(np.linalg.det(M)) / max(1.0, np.prod(np.linalg.norm(M, axis=1))))
data["characters_max_rel_det"] = float(bad)
checks["characters_always_singular"] = bool(bad < 1e-10)

# ---------- 5. Clifford projections ----------
def clifford_J(a, b):
    def j1(t):
        o = np.zeros_like(t)
        return np.stack([np.stack([o+1, o, o], -1), np.stack([np.cos(t), -np.sin(t), -np.cos(t)], -1),
                         np.stack([np.sin(t), np.cos(t), -np.sin(t)], -1)], -2)
    JX, JY = j1(a), j1(b)
    idx = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]
    J = np.zeros(a.shape + (9, 6))
    for i in range(3):
        for k in range(3):
            for c, (p, q) in enumerate(idx):
                J[..., 3*i+k, c] = JX[..., i, p] * JY[..., k, q]
    return J

def clifford_run(seed):
    r = np.random.default_rng(seed)
    g = np.linspace(0, 2*np.pi, 32, endpoint=False)
    A, B = np.meshgrid(g, g, indexing="ij")
    J = clifford_J(A.ravel(), B.ravel())
    gf = np.linspace(0, 2*np.pi, 160, endpoint=False)
    Af, Bf = np.meshgrid(gf, gf, indexing="ij")
    Jf = clifford_J(Af.ravel(), Bf.ravel())
    def obj(p, beta):
        P = p.reshape(6, 9) / np.linalg.norm(p)
        d = np.linalg.det(np.einsum("ij,pjk->pik", P, J)); d *= np.sign(d.mean()) or 1
        return np.log(np.mean(np.exp(-beta * d))) / beta
    p = r.standard_normal(54)
    for beta in [50, 400, 3000]:
        p = minimize(lambda q: obj(q, beta), p, method="L-BFGS-B", options={"maxiter": 150}).x
    P = p.reshape(6, 9) / np.linalg.norm(p)
    d = np.linalg.det(np.einsum("ij,pjk->pik", P, Jf)); d *= np.sign(d.mean()) or 1
    return float(d.min() / np.abs(d).max())

margins = [clifford_run(s) for s in range(4)]
data["clifford_best_relative_margin_160grid"] = margins
checks["clifford_no_robust_frame_found"] = bool(max(margins) < 1e-3)

# ---------- 6. S^2, cubic forms, J^3 at the north pole ----------
# Taylor coefficients of P(x, y, sqrt(1 - x^2 - y^2)) up to order 3 at 0:
# z = 1 - (x^2+y^2)/2 + O(4), z^2 = 1 - x^2 - y^2, z^3 = 1 - 3(x^2+y^2)/2 + O(4).
zpow = {0: {(0, 0): 1.0}, 1: {(0, 0): 1.0, (2, 0): -0.5, (0, 2): -0.5},
        2: {(0, 0): 1.0, (2, 0): -1.0, (0, 2): -1.0}, 3: {(0, 0): 1.0, (2, 0): -1.5, (0, 2): -1.5}}
monos = [(i, j, 3-i-j) for i in range(4) for j in range(4-i)]
jidx = [(i, j) for i in range(4) for j in range(4-i)]
M3 = np.zeros((len(monos), len(jidx)))
for r_, (i, j, k) in enumerate(monos):
    for (p, q), c in zpow[k].items():
        if i+p+j+q <= 3:
            M3[r_, jidx.index((i+p, j+q))] += c
rank3 = np.linalg.matrix_rank(M3)
data["S2_cubic_jet_rank_north_pole"] = int(rank3)
checks["S2_cubic_spans_J3"] = bool(rank3 == 10 and len(monos) == 10)

data["runtime_s"] = time.time() - T0
print("Experiment N3 (inverse Chernoff identification): jet frames")
print(f"  T^2 jet determinant vs 6 + 2cos2y + sin2y: max deviation {data['torus_det_formula_maxerr']:.1e} (paper: identity)")
print(f"  T^2 minimum of the jet determinant: {data['torus_det_min']:.6f} (paper: >= 6 - sqrt5 = {6 - math.sqrt(5):.6f})")
print(f"  S^2 chart determinant vs -4 cos^4 a: max deviation {data['sphere_chart_det_maxerr']:.1e} (paper: identity)")
for d in range(2, 6):
    lo, hi = data[f"S{d}_sigma_min_range"]
    print(f"  S^{d} quadratic forms: smallest singular value {lo:.10f} .. {hi:.10f} over 200 random points")
print(f"  characters: max relative |det| {data['characters_max_rel_det']:.1e} (paper: always singular)")
print("  Clifford projections, best relative margin per start: " + ", ".join(f"{m:.1e}" for m in margins))
print(f"  S^2 cubic forms: rank of the 3-jet matrix at the north pole {data['S2_cubic_jet_rank_north_pole']} (expected 10)")
print()
for k, v in checks.items():
    print(f"[{'PASS' if v else 'FAIL'}] {k}")
ok = all(checks.values())
print(f"runtime {data['runtime_s']:.1f} s")
print(f"all checks passed: {ok}")
sys.exit(0 if ok else 1)
