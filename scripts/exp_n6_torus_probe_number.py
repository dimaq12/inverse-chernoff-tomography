#!/usr/bin/env python3
"""Experiment N6: numerical cross-check of P_2(T^2) = 6.

Paper: "Identification of differential operators from Chernoff approximations:
stability, numbers of test functions and the Duhamel bias",
appendix "Numerical experiments", row N6 ("P_2(T^2)=6 cross-check on a 1024^2 grid,
6 checks"), supporting Proposition "Second-order test-function numbers on T^2 and S^2",
item 1.

Six periodic test functions on T^2: u_0 = 1 and (u_1, ..., u_5) = R(x) v(y) with
R(x) = diag(rot x, rot 2x, 1) and
v(y) = (1 + sin y, 1, -2 - sin y, 1 + cos y + sin y, cos y - 3 sin y)
(De Leo's critical-dimension free map). Their 2-jets (f, f_x, f_y, f_xx, f_xy, f_yy) are
evaluated exactly (product-to-sum expansion) on a 1024 x 1024 grid. The paper states that the
6 x 6 jet determinant equals 6 + 2 cos 2y + sin 2y >= 6 - sqrt 5 > 3 everywhere. As a
control, the extension 1, cos x, sin x, cos y, sin y, cos(x+y) of the standard family has a
determinant that changes sign.

Prints: min/max of the determinant, deviation from the closed form, the control family's range,
and PASS/FAIL lines. Usage: python3 exp_n6_torus_probe_number.py   (about 2 s).
"""
import sys
import time

import numpy as np

T0 = time.time()
N = 1024
x = np.arange(N) * 2 * np.pi / N
X, Y = np.meshgrid(x, x, indexing="ij")
C, S = np.cos, np.sin

ALL_OK = True


def check(name, ok, info=""):
    global ALL_OK
    ALL_OK &= bool(ok)
    print(f"[{'PASS' if ok else 'FAIL'}] {name} {info}")


def jets_mode_sum(terms):
    """terms: list of (coef, a, b, kind) for coef * kind(a x + b y), kind in {'c','s'}.
    Returns the 6 jets (f, f_x, f_y, f_xx, f_xy, f_yy) on the grid."""
    J = np.zeros((6,) + X.shape)
    for c, a, b, kind in terms:
        ph = a * X + b * Y
        f = c * (C(ph) if kind == "c" else S(ph))
        fd = c * (-S(ph) if kind == "c" else C(ph))
        J += np.stack([f, a * fd, b * fd, -a * a * f, -a * b * f, -b * b * f])
    return J


# product-to-sum expansions of the six test functions
frame = [
    [(1, 0, 0, "c")],
    # cos x (1 + sin y) - sin x
    [(1, 1, 0, "c"), (0.5, 1, 1, "s"), (-0.5, 1, -1, "s"), (-1, 1, 0, "s")],
    # sin x (1 + sin y) + cos x
    [(1, 1, 0, "s"), (-0.5, 1, 1, "c"), (0.5, 1, -1, "c"), (1, 1, 0, "c")],
    # -cos 2x (2 + sin y) - sin 2x (1 + cos y + sin y)
    [(-2, 2, 0, "c"), (-0.5, 2, 1, "s"), (0.5, 2, -1, "s"),
     (-1, 2, 0, "s"), (-0.5, 2, 1, "s"), (-0.5, 2, -1, "s"), (-0.5, 2, -1, "c"), (0.5, 2, 1, "c")],
    # -sin 2x (2 + sin y) + cos 2x (1 + cos y + sin y)
    [(-2, 2, 0, "s"), (0.5, 2, 1, "c"), (-0.5, 2, -1, "c"),
     (1, 2, 0, "c"), (0.5, 2, 1, "c"), (0.5, 2, -1, "c"), (0.5, 2, 1, "s"), (-0.5, 2, -1, "s")],
    # cos y - 3 sin y
    [(1, 0, 1, "c"), (-3, 0, 1, "s")],
]
# direct values, used to validate the expansions
direct = [np.ones_like(X), C(X) * (1 + S(Y)) - S(X), S(X) * (1 + S(Y)) + C(X),
          -C(2 * X) * (2 + S(Y)) - S(2 * X) * (1 + C(Y) + S(Y)),
          -S(2 * X) * (2 + S(Y)) + C(2 * X) * (1 + C(Y) + S(Y)), C(Y) - 3 * S(Y)]
M = np.stack([jets_mode_sum(t) for t in frame])  # function, jet, grid
expansion_err = max(np.abs(M[k, 0] - direct[k]).max() for k in range(6))
det = np.linalg.det(np.moveaxis(M, (0, 1), (-2, -1)))
formula = 6 + 2 * C(2 * Y) + S(2 * Y)
det_err = np.abs(det - formula).max()

# control family 1, cos x, sin x, cos y, sin y, cos(x + y)
std = [[(1, 0, 0, "c")], [(1, 1, 0, "c")], [(1, 1, 0, "s")], [(1, 0, 1, "c")], [(1, 0, 1, "s")],
       [(1, 1, 1, "c")]]
Ms = np.stack([jets_mode_sum(t) for t in std])
dets = np.linalg.det(np.moveaxis(Ms, (0, 1), (-2, -1)))

print(f"grid {N} x {N}")
print(f"min det = {det.min():.6f}   (paper: 6 - sqrt5 = {6 - np.sqrt(5):.6f}), max det = {det.max():.6f}")
print(f"max |det - (6 + 2cos2y + sin2y)| = {det_err:.2e}")
print(f"control family det range: [{dets.min():.3f}, {dets.max():.3f}]")
check("expansion matches direct values", expansion_err < 1e-12, f"err={expansion_err:.1e}")
check("det equals 6 + 2cos2y + sin2y", det_err < 1e-9)
check("min det >= 3", det.min() >= 3 - 1e-9)
check("min det close to 6 - sqrt5", abs(det.min() - (6 - np.sqrt(5))) < 1e-4)
check("control family det changes sign", dets.min() < 0 < dets.max())
check("runtime under 45 s", time.time() - T0 < 45, f"({time.time() - T0:.1f} s)")
print(f"all checks passed: {ALL_OK}")
sys.exit(0 if ALL_OK else 1)
