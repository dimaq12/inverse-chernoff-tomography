# Numerical experiments: identification from Chernoff approximations

These scripts reproduce Experiments N1 to N10, listed in the appendix "Numerical experiments" of
the paper *Identification of differential operators from Chernoff approximations: stability,
numbers of test functions and the Duhamel bias*. They also reproduce the numerical observations
in the body of the paper that cite these experiments.

Each script prints the value it computes next to the value the paper reports, then PASS/FAIL lines
for its checks, and ends with `all checks passed: True`. The exit status is 0 exactly when all
checks pass. Random seeds are fixed.

## Running the scripts

```
pip install -r requirements.txt
python3 exp_n1_stability_duhamel.py
python3 exp_n2_bias_correction.py --full   # adds the 1e-8 accuracy target (a few minutes)
```

In default mode each script finishes in under 30 seconds on a laptop.

## Scripts

| script | paper item | expected key output | time |
|---|---|---|---|
| `exp_n1_stability_duhamel.py` | N1: stability, inversion, gauge, Duhamel B and c1, alpha-collapse, ranks (parts V1-V5) | 400 stability checks with no violation. Estimator order ~1.0. Inversion error ~2e-13. B errors 4.5e-5 (Duhamel) vs 7.7e-2 (commuting shortcut). alpha_n -> 1. Ranks 4 (generator data) and 6 (trajectory) | 1 s |
| `exp_n2_bias_correction.py` | N2: bias correction, Richardson and Romberg (Subsection "Numerical application", error table, step-count table) | Parameter errors for raw / Richardson / oracle / plug-in / Romberg estimators. Norms of c1: 0.04544 and 0.00993. Step counts for targets 1e-4 and 1e-6 (and 1e-8 with `--full`, about 2.5 min). Noise crossovers 1.2e-3 and 7.7e-5 | 4 s |
| `exp_n3_jet_frames.py` | N3: jet frames on T^2 and S^2..S^5, characters, Clifford-torus search | T^2 determinant = 6 + 2cos 2y + sin 2y, minimum >= 6 - sqrt 5. S^2 determinant = -4cos^4 a. Character families always singular. Cubic forms of rank 10 on S^2 | 8 s |
| `exp_n4_nonlinear_cole_hopf.py` | N4: Cole-Hopf transfer, viscosity, porous-medium exponent | Transfer exact up to round-off (~1e-15). Viscosity estimate 0.5000. O(t) rate. Porous exponent errors 1e-7..1e-4 | <1 s |
| `exp_n5_one_probe_conditioning.py` | N5: conditioning with one test function, moment-rank exponents | Ranks 4 / 6. Singular-value exponents delta^1, delta^2, delta^3 with multiplicities from the moment ranks. Smallest exponent ~3.0 | 8 s |
| `exp_n6_torus_probe_number.py` | N6: P_2(T^2) = 6 cross-check on a 1024^2 grid | min det = 3.76394 >= 6 - sqrt 5. Closed form matches to ~1e-13. Control family changes sign | 6 s |
| `exp_n7_probe_number_bounds.py` | N7: first-order test-function families, radial projection, ten test functions on T^3 | sigma_min 0.447 (T^2) and 0.164 (T^3). Random triples on T^2 always change sign. Minima 0.389 and 4 - 1/2 - 2 sqrt 2 in part G | 23 s |
| `exp_n8_positivity_order.py` | N8: mixtures of splittings, Euler-type mixtures, word coefficients | Word coefficients agree to 1e-13. Local slopes 2.96 / 2.02 / 3.01. Positive order-p constructions of orders 1..4 | 1 s |
| `exp_n9_exact_rate_order_k.py` | N9: order-k expansion, exact rate, order-k Richardson, quaternion example | n^k error -> norm of B_k. Observed order k, and k+1 after Richardson. B_k(pi) = 0 in the quaternion example | <1 s |
| `exp_n10_aliasing_zeros.py` | N10: zeros of B, aliasing, strip criterion, two-time separation, the l^2 example | B = 0 exactly on aliased support. Principal logarithm recovers L in the strip. A second time separates aliased generators. Three-cycle identities in exact rational arithmetic | <1 s |

## Notes on agreement with the paper

Experiment N2 has some deviations, all at the double-precision round-off floor:

- The Romberg column at n >= 64 is not checked. The script prints the ratio of the Richardson error
  to its bound both over the full scan and over n <= 256 (where it is [0.32, 0.34]).
- With `--full`, the step counts for the 1e-8 target are printed but not checked: the raw-estimator
  counts there depend on round-off.
