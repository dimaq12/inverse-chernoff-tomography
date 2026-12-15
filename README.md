# Identification of differential operators from Chernoff approximations

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25173374.svg)](https://doi.org/10.5281/zenodo.25173374)

Author: Dmitry Serikov (dmitry.serikoff@gmail.com) · Repository: https://github.com/dimaq12/inverse-chernoff-tomography · Zenodo DOI: [10.5281/zenodo.25173374](https://doi.org/10.5281/zenodo.25173374) (all versions: [10.5281/zenodo.25173373](https://doi.org/10.5281/zenodo.25173373))

Lean 4 formalisation accompanying the paper
[*Identification of differential operators from Chernoff approximations: stability, numbers of test functions and the Duhamel bias*](paper/inverse_chernoff_identification.pdf) ([Russian edition](paper/inverse_chernoff_identification_ru.pdf)).

Let $(e^{tL})_{t \ge 0}$ be a $C_0$-semigroup and $(F(t))_{t \ge 0}$ a Chernoff family tangent to
$L$, i.e. $F'(0)f = Lf$ on a core. Given Chernoff data $F(t/n)^n u$ for finitely many test
functions $u = f_1, \dots, f_K$, we ask what they determine about $L$, how stably, from how many
test functions, and with which leading bias at finite $n$. For bounded generators we prove a
Lipschitz stability estimate uniform in $n$, show by single-time aliasing that the small-time
hypothesis is needed, and extend the estimate to unbounded generators on a core under an orbit
bound. We formalise the expansion $F(t/n)^n = e^{tL} + n^{-1} B + O(n^{-2})$ with the Duhamel
coefficient $B$, the exact rate $n^{-k}$ for tangency of order $k$, and a quantitative form of
Neklyudov's inversion of Chernoff's theorem: for bounded generators a uniform operator-norm rate
$\|F(t/n)^n - e^{tL}\| = O(1/n)$ on $[0,T]$ is equivalent to quadratic tangency
$F(s) = e^{sL} + O(s^2)$. For second-order operators we give reconstruction formulas from the
2-jet matrix of the test functions and show that fewer than $(d+1)(d+2)/2$ test functions never
suffice, also on the non-compact space $\mathbb R^d$ with a globally bounded perturbation that
preserves uniform ellipticity.

## Main results

| Result | Lean declaration |
|---|---|
| Lipschitz stability, bounded generators | `ChernoffProductNotes.InverseChernoff.inverse_chernoff_stability` |
| single-time aliasing | `ChernoffProductNotes.InverseChernoff.chernoff_single_time_aliasing` |
| stability on a core, unbounded generators | `ChernoffProductNotes.InverseChernoffUnbounded.inverse_chernoff_vector_stability` |
| Duhamel expansion | `ChernoffProductNotes.InverseChernoffDuhamel.chernoff_power_duhamel_expansion` |
| exact rate for tangency of order $k$ | `ChernoffProductNotes.ChernoffExactRate.chernoff_exact_rate` |
| order barrier for convex mixtures | `ChernoffProductNotes.ChernoffPositivityBarrier.mixture_forward_splitting_order_barrier` |
| rate $O(1/n)$ forces quadratic tangency | `ChernoffProductNotes.QuantitativeNeklyudov.chernoff_rate_forces_quadratic_tangency` |
| quadratic tangency gives rate $O(1/n)$ | `ChernoffProductNotes.QuantitativeNeklyudov.chernoff_rate_of_quadratic_tangency_bounded` |
| one-step consistency for $C_0$-groups without commutativity, for maps $F(s)$ with Lipschitz constant at most one: the rate $O(1/n)$ on $D(L^2)$ forces $O(s)$ | `ChernoffProductNotes.QuantitativeNeklyudov.noncommuting_group_oneStep_linear` |
| one-step consistency for contraction semigroups without commutativity, for maps $F(s)$ with Lipschitz constant at most one: the rate $O(1/n)$ on $D(L^2)$ forces $O(s^{2/3})$ | `ChernoffProductNotes.QuantitativeNeklyudov.noncommuting_dissipative_oneStep_twoThirds` |
| the exponent $2/3$ cannot be improved (commuting self-adjoint example) | `ChernoffProductNotes.QuantitativeNeklyudov.dissipative_twoThirds_sharp_counterexample` |
| zeros of $B$ are aliased spectral pairs | `ChernoffProductNotes.InverseChernoffAliasing.duhamelBias_diagonalizable_eq_zero_iff` |
| one-dimensional operators on a compact space: two test functions never identify the coefficients, keeping ellipticity | `ChernoffProductNotes.InverseChernoff.two_probes_never_identify` |
| compact spaces: fewer test functions than coefficients leave a gauge with values in any open set | `ChernoffProductNotes.InverseChernoffMultiDim.exists_gauge_in_open` |
| $\mathbb R^d$: fewer than $(d+1)(d+2)/2$ test functions leave a globally bounded gauge preserving uniform ellipticity | `ChernoffProductNotes.InverseChernoffMultiDim.exists_bounded_elliptic_coeff_gauge` |
| resolvent rates $O(\sqrt\tau)$ on $D(L)$ and $O(\tau)$ on $D(L^2)$ from a Chernoff product rate | `ChernoffProductNotes.NeklyudovResolventRate.resolvent_rate_of_product_rate` |
| existence of the limit contraction semigroup with resolvent rates under a Lipschitz condition on a dense set (no density of $D(F'(0))$) | `ChernoffProductNotes.NeklyudovResolventRate.neklyudov_quantitative_existence` |
| one test function: stability through the scaled Krylov frame | `ChernoffProductNotes.InverseChernoffConditioning.krylov_stability` |
| one test function: matching instability by a rank-one perturbation | `ChernoffProductNotes.InverseChernoffConditioning.krylov_instability` |
| noisy data: minimax lower bound (Le Cam two-point method) | `ChernoffProductNotes.InverseChernoffConditioning.minimax_lower_sqrt` |
| noisy data: matching upper bound | `ChernoffProductNotes.InverseChernoffConditioning.minimax_upper_sqrt` |
| noisy data: minimax lower bound for estimators using two observation times (the class of the Richardson quotient) | `ChernoffProductNotes.InverseChernoffConditioning.minimax_lower_pow_two_time` |
| $d+2$ periodic functions with spanning 1-jets on $\mathbb T^d$, every $d$ | `ChernoffProductNotes.InverseChernoffTorusProbeNumberGeneral.probeNumber_torus_le` |

In the module `InverseChernoffDissipativeOneStep`, the declarations `norm_sub_le_of_pow_sub_pow_le`,
`commuting_skewAdjoint_oneStep_linear`, `commuting_dissipative_oneStep_twoThirds` and
`dissipative_twoThirds_sharp_counterexample` are scalar lemmas about a single spectral value; the
commuting normal case is reduced to them through the functional calculus on paper. The declarations
`noncommuting_group_oneStep_linear`, `yosida_precursor_defect` and
`noncommuting_dissipative_oneStep_twoThirds` are theorems on an arbitrary real normed space, with no
commutativity and no linearity of $F(s)$ (only Lipschitz constant at most one); the semigroup and its
resolvent enter through explicit hypotheses (semigroup law, contractivity, strong continuity, the
generator and resolvent identities), and the fact that a $C_0$-semigroup satisfies them is not
formalised. This module imports only Mathlib.

Declarations are given by their full names; the formalisation table of the paper lists the
module containing each declaration.
Statements of the paper for which no declaration is cited are proved on paper only.

## Building

The library uses Lean `leanprover/lean4:v4.36.0` and Mathlib (`v4.36.0`, pinned in `lake-manifest.json`), together with the package FracLap (pinned commit).

```
lake exe cache get && lake build
```

The axiom audit prints the axioms of every public theorem and definition of the library:

```
lake env lean AxiomAudit.lean
```

All 894 entries depend at most on the standard axioms `propext`, `Classical.choice` and
`Quot.sound`; there is no `sorry` and no use of `native_decide` (`Lean.ofReduceBool`).

## Contents

| Path | Description |
|---|---|
| `ChernoffProductNotes/` | Lean 4 library, 25 modules (namespace `ChernoffProductNotes`) |
| `ChernoffProductNotes.lean` | root file importing all modules |
| `AxiomAudit.lean` | `#print axioms` for every public declaration |
| `scripts/` | Python scripts reproducing the numerical experiments of the paper (see `scripts/README.md`) |
| `paper/inverse_chernoff_identification.tex`, `.pdf` (`_ru.tex`, `_ru.pdf`) | the paper (English and Russian editions) |

The modules are the minimal set closed under `import` containing the modules cited in the
paper.

## License

Apache License 2.0, see `LICENSE`.
