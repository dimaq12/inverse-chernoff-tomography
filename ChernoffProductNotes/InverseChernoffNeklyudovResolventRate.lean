import Mathlib
import ChernoffProductNotes.InfiniteDimChernoffTheorem
import ChernoffProductNotes.ChernoffUnboundedRate
import ChernoffProductNotes.InverseChernoffQuantitativeNeklyudov
import FracLap.Core.HilleYosidaCorrespondence

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.deprecated false

/-!
# Resolvent convergence with a rate in the inverse Chernoff problem

A. Yu. Neklyudov (Math. Notes 83 (2008) 530–538) identifies the limit generator of Chernoff
products through the resolvent convergence `(z − Z_k)⁻¹ → (z − Z)⁻¹`, where
`Z_k = (n_k/t)(F(t/n_k) − I)`, using Chernoff's `√n` inequality and the semigroups `e^{sZ_k}`.
This module makes that step quantitative for unbounded generators (FracLap contraction
`C₀`-semigroups on a real Banach space). Throughout `Z_τ = τ⁻¹(F(τ) − I)` (`chernoffGen`).

**Part 1. Chernoff's inequality.** `chernoff_sqrt_quantitative`: for a contraction `A`,
`‖Aⁿ f − e^{nτZ_τ} f‖ ≤ √n ‖(A − I) f‖` (from `chernoff_poisson_sqrt_lemma`).

**Part 2. Bounded resolvents as Laplace transforms.** `laplaceResolvent Z μ = ∫₀^∞ e^{-μs} e^{sZ}`
(operator-valued Bochner integral) for `‖e^{sZ}‖ ≤ 1`: `laplaceResolvent_mul`,
`mul_laplaceResolvent` (two-sided inverse of `μ − Z`), `norm_laplaceResolvent_le` (`≤ μ⁻¹`),
`laplaceResolvent_sub` (resolvent identity), `laplaceResolvent_chernoffGen_inverse`.
`norm_laplaceVec_sub_le`: pointwise error `α + βs` gives Laplace error `α/μ + β/μ²`.

**Part 3. Poisson smoothing.** `e^{sZ_τ} g = ∑ₖ pois(s/τ, k) F(τ)ᵏ g`, so
`norm_exp_chernoffGen_apply_sub_le` compares `e^{sZ_τ} g` with any curve `u` that the powers
follow on the grid `kτ`. The smoothing defect `‖∑ₖ pois(s/τ,k) u(kτ) − u(s)‖` is `≤ c√(τs)` for
`c`-Lipschitz `u` (`norm_poisson_smoothing_sub_le_of_lipschitz`) and `≤ 2τs‖L²g‖` for
`u = S(·)g`, `g ∈ D(L²)` (`norm_poisson_smoothing_semigroup_le`; the first moment cancels).

**Part 4. Resolvent rates.** With `‖F(τ)ᵏ g − S(kτ) g‖ ≤ a + b·kτ` for all `k`:
* `resolvent_rate_sqrt` (`g ∈ D(L)`):
  `‖(μ − Z_τ)⁻¹ g − (μ − L)⁻¹ g‖ ≤ (a + ‖Lg‖√τ/2)/μ + (b + ‖Lg‖√τ/2)/μ²`;
* `resolvent_rate_linear` (`g ∈ D(L²)`): `≤ a/μ + (b + 2τ‖L²g‖)/μ²`;
* `resolvent_rate_of_product_rate`: from `‖F(t/n)ⁿ g − S(t) g‖ ≤ K₁t/n + K₂t²/n` (all `t, n`),
  `‖(μ − Z_τ)⁻¹ g − (μ − L)⁻¹ g‖ ≤ τ (K₁/μ + (K₂ + 2‖L²g‖)/μ²)`, rate `O(τ)`;
* `resolvent_rate_of_product_rate_sqrt`: from `K t/n` on `D(L)`, rate `O(√τ)`;
* `resolvent_rate_lipschitz`: the same with any bounded Lipschitz curve `u` in place of an orbit,
  the target being its Laplace transform (no semigroup assumed).

**Part 5. Existence.** `neklyudov_quantitative_existence`: if `F(τ)` are contractions, `τₙ → 0`,
and on a dense set `D` the powers `F(τₙ)ᵏ g` follow bounded Lipschitz curves `u_g` (`u_g(0) = g`)
with error `A_g(n) + B_g(n)·kτₙ → 0`, then there is a contraction `C₀`-semigroup `T` with
`T(t) g = u_g(t)` on `D`, `(μ − Z_{τₙ})⁻¹ → (μ − L_T)⁻¹` strongly, and on `D` the explicit rate
`(A_g(n) + c_g√τₙ/2)/μ + (B_g(n) + c_g√τₙ/2)/μ²`. The limit resolvents form a FracLap
`ContractiveResolvent` (identity, `‖R_μ‖ ≤ μ⁻¹`, dense range from `‖νR_ν g − g‖ ≤ c_g/ν`), and
`T` is its generated semigroup; `T(t) g = u_g(t)` follows from a Trotter–Kato step
(`tendsto_exp_of_tendsto_resolvent`). Unlike Neklyudov's theorem, no density of `D(F'(0))` is
assumed: the Lipschitz rate on the grid replaces it.

References: P. R. Chernoff, J. Funct. Anal. 2 (1968) 238–242; A. Yu. Neklyudov, Math. Notes 83
(2008) 530–538; H. F. Trotter, Pacific J. Math. 8 (1958) 887–919.
-/

open scoped NNReal
open FracLap Filter Topology MeasureTheory Set

namespace ChernoffProductNotes.NeklyudovResolventRate

open ChernoffProductNotes.InfiniteDimChernoff ChernoffProductNotes.InfiniteDimChernoff.Poisson

/-! ## 0. Scalar Laplace integrals and Poisson moments -/

theorem integral_exp_neg_mul_Ioi {μ : ℝ} (hμ : 0 < μ) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-μ * s) = μ⁻¹ := by
  have h := integral_comp_mul_left_Ioi (fun t : ℝ ↦ Real.exp (-t)) 0 hμ
  simp only [mul_zero, integral_exp_neg_Ioi_zero, smul_eq_mul, mul_one] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [neg_mul]

theorem integrableOn_mul_exp_neg_mul {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (fun s : ℝ => s * Real.exp (-μ * s)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := μ)
    (by norm_num) one_pos hμ
  refine h.congr_fun (fun s hs => ?_) measurableSet_Ioi
  simp only [Real.rpow_one]

theorem integral_mul_exp_neg_mul {μ : ℝ} (hμ : 0 < μ) :
    ∫ s in Ioi (0 : ℝ), s * Real.exp (-μ * s) = (μ ^ 2)⁻¹ := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := μ) two_pos hμ
  have e : ∫ t in Ioi (0 : ℝ), t ^ ((2 : ℝ) - 1) * Real.exp (-(μ * t))
      = ∫ s in Ioi (0 : ℝ), s * Real.exp (-μ * s) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    norm_num
  rw [e] at h
  rw [h, Real.Gamma_two, mul_one, one_div, Real.rpow_two, inv_pow]

theorem integrableOn_affine_exp {μ : ℝ} (hμ : 0 < μ) (α β : ℝ) :
    IntegrableOn (fun s : ℝ => Real.exp (-μ * s) * (α + β * s)) (Ioi 0) := by
  have h1 := (exp_neg_integrableOn_Ioi 0 hμ).mul_const α
  have h2 := (integrableOn_mul_exp_neg_mul hμ).const_mul β
  refine IntegrableOn.congr_fun (h1.add h2) (fun s _ => ?_) measurableSet_Ioi
  simp only [Pi.add_apply]; ring

theorem integral_affine_exp {μ : ℝ} (hμ : 0 < μ) (α β : ℝ) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-μ * s) * (α + β * s) = α / μ + β / μ ^ 2 := by
  have h1 := (exp_neg_integrableOn_Ioi 0 hμ).mul_const α
  have h2 := (integrableOn_mul_exp_neg_mul hμ).const_mul β
  have e : (fun s : ℝ => Real.exp (-μ * s) * (α + β * s))
      = fun s => Real.exp (-μ * s) * α + β * (s * Real.exp (-μ * s)) := by
    funext s; ring
  rw [e, integral_add h1 h2, integral_mul_const, integral_const_mul, integral_exp_neg_mul_Ioi hμ,
    integral_mul_exp_neg_mul hμ]
  ring

theorem hasSum_pois (m : ℝ) : HasSum (pois m) 1 :=
  (pois_summable m).hasSum_iff.mpr (tsum_pois m)

/-- First Poisson moment: `∑ₖ pois m k · k = m`. -/
theorem hasSum_pois_mul_nat (m : ℝ) : HasSum (fun k : ℕ => pois m k * k) m := by
  have hs : Summable (fun k : ℕ => (k : ℝ) * q m k) := mul_q_summable m
  have h := (hs.hasSum.mul_left (Real.exp (-m)))
  rw [tsum_mul_q] at h
  have e : Real.exp (-m) * (m * Real.exp m) = m := by
    rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [e] at h
  refine h.congr_fun (fun k => ?_)
  simp only [pois]; ring

theorem hasSum_pois_var (m : ℝ) :
    HasSum (fun k : ℕ => pois m k * ((k : ℝ) - m) ^ 2) m :=
  (pois_mul_sq_summable m).hasSum_iff.mpr (tsum_pois_var m)

/-- Centred first moment: `∑ₖ pois m k · (kτ − mτ) = 0`. -/
theorem hasSum_pois_centered (m τ : ℝ) :
    HasSum (fun k : ℕ => pois m k * ((k : ℝ) * τ - m * τ)) 0 := by
  have h := ((hasSum_pois_mul_nat m).mul_right τ).sub ((hasSum_pois m).mul_right (m * τ))
  rw [one_mul, sub_self] at h
  refine h.congr_fun (fun k => ?_)
  ring

theorem sqrt_mul_le_half {τ s : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) :
    Real.sqrt (τ * s) ≤ Real.sqrt τ / 2 + Real.sqrt τ / 2 * s := by
  rw [Real.sqrt_mul hτ]
  have h1 := Real.sq_sqrt hs
  have h2 := Real.sqrt_nonneg s
  have h3 := Real.sqrt_nonneg τ
  have h4 : Real.sqrt s ≤ (1 + s) / 2 := by nlinarith [sq_nonneg (Real.sqrt s - 1)]
  nlinarith [mul_le_mul_of_nonneg_left h4 h3]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-! ## 1. Chernoff generator and the quantitative `√n` inequality -/

/-- The Chernoff generator `Z_τ = τ⁻¹ (A − I)` of a single step `A = F(τ)`. -/
noncomputable def chernoffGen (τ : ℝ) (A : E →L[ℝ] E) : E →L[ℝ] E := τ⁻¹ • (A - 1)

theorem exp_smul_chernoffGen (τ s : ℝ) (A : E →L[ℝ] E) :
    NormedSpace.exp (s • chernoffGen τ A) = NormedSpace.exp ((s / τ) • (A - 1)) := by
  rw [chernoffGen, smul_smul, div_eq_mul_inv]

/-- `e^{s Z_τ}` is a contraction for a contraction `A` and `s ≥ 0`. -/
theorem norm_exp_smul_chernoffGen_le (A : E →L[ℝ] E) (hA : ‖A‖ ≤ 1) {τ : ℝ} (hτ : 0 < τ)
    {s : ℝ} (hs : 0 ≤ s) : ‖NormedSpace.exp (s • chernoffGen τ A)‖ ≤ 1 := by
  rw [exp_smul_chernoffGen]
  exact norm_exp_smul_sub_one_le_one A hA _ (div_nonneg hs hτ.le)

/-- **Quantitative Chernoff `√n` inequality.** For a contraction `A`, `Z = τ⁻¹(A − I)`, any
`n` and `f`: `‖Aⁿ f − e^{nτZ} f‖ ≤ √n ‖(A − I) f‖`. -/
theorem chernoff_sqrt_quantitative (A : E →L[ℝ] E) (hA : ‖A‖ ≤ 1) {τ : ℝ} (hτ : τ ≠ 0)
    (n : ℕ) (f : E) :
    ‖(A ^ n) f - NormedSpace.exp (((n : ℝ) * τ) • chernoffGen τ A) f‖
      ≤ Real.sqrt n * ‖A f - f‖ := by
  rw [exp_smul_chernoffGen, mul_div_assoc, div_self hτ, mul_one, norm_sub_rev]
  exact chernoff_poisson_sqrt_lemma A hA n f

/-- Poisson representation `e^{s Z_τ} g = ∑ₖ pois(s/τ, k) Aᵏ g`. -/
theorem exp_chernoffGen_apply (A : E →L[ℝ] E) (hA : ‖A‖ ≤ 1) (τ s : ℝ) (g : E) :
    NormedSpace.exp (s • chernoffGen τ A) g = ∑' k : ℕ, pois (s / τ) k • (A ^ k) g := by
  rw [exp_smul_chernoffGen]; exact exp_smul_sub_one_apply A hA _ g


/-! ## 2. Laplace transforms and the resolvent of a bounded contraction generator -/

/-- Laplace transform `∫₀^∞ e^{-μs} u(s) ds` of a vector-valued function. -/
noncomputable def laplaceVec (μ : ℝ) (u : ℝ → E) : E :=
  ∫ s in Ioi (0 : ℝ), Real.exp (-μ * s) • u s

theorem integrableOn_laplace {μ : ℝ} (hμ : 0 < μ) {u : ℝ → E} (hu : Continuous u) {M : ℝ}
    (hM : ∀ s, 0 ≤ s → ‖u s‖ ≤ M) :
    IntegrableOn (fun s => Real.exp (-μ * s) • u s) (Ioi 0) := by
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hμ).mul_const M)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul hu).aestronglyMeasurable.restrict
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hM s (le_of_lt hs)) (Real.exp_pos _).le

/-- **Laplace comparison.** If `‖u(s) − v(s)‖ ≤ α + β s` on `[0, ∞)`, then the Laplace
transforms differ by at most `α/μ + β/μ²`. -/
theorem norm_laplaceVec_sub_le {μ : ℝ} (hμ : 0 < μ) {u v : ℝ → E} (hu : Continuous u)
    (hv : Continuous v) {M N : ℝ} (hM : ∀ s, 0 ≤ s → ‖u s‖ ≤ M) (hN : ∀ s, 0 ≤ s → ‖v s‖ ≤ N)
    {α β : ℝ} (hb : ∀ s, 0 ≤ s → ‖u s - v s‖ ≤ α + β * s) :
    ‖laplaceVec μ u - laplaceVec μ v‖ ≤ α / μ + β / μ ^ 2 := by
  rw [laplaceVec, laplaceVec, ← integral_sub (integrableOn_laplace hμ hu hM)
    (integrableOn_laplace hμ hv hN), ← integral_affine_exp hμ α β]
  refine norm_integral_le_of_norm_le (integrableOn_affine_exp hμ α β)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_))
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hb s (le_of_lt hs)) (Real.exp_pos _).le

/-- The Laplace transform of a constant: `∫₀^∞ e^{-μs} g ds = μ⁻¹ g`. -/
theorem laplaceVec_const {μ : ℝ} (hμ : 0 < μ) (g : E) :
    laplaceVec μ (fun _ => g) = μ⁻¹ • g := by
  rw [laplaceVec, integral_smul_const, integral_exp_neg_mul_Ioi hμ]

/-- The FracLap resolvent is the Laplace transform of the orbit. -/
theorem resolvent_eq_laplaceVec (S : StronglyContinuousContractionSemigroup E)
    (μ : PositiveShift) (g : E) :
    S.resolvent μ g = laplaceVec (μ : ℝ) (fun s => S (Real.toNNReal s) g) :=
  rfl

section Bounded

variable (Z : E →L[ℝ] E)

theorem continuous_exp_smul : Continuous (fun s : ℝ => NormedSpace.exp (s • Z)) :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_exp_smul_const Z s).continuousAt

/-- Operator-valued Laplace integrand `e^{-μs} e^{sZ}`. -/
noncomputable def expIntegrand (μ s : ℝ) : E →L[ℝ] E :=
  Real.exp (-μ * s) • NormedSpace.exp (s • Z)

theorem continuous_expIntegrand (μ : ℝ) : Continuous (expIntegrand Z μ) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul (continuous_exp_smul Z)

theorem norm_expIntegrand_le (hexp : ∀ s : ℝ, 0 ≤ s → ‖NormedSpace.exp (s • Z)‖ ≤ 1)
    (μ : ℝ) {s : ℝ} (hs : 0 ≤ s) : ‖expIntegrand Z μ s‖ ≤ Real.exp (-μ * s) := by
  rw [expIntegrand, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (hexp s hs)

theorem integrableOn_expIntegrand (hexp : ∀ s : ℝ, 0 ≤ s → ‖NormedSpace.exp (s • Z)‖ ≤ 1)
    {μ : ℝ} (hμ : 0 < μ) : IntegrableOn (expIntegrand Z μ) (Ioi 0) :=
  Integrable.mono' (exp_neg_integrableOn_Ioi 0 hμ)
    (continuous_expIntegrand Z μ).aestronglyMeasurable.restrict
    ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun _ hs => norm_expIntegrand_le Z hexp μ (le_of_lt hs)))

/-- The resolvent `(μ − Z)⁻¹ = ∫₀^∞ e^{-μs} e^{sZ} ds` of a bounded generator of contractions,
as an operator-valued Bochner integral. -/
noncomputable def laplaceResolvent (μ : ℝ) : E →L[ℝ] E :=
  ∫ s in Ioi (0 : ℝ), expIntegrand Z μ s

theorem laplaceResolvent_apply (hexp : ∀ s : ℝ, 0 ≤ s → ‖NormedSpace.exp (s • Z)‖ ≤ 1)
    {μ : ℝ} (hμ : 0 < μ) (g : E) :
    laplaceResolvent Z μ g = laplaceVec μ (fun s => NormedSpace.exp (s • Z) g) := by
  rw [laplaceResolvent, ContinuousLinearMap.integral_apply (integrableOn_expIntegrand Z hexp hμ)]
  rfl

theorem norm_laplaceResolvent_le (hexp : ∀ s : ℝ, 0 ≤ s → ‖NormedSpace.exp (s • Z)‖ ≤ 1)
    {μ : ℝ} (hμ : 0 < μ) : ‖laplaceResolvent Z μ‖ ≤ μ⁻¹ := by
  rw [← integral_exp_neg_mul_Ioi hμ]
  exact norm_integral_le_of_norm_le (exp_neg_integrableOn_Ioi 0 hμ)
    ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun s hs => norm_expIntegrand_le Z hexp μ (le_of_lt hs)))

theorem tendsto_expIntegrand (hexp : ∀ s : ℝ, 0 ≤ s → ‖NormedSpace.exp (s • Z)‖ ≤ 1)
    {μ : ℝ} (hμ : 0 < μ) : Tendsto (expIntegrand Z μ) atTop (𝓝 0) := by
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-μ * t)) atTop (𝓝 0) := by
    have := Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hμ))
    refine this.congr fun t ↦ ?_
    simp only [Function.comp, id, neg_mul]
  refine squeeze_zero_norm' ?_ hexp0
  filter_upwards [eventually_ge_atTop 0] with s hs
  exact norm_expIntegrand_le Z hexp μ hs

theorem integral_deriv_expIntegrand (hexp : ∀ s : ℝ, 0 ≤ s → ‖NormedSpace.exp (s • Z)‖ ≤ 1)
    {μ : ℝ} (hμ : 0 < μ) (f' : ℝ → E →L[ℝ] E) (hf'i : IntegrableOn f' (Ioi 0))
    (hd : ∀ s, HasDerivAt (expIntegrand Z μ) (f' s) s) :
    ∫ s in Ioi (0 : ℝ), f' s = -1 := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ => hd s) hf'i (tendsto_expIntegrand Z hexp hμ)]
  simp [expIntegrand]

theorem hasDerivAt_exp_neg_mul (μ s : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-μ * s)) (Real.exp (-μ * s) * (-μ)) s := by
  simpa using ((hasDerivAt_id s).const_mul (-μ)).exp

/-- `R (μ − Z) = 1` for `R = laplaceResolvent Z μ`. -/
theorem laplaceResolvent_mul (hexp : ∀ s : ℝ, 0 ≤ s → ‖NormedSpace.exp (s • Z)‖ ≤ 1)
    {μ : ℝ} (hμ : 0 < μ) : laplaceResolvent Z μ * ((μ : ℝ) • 1 - Z) = 1 := by
  set Mr : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) := (ContinuousLinearMap.mul ℝ (E →L[ℝ] E)).flip Z
  have hMr : ∀ X, Mr X = X * Z := fun X => rfl
  have hi := integrableOn_expIntegrand Z hexp hμ
  have hd : ∀ s, HasDerivAt (expIntegrand Z μ)
      (Mr (expIntegrand Z μ s) - μ • expIntegrand Z μ s) s := by
    intro s
    have := (hasDerivAt_exp_neg_mul μ s).smul (hasDerivAt_exp_smul_const Z s)
    refine (this : HasDerivAt (expIntegrand Z μ) _ s).congr_deriv ?_
    rw [hMr]
    simp only [expIntegrand, smul_mul_assoc]
    module
  have hi1 : IntegrableOn (fun s => Mr (expIntegrand Z μ s)) (Ioi 0) := Mr.integrable_comp hi
  have hi2 : IntegrableOn (fun s => μ • expIntegrand Z μ s) (Ioi 0) := hi.smul μ
  have h := integral_deriv_expIntegrand Z hexp hμ
    (fun s => Mr (expIntegrand Z μ s) - μ • expIntegrand Z μ s) (hi1.sub hi2) hd
  rw [integral_sub hi1 hi2, integral_smul,
    ContinuousLinearMap.integral_comp_comm Mr hi, hMr] at h
  rw [mul_sub, mul_smul_comm, mul_one]
  change μ • laplaceResolvent Z μ - laplaceResolvent Z μ * Z = 1
  rw [laplaceResolvent]
  calc _ = -((∫ s in Ioi (0 : ℝ), expIntegrand Z μ s) * Z - μ • ∫ s in Ioi (0 : ℝ), expIntegrand Z μ s) := by abel
    _ = 1 := by rw [h, neg_neg]

/-- `(μ − Z) R = 1` for `R = laplaceResolvent Z μ`. -/
theorem mul_laplaceResolvent (hexp : ∀ s : ℝ, 0 ≤ s → ‖NormedSpace.exp (s • Z)‖ ≤ 1)
    {μ : ℝ} (hμ : 0 < μ) : ((μ : ℝ) • 1 - Z) * laplaceResolvent Z μ = 1 := by
  set Ml : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) := ContinuousLinearMap.mul ℝ (E →L[ℝ] E) Z
  have hMl : ∀ X, Ml X = Z * X := fun X => rfl
  have hi := integrableOn_expIntegrand Z hexp hμ
  have hd : ∀ s, HasDerivAt (expIntegrand Z μ)
      (Ml (expIntegrand Z μ s) - μ • expIntegrand Z μ s) s := by
    intro s
    have := (hasDerivAt_exp_neg_mul μ s).smul (hasDerivAt_exp_smul_const' Z s)
    refine (this : HasDerivAt (expIntegrand Z μ) _ s).congr_deriv ?_
    rw [hMl]
    simp only [expIntegrand, mul_smul_comm]
    module
  have hi1 : IntegrableOn (fun s => Ml (expIntegrand Z μ s)) (Ioi 0) := Ml.integrable_comp hi
  have hi2 : IntegrableOn (fun s => μ • expIntegrand Z μ s) (Ioi 0) := hi.smul μ
  have h := integral_deriv_expIntegrand Z hexp hμ
    (fun s => Ml (expIntegrand Z μ s) - μ • expIntegrand Z μ s) (hi1.sub hi2) hd
  rw [integral_sub hi1 hi2, integral_smul,
    ContinuousLinearMap.integral_comp_comm Ml hi, hMl] at h
  rw [sub_mul, smul_mul_assoc, one_mul]
  rw [laplaceResolvent]
  calc _ = -(Z * (∫ s in Ioi (0 : ℝ), expIntegrand Z μ s) - μ • ∫ s in Ioi (0 : ℝ), expIntegrand Z μ s) := by abel
    _ = 1 := by rw [h, neg_neg]

/-- Resolvent identity for the bounded resolvents: `R_α − R_β = (β − α) R_α R_β`. -/
theorem laplaceResolvent_sub (hexp : ∀ s : ℝ, 0 ≤ s → ‖NormedSpace.exp (s • Z)‖ ≤ 1)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    laplaceResolvent Z α - laplaceResolvent Z β
      = (β - α) • (laplaceResolvent Z α).comp (laplaceResolvent Z β) := by
  set Rα := laplaceResolvent Z α
  set Rβ := laplaceResolvent Z β
  have h1 : Rα * ((α : ℝ) • 1 - Z) = 1 := laplaceResolvent_mul Z hexp hα
  have h2 : ((β : ℝ) • 1 - Z) * Rβ = 1 := mul_laplaceResolvent Z hexp hβ
  have e : (β - α) • Rα.comp Rβ = Rα * (((β : ℝ) • 1 - Z) - ((α : ℝ) • 1 - Z)) * Rβ := by
    rw [show ((β : ℝ) • (1 : E →L[ℝ] E) - Z) - ((α : ℝ) • 1 - Z) = (β - α) • 1 by module,
      mul_smul_comm, mul_one, smul_mul_assoc]
    rfl
  rw [e, mul_sub, sub_mul, mul_assoc, h2, h1, one_mul, mul_one]

end Bounded


/-! ## 3. Poisson smoothing estimates -/

theorem summable_pois_smul_of_bounded {m : ℝ} (hm : 0 ≤ m) (w : ℕ → E) {M : ℝ}
    (hw : ∀ k, ‖w k‖ ≤ M) : Summable (fun k : ℕ => pois m k • w k) := by
  refine Summable.of_norm_bounded (g := fun k => pois m k * M) ((pois_summable m).mul_right M)
    (fun k => ?_)
  rw [norm_smul, Real.norm_of_nonneg (pois_nonneg hm k)]
  exact mul_le_mul_of_nonneg_left (hw k) (pois_nonneg hm k)

/-- **Pointwise Poisson–Chernoff comparison.** If the powers `Aᵏ g` follow a curve `u` at the
grid times `kτ` with error `a + b·kτ`, then `e^{sZ_τ} g` follows `u(s)` with error
`a + b s + δ`, where `δ` bounds the Poisson smoothing defect of `u` at time `s`. -/
theorem norm_exp_chernoffGen_apply_sub_le (A : E →L[ℝ] E) (hA : ‖A‖ ≤ 1) {τ : ℝ} (hτ : 0 < τ)
    {s : ℝ} (hs : 0 ≤ s) (g : E) (u : ℝ → E) {M : ℝ} (hM : ∀ s, 0 ≤ s → ‖u s‖ ≤ M)
    {a b δ : ℝ} (hrate : ∀ k : ℕ, ‖(A ^ k) g - u (k * τ)‖ ≤ a + b * (k * τ))
    (hδ : ‖∑' k : ℕ, pois (s / τ) k • u (k * τ) - u s‖ ≤ δ) :
    ‖NormedSpace.exp (s • chernoffGen τ A) g - u s‖ ≤ a + b * s + δ := by
  set m := s / τ with hm
  have hm0 : 0 ≤ m := div_nonneg hs hτ.le
  have hS1 : Summable (fun k : ℕ => pois m k • (A ^ k) g) := pois_smul_pow_summable A hA m g
  have hS2 : Summable (fun k : ℕ => pois m k • u (k * τ)) :=
    summable_pois_smul_of_bounded hm0 _ (fun k => hM _ (by positivity))
  have hsplit : NormedSpace.exp (s • chernoffGen τ A) g - u s
      = (∑' k : ℕ, pois m k • ((A ^ k) g - u (k * τ)))
        + (∑' k : ℕ, pois m k • u (k * τ) - u s) := by
    rw [exp_chernoffGen_apply A hA, ← hm]
    simp_rw [smul_sub]
    rw [hS1.tsum_sub hS2]; abel
  have hfirst : ‖∑' k : ℕ, pois m k • ((A ^ k) g - u (k * τ))‖ ≤ a + b * s := by
    have hsum : HasSum (fun k : ℕ => a * pois m k + (b * τ) * (pois m k * k))
        (a * 1 + (b * τ) * m) :=
      ((hasSum_pois m).mul_left a).add ((hasSum_pois_mul_nat m).mul_left (b * τ))
    have e : a * 1 + (b * τ) * m = a + b * s := by rw [hm]; field_simp
    rw [e] at hsum
    refine tsum_of_norm_bounded hsum (fun k => ?_)
    rw [norm_smul, Real.norm_of_nonneg (pois_nonneg hm0 k)]
    calc pois m k * ‖(A ^ k) g - u (k * τ)‖ ≤ pois m k * (a + b * (k * τ)) :=
          mul_le_mul_of_nonneg_left (hrate k) (pois_nonneg hm0 k)
      _ = _ := by ring
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hfirst hδ)

/-- Poisson smoothing of a Lipschitz curve: `‖∑ₖ pois(s/τ,k) u(kτ) − u(s)‖ ≤ c √(τ s)`. -/
theorem norm_poisson_smoothing_sub_le_of_lipschitz {τ : ℝ} (hτ : 0 < τ) {s : ℝ} (hs : 0 ≤ s)
    (u : ℝ → E) {M : ℝ} (hM : ∀ s, 0 ≤ s → ‖u s‖ ≤ M) {c : ℝ} (hc : 0 ≤ c)
    (hlip : ∀ x y, 0 ≤ x → 0 ≤ y → ‖u x - u y‖ ≤ c * |x - y|) :
    ‖∑' k : ℕ, pois (s / τ) k • u (k * τ) - u s‖ ≤ c * Real.sqrt (τ * s) := by
  set m := s / τ with hm
  have hm0 : 0 ≤ m := div_nonneg hs hτ.le
  have hS2 : Summable (fun k : ℕ => pois m k • u (k * τ)) :=
    summable_pois_smul_of_bounded hm0 _ (fun k => hM _ (by positivity))
  have hS3 : Summable (fun k : ℕ => pois m k • u s) := (pois_summable m).smul_const _
  have hconst : ∑' k : ℕ, pois m k • u s = u s := by
    rw [(pois_summable m).tsum_smul_const, tsum_pois, one_smul]
  have e : ∑' k : ℕ, pois m k • u (k * τ) - u s = ∑' k : ℕ, pois m k • (u (k * τ) - u s) := by
    calc ∑' k : ℕ, pois m k • u (k * τ) - u s
        = ∑' k : ℕ, pois m k • u (k * τ) - ∑' k : ℕ, pois m k • u s := by rw [hconst]
      _ = ∑' k : ℕ, (pois m k • u (k * τ) - pois m k • u s) := (hS2.tsum_sub hS3).symm
      _ = _ := by simp_rw [smul_sub]
  have hτm : ∀ k : ℕ, |(k : ℝ) * τ - s| = τ * |(k : ℝ) - m| := by
    intro k
    rw [show (k : ℝ) * τ - s = τ * ((k : ℝ) - m) by rw [hm]; field_simp, abs_mul,
      abs_of_pos hτ]
  have hpt : ∀ k : ℕ, ‖pois m k • (u (k * τ) - u s)‖ ≤ (c * τ) * (pois m k * |(k : ℝ) - m|) := by
    intro k
    rw [norm_smul, Real.norm_of_nonneg (pois_nonneg hm0 k)]
    calc pois m k * ‖u (k * τ) - u s‖ ≤ pois m k * (c * |(k : ℝ) * τ - s|) :=
          mul_le_mul_of_nonneg_left (hlip _ _ (by positivity) hs) (pois_nonneg hm0 k)
      _ = _ := by rw [hτm]; ring
  have hsumB : Summable (fun k : ℕ => (c * τ) * (pois m k * |(k : ℝ) - m|)) :=
    (pois_mul_abs_summable hm0).mul_left _
  have hsumN : Summable (fun k : ℕ => ‖pois m k • (u (k * τ) - u s)‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hpt hsumB
  have hsq : τ * Real.sqrt m = Real.sqrt (τ * s) := by
    rw [show τ * s = τ ^ 2 * m by rw [hm]; field_simp, Real.sqrt_mul (sq_nonneg τ),
      Real.sqrt_sq hτ.le]
  rw [e]
  calc ‖∑' k : ℕ, pois m k • (u (k * τ) - u s)‖
      ≤ ∑' k : ℕ, ‖pois m k • (u (k * τ) - u s)‖ := norm_tsum_le_tsum_norm hsumN
    _ ≤ ∑' k : ℕ, (c * τ) * (pois m k * |(k : ℝ) - m|) := Summable.tsum_le_tsum hpt hsumN hsumB
    _ = (c * τ) * ∑' k : ℕ, pois m k * |(k : ℝ) - m| := tsum_mul_left
    _ ≤ (c * τ) * Real.sqrt m :=
        mul_le_mul_of_nonneg_left (tsum_pois_abs_le_sqrt hm0) (mul_nonneg hc hτ.le)
    _ = c * Real.sqrt (τ * s) := by rw [← hsq]; ring

/-! ## 4. The resolvent rate -/

/-- **General resolvent rate.** Let `A` be a contraction, `τ > 0`, `μ > 0`, and let the powers
`Aᵏ g` follow a bounded continuous curve `u` at the grid `kτ` with error `a + b·kτ`; suppose the
Poisson smoothing defect of `u` is at most `p + q s`. Then
`‖(μ − Z_τ)⁻¹ g − ∫₀^∞ e^{-μs} u(s) ds‖ ≤ (a + p)/μ + (b + q)/μ²`. -/
theorem norm_laplaceResolvent_chernoffGen_sub_le (A : E →L[ℝ] E) (hA : ‖A‖ ≤ 1) {τ : ℝ}
    (hτ : 0 < τ) {μ : ℝ} (hμ : 0 < μ) (g : E) (u : ℝ → E) (hu : Continuous u) {M : ℝ}
    (hM : ∀ s, 0 ≤ s → ‖u s‖ ≤ M) {a b p q : ℝ}
    (hrate : ∀ k : ℕ, ‖(A ^ k) g - u (k * τ)‖ ≤ a + b * (k * τ))
    (hδ : ∀ s, 0 ≤ s → ‖∑' k : ℕ, pois (s / τ) k • u (k * τ) - u s‖ ≤ p + q * s) :
    ‖laplaceResolvent (chernoffGen τ A) μ g - laplaceVec μ u‖
      ≤ (a + p) / μ + (b + q) / μ ^ 2 := by
  have hexp : ∀ s : ℝ, 0 ≤ s → ‖NormedSpace.exp (s • chernoffGen τ A)‖ ≤ 1 :=
    fun s hs => norm_exp_smul_chernoffGen_le A hA hτ hs
  rw [laplaceResolvent_apply _ hexp hμ]
  refine norm_laplaceVec_sub_le hμ ((continuous_exp_smul _).clm_apply continuous_const) hu
    (M := ‖g‖) (fun s hs => ?_) hM (fun s hs => ?_)
  · calc ‖NormedSpace.exp (s • chernoffGen τ A) g‖
        ≤ ‖NormedSpace.exp (s • chernoffGen τ A)‖ * ‖g‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖g‖ := mul_le_mul_of_nonneg_right (hexp s hs) (norm_nonneg _)
      _ = ‖g‖ := one_mul _
  · have := norm_exp_chernoffGen_apply_sub_le A hA hτ hs g u hM hrate (hδ s hs)
    linarith

/-- The bounded resolvent is a two-sided inverse of `μ − Z_τ`. -/
theorem laplaceResolvent_chernoffGen_inverse (A : E →L[ℝ] E) (hA : ‖A‖ ≤ 1) {τ : ℝ}
    (hτ : 0 < τ) {μ : ℝ} (hμ : 0 < μ) :
    laplaceResolvent (chernoffGen τ A) μ * (μ • 1 - chernoffGen τ A) = 1 ∧
      (μ • 1 - chernoffGen τ A) * laplaceResolvent (chernoffGen τ A) μ = 1 ∧
      ‖laplaceResolvent (chernoffGen τ A) μ‖ ≤ μ⁻¹ := by
  have hexp : ∀ s : ℝ, 0 ≤ s → ‖NormedSpace.exp (s • chernoffGen τ A)‖ ≤ 1 :=
    fun s hs => norm_exp_smul_chernoffGen_le A hA hτ hs
  exact ⟨laplaceResolvent_mul _ hexp hμ, mul_laplaceResolvent _ hexp hμ,
    norm_laplaceResolvent_le _ hexp hμ⟩

section Semigroup

variable (S : StronglyContinuousContractionSemigroup E)

/-- Centred second-order Taylor bound on `D(L²)`:
`‖S(a) g − S(b) g − (a − b) S(b) L g‖ ≤ 2 (a − b)² ‖L² g‖`. -/
theorem semigroup_centered_second_order (g : S.generatorDomain)
    (hLg : S.generator g ∈ S.generatorDomain) (a b : ℝ≥0) :
    ‖S a g - S b g - ((a : ℝ) - b) • S b (S.generator g)‖
      ≤ 2 * ((a : ℝ) - b) ^ 2 * ‖S.generator ⟨_, hLg⟩‖ := by
  set L2 := ‖S.generator ⟨_, hLg⟩‖ with hL2def
  have hL2 : 0 ≤ L2 := norm_nonneg _
  rcases le_total b a with hab | hab
  · obtain ⟨d, rfl⟩ : ∃ d, a = b + d := ⟨a - b, (add_tsub_cancel_of_le hab).symm⟩
    have e : S (b + d) g - S b g - (((b + d : ℝ≥0) : ℝ) - b) • S b (S.generator g)
        = S b (S d g - g - (d : ℝ) • S.generator g) := by
      rw [S.add_apply, NNReal.coe_add, add_sub_cancel_left, map_sub, map_sub, map_smul]
    rw [e]
    have h2 := QuantitativeNeklyudov.semigroup_second_order S g hLg d
    have hsq : (((b + d : ℝ≥0) : ℝ) - b) ^ 2 = (d : ℝ) ^ 2 := by push_cast; ring
    rw [hsq]
    calc _ ≤ ‖S d g - g - (d : ℝ) • S.generator g‖ := S.norm_apply_le _ _
      _ ≤ (d : ℝ) ^ 2 * L2 := h2
      _ ≤ 2 * (d : ℝ) ^ 2 * L2 := by nlinarith [sq_nonneg (d : ℝ)]
  · obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, (add_tsub_cancel_of_le hab).symm⟩
    have e : S a g - S (a + d) g - ((a : ℝ) - ((a + d : ℝ≥0) : ℝ)) • S (a + d) (S.generator g)
        = -S a (S d g - g - (d : ℝ) • S.generator g)
          + (d : ℝ) • S a (S d (S.generator g) - S.generator g) := by
      rw [S.add_apply, S.add_apply, NNReal.coe_add]
      simp only [map_sub, map_smul]
      module
    rw [e]
    have h2 := QuantitativeNeklyudov.semigroup_second_order S g hLg d
    have h1 : ‖S d (S.generator g) - S.generator g‖ ≤ (d : ℝ) * L2 :=
      QuantitativeNeklyudov.semigroup_first_order S ⟨_, hLg⟩ d
    have hsq : ((a : ℝ) - ((a + d : ℝ≥0) : ℝ)) ^ 2 = (d : ℝ) ^ 2 := by push_cast; ring
    rw [hsq]
    have hd : (0 : ℝ) ≤ d := d.2
    calc _ ≤ ‖-S a (S d g - g - (d : ℝ) • S.generator g)‖
          + ‖(d : ℝ) • S a (S d (S.generator g) - S.generator g)‖ := norm_add_le _ _
      _ ≤ (d : ℝ) ^ 2 * L2 + (d : ℝ) * ((d : ℝ) * L2) := by
          rw [norm_neg, norm_smul, Real.norm_of_nonneg hd]
          gcongr
          · exact (S.norm_apply_le _ _).trans h2
          · exact (S.norm_apply_le _ _).trans h1
      _ = 2 * (d : ℝ) ^ 2 * L2 := by ring

/-- Poisson smoothing of a `D(L²)` orbit is second order:
`‖∑ₖ pois(s/τ,k) S(kτ) g − S(s) g‖ ≤ 2 τ s ‖L² g‖` (the first moment cancels). -/
theorem norm_poisson_smoothing_semigroup_le (g : S.generatorDomain)
    (hLg : S.generator g ∈ S.generatorDomain) {τ : ℝ} (hτ : 0 < τ) {s : ℝ} (hs : 0 ≤ s) :
    ‖∑' k : ℕ, pois (s / τ) k • S (Real.toNNReal (k * τ)) g - S (Real.toNNReal s) g‖
      ≤ 2 * τ * s * ‖S.generator ⟨_, hLg⟩‖ := by
  set m := s / τ with hm
  have hm0 : 0 ≤ m := div_nonneg hs hτ.le
  have hmτ : m * τ = s := by rw [hm]; field_simp
  set L2 := ‖S.generator ⟨_, hLg⟩‖ with hL2def
  set v := S (Real.toNNReal s) (S.generator g) with hv
  set w : ℕ → E := fun k => S (Real.toNNReal (k * τ)) g - S (Real.toNNReal s) g
    - ((k : ℝ) * τ - s) • v with hw
  have h1 : HasSum (fun k : ℕ => pois m k • S (Real.toNNReal s) g) (S (Real.toNNReal s) g) := by
    simpa using (hasSum_pois m).smul_const (S (Real.toNNReal s) g)
  have h2 : HasSum (fun k : ℕ => (pois m k * ((k : ℝ) * τ - m * τ)) • v) 0 := by
    simpa using (hasSum_pois_centered m τ).smul_const v
  rw [hmτ] at h2
  have hS : Summable (fun k : ℕ => pois m k • S (Real.toNNReal (k * τ)) g) :=
    summable_pois_smul_of_bounded hm0 _ (fun k => S.norm_apply_le _ _)
  have hpw : ∀ k : ℕ, pois m k • w k = pois m k • S (Real.toNNReal (k * τ)) g
      - pois m k • S (Real.toNNReal s) g - (pois m k * ((k : ℝ) * τ - s)) • v := by
    intro k; simp only [hw, smul_sub, smul_smul]
  have hW : Summable (fun k : ℕ => pois m k • w k) := by
    refine ((hS.sub h1.summable).sub h2.summable).congr (fun k => ?_)
    rw [hpw]
  have hall := (hW.hasSum.add h1).add h2
  have hfun : (fun k : ℕ => pois m k • w k + pois m k • S (Real.toNNReal s) g
      + (pois m k * ((k : ℝ) * τ - s)) • v)
      = fun k : ℕ => pois m k • S (Real.toNNReal (k * τ)) g := by
    funext k; rw [hpw]; abel
  rw [hfun, add_zero] at hall
  rw [hall.tsum_eq, add_sub_cancel_right]
  have hsum : HasSum (fun k : ℕ => (2 * τ ^ 2 * L2) * (pois m k * ((k : ℝ) - m) ^ 2))
      ((2 * τ ^ 2 * L2) * m) := (hasSum_pois_var m).mul_left _
  have e : (2 * τ ^ 2 * L2) * m = 2 * τ * s * L2 := by rw [← hmτ]; ring
  rw [e] at hsum
  refine tsum_of_norm_bounded hsum (fun k => ?_)
  rw [norm_smul, Real.norm_of_nonneg (pois_nonneg hm0 k)]
  have hk : 0 ≤ (k : ℝ) * τ := by positivity
  have hc := semigroup_centered_second_order S g hLg (Real.toNNReal (k * τ)) (Real.toNNReal s)
  rw [Real.coe_toNNReal _ hk, Real.coe_toNNReal _ hs] at hc
  have hsq : ((k : ℝ) * τ - s) ^ 2 = τ ^ 2 * ((k : ℝ) - m) ^ 2 := by rw [← hmτ]; ring
  calc pois m k * ‖w k‖ ≤ pois m k * (2 * ((k : ℝ) * τ - s) ^ 2 * L2) :=
        mul_le_mul_of_nonneg_left hc (pois_nonneg hm0 k)
    _ = _ := by rw [hsq]; ring

theorem orbit_lipschitz (g : S.generatorDomain) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖S (Real.toNNReal x) g - S (Real.toNNReal y) g‖ ≤ ‖S.generator g‖ * |x - y| := by
  have h : ChernoffUnboundedRate.IsGenStep S g (S.generator g) := ⟨g.2, rfl⟩
  have := h.norm_operator_sub_le (Real.toNNReal x) (Real.toNNReal y)
  rw [Real.coe_toNNReal _ hx, Real.coe_toNNReal _ hy] at this
  linarith [this]

theorem grid_toNNReal (k : ℕ) (τ : ℝ≥0) : Real.toNNReal ((k : ℝ) * τ) = (k : ℝ≥0) * τ := by
  rw [show ((k : ℝ) * τ) = (((k : ℝ≥0) * τ : ℝ≥0) : ℝ) by push_cast; ring, Real.toNNReal_coe]

/-- **Resolvent rate `O(√τ)` on `D(L)`.** If `‖F^k g − S(kτ) g‖ ≤ a + b·kτ` for all `k`, then
`‖(μ − Z_τ)⁻¹ g − (μ − L)⁻¹ g‖ ≤ (a + ‖Lg‖√τ/2)/μ + (b + ‖Lg‖√τ/2)/μ²`. -/
theorem resolvent_rate_sqrt (F : E →L[ℝ] E) (hF : ‖F‖ ≤ 1) {τ : ℝ≥0} (hτ : 0 < τ)
    (μ : PositiveShift) (g : S.generatorDomain) {a b : ℝ}
    (hrate : ∀ k : ℕ, ‖(F ^ k) g - S (k * τ) g‖ ≤ a + b * (k * τ)) :
    ‖laplaceResolvent (chernoffGen τ F) μ g - S.resolvent μ g‖
      ≤ (a + ‖S.generator g‖ * Real.sqrt τ / 2) / μ
        + (b + ‖S.generator g‖ * Real.sqrt τ / 2) / μ ^ 2 := by
  rw [resolvent_eq_laplaceVec]
  have hτ' : (0 : ℝ) < τ := hτ
  refine norm_laplaceResolvent_chernoffGen_sub_le F hF hτ' μ.2 g
    (fun s => S (Real.toNNReal s) g) (S.continuous_operator_toNNReal _) (M := ‖(g : E)‖)
    (fun s _ => S.norm_apply_le _ _) (fun k => ?_) (fun s hs => ?_)
  · rw [grid_toNNReal]
    exact hrate k
  · refine (norm_poisson_smoothing_sub_le_of_lipschitz hτ' hs _ (M := ‖(g : E)‖)
      (fun s _ => S.norm_apply_le _ _) (norm_nonneg _) (orbit_lipschitz S g)).trans ?_
    have := sqrt_mul_le_half (τ := (τ : ℝ)) τ.2 hs
    have hc := norm_nonneg (S.generator g)
    nlinarith [mul_le_mul_of_nonneg_left this hc]

/-- **Resolvent rate `O(τ)` on `D(L²)`.** If `‖F^k g − S(kτ) g‖ ≤ a + b·kτ` for all `k`, then
`‖(μ − Z_τ)⁻¹ g − (μ − L)⁻¹ g‖ ≤ a/μ + (b + 2τ‖L²g‖)/μ²`. -/
theorem resolvent_rate_linear (F : E →L[ℝ] E) (hF : ‖F‖ ≤ 1) {τ : ℝ≥0} (hτ : 0 < τ)
    (μ : PositiveShift) (g : S.generatorDomain) (hLg : S.generator g ∈ S.generatorDomain)
    {a b : ℝ} (hrate : ∀ k : ℕ, ‖(F ^ k) g - S (k * τ) g‖ ≤ a + b * (k * τ)) :
    ‖laplaceResolvent (chernoffGen τ F) μ g - S.resolvent μ g‖
      ≤ a / μ + (b + 2 * τ * ‖S.generator ⟨_, hLg⟩‖) / μ ^ 2 := by
  rw [resolvent_eq_laplaceVec]
  have hτ' : (0 : ℝ) < τ := hτ
  have h := norm_laplaceResolvent_chernoffGen_sub_le F hF hτ' μ.2 g
    (fun s => S (Real.toNNReal s) g) (S.continuous_operator_toNNReal _) (M := ‖(g : E)‖)
    (fun s _ => S.norm_apply_le _ _) (a := a) (b := b) (p := 0)
    (q := 2 * τ * ‖S.generator ⟨_, hLg⟩‖) (fun k => ?_) (fun s hs => ?_)
  · simpa using h
  · rw [grid_toNNReal]
    exact hrate k
  · refine (norm_poisson_smoothing_semigroup_le S g hLg hτ' hs).trans (le_of_eq ?_)
    ring

/-- **Resolvent rate from the standard Chernoff product rate.** If
`‖F(t/n)ⁿ g − S(t) g‖ ≤ K₁ t/n + K₂ t²/n` for all `t ≥ 0`, `n ≥ 1` and `g ∈ D(L²)`, then for every
`τ > 0`, `‖(μ − Z_τ)⁻¹ g − (μ − L)⁻¹ g‖ ≤ τ (K₁/μ + (K₂ + 2‖L²g‖)/μ²)`, with
`Z_τ = τ⁻¹(F(τ) − I)`. -/
theorem resolvent_rate_of_product_rate (F : ℝ≥0 → E →L[ℝ] E) (hF : ∀ τ, ‖F τ‖ ≤ 1)
    (g : S.generatorDomain) (hLg : S.generator g ∈ S.generatorDomain) {K₁ K₂ : ℝ}
    (hK₁ : 0 ≤ K₁)
    (hrate : ∀ (t : ℝ≥0) (n : ℕ), 0 < n →
      ‖(F (t / n) ^ n) g - S t g‖ ≤ K₁ * t / n + K₂ * (t : ℝ) ^ 2 / n)
    {τ : ℝ≥0} (hτ : 0 < τ) (μ : PositiveShift) :
    ‖laplaceResolvent (chernoffGen τ (F τ)) μ g - S.resolvent μ g‖
      ≤ τ * (K₁ / μ + (K₂ + 2 * ‖S.generator ⟨_, hLg⟩‖) / μ ^ 2) := by
  have hτ' : (0 : ℝ) < τ := hτ
  have h := resolvent_rate_linear S (F τ) (hF τ) hτ μ g hLg (a := K₁ * τ) (b := K₂ * τ)
    (fun k => ?_)
  · refine h.trans (le_of_eq ?_)
    ring
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [pow_zero, Nat.cast_zero, zero_mul, ContinuousLinearMap.one_apply, S.zero_apply,
        sub_self, norm_zero, mul_zero, add_zero]
      positivity
    · have hk0 : (k : ℝ≥0) ≠ 0 := by exact_mod_cast hk.ne'
      have hr := hrate ((k : ℝ≥0) * τ) k hk
      rw [mul_div_cancel_left₀ τ hk0] at hr
      refine hr.trans (le_of_eq ?_)
      have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      push_cast
      field_simp

/-- **Resolvent rate `O(√τ)` from a first-order product rate on `D(L)`.** If
`‖F(t/n)ⁿ g − S(t) g‖ ≤ K t/n` for all `t ≥ 0`, `n ≥ 1`, then
`‖(μ − Z_τ)⁻¹ g − (μ − L)⁻¹ g‖ ≤ (Kτ + ‖Lg‖√τ/2)/μ + (‖Lg‖√τ/2)/μ²`. -/
theorem resolvent_rate_of_product_rate_sqrt (F : ℝ≥0 → E →L[ℝ] E) (hF : ∀ τ, ‖F τ‖ ≤ 1)
    (g : S.generatorDomain) {K : ℝ} (hK : 0 ≤ K)
    (hrate : ∀ (t : ℝ≥0) (n : ℕ), 0 < n → ‖(F (t / n) ^ n) g - S t g‖ ≤ K * t / n)
    {τ : ℝ≥0} (hτ : 0 < τ) (μ : PositiveShift) :
    ‖laplaceResolvent (chernoffGen τ (F τ)) μ g - S.resolvent μ g‖
      ≤ (K * τ + ‖S.generator g‖ * Real.sqrt τ / 2) / μ
        + (‖S.generator g‖ * Real.sqrt τ / 2) / μ ^ 2 := by
  have h := resolvent_rate_sqrt S (F τ) (hF τ) hτ μ g (a := K * τ) (b := 0) (fun k => ?_)
  · simpa using h
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [pow_zero, Nat.cast_zero, zero_mul, ContinuousLinearMap.one_apply, S.zero_apply,
        sub_self, norm_zero, add_zero]
      positivity
    · have hk0 : (k : ℝ≥0) ≠ 0 := by exact_mod_cast hk.ne'
      have hr := hrate ((k : ℝ≥0) * τ) k hk
      rw [mul_div_cancel_left₀ τ hk0] at hr
      refine hr.trans (le_of_eq ?_)
      have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      push_cast
      field_simp
      ring

end Semigroup


/-! ## 5. Lipschitz curves: resolvent rate without a reference semigroup -/

/-- Pointwise comparison for a Lipschitz curve: `‖e^{sZ_τ} g − u(s)‖ ≤ a + b s + c √(τ s)`. -/
theorem norm_exp_chernoffGen_apply_sub_le_of_lipschitz (A : E →L[ℝ] E) (hA : ‖A‖ ≤ 1) {τ : ℝ}
    (hτ : 0 < τ) {s : ℝ} (hs : 0 ≤ s) (g : E) (u : ℝ → E) {M : ℝ}
    (hM : ∀ s, 0 ≤ s → ‖u s‖ ≤ M) {c : ℝ} (hc : 0 ≤ c)
    (hlip : ∀ x y, 0 ≤ x → 0 ≤ y → ‖u x - u y‖ ≤ c * |x - y|) {a b : ℝ}
    (hrate : ∀ k : ℕ, ‖(A ^ k) g - u (k * τ)‖ ≤ a + b * (k * τ)) :
    ‖NormedSpace.exp (s • chernoffGen τ A) g - u s‖ ≤ a + b * s + c * Real.sqrt (τ * s) :=
  norm_exp_chernoffGen_apply_sub_le A hA hτ hs g u hM hrate
    (norm_poisson_smoothing_sub_le_of_lipschitz hτ hs u hM hc hlip)

/-- **Resolvent rate towards the Laplace transform of a Lipschitz curve.** No semigroup is
assumed: if `‖Aᵏ g − u(kτ)‖ ≤ a + b·kτ` and `u` is `c`-Lipschitz and bounded on `[0, ∞)`, then
`‖(μ − Z_τ)⁻¹ g − ∫₀^∞ e^{-μs} u(s) ds‖ ≤ (a + c√τ/2)/μ + (b + c√τ/2)/μ²`. -/
theorem resolvent_rate_lipschitz (A : E →L[ℝ] E) (hA : ‖A‖ ≤ 1) {τ : ℝ} (hτ : 0 < τ)
    {μ : ℝ} (hμ : 0 < μ) (g : E) (u : ℝ → E) (hu : Continuous u) {M : ℝ}
    (hM : ∀ s, 0 ≤ s → ‖u s‖ ≤ M) {c : ℝ} (hc : 0 ≤ c)
    (hlip : ∀ x y, 0 ≤ x → 0 ≤ y → ‖u x - u y‖ ≤ c * |x - y|) {a b : ℝ}
    (hrate : ∀ k : ℕ, ‖(A ^ k) g - u (k * τ)‖ ≤ a + b * (k * τ)) :
    ‖laplaceResolvent (chernoffGen τ A) μ g - laplaceVec μ u‖
      ≤ (a + c * Real.sqrt τ / 2) / μ + (b + c * Real.sqrt τ / 2) / μ ^ 2 := by
  refine norm_laplaceResolvent_chernoffGen_sub_le A hA hτ hμ g u hu hM hrate (fun s hs => ?_)
  refine (norm_poisson_smoothing_sub_le_of_lipschitz hτ hs u hM hc hlip).trans ?_
  have := sqrt_mul_le_half hτ.le hs
  nlinarith [mul_le_mul_of_nonneg_left this hc]

/-! ## 6. Existence of the limit semigroup (quantitative Neklyudov theorem) -/

/-- Strong limits of uniformly bounded operators that are Cauchy on a dense set. -/
theorem exists_strong_limit (T : ℕ → E →L[ℝ] E) {C : ℝ} (hT : ∀ n, ‖T n‖ ≤ C) {D : Set E}
    (hD : Dense D) (hconv : ∀ g ∈ D, CauchySeq (fun n => T n g)) :
    ∃ R : E →L[ℝ] E, ∀ x, Tendsto (fun n => T n x) atTop (𝓝 (R x)) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hT 0)
  have hlip : ∀ n x y, dist (T n x) (T n y) ≤ C * dist x y := by
    intro n x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact ((T n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hT n) (norm_nonneg _))
  have hcauchy : ∀ x, CauchySeq (fun n => T n x) := by
    intro x
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have hδ : 0 < ε / (4 * (C + 1)) := by positivity
    obtain ⟨g, hgD, hg⟩ := Metric.mem_closure_iff.mp (hD.closure_eq ▸ mem_univ x) _ hδ
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp (hconv g hgD) (ε / 2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have hCg : C * dist x g ≤ ε / 4 := by
      have h1 : C * dist x g ≤ (C + 1) * (ε / (4 * (C + 1))) := by
        apply mul_le_mul (by linarith) hg.le dist_nonneg (by linarith)
      have h2 : (C + 1) * (ε / (4 * (C + 1))) = ε / 4 := by field_simp
      linarith
    have h1 := hlip n x g
    have h2 := hlip N x g
    rw [dist_comm (T N x)] at h2
    have h3 := hN n hn
    calc dist (T n x) (T N x) ≤ dist (T n x) (T n g) + dist (T n g) (T N g)
          + dist (T N g) (T N x) := dist_triangle4 _ _ _ _
      _ < ε := by linarith
  choose f hf using fun x => cauchySeq_tendsto_of_complete (hcauchy x)
  exact ⟨continuousLinearMapOfTendsto T (tendsto_pi_nhds.2 hf), fun x => hf x⟩

theorem tendsto_apply_of_bdd (T : ℕ → E →L[ℝ] E) (R : E →L[ℝ] E) {C : ℝ}
    (hT : ∀ n, ‖T n‖ ≤ C) (hconv : ∀ x, Tendsto (fun n => T n x) atTop (𝓝 (R x)))
    {y : ℕ → E} {y₀ : E} (hy : Tendsto y atTop (𝓝 y₀)) :
    Tendsto (fun n => T n (y n)) atTop (𝓝 (R y₀)) := by
  have h1 : Tendsto (fun n => T n (y n) - T n y₀) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_)
      (by simpa using (tendsto_sub_nhds_zero_iff.2 hy).norm.const_mul C)
    rw [← map_sub]
    exact ((T n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hT n) (norm_nonneg _))
  simpa using h1.add (hconv y₀)

/-- **Trotter–Kato from resolvent convergence.** Bounded generators `A n` of contraction
semigroups whose resolvents `(1 − A n)⁻¹` converge strongly to the resolvent of `S` at `μ = 1`
satisfy `e^{t A n} x → S(t) x`. -/
theorem tendsto_exp_of_tendsto_resolvent (S : StronglyContinuousContractionSemigroup E)
    (A Rn : ℕ → (E →L[ℝ] E)) (hRn2 : ∀ n, (1 - A n) * Rn n = 1) (hRnorm : ∀ n, ‖Rn n‖ ≤ 1)
    (hexp : ∀ n, ∀ s : ℝ, 0 ≤ s → ‖NormedSpace.exp (s • A n)‖ ≤ 1)
    (hRconv : ∀ x, Tendsto (fun n => Rn n x) atTop (𝓝 (S.resolvent shiftOne x)))
    (t : ℝ≥0) (x : E) :
    Tendsto (fun n => NormedSpace.exp ((t : ℝ) • A n) x) atTop (𝓝 (S t x)) := by
  set R := S.resolvent shiftOne with hRdef
  have hdense : Dense (Set.range (fun z => R (R z))) :=
    DenseRange.comp (S.denseRange_resolvent shiftOne) (S.denseRange_resolvent shiftOne) R.continuous
  refine tendsto_of_dense_contractions (fun n => NormedSpace.exp ((t : ℝ) • A n)) (S t)
    (Eventually.of_forall fun n => hexp n t t.2) (S.norm_operator_le_one t) hdense ?_ x
  rintro _ ⟨z, rfl⟩
  have hRnR : ∀ v : E, Tendsto (fun n => ‖R v - Rn n v‖) atTop (𝓝 0) := by
    intro v
    have := (tendsto_const_nhds (x := R v)).sub (hRconv v)
    simpa using this.norm
  have ha : Tendsto (fun n => NormedSpace.exp ((t : ℝ) • A n) (R (R z) - Rn n (R z)))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (hRnR (R z))
    calc ‖NormedSpace.exp ((t : ℝ) • A n) (R (R z) - Rn n (R z))‖
        ≤ ‖NormedSpace.exp ((t : ℝ) • A n)‖ * ‖R (R z) - Rn n (R z)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖R (R z) - Rn n (R z)‖ :=
          mul_le_mul_of_nonneg_right (hexp n t t.2) (norm_nonneg _)
      _ = _ := one_mul _
  have hI : Tendsto (fun n => ∫ s in (0 : ℝ)..(t : ℝ),
      ‖R (S (Real.toNNReal s) z) - Rn n (S (Real.toNNReal s) z)‖) atTop (𝓝 0) := by
    have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (μ := MeasureTheory.volume) (a := 0) (b := (t : ℝ)) (l := atTop)
      (F := fun n s => ‖R (S (Real.toNNReal s) z) - Rn n (S (Real.toNNReal s) z)‖)
      (f := fun _ => (0 : ℝ)) (fun _ => 2 * ‖z‖)
      (Eventually.of_forall fun n =>
        (((R.continuous.comp (S.continuous_operator_toNNReal z)).sub
          ((Rn n).continuous.comp (S.continuous_operator_toNNReal z))).norm).aestronglyMeasurable)
      (Eventually.of_forall fun n => Eventually.of_forall fun s _ => by
        rw [norm_norm]
        calc ‖R (S (Real.toNNReal s) z) - Rn n (S (Real.toNNReal s) z)‖
            ≤ ‖R (S (Real.toNNReal s) z)‖ + ‖Rn n (S (Real.toNNReal s) z)‖ := norm_sub_le _ _
          _ ≤ ‖S (Real.toNNReal s) z‖ + ‖S (Real.toNNReal s) z‖ := by
              gcongr
              · calc ‖R (S (Real.toNNReal s) z)‖ ≤ ‖R‖ * ‖S (Real.toNNReal s) z‖ := R.le_opNorm _
                  _ ≤ 1 * ‖S (Real.toNNReal s) z‖ := by
                      gcongr
                      simpa [shiftOne_coe] using S.opNorm_resolvent_le shiftOne
                  _ = _ := one_mul _
              · calc ‖Rn n (S (Real.toNNReal s) z)‖ ≤ ‖Rn n‖ * ‖S (Real.toNNReal s) z‖ :=
                      (Rn n).le_opNorm _
                  _ ≤ 1 * ‖S (Real.toNNReal s) z‖ := by gcongr; exact hRnorm n
                  _ = _ := one_mul _
          _ ≤ ‖z‖ + ‖z‖ := add_le_add (S.norm_apply_le _ z) (S.norm_apply_le _ z)
          _ = 2 * ‖z‖ := by ring)
      intervalIntegrable_const
      (Eventually.of_forall fun s _ => hRnR (S (Real.toNNReal s) z))
    simpa using h
  have hb : Tendsto (fun n => NormedSpace.exp ((t : ℝ) • A n) (Rn n (R z))
      - Rn n (S t (R z))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hI
    have := norm_exp_resolvent_sub_le S (A n) (Rn n) (hRn2 n) (hexp n) t.2 z
    simpa [Real.toNNReal_coe] using this
  have hd : Tendsto (fun n => Rn n (S t (R z)) - R (S t (R z))) atTop (𝓝 0) := by
    rw [tendsto_sub_nhds_zero_iff]; exact hRconv _
  rw [← tendsto_sub_nhds_zero_iff]
  refine ((ha.add hb).add hd).congr (fun n => ?_) |>.trans (by simp)
  rw [S.operator_resolvent shiftOne t (R z), map_sub]
  abel

/-- **Quantitative Neklyudov theorem (existence, identification and resolvent rate).**
Let `F(τ)` be contractions, `τₙ ↓ 0`, and let `D` be dense. Suppose every `g ∈ D` has a bounded,
continuous, `c_g`-Lipschitz curve `u_g` with `u_g(0) = g` which the Chernoff powers follow on
the grids `kτₙ` with a uniform rate:
`‖F(τₙ)ᵏ g − u_g(kτₙ)‖ ≤ A_g(n) + B_g(n)·kτₙ`, `A_g(n), B_g(n) → 0`.
Then there is a contraction `C₀`-semigroup `T` such that
1. for all `μ > 0`, `g ∈ D`, `n`:
   `‖(μ − Z_{τₙ})⁻¹ g − (μ − L_T)⁻¹ g‖ ≤ (A_g(n) + c_g√τₙ/2)/μ + (B_g(n) + c_g√τₙ/2)/μ²`;
2. `(μ − Z_{τₙ})⁻¹ x → (μ − L_T)⁻¹ x` for every `x ∈ E`;
3. `T(t) g = u_g(t)` for all `g ∈ D`, `t ≥ 0`: the limit curves are the orbits of `T`.
Here `Z_τ = τ⁻¹(F(τ) − I)`. No differentiability of `F` at `0` is assumed. -/
theorem neklyudov_quantitative_existence (F : ℝ≥0 → E →L[ℝ] E) (hF : ∀ τ, ‖F τ‖ ≤ 1)
    (τ : ℕ → ℝ≥0) (hτpos : ∀ n, 0 < τ n) (hτ0 : Tendsto τ atTop (𝓝 0))
    (D : Set E) (hD : Dense D) (u : E → ℝ → E) (c M : E → ℝ) (A B : E → ℕ → ℝ)
    (hu : ∀ g ∈ D, Continuous (u g)) (hu0 : ∀ g ∈ D, u g 0 = g)
    (hM : ∀ g ∈ D, ∀ s, 0 ≤ s → ‖u g s‖ ≤ M g) (hc : ∀ g ∈ D, 0 ≤ c g)
    (hlip : ∀ g ∈ D, ∀ x y, 0 ≤ x → 0 ≤ y → ‖u g x - u g y‖ ≤ c g * |x - y|)
    (hA : ∀ g ∈ D, Tendsto (A g) atTop (𝓝 0)) (hB : ∀ g ∈ D, Tendsto (B g) atTop (𝓝 0))
    (hrate : ∀ g ∈ D, ∀ n k : ℕ,
      ‖(F (τ n) ^ k) g - u g (k * τ n)‖ ≤ A g n + B g n * (k * τ n)) :
    ∃ T : StronglyContinuousContractionSemigroup E,
      (∀ μ : PositiveShift, ∀ g ∈ D, ∀ n : ℕ,
        ‖laplaceResolvent (chernoffGen (τ n) (F (τ n))) μ g - T.resolvent μ g‖
          ≤ (A g n + c g * Real.sqrt (τ n) / 2) / μ
            + (B g n + c g * Real.sqrt (τ n) / 2) / μ ^ 2) ∧
      (∀ μ : PositiveShift, ∀ x : E,
        Tendsto (fun n => laplaceResolvent (chernoffGen (τ n) (F (τ n))) μ x) atTop
          (𝓝 (T.resolvent μ x))) ∧
      (∀ g ∈ D, ∀ t : ℝ≥0, T t g = u g t) := by
  set Zs : ℕ → E →L[ℝ] E := fun n => chernoffGen (τ n) (F (τ n)) with hZs
  have hτr : ∀ n, (0 : ℝ) < τ n := fun n => hτpos n
  have hexp : ∀ n, ∀ s : ℝ, 0 ≤ s → ‖NormedSpace.exp (s • Zs n)‖ ≤ 1 :=
    fun n s hs => norm_exp_smul_chernoffGen_le _ (hF _) (hτr n) hs
  set bnd : E → ℕ → ℝ → ℝ := fun g n μ => (A g n + c g * Real.sqrt (τ n) / 2) / μ
    + (B g n + c g * Real.sqrt (τ n) / 2) / μ ^ 2 with hbnd
  have hrateD : ∀ g ∈ D, ∀ n, ∀ μ : ℝ, 0 < μ →
      ‖laplaceResolvent (Zs n) μ g - laplaceVec μ (u g)‖ ≤ bnd g n μ :=
    fun g hg n μ hμ => resolvent_rate_lipschitz _ (hF _) (hτr n) hμ g (u g) (hu g hg)
      (hM g hg) (hc g hg) (hlip g hg) (hrate g hg n)
  have hsq : Tendsto (fun n => Real.sqrt (τ n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.continuous_sqrt.tendsto _).comp (NNReal.tendsto_coe.2 hτ0)
  have hbnd0 : ∀ g ∈ D, ∀ μ : ℝ, Tendsto (fun n => bnd g n μ) atTop (𝓝 0) := by
    intro g hg μ
    have h1 := ((hA g hg).add ((hsq.const_mul (c g)).div_const 2)).div_const μ
    have h2 := ((hB g hg).add ((hsq.const_mul (c g)).div_const 2)).div_const (μ ^ 2)
    simpa [hbnd] using h1.add h2
  have hconvD : ∀ μ : ℝ, 0 < μ → ∀ g ∈ D,
      Tendsto (fun n => laplaceResolvent (Zs n) μ g) atTop (𝓝 (laplaceVec μ (u g))) := by
    intro μ hμ g hg
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => hrateD g hg n μ hμ) (hbnd0 g hg μ)
  have hRnorm : ∀ μ : ℝ, 0 < μ → ∀ n, ‖laplaceResolvent (Zs n) μ‖ ≤ μ⁻¹ :=
    fun μ hμ n => norm_laplaceResolvent_le _ (hexp n) hμ
  have hlim : ∀ μ : PositiveShift, ∃ R : E →L[ℝ] E,
      ∀ x, Tendsto (fun n => laplaceResolvent (Zs n) μ x) atTop (𝓝 (R x)) :=
    fun μ => exists_strong_limit _ (hRnorm μ μ.2) hD
      (fun g hg => (hconvD μ μ.2 g hg).cauchySeq)
  choose R hR using hlim
  have hRD : ∀ μ : PositiveShift, ∀ g ∈ D, R μ g = laplaceVec μ (u g) :=
    fun μ g hg => tendsto_nhds_unique (hR μ g) (hconvD μ μ.2 g hg)
  have hRn : ∀ μ : PositiveShift, ‖R μ‖ ≤ (μ : ℝ)⁻¹ := by
    intro μ
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 μ.2.le) (fun x => ?_)
    refine le_of_tendsto (hR μ x).norm (Eventually.of_forall fun n => ?_)
    exact ((laplaceResolvent (Zs n) μ).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hRnorm μ μ.2 n) (norm_nonneg _))
  have hident : ∀ α β : PositiveShift,
      R α - R β = ((β : ℝ) - (α : ℝ)) • (R α).comp (R β) := by
    intro α β
    ext x
    have hl : Tendsto (fun n => laplaceResolvent (Zs n) α x - laplaceResolvent (Zs n) β x)
        atTop (𝓝 ((R α - R β) x)) := (hR α x).sub (hR β x)
    have hr : Tendsto (fun n => ((β : ℝ) - (α : ℝ)) •
        laplaceResolvent (Zs n) α (laplaceResolvent (Zs n) β x)) atTop
        (𝓝 ((((β : ℝ) - (α : ℝ)) • (R α).comp (R β)) x)) :=
      (tendsto_apply_of_bdd _ (R α) (hRnorm α α.2) (hR α) (hR β x)).const_smul _
    refine tendsto_nhds_unique (hl.congr (fun n => ?_)) hr
    have := congrArg (fun T : E →L[ℝ] E => T x) (laplaceResolvent_sub (Zs n) (hexp n) α.2 β.2)
    simpa using this
  have hdense : ∀ μ : PositiveShift, DenseRange (R μ) := by
    intro μ
    have hsub : D ⊆ closure (Set.range (R μ)) := by
      intro g hg
      rw [Metric.mem_closure_iff]
      intro ε hε
      set ν : ℝ := (c g + 1) / ε with hν
      have hνpos : 0 < ν := div_pos (by linarith [hc g hg]) hε
      set νs : PositiveShift := ⟨ν, Set.mem_Ioi.2 hνpos⟩
      have hRν : ‖R νs g - ν⁻¹ • g‖ ≤ c g / ν ^ 2 := by
        rw [hRD νs g hg, ← laplaceVec_const hνpos g]
        have := norm_laplaceVec_sub_le hνpos (hu g hg) continuous_const (hM g hg)
          (N := ‖g‖) (fun _ _ => le_rfl) (α := 0) (β := c g) (fun s hs => ?_)
        · simpa using this
        · have := hlip g hg s 0 hs le_rfl
          rw [hu0 g hg, sub_zero, abs_of_nonneg hs] at this
          linarith
      have hmem : ν • R νs g ∈ Set.range (R μ) := by
        have hid := congrArg (fun T : E →L[ℝ] E => T g) (hident μ νs)
        simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.comp_apply] at hid
        refine ⟨ν • (g - ((ν : ℝ) - (μ : ℝ)) • R νs g), ?_⟩
        rw [map_smul, map_sub, map_smul]
        have e : R μ g - ((ν : ℝ) - (μ : ℝ)) • R μ (R νs g) = R νs g := by
          rw [show ((νs : ℝ)) = ν from rfl] at hid
          rw [← hid]; abel
        rw [e]
      refine ⟨_, hmem, ?_⟩
      rw [dist_eq_norm]
      have e : g - ν • R νs g = -(ν • (R νs g - ν⁻¹ • g)) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hνpos.ne', one_smul]; abel
      rw [e, norm_neg, norm_smul, Real.norm_of_nonneg hνpos.le]
      calc ν * ‖R νs g - ν⁻¹ • g‖ ≤ ν * (c g / ν ^ 2) :=
            mul_le_mul_of_nonneg_left hRν hνpos.le
        _ = c g / ν := by field_simp
        _ = c g * ε / (c g + 1) := by rw [hν]; field_simp
        _ < ε := by
            rw [div_lt_iff₀ (by linarith [hc g hg])]
            nlinarith [hc g hg]
    exact dense_closure.mp (hD.mono hsub)
  let CR : ContractiveResolvent E :=
    { operator := R
      resolvent_identity := hident
      opNorm_le_inv := hRn
      denseRange := hdense }
  refine ⟨CR.generatedSemigroup, ?_, ?_, ?_⟩
  · intro μ g hg n
    rw [ContractiveResolvent.resolvent_generatedSemigroup]
    change ‖laplaceResolvent (Zs n) μ g - R μ g‖ ≤ _
    rw [hRD μ g hg]
    exact hrateD g hg n μ μ.2
  · intro μ x
    rw [ContractiveResolvent.resolvent_generatedSemigroup]
    exact hR μ x
  · intro g hg t
    have hTK := tendsto_exp_of_tendsto_resolvent CR.generatedSemigroup Zs
      (fun n => laplaceResolvent (Zs n) 1)
      (fun n => by simpa using mul_laplaceResolvent (Zs n) (hexp n) one_pos)
      (fun n => by simpa using hRnorm 1 one_pos n) hexp
      (fun x => by
        rw [ContractiveResolvent.resolvent_generatedSemigroup]
        exact hR shiftOne x) t g
    have hpt : Tendsto (fun n => NormedSpace.exp ((t : ℝ) • Zs n) g) atTop (𝓝 (u g t)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsqt : Tendsto (fun n => Real.sqrt (τ n * (t : ℝ))) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto _).comp
          ((NNReal.tendsto_coe.2 hτ0).mul_const (t : ℝ))
      have hb := ((hA g hg).add ((hB g hg).mul_const (t : ℝ))).add (hsqt.const_mul (c g))
      simp only [zero_mul, add_zero, mul_zero] at hb
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hb
      exact norm_exp_chernoffGen_apply_sub_le_of_lipschitz _ (hF _) (hτr n) t.2 g (u g)
        (hM g hg) (hc g hg) (hlip g hg) (hrate g hg n)
    exact tendsto_nhds_unique hTK hpt

end ChernoffProductNotes.NeklyudovResolventRate
