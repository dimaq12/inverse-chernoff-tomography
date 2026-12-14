import Mathlib
import ChernoffProductNotes.InverseChernoffFullTheorem

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

/-!
# Bias correction and Richardson extrapolation for inverse Chernoff estimators

An estimator `θ̂_n` of a parameter `θ*`, obtained by fitting a Chernoff (splitting,
time-stepping) forward model with `n` steps, typically satisfies the first-order expansion
`θ̂_n = θ* + c₁/n + O(n⁻²)` (Part C of `InverseChernoffFullTheorem`). This module records the
elementary but quantitative consequences of that expansion, with explicit constants.

* `bias_corrected_error`: `‖(θ̂_n − c₁/n) − θ*‖ ≤ K/n²` (the coefficient `c₁` is known).
* `richardson_error`: `‖(2θ̂_{2n} − θ̂_n) − θ*‖ ≤ 3K/(2n²)`, without knowledge of `c₁`;
  `richardson_ratio_error`: for a general refinement ratio `p > 1`,
  `‖(p − 1)⁻¹(p θ̂_{pn} − θ̂_n) − θ*‖ ≤ K(p + 1)/(p(p − 1)n²)`.
* `bias_corrected_error_of_bias_expansion`, `richardson_error_of_bias_expansion`: the same
  conclusions with the constant produced by `inverse_chernoff_bias_expansion` (the coefficient
  `c₁` with `A c₁ = −h` is the same at `n` and `2n` because `A` and `h` do not depend on `n`).
* `raw_error_lower`, `raw_error_upper`: `‖c₁‖/n − K/n² ≤ ‖θ̂_n − θ*‖ ≤ ‖c₁‖/n + K/n²`;
  `tendsto_mul_raw_error`: `n‖θ̂_n − θ*‖ → ‖c₁‖`, `tendsto_mul_richardson_error`:
  `n‖2θ̂_{2n} − θ̂_n − θ*‖ → 0`. Hence the order gain is real exactly when `c₁ ≠ 0`.
* `richardson_second_order`: under `θ̂_n = θ* + c₁/n + c₂/n² + O(n⁻³)` the Richardson error is
  `−c₂/(2n²) + O(n⁻³)` with explicit constant `5K/4`; `richardson_error_lower` makes the rate
  `n⁻²` sharp when `c₂ ≠ 0`; `romberg_error`: the second extrapolation
  `(8θ̂_{4n} − 6θ̂_{2n} + θ̂_n)/3` has error `≤ 5K/(8n³)`.
* `noisy_richardson_error`, `richardson_better_than_raw`: with perturbations `η_n` of size `δ`
  whose variation between `n` and `2n` is `ε` (data noise enters both fits through the same
  data), the Richardson error is at most `3K/(2n²) + δ + 2ε`, and it is strictly smaller than
  the raw error as soon as `‖c₁‖/n > 5K/(2n²) + 2δ + 2ε`.
-/

open Filter Topology

namespace ChernoffProductNotes.InverseChernoffBiasCorrection

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ## First-order expansion: bias correction and Richardson extrapolation -/

/-- **Bias-corrected estimator.** If `‖θ̂ − θ* − n⁻¹ c₁‖ ≤ K/n²`, then the corrected estimator
`θ̂ − n⁻¹ c₁` has error at most `K/n²`. -/
theorem bias_corrected_error {θs c₁ x : V} {n K : ℝ}
    (hx : ‖x - θs - n⁻¹ • c₁‖ ≤ K / n ^ 2) :
    ‖(x - n⁻¹ • c₁) - θs‖ ≤ K / n ^ 2 := by
  rwa [sub_right_comm]

/-- Algebraic identity behind Richardson extrapolation with ratio `p`. -/
lemma richardson_ratio_identity (θs c₁ x y : V) {n p : ℝ} (hn : n ≠ 0) (hp : p ≠ 0)
    (hp1 : p - 1 ≠ 0) :
    (p - 1)⁻¹ • (p • y - x) - θs =
      (p - 1)⁻¹ • (p • (y - θs - (p * n)⁻¹ • c₁) - (x - θs - n⁻¹ • c₁)) := by
  have e : p • ((p * n)⁻¹ • c₁) = n⁻¹ • c₁ := by
    rw [smul_smul]; congr 1; field_simp
  have e2 : (p - 1)⁻¹ • (p • θs - θs) = θs := by
    rw [show p • θs - θs = (p - 1) • θs by rw [sub_smul, one_smul], smul_smul,
      inv_mul_cancel₀ hp1, one_smul]
  calc (p - 1)⁻¹ • (p • y - x) - θs
      = (p - 1)⁻¹ • (p • y - x) - (p - 1)⁻¹ • (p • θs - θs) := by rw [e2]
    _ = (p - 1)⁻¹ • (p • (y - θs - (p * n)⁻¹ • c₁) - (x - θs - n⁻¹ • c₁)) := by
        rw [← smul_sub]; congr 1
        rw [smul_sub, smul_sub, e]; abel

/-- **Richardson extrapolation with ratio `p > 1`.** If the first-order expansion holds at `n`
and at `p n` with the same `c₁` and constant `K`, then
`‖(p − 1)⁻¹ (p θ̂_{pn} − θ̂_n) − θ*‖ ≤ K (p + 1) / (p (p − 1) n²)`. -/
theorem richardson_ratio_error {θs c₁ x y : V} {n p K : ℝ} (hn : 0 < n) (hp : 1 < p)
    (hx : ‖x - θs - n⁻¹ • c₁‖ ≤ K / n ^ 2)
    (hy : ‖y - θs - (p * n)⁻¹ • c₁‖ ≤ K / (p * n) ^ 2) :
    ‖(p - 1)⁻¹ • (p • y - x) - θs‖ ≤ K * (p + 1) / (p * (p - 1) * n ^ 2) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  rw [richardson_ratio_identity θs c₁ x y hn.ne' hp0.ne' hp1.ne', norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hp1.le)]
  have h1 : ‖p • (y - θs - (p * n)⁻¹ • c₁) - (x - θs - n⁻¹ • c₁)‖ ≤
      p * (K / (p * n) ^ 2) + K / n ^ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hp0.le]
    gcongr
  calc (p - 1)⁻¹ * ‖p • (y - θs - (p * n)⁻¹ • c₁) - (x - θs - n⁻¹ • c₁)‖
      ≤ (p - 1)⁻¹ * (p * (K / (p * n) ^ 2) + K / n ^ 2) := by gcongr
    _ = K * (p + 1) / (p * (p - 1) * n ^ 2) := by field_simp; ring

/-- **Richardson extrapolation (ratio 2).** If `‖θ̂_n − θ* − c₁/n‖ ≤ K/n²` and
`‖θ̂_{2n} − θ* − c₁/(2n)‖ ≤ K/(2n)²` with the same unknown `c₁`, then
`‖(2θ̂_{2n} − θ̂_n) − θ*‖ ≤ 3K/(2n²)`. -/
theorem richardson_error {θs c₁ x y : V} {n K : ℝ} (hn : 0 < n)
    (hx : ‖x - θs - n⁻¹ • c₁‖ ≤ K / n ^ 2)
    (hy : ‖y - θs - (2 * n)⁻¹ • c₁‖ ≤ K / (2 * n) ^ 2) :
    ‖((2 : ℝ) • y - x) - θs‖ ≤ 3 * K / (2 * n ^ 2) := by
  have := richardson_ratio_error (p := 2) hn (by norm_num) hx hy
  norm_num at this
  convert this using 2; ring

/-! ## Constants from the quantitative bias expansion -/

/-- **Bias correction with the constant of `inverse_chernoff_bias_expansion`.** Here
`Δ = θ̂_n − θ*` solves the perturbed normal equation of that theorem. -/
theorem bias_corrected_error_of_bias_expansion {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (A : V →L[ℝ] W) {σ K ρ n : ℝ}
    (hσ : 0 < σ) (hK : 0 ≤ K) (hn : 1 ≤ n) (hA : ∀ v, σ * ‖v‖ ≤ ‖A v‖)
    (h : W) (c₁ θs x : V) (q r s : W) (hc : A c₁ = -h)
    (heq : A (x - θs) + q + n⁻¹ • (h + r) + s = 0)
    (hq : ‖q‖ ≤ K * ‖x - θs‖ ^ 2) (hr : ‖r‖ ≤ K * ‖x - θs‖) (hs : ‖s‖ ≤ K / n ^ 2)
    (hρ : ‖x - θs‖ ≤ ρ) (hKρ : K * ρ ≤ σ / 4) (hKn : K / n ≤ σ / 4) :
    ‖(x - n⁻¹ • c₁) - θs‖ ≤
      K * ((2 * (‖h‖ + K) / σ) ^ 2 + 2 * (‖h‖ + K) / σ + 1) / σ / n ^ 2 :=
  bias_corrected_error
    (ChernoffProductNotes.InverseChernoff.inverse_chernoff_bias_expansion A hσ hK hn hA h c₁
      (x - θs) q r s hc heq hq hr hs hρ hKρ hKn).2

/-- **Richardson extrapolation with the constant of `inverse_chernoff_bias_expansion`.**
The fits at `n` and `2n` solve perturbed normal equations with the same coercive `A` and the
same leading forcing `h`; no knowledge of `c₁` is used by the estimator `2θ̂_{2n} − θ̂_n`. -/
theorem richardson_error_of_bias_expansion {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (A : V →L[ℝ] W) {σ K ρ₁ ρ₂ n : ℝ}
    (hσ : 0 < σ) (hK : 0 ≤ K) (hn : 1 ≤ n) (hA : ∀ v, σ * ‖v‖ ≤ ‖A v‖)
    (h : W) (c₁ θs x y : V) (q₁ r₁ s₁ q₂ r₂ s₂ : W) (hc : A c₁ = -h)
    (heq₁ : A (x - θs) + q₁ + n⁻¹ • (h + r₁) + s₁ = 0)
    (heq₂ : A (y - θs) + q₂ + (2 * n)⁻¹ • (h + r₂) + s₂ = 0)
    (hq₁ : ‖q₁‖ ≤ K * ‖x - θs‖ ^ 2) (hr₁ : ‖r₁‖ ≤ K * ‖x - θs‖) (hs₁ : ‖s₁‖ ≤ K / n ^ 2)
    (hq₂ : ‖q₂‖ ≤ K * ‖y - θs‖ ^ 2) (hr₂ : ‖r₂‖ ≤ K * ‖y - θs‖)
    (hs₂ : ‖s₂‖ ≤ K / (2 * n) ^ 2)
    (hρ₁ : ‖x - θs‖ ≤ ρ₁) (hρ₂ : ‖y - θs‖ ≤ ρ₂) (hKρ₁ : K * ρ₁ ≤ σ / 4)
    (hKρ₂ : K * ρ₂ ≤ σ / 4) (hKn : K / n ≤ σ / 4) :
    ‖((2 : ℝ) • y - x) - θs‖ ≤
      3 * (K * ((2 * (‖h‖ + K) / σ) ^ 2 + 2 * (‖h‖ + K) / σ + 1) / σ) / (2 * n ^ 2) := by
  have hn0 : 0 < n := by linarith
  have hKn₂ : K / (2 * n) ≤ σ / 4 :=
    (div_le_div_of_nonneg_left hK hn0 (by linarith)).trans hKn
  have e₁ := (ChernoffProductNotes.InverseChernoff.inverse_chernoff_bias_expansion A hσ hK hn
    hA h c₁ (x - θs) q₁ r₁ s₁ hc heq₁ hq₁ hr₁ hs₁ hρ₁ hKρ₁ hKn).2
  have e₂ := (ChernoffProductNotes.InverseChernoff.inverse_chernoff_bias_expansion A hσ hK
    (by linarith) hA h c₁ (y - θs) q₂ r₂ s₂ hc heq₂ hq₂ hr₂ hs₂ hρ₂ hKρ₂ hKn₂).2
  exact richardson_error hn0 e₁ e₂

/-! ## The order gain is real: two-sided bounds and asymptotics -/

/-- **Lower bound for the uncorrected estimator.** `‖θ̂_n − θ*‖ ≥ ‖c₁‖/n − K/n²`. -/
theorem raw_error_lower {θs c₁ x : V} {n K : ℝ} (hn : 0 < n)
    (hx : ‖x - θs - n⁻¹ • c₁‖ ≤ K / n ^ 2) :
    ‖c₁‖ / n - K / n ^ 2 ≤ ‖x - θs‖ := by
  have h1 := norm_sub_norm_le (n⁻¹ • c₁) (x - θs)
  have h2 : ‖n⁻¹ • c₁ - (x - θs)‖ = ‖x - θs - n⁻¹ • c₁‖ := norm_sub_rev _ _
  rw [h2, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le)] at h1
  rw [div_eq_inv_mul]
  linarith

/-- **Upper bound for the uncorrected estimator.** `‖θ̂_n − θ*‖ ≤ ‖c₁‖/n + K/n²`. -/
theorem raw_error_upper {θs c₁ x : V} {n K : ℝ} (hn : 0 < n)
    (hx : ‖x - θs - n⁻¹ • c₁‖ ≤ K / n ^ 2) :
    ‖x - θs‖ ≤ ‖c₁‖ / n + K / n ^ 2 := by
  have e : x - θs = (x - θs - n⁻¹ • c₁) + n⁻¹ • c₁ := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), div_eq_inv_mul (‖c₁‖)]
  linarith

/-- If `θ̂_n = θ* + c₁/n + O(n⁻²)` along `ℕ`, then `n (θ̂_n − θ*) → c₁`. -/
theorem tendsto_smul_raw_error (θ : ℕ → V) (θs c₁ : V) {K : ℝ}
    (hexp : ∀ n : ℕ, 0 < n → ‖θ n - θs - (n : ℝ)⁻¹ • c₁‖ ≤ K / (n : ℝ) ^ 2) :
    Tendsto (fun n : ℕ => (n : ℝ) • (θ n - θs)) atTop (𝓝 c₁) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat K)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have e : (n : ℝ) • (θ n - θs) - c₁ = (n : ℝ) • (θ n - θs - (n : ℝ)⁻¹ • c₁) := by
    rw [smul_sub (n : ℝ) (θ n - θs), smul_smul, mul_inv_cancel₀ hnR.ne', one_smul]
  rw [e, norm_smul, Real.norm_of_nonneg hnR.le]
  calc (n : ℝ) * ‖θ n - θs - (n : ℝ)⁻¹ • c₁‖ ≤ n * (K / (n : ℝ) ^ 2) := by
        gcongr; exact hexp n hn
    _ = K / n := by field_simp

/-- **The uncorrected error is exactly of order `1/n`:** `n ‖θ̂_n − θ*‖ → ‖c₁‖`. -/
theorem tendsto_mul_raw_error (θ : ℕ → V) (θs c₁ : V) {K : ℝ}
    (hexp : ∀ n : ℕ, 0 < n → ‖θ n - θs - (n : ℝ)⁻¹ • c₁‖ ≤ K / (n : ℝ) ^ 2) :
    Tendsto (fun n : ℕ => (n : ℝ) * ‖θ n - θs‖) atTop (𝓝 ‖c₁‖) := by
  refine ((tendsto_smul_raw_error θ θs c₁ hexp).norm).congr' ?_
  filter_upwards with n
  rw [norm_smul, Real.norm_natCast]

/-- **The Richardson error is `o(1/n)`:** `n ‖2θ̂_{2n} − θ̂_n − θ*‖ → 0`; more precisely it is
bounded by `3K/(2n)`. -/
theorem tendsto_mul_richardson_error (θ : ℕ → V) (θs c₁ : V) {K : ℝ}
    (hexp : ∀ n : ℕ, 0 < n → ‖θ n - θs - (n : ℝ)⁻¹ • c₁‖ ≤ K / (n : ℝ) ^ 2) :
    Tendsto (fun n : ℕ => (n : ℝ) * ‖((2 : ℝ) • θ (2 * n) - θ n) - θs‖) atTop (𝓝 0) := by
  have hK : 0 ≤ K := by
    have := (norm_nonneg _).trans (hexp 1 one_pos); simpa using this
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_
    ((tendsto_const_div_atTop_nhds_zero_nat (3 * K / 2)))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 := hexp (2 * n) (by omega)
  push_cast at h2
  have hR := richardson_error hnR (hexp n hn) h2
  calc (n : ℝ) * ‖((2 : ℝ) • θ (2 * n) - θ n) - θs‖ ≤ n * (3 * K / (2 * (n : ℝ) ^ 2)) := by
        gcongr
    _ = 3 * K / 2 / n := by field_simp

/-! ## Second-order expansion: sharpness of the Richardson rate and Romberg step -/

/-- **Next term of the Richardson error.** If
`‖θ̂_m − θ* − c₁/m − c₂/m²‖ ≤ K/m³` at `m = n` and `m = 2n`, then
`‖(2θ̂_{2n} − θ̂_n) − θ* + c₂/(2n²)‖ ≤ 5K/(4n³)`. -/
theorem richardson_second_order {θs c₁ c₂ x y : V} {n K : ℝ} (hn : 0 < n)
    (hx : ‖x - θs - n⁻¹ • c₁ - (n ^ 2)⁻¹ • c₂‖ ≤ K / n ^ 3)
    (hy : ‖y - θs - (2 * n)⁻¹ • c₁ - ((2 * n) ^ 2)⁻¹ • c₂‖ ≤ K / (2 * n) ^ 3) :
    ‖((2 : ℝ) • y - x) - θs + (2 * n ^ 2)⁻¹ • c₂‖ ≤ 5 * K / (4 * n ^ 3) := by
  have e : ((2 : ℝ) • y - x) - θs + (2 * n ^ 2)⁻¹ • c₂ =
      (2 : ℝ) • (y - θs - (2 * n)⁻¹ • c₁ - ((2 * n) ^ 2)⁻¹ • c₂) -
        (x - θs - n⁻¹ • c₁ - (n ^ 2)⁻¹ • c₂) := by
    have a1 : (2 : ℝ) • ((2 * n)⁻¹ • c₁) = n⁻¹ • c₁ := by
      rw [smul_smul]; congr 1; field_simp
    have a2 : (2 : ℝ) • (((2 * n) ^ 2)⁻¹ • c₂) = (n ^ 2)⁻¹ • c₂ - (2 * n ^ 2)⁻¹ • c₂ := by
      rw [smul_smul, ← sub_smul]; congr 1; field_simp; ring
    rw [smul_sub, smul_sub, smul_sub, a1, a2]
    module
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_two]
  calc 2 * ‖y - θs - (2 * n)⁻¹ • c₁ - ((2 * n) ^ 2)⁻¹ • c₂‖ +
        ‖x - θs - n⁻¹ • c₁ - (n ^ 2)⁻¹ • c₂‖ ≤ 2 * (K / (2 * n) ^ 3) + K / n ^ 3 := by
        gcongr
    _ = 5 * K / (4 * n ^ 3) := by field_simp; ring

/-- **Sharpness of the Richardson rate.** Under the second-order expansion,
`‖(2θ̂_{2n} − θ̂_n) − θ*‖ ≥ ‖c₂‖/(2n²) − 5K/(4n³)`; so the rate `n⁻²` cannot be improved when
`c₂ ≠ 0`. -/
theorem richardson_error_lower {θs c₁ c₂ x y : V} {n K : ℝ} (hn : 0 < n)
    (hx : ‖x - θs - n⁻¹ • c₁ - (n ^ 2)⁻¹ • c₂‖ ≤ K / n ^ 3)
    (hy : ‖y - θs - (2 * n)⁻¹ • c₁ - ((2 * n) ^ 2)⁻¹ • c₂‖ ≤ K / (2 * n) ^ 3) :
    ‖c₂‖ / (2 * n ^ 2) - 5 * K / (4 * n ^ 3) ≤ ‖((2 : ℝ) • y - x) - θs‖ := by
  have h := richardson_second_order hn hx hy
  have h1 := norm_sub_norm_le ((2 * n ^ 2)⁻¹ • c₂) (-(((2 : ℝ) • y - x) - θs))
  rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_neg, sub_neg_eq_add,
    add_comm] at h1
  rw [div_eq_inv_mul (‖c₂‖)]
  linarith

/-- **Romberg step.** Under the second-order expansion at `n`, `2n`, `4n`, the twice
extrapolated estimator `(8θ̂_{4n} − 6θ̂_{2n} + θ̂_n)/3 = (4R_{2n} − R_n)/3`, with
`R_m = 2θ̂_{2m} − θ̂_m`, has error at most `5K/(8n³)`. -/
theorem romberg_error {θs c₁ c₂ x y z : V} {n K : ℝ} (hn : 0 < n)
    (hx : ‖x - θs - n⁻¹ • c₁ - (n ^ 2)⁻¹ • c₂‖ ≤ K / n ^ 3)
    (hy : ‖y - θs - (2 * n)⁻¹ • c₁ - ((2 * n) ^ 2)⁻¹ • c₂‖ ≤ K / (2 * n) ^ 3)
    (hz : ‖z - θs - (4 * n)⁻¹ • c₁ - ((4 * n) ^ 2)⁻¹ • c₂‖ ≤ K / (4 * n) ^ 3) :
    ‖(3 : ℝ)⁻¹ • ((8 : ℝ) • z - (6 : ℝ) • y + x) - θs‖ ≤ 5 * K / (8 * n ^ 3) := by
  set ex := x - θs - n⁻¹ • c₁ - (n ^ 2)⁻¹ • c₂
  set ey := y - θs - (2 * n)⁻¹ • c₁ - ((2 * n) ^ 2)⁻¹ • c₂
  set ez := z - θs - (4 * n)⁻¹ • c₁ - ((4 * n) ^ 2)⁻¹ • c₂
  have hx' : x = ex + θs + n⁻¹ • c₁ + (n ^ 2)⁻¹ • c₂ := by simp only [ex]; abel
  have hy' : y = ey + θs + (2 * n)⁻¹ • c₁ + ((2 * n) ^ 2)⁻¹ • c₂ := by simp only [ey]; abel
  have hz' : z = ez + θs + (4 * n)⁻¹ • c₁ + ((4 * n) ^ 2)⁻¹ • c₂ := by simp only [ez]; abel
  have e : (3 : ℝ)⁻¹ • ((8 : ℝ) • z - (6 : ℝ) • y + x) - θs =
      (3 : ℝ)⁻¹ • ((8 : ℝ) • ez - (6 : ℝ) • ey + ex) := by
    rw [hx', hy', hz']
    have hn' : n ≠ 0 := hn.ne'
    have k1 : (3 : ℝ)⁻¹ * (8 * (4 * n)⁻¹ - 6 * (2 * n)⁻¹ + n⁻¹) = 0 := by field_simp; ring
    have k2 : (3 : ℝ)⁻¹ * (8 * ((4 * n) ^ 2)⁻¹ - 6 * ((2 * n) ^ 2)⁻¹ + (n ^ 2)⁻¹) = 0 := by
      field_simp; ring
    have k3 : (3 : ℝ)⁻¹ * (8 - 6 + 1) = 1 := by norm_num
    calc (3 : ℝ)⁻¹ • ((8 : ℝ) • (ez + θs + (4 * n)⁻¹ • c₁ + ((4 * n) ^ 2)⁻¹ • c₂) -
            (6 : ℝ) • (ey + θs + (2 * n)⁻¹ • c₁ + ((2 * n) ^ 2)⁻¹ • c₂) +
            (ex + θs + n⁻¹ • c₁ + (n ^ 2)⁻¹ • c₂)) - θs
        = (3 : ℝ)⁻¹ • ((8 : ℝ) • ez - (6 : ℝ) • ey + ex) +
            ((3 : ℝ)⁻¹ * (8 - 6 + 1)) • θs +
            ((3 : ℝ)⁻¹ * (8 * (4 * n)⁻¹ - 6 * (2 * n)⁻¹ + n⁻¹)) • c₁ +
            ((3 : ℝ)⁻¹ * (8 * ((4 * n) ^ 2)⁻¹ - 6 * ((2 * n) ^ 2)⁻¹ + (n ^ 2)⁻¹)) • c₂ - θs := by
          module
      _ = (3 : ℝ)⁻¹ • ((8 : ℝ) • ez - (6 : ℝ) • ey + ex) := by
          rw [k1, k2, k3, zero_smul, zero_smul, one_smul]; abel
  rw [e, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hb : ‖(8 : ℝ) • ez - (6 : ℝ) • ey + ex‖ ≤ 8 * ‖ez‖ + 6 * ‖ey‖ + ‖ex‖ := by
    refine (norm_add_le _ _).trans ?_
    have := norm_sub_le ((8 : ℝ) • ez) ((6 : ℝ) • ey)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
      Real.norm_of_nonneg (by norm_num)] at this
    linarith
  calc (3 : ℝ)⁻¹ * ‖(8 : ℝ) • ez - (6 : ℝ) • ey + ex‖
      ≤ (3 : ℝ)⁻¹ * (8 * (K / (4 * n) ^ 3) + 6 * (K / (2 * n) ^ 3) + K / n ^ 3) := by
        gcongr; exact hb.trans (by gcongr)
    _ = 5 * K / (8 * n ^ 3) := by field_simp; ring

/-! ## Perturbed estimators: discretisation bias against data noise -/

/-- **Richardson extrapolation of perturbed estimators.** Let `x' = x + η₁`, `y' = y + η₂`
(for instance `η` caused by data noise) with `‖η₁‖ ≤ δ` and `‖η₂ − η₁‖ ≤ ε`. Then
`‖(2y' − x') − θ*‖ ≤ 3K/(2n²) + δ + 2ε`. When both fits use the same data, `ε` is typically
much smaller than `δ`; the crude choice `ε = 2δ` gives the worst case `3K/(2n²) + 5δ`. -/
theorem noisy_richardson_error {θs c₁ x y η₁ η₂ : V} {n K δ ε : ℝ} (hn : 0 < n)
    (hx : ‖x - θs - n⁻¹ • c₁‖ ≤ K / n ^ 2)
    (hy : ‖y - θs - (2 * n)⁻¹ • c₁‖ ≤ K / (2 * n) ^ 2)
    (hη₁ : ‖η₁‖ ≤ δ) (hη : ‖η₂ - η₁‖ ≤ ε) :
    ‖((2 : ℝ) • (y + η₂) - (x + η₁)) - θs‖ ≤ 3 * K / (2 * n ^ 2) + δ + 2 * ε := by
  have hR := richardson_error hn hx hy
  have e : ((2 : ℝ) • (y + η₂) - (x + η₁)) - θs =
      (((2 : ℝ) • y - x) - θs) + (η₁ + (2 : ℝ) • (η₂ - η₁)) := by
    module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h2 : ‖η₁ + (2 : ℝ) • (η₂ - η₁)‖ ≤ δ + 2 * ε := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_two]; linarith
  linarith

/-- **When the extrapolation pays off.** Under the hypotheses of `noisy_richardson_error`, if
`‖c₁‖/n > 5K/(2n²) + 2δ + 2ε`, then the Richardson estimator `2y' − x'` is strictly closer to
`θ*` than the uncorrected perturbed estimator `x'`. -/
theorem richardson_better_than_raw {θs c₁ x y η₁ η₂ : V} {n K δ ε : ℝ} (hn : 0 < n)
    (hx : ‖x - θs - n⁻¹ • c₁‖ ≤ K / n ^ 2)
    (hy : ‖y - θs - (2 * n)⁻¹ • c₁‖ ≤ K / (2 * n) ^ 2)
    (hη₁ : ‖η₁‖ ≤ δ) (hη : ‖η₂ - η₁‖ ≤ ε)
    (hgap : 5 * K / (2 * n ^ 2) + 2 * δ + 2 * ε < ‖c₁‖ / n) :
    ‖((2 : ℝ) • (y + η₂) - (x + η₁)) - θs‖ < ‖(x + η₁) - θs‖ := by
  have hR := noisy_richardson_error hn hx hy hη₁ hη
  have hlow := raw_error_lower hn hx
  have hraw : ‖x - θs‖ - δ ≤ ‖(x + η₁) - θs‖ := by
    have e : (x + η₁) - θs = (x - θs) + η₁ := by abel
    rw [e]
    have := norm_sub_norm_le (x - θs) (-η₁)
    rw [sub_neg_eq_add, norm_neg] at this
    linarith
  have e3 : 3 * K / (2 * n ^ 2) + K / n ^ 2 = 5 * K / (2 * n ^ 2) := by
    field_simp; ring
  linarith

end ChernoffProductNotes.InverseChernoffBiasCorrection
