import Mathlib
import ChernoffProductNotes.InverseChernoffQuantitativeNeklyudov
import ChernoffProductNotes.InverseChernoffOrbitBoundNecessity

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

/-!
# Literal-statement bridges

Short corollaries that restate existing inverse-Chernoff and Chernoff-rate results in the exact
form used in the source texts. (The eventual-rate criterion
`RemizovProblem30Partial.rateSet_eventually_iff` is in `RemizovProblem30Partial`.)

* `QuantitativeNeklyudov.chernoff_rate_of_quadratic_tangency_bounded` and
  `QuantitativeNeklyudov.chernoff_uniform_rate_of_quadratic_tangency_bounded`: in a normed
  `ℝ`-algebra, if `S(r)^m = S(mr)`, `‖S(r) − 1‖ ≤ λ r` on `[0, T]` and
  `‖F(s) − S(s)‖ ≤ K s²` for `0 < s ≤ s₀`, then the power bounds on `F(t/n)` and `S(t/n)` are
  automatic and `‖F(t/n)ⁿ − S(t)‖ ≤ e^{(λ + K s₀) t} e^{λ t} K t² / n` whenever `t/n ≤ s₀`.
  Together with `chernoff_rate_forces_quadratic_tangency` this gives, for bounded generators,
  "uniform operator-norm `O(1/n)` rate on `[0, T]` ⇔ `F(s) = S(s) + O(s²)`" with no a priori power
  bound on `F` (the rate is obtained for `n ≥ T/s₀`).
* `InverseChernoffOrbitBound.power_bound_necessary_strong`: the name used in the manuscript for
  `orbit_bound_necessary_strong` (same statement).
-/

open Filter Topology Set

namespace ChernoffProductNotes.QuantitativeNeklyudov

variable {R : Type*} [NormedRing R] [NormOneClass R] [NormedAlgebra ℝ R]

/-- Power bound from first-order closeness: `‖S(τ)^m‖ ≤ e^{λ t}` for `m τ ≤ t`. -/
lemma norm_pow_le_exp_of_lip (A : R) {c τ t : ℝ} (hc : 0 ≤ c)
    (hA : ‖A‖ ≤ 1 + c * τ) {m : ℕ} (hm : (m : ℝ) * τ ≤ t) :
    ‖A ^ m‖ ≤ Real.exp (c * t) := by
  have h1 : ‖A‖ ≤ Real.exp (c * τ) := hA.trans (by
    have := Real.add_one_le_exp (c * τ); linarith)
  calc ‖A ^ m‖ ≤ ‖A‖ ^ m := norm_pow_le A m
    _ ≤ Real.exp (c * τ) ^ m := pow_le_pow_left₀ (norm_nonneg _) h1 m
    _ = Real.exp (m * (c * τ)) := (Real.exp_nat_mul _ m).symm
    _ ≤ Real.exp (c * t) := by
        apply Real.exp_le_exp.mpr
        have : (m : ℝ) * (c * τ) = c * ((m : ℝ) * τ) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hm hc

/-- **Chernoff with rate, bounded case, without a power-bound hypothesis.** In a normed
`ℝ`-algebra, let `S(r)^m = S(mr)`, `‖S(r) − 1‖ ≤ λ r` for `r ∈ [0, T]`, and
`‖F(s) − S(s)‖ ≤ K s²` for `0 < s ≤ s₀`. Then for `0 < t ≤ T` and `n ≥ 1` with `t/n ≤ s₀`,
`‖F(t/n)ⁿ − S(t)‖ ≤ e^{(λ + K s₀) t} e^{λ t} K t² / n`. The power bounds required by
`chernoff_rate_of_quadratic_tangency` are derived, not assumed. -/
theorem chernoff_rate_of_quadratic_tangency_bounded (F S : ℝ → R) {T K lam s₀ t : ℝ} {n : ℕ}
    (hn : 0 < n) (hK : 0 ≤ K) (hlam : 0 ≤ lam)
    (hS_pow : ∀ (m : ℕ) (r : ℝ), S r ^ m = S (m * r))
    (hS_lip : ∀ r ∈ Icc 0 T, ‖S r - 1‖ ≤ lam * r)
    (htan : ∀ s : ℝ, 0 < s → s ≤ s₀ → ‖F s - S s‖ ≤ K * s ^ 2)
    (ht : 0 < t) (htT : t ≤ T) (hts : t / n ≤ s₀) :
    ‖F (t / n) ^ n - S t‖
      ≤ Real.exp ((lam + K * s₀) * t) * Real.exp (lam * t) * K * t ^ 2 / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set τ := t / n with hτdef
  have hτ : 0 < τ := div_pos ht hnR
  have hτT : τ ∈ Icc 0 T := by
    refine ⟨hτ.le, le_trans ?_ htT⟩
    rw [hτdef, div_le_iff₀ hnR]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hs₀ : 0 ≤ s₀ := hτ.le.trans hts
  have hSτ : ‖S τ‖ ≤ 1 + lam * τ := by
    have := hS_lip τ hτT
    calc ‖S τ‖ = ‖(S τ - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖S τ - 1‖ + ‖(1 : R)‖ := norm_add_le _ _
      _ ≤ lam * τ + 1 := by rw [norm_one]; linarith
      _ = 1 + lam * τ := by ring
  have hFτ : ‖F τ‖ ≤ 1 + (lam + K * s₀) * τ := by
    have h1 := htan τ hτ hts
    have h2 : K * τ ^ 2 ≤ K * s₀ * τ := by
      have : τ ^ 2 ≤ s₀ * τ := by nlinarith
      nlinarith
    calc ‖F τ‖ = ‖(F τ - S τ) + S τ‖ := by rw [sub_add_cancel]
      _ ≤ ‖F τ - S τ‖ + ‖S τ‖ := norm_add_le _ _
      _ ≤ K * τ ^ 2 + (1 + lam * τ) := add_le_add h1 hSτ
      _ ≤ 1 + (lam + K * s₀) * τ := by nlinarith
  have hmt : ∀ m < n, (m : ℝ) * τ ≤ t := by
    intro m hm
    have : (m : ℝ) ≤ n := by exact_mod_cast hm.le
    calc (m : ℝ) * τ ≤ n * τ := mul_le_mul_of_nonneg_right this hτ.le
      _ = t := by rw [hτdef]; field_simp
  have hM : ∀ j < n, ‖F τ ^ j‖ ≤ Real.exp ((lam + K * s₀) * t) := fun j hj =>
    norm_pow_le_exp_of_lip (F τ) (by positivity) hFτ (hmt j hj)
  have hβ : ∀ m < n, ‖S τ ^ m‖ ≤ Real.exp (lam * t) := fun m hm =>
    norm_pow_le_exp_of_lip (S τ) hlam hSτ (hmt m hm)
  have htan' : ‖F τ - S τ‖ ≤ K * τ ^ 2 := htan τ hτ hts
  exact chernoff_rate_of_quadratic_tangency F S hn (Real.exp_pos _).le (Real.exp_pos _).le
    hS_pow hM hβ htan'

/-- **Uniform `O(1/n)` rate on `(0, T]` from quadratic tangency (bounded case).** Under the
hypotheses of `chernoff_rate_of_quadratic_tangency_bounded` with `s₀ > 0`, for every `n ≥ 1` with
`T/n ≤ s₀` and every `t ∈ (0, T]`,
`‖F(t/n)ⁿ − S(t)‖ ≤ e^{(λ + K s₀) T} e^{λ T} K T² / n`. -/
theorem chernoff_uniform_rate_of_quadratic_tangency_bounded (F S : ℝ → R) {T K lam s₀ : ℝ}
    (hK : 0 ≤ K) (hlam : 0 ≤ lam) (hs₀ : 0 < s₀)
    (hS_pow : ∀ (m : ℕ) (r : ℝ), S r ^ m = S (m * r))
    (hS_lip : ∀ r ∈ Icc 0 T, ‖S r - 1‖ ≤ lam * r)
    (htan : ∀ s : ℝ, 0 < s → s ≤ s₀ → ‖F s - S s‖ ≤ K * s ^ 2) :
    ∀ n : ℕ, 0 < n → T / n ≤ s₀ → ∀ t ∈ Ioc 0 T,
      ‖F (t / n) ^ n - S t‖
        ≤ Real.exp ((lam + K * s₀) * T) * Real.exp (lam * T) * K * T ^ 2 / n := by
  intro n hn hTn t ht
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hts : t / n ≤ s₀ := le_trans (div_le_div_of_nonneg_right ht.2 hnR.le) hTn
  refine (chernoff_rate_of_quadratic_tangency_bounded F S hn hK hlam hS_pow hS_lip htan
    ht.1 ht.2 hts).trans ?_
  have hc : 0 ≤ lam + K * s₀ := by positivity
  have e1 : Real.exp ((lam + K * s₀) * t) ≤ Real.exp ((lam + K * s₀) * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hc)
  have e2 : Real.exp (lam * t) ≤ Real.exp (lam * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hlam)
  have e3 : t ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ ht.1.le ht.2 2
  gcongr

end ChernoffProductNotes.QuantitativeNeklyudov

namespace ChernoffProductNotes.InverseChernoffOrbitBound

open ChernoffProductNotes.InverseChernoffUnbounded

/-- `power_bound_necessary_strong` is the manuscript name of `orbit_bound_necessary_strong`
(identical statement; see that theorem for the list of properties). -/
theorem power_bound_necessary_strong :
    F₁ 0 = 1 ∧ F₂ 0 = 1 ∧ Dense (finSupp : Set L2) ∧ L₁ ≠ L₂ ∧
      (∀ v ∈ finSupp, Tendsto (fun τ => ‖F₁ τ v - v - τ • L₁ v‖ / τ) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ v ∈ finSupp, ∀ τ : ℝ, F₂ τ v - v - τ • L₂ v = 0) ∧
      (∀ v ∈ finSupp, ∃ ρ > 0, ∀ τ, 0 < τ → τ < ρ → ‖F₁ τ v - v - τ • L₁ v‖ ≤ τ ^ 2 * ‖v‖) ∧
      (∀ v : L2, ∀ τ, 0 < τ → τ ≤ 1 → ‖F₁ τ (L₁ v) - L₁ v‖ ≤ τ * ‖v‖) ∧
      (∀ v : L2, ∀ τ : ℝ, F₂ τ (L₂ v) - L₂ v = 0) ∧
      (∀ t, 0 < t → ∀ n : ℕ, 0 < n → 3 ∣ n → F₁ (t / n) ^ n = F₂ (t / n) ^ n) ∧
      (∀ t, 0 < t → Tendsto (fun n : ℕ => (F₁ (t / n) ^ n) (bvec 0)) atTop (𝓝 (bvec 0))) ∧
      (∀ t : ℝ, Tendsto (fun n : ℕ => (F₂ (t / n) ^ n) (bvec 0)) atTop (𝓝 (bvec 0))) ∧
      (∀ τ, ∃ C, ∀ k : ℕ, ‖F₁ τ ^ k‖ ≤ C) ∧
      (∀ δ > 0, ∀ M : ℝ, ∃ τ, 0 < τ ∧ τ ≤ δ ∧ ∃ k : ℕ, M < ‖F₁ τ ^ k‖) :=
  orbit_bound_necessary_strong

end ChernoffProductNotes.InverseChernoffOrbitBound
