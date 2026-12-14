import Mathlib

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.deprecated false
set_option maxHeartbeats 4000000

/-!
# The inverse Chernoff theorem in full form

Chernoff's theorem goes from a generator `L` to the semigroup: `F(t/n)^n → e^{tL}` when
`F(τ) = I + τL + o(τ)` and `‖F(τ)^k‖ ≤ M`. This module proves the converse direction in general
form: what the Chernoff data `F(t/n)^n u` determine, how stably, from how many probes, and with
which leading bias.

**Part A. Generator from Chernoff data (any normed `ℝ`-algebra, no exponentials).**
* `chernoff_power_first_order`: `‖F^n − 1 − tL‖ ≤ t²(M(‖L‖ + Ct/n)²/2 + C/n)` whenever
  `‖F − 1 − (t/n)L‖ ≤ C(t/n)²` and `‖F^k‖ ≤ M` for `k < n`.
* `inverse_chernoff_stability`: the Lipschitz estimate
  `‖L₁ − L₂‖ ≤ ‖F₁(t/n)^n − F₂(t/n)^n‖ / t + t · Q`, with `Q` explicit, uniform in `n`.
* `inverse_chernoff_uniqueness`: equal data `F₁(t/n)^n = F₂(t/n)^n` at arbitrarily small
  times `t` (any `n = n(t)`) force `L₁ = L₂`; `inverse_chernoff_uniqueness_of_limits`: the same
  from equal Chernoff limits `S₁(t) = S₂(t)`.
* `chernoff_single_time_aliasing`: the small-time hypothesis cannot be dropped. For
  `L₁ = 0`, `L₂ = 2πi` the data `exp(L/n)^n` coincide for every `n` at `t = 1`.

**Part B. Coefficients from the generator action.**
* `observation_not_injective_of_lt`: `K < N` linear observations of `N` unknowns are never
  injective; `secondOrderCoeffCount_mul_two`: a second-order operator on `ℝ^d` has
  `(d+1)(d+2)/2` coefficients, so at least that many probes are needed pointwise.
* `torus_coefficient_reconstruction`: on `𝕋¹`, with probes `1, cos, sin`,
  `c = L1`, `a = L1 − (L cos) cos x − (L sin) sin x`, `b = (L sin) cos x − (L cos) sin x`;
  `line_coefficient_reconstruction`: on `ℝ`, with probes `1, x, x²`.
* `two_probes_never_identify`: for any two continuous probe jets on a compact space and any
  continuous elliptic coefficients there are *different* continuous elliptic coefficients with
  identical generator action on both probes (a cross-product gauge field). Hence `K_min = 3`.
* `generator_value_of_trajectory` and `inverse_chernoff_torus_full`: equal observed trajectories
  `(e^{tL_i} u_m)(x)` on `t ∈ [0, δ)` for the three probes force equal coefficients
  `(a₁, b₁, c₁) = (a₂, b₂, c₂)`. This is a nonlinear statement, not a linearised one.

**Part C. The `1/n` bias of the estimator.**
* `inverse_chernoff_bias_expansion`: if `θ̂_n − θ* = Δ` solves a perturbed normal equation
  `AΔ + q + n⁻¹(h + r) + s = 0` with `‖q‖ ≤ K‖Δ‖²`, `‖r‖ ≤ K‖Δ‖`, `‖s‖ ≤ K/n²` and `A` coercive,
  then `‖Δ‖ = O(1/n)` and `‖Δ − c₁/n‖ ≤ K(E² + E + 1)/(σ n²)` with `A c₁ = −h`.
* `gaussNewton_coercive`: `‖J*J v‖ ≥ s²‖v‖` if `‖Jv‖ ≥ s‖v‖`; `exists_bias_vector`: `c₁` exists.

**Part D. The α-collapse.**
* `alpha_collapse`: if `P_n = S + B/n + O(n⁻²)` with `B ≠ 0`, the two-resolution defect ratio
  `‖P_n − P_{2n}‖ / ‖P_{2n} − P_{4n}‖ → 2` and its `log₂` tends to `1`.

The identification of the leading coefficient `B` with the Duhamel integral
`t ∫₀ᵗ e^{(t−s)L} E₂ e^{sL} ds` (`E₂ = F''(0)/2 − L²/2`) is not formalised here. It reduces to
`t² e^{tL} E₂` only when `E₂` commutes with `L`. It is checked numerically by the companion
script `exp_n1_stability_duhamel.py` (Experiment N1 of the accompanying paper).

Reference: P. R. Chernoff, J. Funct. Anal. 2 (1968) 238–242.
-/

open Filter Topology Set Matrix

namespace ChernoffProductNotes.InverseChernoff

/-! ## Part A. Generator from Chernoff data -/

section PowerExpansion

variable {R : Type*} [NormedRing R]

lemma sum_range_cast_id (n : ℕ) : ∑ k ∈ Finset.range n, (k : ℝ) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma norm_pow_sub_one_le (F : R) {M : ℝ} (k : ℕ) (hM : ∀ j < k, ‖F ^ j‖ ≤ M) :
    ‖F ^ k - 1‖ ≤ k * M * ‖F - 1‖ := by
  rw [← geom_sum_mul]
  calc ‖(∑ j ∈ Finset.range k, F ^ j) * (F - 1)‖
      ≤ ‖∑ j ∈ Finset.range k, F ^ j‖ * ‖F - 1‖ := norm_mul_le _ _
    _ ≤ (k * M) * ‖F - 1‖ := by
        gcongr
        calc ‖∑ j ∈ Finset.range k, F ^ j‖ ≤ ∑ j ∈ Finset.range k, ‖F ^ j‖ := norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.range k, M :=
              Finset.sum_le_sum fun j hj => hM j (Finset.mem_range.mp hj)
          _ = k * M := by simp

lemma pow_sub_one_sub_nsmul (F : R) (n : ℕ) :
    F ^ n - 1 - n • (F - 1) = ∑ k ∈ Finset.range n, (F ^ k - 1) * (F - 1) := by
  rw [Finset.sum_congr rfl (fun k _ => sub_mul (F ^ k) 1 (F - 1)), Finset.sum_sub_distrib,
    ← Finset.sum_mul, geom_sum_mul]
  simp [mul_sub]

lemma norm_pow_sub_one_sub_nsmul_le (F : R) {M : ℝ} (n : ℕ) (hM : ∀ j < n, ‖F ^ j‖ ≤ M) :
    ‖F ^ n - 1 - n • (F - 1)‖ ≤ ((n : ℝ) * (n - 1) / 2) * M * ‖F - 1‖ ^ 2 := by
  rw [pow_sub_one_sub_nsmul]
  calc ‖∑ k ∈ Finset.range n, (F ^ k - 1) * (F - 1)‖
      ≤ ∑ k ∈ Finset.range n, ‖(F ^ k - 1) * (F - 1)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range n, ((k : ℝ) * M * ‖F - 1‖) * ‖F - 1‖ := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' := Finset.mem_range.mp hk
        refine (norm_mul_le _ _).trans ?_
        gcongr
        exact norm_pow_sub_one_le F k fun j hj => hM j (by omega)
    _ = (∑ k ∈ Finset.range n, (k : ℝ)) * M * ‖F - 1‖ ^ 2 := by
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = ((n : ℝ) * (n - 1) / 2) * M * ‖F - 1‖ ^ 2 := by rw [sum_range_cast_id]

variable [NormedAlgebra ℝ R]

/-- **First-order Chernoff power estimate (no exponentials).** -/
theorem chernoff_power_first_order (F L : R) {n : ℕ} (hn : 0 < n) {t C M : ℝ} (ht : 0 ≤ t)
    (hM : ∀ k < n, ‖F ^ k‖ ≤ M) (hC : ‖F - 1 - (t / n) • L‖ ≤ C * (t / n) ^ 2) :
    ‖F ^ n - 1 - t • L‖ ≤ t ^ 2 * (M * (‖L‖ + C * (t / n)) ^ 2 / 2 + C / n) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set τ : ℝ := t / n with hτ
  have hτ0 : 0 ≤ τ := div_nonneg ht hnR.le
  have hnτ : (n : ℝ) * τ = t := by rw [hτ]; field_simp
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 hn)
  have hFL : ‖F - 1‖ ≤ τ * (‖L‖ + C * τ) := by
    have : F - 1 = (F - 1 - τ • L) + τ • L := by abel
    rw [this]
    calc ‖(F - 1 - τ • L) + τ • L‖ ≤ ‖F - 1 - τ • L‖ + ‖τ • L‖ := norm_add_le _ _
      _ ≤ C * τ ^ 2 + τ * ‖L‖ := by
          rw [norm_smul, Real.norm_of_nonneg hτ0]; linarith
      _ = τ * (‖L‖ + C * τ) := by ring
  have hsq : ‖F - 1‖ ^ 2 ≤ (τ * (‖L‖ + C * τ)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hFL 2
  have hA : ‖F ^ n - 1 - n • (F - 1)‖ ≤ t ^ 2 * (M * (‖L‖ + C * τ) ^ 2 / 2) := by
    refine (norm_pow_sub_one_sub_nsmul_le F n hM).trans ?_
    have ha : (n : ℝ) * (n - 1) / 2 ≤ n ^ 2 / 2 := by nlinarith
    calc ((n : ℝ) * (n - 1) / 2) * M * ‖F - 1‖ ^ 2
        ≤ ((n : ℝ) ^ 2 / 2) * M * (τ * (‖L‖ + C * τ)) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right ha hM0) hsq (sq_nonneg _)
            (mul_nonneg (by positivity) hM0)
      _ = ((n : ℝ) * τ) ^ 2 * (M * (‖L‖ + C * τ) ^ 2 / 2) := by ring
      _ = t ^ 2 * (M * (‖L‖ + C * τ) ^ 2 / 2) := by rw [hnτ]
  have h2 : (n : ℝ) • (F - 1 - τ • L) = n • (F - 1) - t • L := by
    rw [smul_sub (n : ℝ) (F - 1) (τ • L), smul_smul, hnτ, Nat.cast_smul_eq_nsmul]
  have hB : ‖n • (F - 1) - t • L‖ ≤ t ^ 2 * (C / n) := by
    rw [← h2, norm_smul, Real.norm_of_nonneg hnR.le]
    calc (n : ℝ) * ‖F - 1 - τ • L‖ ≤ n * (C * τ ^ 2) := by gcongr
      _ = t ^ 2 * (C / n) := by rw [hτ]; field_simp
  have hdec : F ^ n - 1 - t • L = (F ^ n - 1 - n • (F - 1)) + (n • (F - 1) - t • L) := by abel
  rw [hdec]
  calc ‖(F ^ n - 1 - n • (F - 1)) + (n • (F - 1) - t • L)‖
      ≤ ‖F ^ n - 1 - n • (F - 1)‖ + ‖n • (F - 1) - t • L‖ := norm_add_le _ _
    _ ≤ t ^ 2 * (M * (‖L‖ + C * τ) ^ 2 / 2) + t ^ 2 * (C / n) := add_le_add hA hB
    _ = t ^ 2 * (M * (‖L‖ + C * τ) ^ 2 / 2 + C / n) := by ring

/-- **Inverse Chernoff stability (Lipschitz recovery of the generator).** -/
theorem inverse_chernoff_stability (F₁ F₂ L₁ L₂ : R) {n : ℕ} (hn : 0 < n) {t C M : ℝ}
    (ht : 0 < t) (hM₁ : ∀ k < n, ‖F₁ ^ k‖ ≤ M) (hM₂ : ∀ k < n, ‖F₂ ^ k‖ ≤ M)
    (hC₁ : ‖F₁ - 1 - (t / n) • L₁‖ ≤ C * (t / n) ^ 2)
    (hC₂ : ‖F₂ - 1 - (t / n) • L₂‖ ≤ C * (t / n) ^ 2) :
    ‖L₁ - L₂‖ ≤ ‖F₁ ^ n - F₂ ^ n‖ / t +
      t * (M * (‖L₁‖ + C * (t / n)) ^ 2 / 2 + M * (‖L₂‖ + C * (t / n)) ^ 2 / 2 + 2 * C / n) := by
  have e₁ := chernoff_power_first_order F₁ L₁ hn ht.le hM₁ hC₁
  have e₂ := chernoff_power_first_order F₂ L₂ hn ht.le hM₂ hC₂
  have hdec : t • (L₁ - L₂) =
      (F₁ ^ n - F₂ ^ n) - (F₁ ^ n - 1 - t • L₁) + (F₂ ^ n - 1 - t • L₂) := by
    rw [smul_sub]; abel
  have key : t * ‖L₁ - L₂‖ ≤ ‖F₁ ^ n - F₂ ^ n‖ +
      t ^ 2 * (M * (‖L₁‖ + C * (t / n)) ^ 2 / 2 + C / n) +
      t ^ 2 * (M * (‖L₂‖ + C * (t / n)) ^ 2 / 2 + C / n) := by
    have : ‖t • (L₁ - L₂)‖ = t * ‖L₁ - L₂‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
    rw [← this, hdec]
    have h3 := norm_add_le ((F₁ ^ n - F₂ ^ n) - (F₁ ^ n - 1 - t • L₁)) (F₂ ^ n - 1 - t • L₂)
    have h4 := norm_sub_le (F₁ ^ n - F₂ ^ n) (F₁ ^ n - 1 - t • L₁)
    linarith
  rw [div_add' _ _ _ ht.ne', le_div_iff₀ ht]
  have e : t * (M * (‖L₁‖ + C * (t / n)) ^ 2 / 2 + M * (‖L₂‖ + C * (t / n)) ^ 2 / 2
      + 2 * C / n) * t = t ^ 2 * (M * (‖L₁‖ + C * (t / n)) ^ 2 / 2 + C / n) +
      t ^ 2 * (M * (‖L₂‖ + C * (t / n)) ^ 2 / 2 + C / n) := by ring
  rw [e]; linarith

/-- A norm bounded by `t * B` for arbitrarily small `t > 0` vanishes. -/
lemma eq_zero_of_le_small {d B δ : ℝ} (hB : 0 ≤ B)
    (h : ∀ ε > 0, ∃ t, 0 < t ∧ t < ε ∧ t ≤ δ ∧ d ≤ t * B) (hd : 0 ≤ d) : d = 0 := by
  by_contra hne
  have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hne)
  obtain ⟨t, ht0, htε, -, hle⟩ := h (d / (B + 1)) (by positivity)
  have : t * B < d := by
    calc t * B ≤ t * (B + 1) := by nlinarith
      _ < d / (B + 1) * (B + 1) := by gcongr
      _ = d := by field_simp
  linarith

omit [NormedAlgebra ℝ R] in
/-- Common constant bound for the stability remainder on `(0, δ]`. -/
lemma stability_remainder_le {L₁ L₂ : R} {C M δ t : ℝ} {n : ℕ} (hn : 0 < n) (hC : 0 ≤ C)
    (hM : 0 ≤ M) (ht : 0 < t) (htδ : t ≤ δ) :
    M * (‖L₁‖ + C * (t / n)) ^ 2 / 2 + M * (‖L₂‖ + C * (t / n)) ^ 2 / 2 + 2 * C / n ≤
      M * (‖L₁‖ + C * δ) ^ 2 / 2 + M * (‖L₂‖ + C * δ) ^ 2 / 2 + 2 * C := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have htn : t / n ≤ δ := (div_le_self ht.le hn1).trans htδ
  have htn0 : 0 ≤ t / n := by positivity
  have hCt : C * (t / n) ≤ C * δ := mul_le_mul_of_nonneg_left htn hC
  have s₁ : (‖L₁‖ + C * (t / n)) ^ 2 ≤ (‖L₁‖ + C * δ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have s₂ : (‖L₂‖ + C * (t / n)) ^ 2 ≤ (‖L₂‖ + C * δ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hc : 2 * C / n ≤ 2 * C := div_le_self (by positivity) hn1
  have m₁ := mul_le_mul_of_nonneg_left s₁ hM
  have m₂ := mul_le_mul_of_nonneg_left s₂ hM
  linarith

/-- **Inverse Chernoff uniqueness from finite-`n` data.** -/
theorem inverse_chernoff_uniqueness (F₁ F₂ : ℝ → R) (L₁ L₂ : R) {δ C M : ℝ} (hδ : 0 < δ)
    (hM₁ : ∀ τ, 0 < τ → τ ≤ δ → ∀ k : ℕ, ‖F₁ τ ^ k‖ ≤ M)
    (hM₂ : ∀ τ, 0 < τ → τ ≤ δ → ∀ k : ℕ, ‖F₂ τ ^ k‖ ≤ M)
    (hC₁ : ∀ τ, 0 < τ → τ ≤ δ → ‖F₁ τ - 1 - τ • L₁‖ ≤ C * τ ^ 2)
    (hC₂ : ∀ τ, 0 < τ → τ ≤ δ → ‖F₂ τ - 1 - τ • L₂‖ ≤ C * τ ^ 2)
    (hdata : ∀ ε > 0, ∃ t, 0 < t ∧ t < ε ∧ ∃ n : ℕ, 0 < n ∧ F₁ (t / n) ^ n = F₂ (t / n) ^ n) :
    L₁ = L₂ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM₁ δ hδ le_rfl 0)
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hC₁ δ hδ le_rfl)
    exact nonneg_of_mul_nonneg_left this (by positivity)
  set B := M * (‖L₁‖ + C * δ) ^ 2 / 2 + M * (‖L₂‖ + C * δ) ^ 2 / 2 + 2 * C
  have hB : 0 ≤ B := by positivity
  rw [← sub_eq_zero, ← norm_eq_zero]
  refine eq_zero_of_le_small (δ := δ) hB (fun ε hε => ?_) (norm_nonneg _)
  obtain ⟨t, ht0, htε, n, hn, heq⟩ := hdata (min ε δ) (lt_min hε hδ)
  have htδ : t ≤ δ := (lt_of_lt_of_le htε (min_le_right _ _)).le
  refine ⟨t, ht0, lt_of_lt_of_le htε (min_le_left _ _), htδ, ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hτ0 : 0 < t / n := by positivity
  have hτδ : t / n ≤ δ := (div_le_self ht0.le hn1).trans htδ
  have hs := inverse_chernoff_stability (F₁ (t / n)) (F₂ (t / n)) L₁ L₂ hn ht0
    (fun k _ => hM₁ _ hτ0 hτδ k) (fun k _ => hM₂ _ hτ0 hτδ k) (hC₁ _ hτ0 hτδ) (hC₂ _ hτ0 hτδ)
  rw [heq, sub_self, norm_zero, zero_div, zero_add] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left
    (stability_remainder_le hn hC0 hM0 ht0 htδ) ht0.le)

/-- **Inverse Chernoff uniqueness from the limits `S(t) = lim F(t/n)^n`.** -/
theorem inverse_chernoff_uniqueness_of_limits (F₁ F₂ : ℝ → R) (S₁ S₂ : ℝ → R) (L₁ L₂ : R)
    {δ C M : ℝ} (hδ : 0 < δ)
    (hM₁ : ∀ τ, 0 < τ → τ ≤ δ → ∀ k : ℕ, ‖F₁ τ ^ k‖ ≤ M)
    (hM₂ : ∀ τ, 0 < τ → τ ≤ δ → ∀ k : ℕ, ‖F₂ τ ^ k‖ ≤ M)
    (hC₁ : ∀ τ, 0 < τ → τ ≤ δ → ‖F₁ τ - 1 - τ • L₁‖ ≤ C * τ ^ 2)
    (hC₂ : ∀ τ, 0 < τ → τ ≤ δ → ‖F₂ τ - 1 - τ • L₂‖ ≤ C * τ ^ 2)
    (hlim₁ : ∀ t, 0 < t → t ≤ δ → Tendsto (fun n : ℕ => F₁ (t / n) ^ n) atTop (𝓝 (S₁ t)))
    (hlim₂ : ∀ t, 0 < t → t ≤ δ → Tendsto (fun n : ℕ => F₂ (t / n) ^ n) atTop (𝓝 (S₂ t)))
    (hdata : ∀ ε > 0, ∃ t, 0 < t ∧ t < ε ∧ S₁ t = S₂ t) :
    L₁ = L₂ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM₁ δ hδ le_rfl 0)
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hC₁ δ hδ le_rfl)
    exact nonneg_of_mul_nonneg_left this (by positivity)
  set B := M * (‖L₁‖ + C * δ) ^ 2 / 2 + M * (‖L₂‖ + C * δ) ^ 2 / 2 + 2 * C
  have hB : 0 ≤ B := by positivity
  rw [← sub_eq_zero, ← norm_eq_zero]
  refine eq_zero_of_le_small (δ := δ) hB (fun ε hε => ?_) (norm_nonneg _)
  obtain ⟨t, ht0, htε, heq⟩ := hdata (min ε δ) (lt_min hε hδ)
  have htδ : t ≤ δ := (lt_of_lt_of_le htε (min_le_right _ _)).le
  refine ⟨t, ht0, lt_of_lt_of_le htε (min_le_left _ _), htδ, ?_⟩
  have hT : Tendsto (fun n : ℕ => ‖F₁ (t / n) ^ n - F₂ (t / n) ^ n‖ / t + t * B) atTop
      (𝓝 (‖S₁ t - S₂ t‖ / t + t * B)) :=
    ((((hlim₁ t ht0 htδ).sub (hlim₂ t ht0 htδ)).norm).div_const t).add_const _
  rw [heq, sub_self, norm_zero, zero_div, zero_add] at hT
  refine ge_of_tendsto hT (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  have hn' : 0 < n := hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hτ0 : 0 < t / n := by positivity
  have hτδ : t / n ≤ δ := (div_le_self ht0.le hn1).trans htδ
  have hs := inverse_chernoff_stability (F₁ (t / n)) (F₂ (t / n)) L₁ L₂ hn' ht0
    (fun k _ => hM₁ _ hτ0 hτδ k) (fun k _ => hM₂ _ hτ0 hτδ k) (hC₁ _ hτ0 hτδ) (hC₂ _ hτ0 hτδ)
  exact hs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (stability_remainder_le hn' hC0 hM0 ht0 htδ) ht0.le))

end PowerExpansion

/-- **Sharpness: one observation time is not enough (spectral aliasing).** -/
theorem chernoff_single_time_aliasing :
    ∃ L₁ L₂ : ℂ, L₁ ≠ L₂ ∧ ∀ n : ℕ, 0 < n →
      Complex.exp (((1 : ℝ) / n) • L₁) ^ n = Complex.exp (((1 : ℝ) / n) • L₂) ^ n ∧
      ‖Complex.exp (((1 : ℝ) / n) • L₂)‖ = 1 := by
  refine ⟨0, 2 * Real.pi * Complex.I, ?_, fun n hn => ⟨?_, ?_⟩⟩
  · exact (Complex.two_pi_I_ne_zero).symm
  · have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [smul_zero, Complex.exp_zero, one_pow, ← Complex.exp_nat_mul, Complex.real_smul]
    push_cast
    rw [show (n : ℂ) * (1 / n * (2 * Real.pi * Complex.I)) = 2 * Real.pi * Complex.I by
      field_simp]
    exact Complex.exp_two_pi_mul_I.symm
  · rw [Complex.real_smul, show ((((1 : ℝ) / n : ℝ)) : ℂ) * (2 * Real.pi * Complex.I) =
      (((1 : ℝ) / n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _

/-! ## Part B. Coefficients from the generator action -/

section Coefficients

/-! ## B.1 Counting obstruction in any dimension -/

/-- A linear observation of `N` unknowns by `K < N` numbers always has a nonzero kernel vector. -/
theorem observation_not_injective_of_lt {K N : ℕ} (Obs : (Fin N → ℝ) →ₗ[ℝ] (Fin K → ℝ))
    (h : K < N) : ∃ θ : Fin N → ℝ, θ ≠ 0 ∧ Obs θ = 0 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker Obs
  have h2 : Module.finrank ℝ (LinearMap.range Obs) ≤ K := by
    simpa using Submodule.finrank_le (LinearMap.range Obs)
  rw [Module.finrank_fin_fun] at h1
  have hker : LinearMap.ker Obs ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at h1
    omega
  obtain ⟨θ, hθ, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨θ, hne, hθ⟩

/-- Number of coefficients `(a_{ij})_{i ≤ j}, (b_i), c` of a general second-order operator on `ℝ^d`. -/
def secondOrderCoeffCount (d : ℕ) : ℕ := d * (d + 1) / 2 + d + 1

theorem secondOrderCoeffCount_mul_two (d : ℕ) :
    secondOrderCoeffCount d * 2 = (d + 1) * (d + 2) := by
  unfold secondOrderCoeffCount
  have h : d * (d + 1) / 2 * 2 = d * (d + 1) :=
    Nat.div_two_mul_two_of_even (Nat.even_mul_succ_self d)
  rw [add_mul, add_mul, h]
  ring

/-! ## B.2 Explicit reconstruction on the circle and on the line -/

/-- `L_{a,b,c} u (x) = a(x) u''(x) + b(x) u'(x) + c(x) u(x)`. -/
noncomputable def secondOrderOp (a b c : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  a x * deriv (deriv u) x + b x * deriv u x + c x * u x

variable (a b c : ℝ → ℝ)

lemma secondOrderOp_one (x : ℝ) : secondOrderOp a b c (fun _ => 1) x = c x := by
  simp [secondOrderOp]

lemma secondOrderOp_cos (x : ℝ) :
    secondOrderOp a b c Real.cos x = -a x * Real.cos x - b x * Real.sin x + c x * Real.cos x := by
  have h1 : deriv (deriv Real.cos) x = -Real.cos x := by
    rw [Real.deriv_cos']; simp
  simp only [secondOrderOp, h1, Real.deriv_cos]
  ring

lemma secondOrderOp_sin (x : ℝ) :
    secondOrderOp a b c Real.sin x = -a x * Real.sin x + b x * Real.cos x + c x * Real.sin x := by
  simp only [secondOrderOp, Real.deriv_sin, Real.deriv_cos]
  ring

/-- **Explicit inversion formula on `𝕋¹` with the three probes `1, cos, sin`.** -/
theorem torus_coefficient_reconstruction (x : ℝ) :
    c x = secondOrderOp a b c (fun _ => 1) x ∧
    a x = secondOrderOp a b c (fun _ => 1) x - secondOrderOp a b c Real.cos x * Real.cos x
        - secondOrderOp a b c Real.sin x * Real.sin x ∧
    b x = secondOrderOp a b c Real.sin x * Real.cos x
        - secondOrderOp a b c Real.cos x * Real.sin x := by
  rw [secondOrderOp_one, secondOrderOp_cos, secondOrderOp_sin]
  refine ⟨rfl, ?_, ?_⟩
  · linear_combination (c x - a x) * Real.sin_sq_add_cos_sq x
  · linear_combination (-b x) * Real.sin_sq_add_cos_sq x

/-- The three probes `1, cos x, sin x`. -/
noncomputable def torusProbe : Fin 3 → ℝ → ℝ := ![fun _ => 1, Real.cos, Real.sin]

/-- **Global uniqueness of the coefficients from the action on the three probes.** -/
theorem torus_coefficients_unique (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ → ℝ)
    (h : ∀ m x, secondOrderOp a₁ b₁ c₁ (torusProbe m) x = secondOrderOp a₂ b₂ c₂ (torusProbe m) x) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have h0 : ∀ x, secondOrderOp a₁ b₁ c₁ (fun _ => 1) x = secondOrderOp a₂ b₂ c₂ (fun _ => 1) x :=
    h 0
  have h1 : ∀ x, secondOrderOp a₁ b₁ c₁ Real.cos x = secondOrderOp a₂ b₂ c₂ Real.cos x := h 1
  have h2 : ∀ x, secondOrderOp a₁ b₁ c₁ Real.sin x = secondOrderOp a₂ b₂ c₂ Real.sin x := h 2
  refine ⟨funext fun x => ?_, funext fun x => ?_, funext fun x => ?_⟩
  · rw [(torus_coefficient_reconstruction a₁ b₁ c₁ x).2.1,
      (torus_coefficient_reconstruction a₂ b₂ c₂ x).2.1, h0, h1, h2]
  · rw [(torus_coefficient_reconstruction a₁ b₁ c₁ x).2.2,
      (torus_coefficient_reconstruction a₂ b₂ c₂ x).2.2, h1, h2]
  · rw [(torus_coefficient_reconstruction a₁ b₁ c₁ x).1,
      (torus_coefficient_reconstruction a₂ b₂ c₂ x).1, h0]

lemma secondOrderOp_id (x : ℝ) : secondOrderOp a b c (fun y => y) x = b x + c x * x := by
  have h1 : deriv (fun y : ℝ => y) = fun _ => 1 := by funext y; simp
  simp [secondOrderOp, h1]

lemma secondOrderOp_sq (x : ℝ) :
    secondOrderOp a b c (fun y => y ^ 2) x = 2 * a x + 2 * b x * x + c x * x ^ 2 := by
  have h1 : deriv (fun y : ℝ => y ^ 2) = fun y => 2 * y := by funext y; simp
  have h2 : deriv (fun y : ℝ => 2 * y) = fun _ => 2 := by funext y; simp
  simp only [secondOrderOp, h1, h2]
  ring

/-- **Explicit inversion formula on `ℝ` with the probes `1, x, x²`.** -/
theorem line_coefficient_reconstruction (x : ℝ) :
    c x = secondOrderOp a b c (fun _ => 1) x ∧
    b x = secondOrderOp a b c (fun y => y) x - x * secondOrderOp a b c (fun _ => 1) x ∧
    a x = (secondOrderOp a b c (fun y => y ^ 2) x - 2 * x * secondOrderOp a b c (fun y => y) x
        + x ^ 2 * secondOrderOp a b c (fun _ => 1) x) / 2 := by
  rw [secondOrderOp_one, secondOrderOp_id, secondOrderOp_sq]
  refine ⟨rfl, by ring, by ring⟩

/-! ## B.3 Two probes never suffice: a continuous gauge field -/

lemma continuous_cross {X : Type*} [TopologicalSpace X] {f g : X → Fin 3 → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => crossProduct (f x) (g x) := by
  have hf' : ∀ i, Continuous fun x => f x i := fun i => (continuous_apply i).comp hf
  have hg' : ∀ i, Continuous fun x => g x i := fun i => (continuous_apply i).comp hg
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [cross_apply] <;> fun_prop

lemma exists_cross_single_ne_zero {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    ∃ k : Fin 3, crossProduct v (Pi.single k 1) ≠ 0 := by
  by_contra h
  push Not at h
  apply hv
  have h0 := congrFun (h 0) 1
  have h0' := congrFun (h 0) 2
  have h1 := congrFun (h 1) 2
  simp [cross_apply] at h0 h0' h1
  funext i
  fin_cases i <;> simp_all

lemma cross_dot_eq_zero_of_cross_eq_zero {u v : Fin 3 → ℝ} (huv : crossProduct u v = 0)
    (e : Fin 3 → ℝ) : crossProduct u e ⬝ᵥ v = 0 := by
  rw [dotProduct_comm, triple_product_permutation, triple_product_permutation,
    ← cross_anticomm, huv, neg_zero, dotProduct_zero]

/-- For any two continuous jet fields there is a nonzero continuous field orthogonal to both. -/
theorem exists_continuous_gauge_field {X : Type*} [TopologicalSpace X] [Nonempty X]
    (J₁ J₂ : X → Fin 3 → ℝ) (hJ₁ : Continuous J₁) (hJ₂ : Continuous J₂) :
    ∃ w : X → Fin 3 → ℝ, Continuous w ∧ (∃ x, w x ≠ 0) ∧
      ∀ x, w x ⬝ᵥ J₁ x = 0 ∧ w x ⬝ᵥ J₂ x = 0 := by
  by_cases hc : ∃ x, crossProduct (J₁ x) (J₂ x) ≠ 0
  · refine ⟨fun x => crossProduct (J₁ x) (J₂ x), continuous_cross hJ₁ hJ₂, hc, fun x => ⟨?_, ?_⟩⟩
    · rw [dotProduct_comm]; exact dot_self_cross _ _
    · rw [dotProduct_comm]; exact dot_cross_self _ _
  push Not at hc
  by_cases h₁ : ∃ x, J₁ x ≠ 0
  · obtain ⟨x₀, hx₀⟩ := h₁
    obtain ⟨k, hk⟩ := exists_cross_single_ne_zero hx₀
    refine ⟨fun x => crossProduct (J₁ x) (Pi.single k 1),
      continuous_cross hJ₁ continuous_const, ⟨x₀, hk⟩, fun x => ⟨?_, ?_⟩⟩
    · rw [dotProduct_comm]; exact dot_self_cross _ _
    · exact cross_dot_eq_zero_of_cross_eq_zero (hc x) _
  push Not at h₁
  by_cases h₂ : ∃ x, J₂ x ≠ 0
  · obtain ⟨x₀, hx₀⟩ := h₂
    obtain ⟨k, hk⟩ := exists_cross_single_ne_zero hx₀
    refine ⟨fun x => crossProduct (J₂ x) (Pi.single k 1),
      continuous_cross hJ₂ continuous_const, ⟨x₀, hk⟩, fun x => ⟨?_, ?_⟩⟩
    · rw [h₁ x, dotProduct_zero]
    · rw [dotProduct_comm]; exact dot_self_cross _ _
  push Not at h₂
  refine ⟨fun _ => Pi.single 0 1, continuous_const, ⟨Classical.arbitrary X, ?_⟩,
    fun x => ⟨?_, ?_⟩⟩
  · intro h0
    have := congrFun h0 0
    simp at this
  · rw [h₁ x, dotProduct_zero]
  · rw [h₂ x, dotProduct_zero]

/-- **Two probes never identify the coefficients, even keeping ellipticity.**
Coefficients are `θ x = (a x, b x, c x)` and a probe acts through its jet `J x = (u'', u', u)`:
`L_θ u (x) = θ x ⬝ᵥ J x`. On a compact space, for any continuous elliptic `θ` (`a > 0`) and any
two continuous jet fields there is a different continuous elliptic `θ'` with identical data. -/
theorem two_probes_never_identify {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (θ J₁ J₂ : X → Fin 3 → ℝ) (hθ : Continuous θ) (hJ₁ : Continuous J₁) (hJ₂ : Continuous J₂)
    (hell : ∀ x, 0 < θ x 0) :
    ∃ θ' : X → Fin 3 → ℝ, Continuous θ' ∧ θ' ≠ θ ∧ (∀ x, 0 < θ' x 0) ∧
      ∀ x, θ' x ⬝ᵥ J₁ x = θ x ⬝ᵥ J₁ x ∧ θ' x ⬝ᵥ J₂ x = θ x ⬝ᵥ J₂ x := by
  obtain ⟨w, hw, ⟨x₀, hx₀⟩, horth⟩ := exists_continuous_gauge_field J₁ J₂ hJ₁ hJ₂
  have ha : Continuous fun x => θ x 0 := (continuous_apply 0).comp hθ
  obtain ⟨xm, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty ha.continuousOn
  set a₀ := θ xm 0
  have ha₀ : 0 < a₀ := hell xm
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x₀ (mem_univ _))
  set ε := a₀ / (2 * (B + 1))
  have hε : 0 < ε := by positivity
  refine ⟨fun x => θ x + ε • w x, hθ.add (hw.const_smul ε), ?_, ?_, fun x => ⟨?_, ?_⟩⟩
  · intro heq
    have := congrFun heq x₀
    simp only [add_eq_left] at this
    exact hx₀ ((smul_eq_zero.mp this).resolve_left hε.ne')
  · intro x
    have hwx : |w x 0| ≤ B := by
      have := norm_le_pi_norm (w x) 0
      rw [Real.norm_eq_abs] at this
      exact this.trans (hB x (mem_univ _))
    have hmx : a₀ ≤ θ x 0 := hmin (mem_univ x)
    have hεB : ε * B < a₀ := by
      have : ε * B = a₀ * (B / (2 * (B + 1))) := by ring
      rw [this]
      have : B / (2 * (B + 1)) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      nlinarith
    have : -B ≤ w x 0 := (abs_le.mp hwx).1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith
  · rw [add_dotProduct, smul_dotProduct, (horth x).1, smul_zero, add_zero]
  · rw [add_dotProduct, smul_dotProduct, (horth x).2, smul_zero, add_zero]

/-! ## B.4 From observed trajectories to the generator action -/

/-- Equal trajectories on `[0, δ)` have equal right derivatives at `0`. -/
theorem generator_value_of_trajectory {v₁ v₂ : ℝ → ℝ} {g₁ g₂ δ : ℝ} (hδ : 0 < δ)
    (h₁ : HasDerivWithinAt v₁ g₁ (Ici 0) 0) (h₂ : HasDerivWithinAt v₂ g₂ (Ici 0) 0)
    (heq : ∀ t, 0 ≤ t → t < δ → v₁ t = v₂ t) : g₁ = g₂ := by
  have hev : v₁ =ᶠ[𝓝[Ici 0] 0] v₂ := by
    filter_upwards [inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hδ)] with t ht
    exact heq t ht.1 ht.2
  have h₂' : HasDerivWithinAt v₁ g₂ (Ici 0) 0 :=
    h₂.congr_of_eventuallyEq hev (heq 0 le_rfl hδ)
  exact (uniqueDiffWithinAt_Ici 0).eq_deriv _ h₁ h₂'

/-- **Nonlinear inverse Chernoff theorem on the circle.**
`V i m t x` is the observed Chernoff data `(e^{t L_i} u_m)(x) = lim_n (F_i(t/n)^n u_m)(x)` for the
probes `u_m ∈ {1, cos, sin}`; the hypothesis `hder` is the generator property of the probes. If the
data of two operators coincide for `t ∈ [0, δ)`, all three coefficients coincide. -/
theorem inverse_chernoff_torus_full (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ → ℝ) (V₁ V₂ : Fin 3 → ℝ → ℝ → ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (hder₁ : ∀ m x, HasDerivWithinAt (fun t => V₁ m t x)
      (secondOrderOp a₁ b₁ c₁ (torusProbe m) x) (Ici 0) 0)
    (hder₂ : ∀ m x, HasDerivWithinAt (fun t => V₂ m t x)
      (secondOrderOp a₂ b₂ c₂ (torusProbe m) x) (Ici 0) 0)
    (hdata : ∀ m x t, 0 ≤ t → t < δ → V₁ m t x = V₂ m t x) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ :=
  torus_coefficients_unique a₁ b₁ c₁ a₂ b₂ c₂ fun m x =>
    generator_value_of_trajectory hδ (hder₁ m x) (hder₂ m x) (fun t ht htδ => hdata m x t ht htδ)

end Coefficients

/-! ## C. The `1/n` bias expansion of the inverse-Chernoff estimator -/

/-- **Quantitative `1/n` bias expansion.** -/
theorem inverse_chernoff_bias_expansion {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (A : V →L[ℝ] W) {σ K ρ n : ℝ}
    (hσ : 0 < σ) (hK : 0 ≤ K) (hn : 1 ≤ n) (hA : ∀ v, σ * ‖v‖ ≤ ‖A v‖)
    (h : W) (c₁ Δ : V) (q r s : W) (hc : A c₁ = -h)
    (heq : A Δ + q + n⁻¹ • (h + r) + s = 0)
    (hq : ‖q‖ ≤ K * ‖Δ‖ ^ 2) (hr : ‖r‖ ≤ K * ‖Δ‖) (hs : ‖s‖ ≤ K / n ^ 2)
    (hρ : ‖Δ‖ ≤ ρ) (hKρ : K * ρ ≤ σ / 4) (hKn : K / n ≤ σ / 4) :
    ‖Δ‖ ≤ 2 * (‖h‖ + K) / σ / n ∧
    ‖Δ - n⁻¹ • c₁‖ ≤ K * ((2 * (‖h‖ + K) / σ) ^ 2 + 2 * (‖h‖ + K) / σ + 1) / σ / n ^ 2 := by
  set D := ‖Δ‖ with hDdef
  have hD0 : 0 ≤ D := norm_nonneg _
  have hn0 : 0 < n := by linarith
  set m := n⁻¹ with hmdef
  have hm0 : 0 < m := inv_pos.mpr hn0
  have hm1 : m ≤ 1 := inv_le_one_of_one_le₀ hn
  have hKm : K * m ≤ σ / 4 := by rwa [div_eq_mul_inv] at hKn
  have hs' : ‖s‖ ≤ K * m ^ 2 := by rwa [div_eq_mul_inv, ← inv_pow] at hs
  have hAΔ : A Δ = -(q + m • (h + r) + s) := by
    rw [eq_neg_iff_add_eq_zero, ← heq]; abel
  have hnorm3 : ∀ x y z : W, ‖x + m • y + z‖ ≤ ‖x‖ + m * ‖y‖ + ‖z‖ := by
    intro x y z
    have e1 := norm_add_le (x + m • y) z
    have e2 := norm_add_le x (m • y)
    rw [norm_smul, Real.norm_of_nonneg hm0.le] at e2
    linarith
  have hhr : ‖h + r‖ ≤ ‖h‖ + ‖r‖ := norm_add_le _ _
  have f1 : σ * D ≤ ‖q‖ + m * (‖h‖ + ‖r‖) + ‖s‖ := by
    have := hA Δ
    rw [hAΔ, norm_neg] at this
    have e := hnorm3 q (h + r) s
    have : m * ‖h + r‖ ≤ m * (‖h‖ + ‖r‖) := mul_le_mul_of_nonneg_left hhr hm0.le
    linarith
  have hKD : 0 ≤ K * D := mul_nonneg hK hD0
  have t1 : K * D ^ 2 ≤ σ / 4 * D := by
    nlinarith [mul_nonneg hKD (sub_nonneg.2 hρ), mul_le_mul_of_nonneg_right hKρ hD0]
  have t2 : m * ‖r‖ ≤ σ / 4 * D := by
    have := mul_le_mul_of_nonneg_left hr hm0.le
    have := mul_le_mul_of_nonneg_right hKm hD0
    nlinarith
  have hmm : m ^ 2 ≤ m := by nlinarith
  have t3 : K * m ^ 2 ≤ K * m := mul_le_mul_of_nonneg_left hmm hK
  have hhalf : σ * D ≤ 2 * ((‖h‖ + K) * m) := by nlinarith
  set E := 2 * (‖h‖ + K) / σ with hEdef
  have hE0 : 0 ≤ E := by positivity
  have hDE : D ≤ E * m := by
    rw [hEdef, div_mul_eq_mul_div, le_div_iff₀ hσ]; linarith
  refine ⟨?_, ?_⟩
  · rw [div_eq_mul_inv (2 * (‖h‖ + K) / σ) n]; exact hDE
  · have hA2 : A (Δ - m • c₁) = -(q + m • r + s) := by
      rw [map_sub, map_smul, hc, hAΔ, smul_neg, smul_add]; abel
    have f2 : σ * ‖Δ - m • c₁‖ ≤ ‖q‖ + m * ‖r‖ + ‖s‖ := by
      have := hA (Δ - m • c₁)
      rw [hA2, norm_neg] at this
      linarith [hnorm3 q r s]
    have u1 : K * D ^ 2 ≤ K * (E * m) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD0 hDE 2) hK
    have u2 : m * ‖r‖ ≤ m * (K * (E * m)) := by
      have := mul_le_mul_of_nonneg_left hr hm0.le
      have := mul_le_mul_of_nonneg_left hDE (mul_nonneg hm0.le hK)
      nlinarith
    have key : σ * ‖Δ - m • c₁‖ ≤ K * (E ^ 2 + E + 1) * m ^ 2 := by nlinarith
    have hm' : m = n⁻¹ := rfl
    have hgoal : K * (E ^ 2 + E + 1) / σ / n ^ 2 = K * (E ^ 2 + E + 1) * m ^ 2 / σ := by
      rw [hm', inv_pow]; field_simp
    rw [hgoal, le_div_iff₀ hσ]; linarith [key]

/-- The Gauss–Newton operator `J* J` is coercive with constant `s²` when `J` is bounded below. -/
theorem gaussNewton_coercive {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (J : E →L[ℝ] F) {s : ℝ} (hs : 0 ≤ s) (hJ : ∀ v, s * ‖v‖ ≤ ‖J v‖) (v : E) :
    s ^ 2 * ‖v‖ ≤ ‖(ContinuousLinearMap.adjoint J ∘L J) v‖ := by
  rcases eq_or_ne v 0 with hv | hv
  · simp [hv]
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h1 : ‖J v‖ ^ 2 = inner ℝ ((ContinuousLinearMap.adjoint J ∘L J) v) v := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
      real_inner_self_eq_norm_sq]
  have h2 := real_inner_le_norm ((ContinuousLinearMap.adjoint J ∘L J) v) v
  have h3 : (s * ‖v‖) ^ 2 ≤ ‖J v‖ ^ 2 := pow_le_pow_left₀ (by positivity) (hJ v) 2
  have : s ^ 2 * ‖v‖ * ‖v‖ ≤ ‖(ContinuousLinearMap.adjoint J ∘L J) v‖ * ‖v‖ := by nlinarith
  exact le_of_mul_le_mul_right this hpos

/-- In finite dimension a coercive operator is onto: the bias vector `c₁ = -A⁻¹ h` exists. -/
theorem exists_bias_vector {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (A : V →L[ℝ] V) {σ : ℝ} (hσ : 0 < σ)
    (hA : ∀ v, σ * ‖v‖ ≤ ‖A v‖) (h : V) : ∃ c, A c = -h := by
  have inj : Function.Injective (A : V →ₗ[ℝ] V) := by
    intro x y hxy
    have := hA (x - y)
    simp only [ContinuousLinearMap.coe_coe] at hxy
    rw [map_sub, hxy, sub_self, norm_zero] at this
    have : ‖x - y‖ ≤ 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
  obtain ⟨c, hc⟩ := LinearMap.injective_iff_surjective.mp inj (-h)
  exact ⟨c, hc⟩

/-! ## D. The `α`-collapse of the two-resolution defect -/

/-- **α-collapse.** If `P n = S + B/n + O(n⁻²)` with `B ≠ 0`, then the defect ratio
`‖P n − P(2n)‖ / ‖P(2n) − P(4n)‖ → 2`, i.e. the observed order `log₂` of the ratio tends to `1`. -/
theorem alpha_collapse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (P : ℕ → E)
    (S B : E) (hB : B ≠ 0) {C : ℝ}
    (hexp : ∀ n : ℕ, 0 < n → ‖P n - S - (n : ℝ)⁻¹ • B‖ ≤ C / (n : ℝ) ^ 2) :
    Tendsto (fun n : ℕ => ‖P n - P (2 * n)‖ / ‖P (2 * n) - P (4 * n)‖) atTop (𝓝 2) ∧
    Tendsto (fun n : ℕ => Real.logb 2 (‖P n - P (2 * n)‖ / ‖P (2 * n) - P (4 * n)‖))
      atTop (𝓝 1) := by
  -- `a n = 2n (P n − P (2n)) → B`
  set a : ℕ → E := fun n => (2 * (n : ℝ)) • (P n - P (2 * n)) with ha
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hexp 1 one_pos); simpa using this
  have hbound : ∀ n : ℕ, 0 < n → ‖a n - B‖ ≤ 5 * C / 2 / n := by
    intro n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 := hexp n hn
    have h2 := hexp (2 * n) (by omega)
    push_cast at h2
    have hid : a n - B = (2 * (n : ℝ)) • (P n - S - (n : ℝ)⁻¹ • B)
        - (2 * (n : ℝ)) • (P (2 * n) - S - (2 * (n : ℝ))⁻¹ • B) := by
      have k1 : (2 * (n : ℝ)) * (n : ℝ)⁻¹ = 2 := by field_simp
      have k2 : (2 * (n : ℝ)) * (2 * (n : ℝ))⁻¹ = 1 := by field_simp
      simp only [ha, smul_sub, smul_smul, k1, k2]
      module
    rw [hid]
    calc ‖(2 * (n : ℝ)) • (P n - S - (n : ℝ)⁻¹ • B)
          - (2 * (n : ℝ)) • (P (2 * n) - S - (2 * (n : ℝ))⁻¹ • B)‖
        ≤ ‖(2 * (n : ℝ)) • (P n - S - (n : ℝ)⁻¹ • B)‖
          + ‖(2 * (n : ℝ)) • (P (2 * n) - S - (2 * (n : ℝ))⁻¹ • B)‖ := norm_sub_le _ _
      _ = 2 * n * ‖P n - S - (n : ℝ)⁻¹ • B‖
          + 2 * n * ‖P (2 * n) - S - (2 * (n : ℝ))⁻¹ • B‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ 2 * n * (C / (n : ℝ) ^ 2) + 2 * n * (C / (2 * (n : ℝ)) ^ 2) := by gcongr
      _ = 5 * C / 2 / n := by field_simp; ring
  have ha_lim : Tendsto a atTop (𝓝 B) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun n : ℕ => 5 * C / 2 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with n hn using hbound n hn
  have ha2_lim : Tendsto (fun n : ℕ => a (2 * n)) atTop (𝓝 B) :=
    ha_lim.comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
  have hratio : Tendsto (fun n : ℕ => 2 * (‖a n‖ / ‖a (2 * n)‖)) atTop (𝓝 2) := by
    have : Tendsto (fun n : ℕ => 2 * (‖a n‖ / ‖a (2 * n)‖)) atTop (𝓝 (2 * (‖B‖ / ‖B‖))) :=
      (ha_lim.norm.div ha2_lim.norm (norm_ne_zero_iff.mpr hB)).const_mul 2
    rwa [div_self (norm_ne_zero_iff.mpr hB), mul_one] at this
  have hfirst : Tendsto (fun n : ℕ => ‖P n - P (2 * n)‖ / ‖P (2 * n) - P (4 * n)‖)
      atTop (𝓝 2) := by
    refine hratio.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have e1 : ‖a n‖ = 2 * n * ‖P n - P (2 * n)‖ := by
      rw [ha]; simp only; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have e2 : ‖a (2 * n)‖ = 4 * n * ‖P (2 * n) - P (4 * n)‖ := by
      rw [ha]; simp only
      rw [norm_smul, Real.norm_of_nonneg (by positivity), show 2 * (2 * n) = 4 * n by ring]
      push_cast; ring
    rw [e1, e2]
    rcases eq_or_ne ‖P (2 * n) - P (4 * n)‖ 0 with hz | hz
    · rw [hz]; simp
    · field_simp; ring
  refine ⟨hfirst, ?_⟩
  have hlog := (hfirst.log (by norm_num : (2 : ℝ) ≠ 0)).div_const (Real.log 2)
  rw [div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'] at hlog
  exact hlog.congr fun n => by simp [Real.logb]

end ChernoffProductNotes.InverseChernoff
