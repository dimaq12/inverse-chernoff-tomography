import Mathlib
import ChernoffProductNotes.InverseChernoffFullTheorem
import ChernoffProductNotes.InverseChernoffDuhamelBias
import ChernoffProductNotes.ChernoffExactRateOrderK
import ChernoffProductNotes.InverseChernoffBiasCorrection
import ChernoffProductNotes.InverseChernoffUnboundedStability
import ChernoffProductNotes.ChernoffUnboundedRate
import ChernoffProductNotes.InverseChernoffQuantitativeNeklyudov
import ChernoffProductNotes.InverseChernoffAliasingAndBiasZeros
import ChernoffProductNotes.InverseChernoffOrbitBoundNecessity

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.deprecated false

/-!
# The inverse Chernoff theorem: master statement

This module adds no new mathematics. It packages the quantitative inverse Chernoff theory proved in
the modules imported above into two headline theorems. Each field of the two conclusion structures
is discharged by a named theorem of an existing module; the only new arguments are elementary
glue estimates (a second-order expansion implies a first-order one; a local quadratic bound plus a
power bound gives a global one on `[0, T]`; bounds for `e^{sL}`).

Notation. `P_n(t) = F(t/n)ⁿ` is the Chernoff product (`chernoffPower F t n`). For a family with
`F(τ) = 1 + τL + τ²P + O(τ³)` the *second-order defect* is `E = P − L²/2` (`secondDefect L P`), and
the *Duhamel coefficient* is `B(t) = t ∫₀ᵗ e^{(t−s)L} E e^{sL} ds` (`duhamelBias L E t`).

## Theorem A (bounded generators): `inverse_chernoff_master_bounded`

Let `𝔸` be a real Banach algebra with `‖1‖ = 1`, and let `F₁, F₂ : ℝ → 𝔸` be Chernoff families that
are **stable** and **tangent with quadratic remainder** on `(0, δ]`
(`StableTangentFamily F_i L_i P_i δ K M`):
`‖F_i(τ)ᵏ‖ ≤ M` for all `k`, and `‖F_i(τ) − (1 + τL_i + τ²P_i)‖ ≤ Kτ³`. Then:

* **(i) Lipschitz stability, uniform in `n`.** There is an explicit `Q ≥ 0` with
  `‖L₁ − L₂‖ ≤ ‖F₁(t/n)ⁿ − F₂(t/n)ⁿ‖ / t + tQ` for all `0 < t ≤ δ` and all `n ≥ 1`
  (`InverseChernoff.inverse_chernoff_stability`, `InverseChernoff.stability_remainder_le`).
* **(ii) Uniqueness.** If `F₁(t/n)ⁿ = F₂(t/n)ⁿ` for arbitrarily small `t` (for some `n = n(t)`),
  or if the limits `S_i(t) = lim_n F_i(t/n)ⁿ` agree for arbitrarily small `t`, then `L₁ = L₂`
  (`InverseChernoff.inverse_chernoff_uniqueness`, `…_of_limits`).
* **(iii) Rate expansion with Duhamel leading term.** For `0 < t ≤ δ`,
  `‖P_n(t) − e^{tL} − B(t)/n‖ ≤ C/n²` (`InverseChernoffDuhamel.exists_chernoff_power_duhamel_expansion`).
  If `E ≠ 0` then `B(t) ≠ 0` for all small `t > 0`, `n‖P_n(t) − e^{tL}‖ → ‖B(t)‖`, and the
  α-collapse holds: `‖P_n − P_{2n}‖ / ‖P_{2n} − P_{4n}‖ → 2`, its `log₂ → 1`
  (`ChernoffExactRate.exists_time_alpha_collapse_order_one`). If `[L, E] = 0` then
  `B(t) = t² e^{tL} E` (`InverseChernoffDuhamel.duhamelBias_of_commute`).
* **(iv) Richardson.** `‖2P_{2n}(t) − P_n(t) − e^{tL}‖ ≤ C'/n²`
  (`InverseChernoffBiasCorrection.richardson_error` applied to (iii)).
* **(v) Sharpness.**
  - a single snapshot cannot identify: `L₁ = 0`, `L₂ = 2πi` in `ℂ` give identical data
    `exp(L/n)ⁿ` at `t = 1` for every `n` (`InverseChernoff.chernoff_single_time_aliasing`); every
    matrix generator has an alias `e^{tL'} = e^{tL}`, `L' ≠ L`; uniqueness holds in the strip
    `|Im λ| < π/t` (`InverseChernoffAliasing.exists_aliased_generator`,
    `InverseChernoffAliasing.diagonalizable_generator_unique_of_strip`);
  - **zeros of `B`**: for diagonalizable `L = P diag(d) P⁻¹`, `B(t) = 0` iff every nonzero entry
    `(P⁻¹EP)_{ij}` sits on an aliased pair `d_i − d_j ∈ (2πi/t)(ℤ∖{0})`
    (`InverseChernoffAliasing.duhamelBias_diagonalizable_eq_zero_iff`, `phiKernel_eq_zero_iff_aliased`);
  - **rate–tangency equivalence (quantitative Neklyudov)**: for a power-bounded family with
    `F(0) = 1`, the rate `‖F(t/j)ʲ − e^{tL}‖ ≤ C/j` on `[0, T]` holds iff
    `‖F(s) − e^{sL}‖ ≤ Ks²` on `[0, T]`, and then `‖F(s) − 1 − sL‖ ≤ K's²` near `0`
    (`QuantitativeNeklyudov.chernoff_rate_forces_quadratic_tangency`,
    `QuantitativeNeklyudov.chernoff_rate_of_quadratic_tangency`,
    `QuantitativeNeklyudov.chernoff_rate_forces_generator_tangency`).

## Theorem B (unbounded generators): `inverse_chernoff_master_unbounded`

Let `S₁, S₂` be `C₀` contraction semigroups on a real Banach space `E` with generators `L₁, L₂`
(FracLap's `StronglyContinuousContractionSemigroup`), and let `F₁, F₂ : ℝ≥0 → (E →L[ℝ] E)` satisfy
the power bound `‖F_i(τ)ᵏ‖ ≤ M`. Write `IsGenStep S f g` for `f ∈ D(L)`, `Lf = g`. Then:

* **(i) Stability on `D(L²)`.** Semigroup level: for `f ∈ D(L₁²) ∩ D(L₂²)`,
  `‖L₁f − L₂f‖ ≤ ‖S₁(t)f − S₂(t)f‖ / t + (t/2)(‖L₁²f‖ + ‖L₂²f‖)`
  (`InverseChernoffUnboundedStability.Semigroup.inverse_semigroup_stability`). Chernoff level:
  if `F_i` is tangent at `f` with constant `K` and satisfies the orbit bound at `L_if` with
  constant `K'`, then `‖L₁f − L₂f‖ ≤ ‖F₁(t/n)ⁿf − F₂(t/n)ⁿf‖ / t + t(2MK + MK')` for every
  `n ≥ 1` with `t ≤ nδ` (`…Semigroup.inverse_chernoff_unbounded_stability`).
* **(ii) The generator is determined by Chernoff data.** If `F_i` is tangent at `f` to a vector
  `g` and `F_i(t/n)ⁿf → S_i(t)f`, then `f ∈ D(L_i)` and `L_if = g`
  (`…Semigroup.generator_eq_of_chernoff_tendsto`). If the data of `F₁, F₂` agree to `o(t)` on
  `D(L₁²) ⊆ D(L₂)`, then `S₁ = S₂` (`…Semigroup.semigroup_eq_of_chernoff_data_sqDomain`).
* **(iii) Rate and Duhamel leading term.** Second-order consistency
  `‖F(τ)g − S(τ)g‖ ≤ Kτ²‖L²g‖` gives `‖F(t/n)ⁿf − S(t)f‖ ≤ MKt²/n · ‖L²f‖`
  (`ChernoffUnboundedRate.chernoff_rate_family`); a third-order defect `τ²Q` gives
  `F(t/n)ⁿf = S(t)f + (t/n)∫₀ᵗ S(t−s) Q S(s)f ds + O(n⁻²)`
  (`ChernoffUnboundedRate.chernoff_duhamel_bias_family`). For backward Euler `J_τ = (1 − τL)⁻¹`:
  rate `(3/2)t²/n · ‖L²f‖` and leading term `(t²/2n) S(t)L²f`
  (`ChernoffUnboundedRate.backward_euler_rate`, `…backward_euler_duhamel_bias`). Averaged
  converse: the Cesàro mean of `F(t/n)ᵏ (F(t/n)f − f)/(t/n)` is within `δ/t + t‖L²f‖` of `Lf`
  (`QuantitativeNeklyudov.cesaro_tangency_semigroup`).
* **(iv) Sharpness: stability (the uniform power bound) is necessary.** On `ℓ²` there are
  families with `F_i(0) = 1`, tangent on a dense core to `L₁ ≠ L₂`, with
  `F₁(t/n)ⁿ = F₂(t/n)ⁿ` for all `t > 0`, `3 ∣ n`; each `F₁(τ)` is power bounded, but
  `sup_{0<τ≤1} sup_k ‖F₁(τ)ᵏ‖ = ∞` (`InverseChernoffOrbitBound.orbit_bound_necessary_strong`,
  `…no_uniform_power_bound_via_inverse_theorem`; despite the name of the first theorem, the orbit
  bound `‖F_i(τ)L_iv − L_iv‖ ≤ τ‖v‖` *holds* in this example, so it shows that the uniform power
  bound cannot be dropped, not that the orbit bound is necessary). A strong `O(1/n)` rate on a vector does not give
  pointwise tangency there (`ℓ^∞` sign flip, `QuantitativeNeklyudov.strong_rate_without_tangency`).

All statements use only the axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

open Filter Topology Set NormedSpace Matrix
open scoped NNReal BoundedContinuousFunction

namespace ChernoffProductNotes.InverseChernoffMaster

open ChernoffProductNotes.InverseChernoffDuhamel

/-! ## Part A: bounded generators -/

section Bounded

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- Hypotheses of Theorem A for one family: on `(0, δ]`, `‖F(τ)ᵏ‖ ≤ M` for all `k` (stability)
and `‖F(τ) − (1 + τL + τ²P)‖ ≤ Kτ³` (tangency with quadratic remainder). -/
structure StableTangentFamily (F : ℝ → 𝔸) (L P : 𝔸) (δ K M : ℝ) : Prop where
  delta_pos : 0 < δ
  power_bound : ∀ τ, 0 < τ → τ ≤ δ → ∀ k : ℕ, ‖F τ ^ k‖ ≤ M
  tangent : ∀ τ, 0 < τ → τ ≤ δ → ‖F τ - (1 + τ • L + τ ^ 2 • P)‖ ≤ K * τ ^ 3

namespace StableTangentFamily

variable {F : ℝ → 𝔸} {L P : 𝔸} {δ K M : ℝ}

lemma M_nonneg (h : StableTangentFamily F L P δ K M) : 0 ≤ M :=
  (norm_nonneg _).trans (h.power_bound δ h.delta_pos le_rfl 0)

lemma K_nonneg (h : StableTangentFamily F L P δ K M) : 0 ≤ K := by
  have h1 := (norm_nonneg _).trans (h.tangent δ h.delta_pos le_rfl)
  have h2 : 0 < δ ^ 3 := pow_pos h.delta_pos 3
  by_contra hK
  have hK : K < 0 := lt_of_not_ge hK
  nlinarith [mul_neg_of_neg_of_pos hK h2]

/-- Glue: the second-order expansion gives first-order tangency with constant `‖P‖ + Kδ`. -/
lemma first_order (h : StableTangentFamily F L P δ K M) {τ : ℝ} (hτ : 0 < τ) (hτδ : τ ≤ δ) :
    ‖F τ - 1 - τ • L‖ ≤ (‖P‖ + K * δ) * τ ^ 2 := by
  have hK := h.K_nonneg
  have e : F τ - 1 - τ • L = (F τ - (1 + τ • L + τ ^ 2 • P)) + τ ^ 2 • P := by abel
  rw [e]
  have h3 : τ ^ 3 ≤ δ * τ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hτδ (sq_nonneg τ)
    nlinarith
  calc _ ≤ ‖F τ - (1 + τ • L + τ ^ 2 • P)‖ + ‖τ ^ 2 • P‖ := norm_add_le _ _
    _ ≤ K * τ ^ 3 + τ ^ 2 * ‖P‖ := by
        gcongr
        · exact h.tangent τ hτ hτδ
        · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    _ ≤ K * (δ * τ ^ 2) + τ ^ 2 * ‖P‖ := by gcongr
    _ = (‖P‖ + K * δ) * τ ^ 2 := by ring

lemma stab_chernoff (h : StableTangentFamily F L P δ K M) {t : ℝ} (ht : 0 < t) (htδ : t ≤ δ) :
    ∀ n : ℕ, 0 < n → ∀ j < n, ‖F (t / n) ^ j‖ ≤ M := by
  intro n hn j _
  have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  exact h.power_bound _ (div_pos ht (by positivity)) ((div_le_self ht.le hn').trans htδ) j

end StableTangentFamily

/-- Conclusions (iii)–(iv) of Theorem A for one family. -/
structure ChernoffBiasExpansion (F : ℝ → 𝔸) (L P : 𝔸) (δ : ℝ) : Prop where
  /-- (iii) `‖F(t/n)ⁿ − e^{tL} − B(t)/n‖ ≤ C/n²` with the Duhamel coefficient `B`. -/
  expansion : ∀ t, 0 < t → t ≤ δ → ∃ C, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
    ‖chernoffPower F t n - exp (t • L) - (n : ℝ)⁻¹ • duhamelBias L (secondDefect L P) t‖
      ≤ C / (n : ℝ) ^ 2
  /-- (iii) `E ≠ 0` forces `B(t) ≠ 0` for small `t`, the exact rate `‖B‖/n`, and α-collapse. -/
  bias_ne_zero_and_alpha_collapse : secondDefect L P ≠ 0 → ∃ t₀ > 0, ∀ t, 0 < t → t < t₀ →
    duhamelBias L (secondDefect L P) t ≠ 0 ∧
    Tendsto (fun n : ℕ => (n : ℝ) * ‖chernoffPower F t n - exp (t • L)‖) atTop
      (𝓝 ‖duhamelBias L (secondDefect L P) t‖) ∧
    Tendsto (fun n : ℕ => ‖chernoffPower F t n - chernoffPower F t (2 * n)‖ /
      ‖chernoffPower F t (2 * n) - chernoffPower F t (4 * n)‖) atTop (𝓝 2) ∧
    Tendsto (fun n : ℕ => Real.logb 2 (‖chernoffPower F t n - chernoffPower F t (2 * n)‖ /
      ‖chernoffPower F t (2 * n) - chernoffPower F t (4 * n)‖)) atTop (𝓝 1)
  /-- (iii) commutative case: `B(t) = t² e^{tL} E` when `[L, E] = 0`. -/
  commuting_bias : Commute L (secondDefect L P) → ∀ t,
    duhamelBias L (secondDefect L P) t = t ^ 2 • (exp (t • L) * secondDefect L P)
  /-- (iv) Richardson extrapolation is `O(n⁻²)`. -/
  richardson : ∀ t, 0 < t → t ≤ δ → ∃ C, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
    ‖((2 : ℝ) • chernoffPower F t (2 * n) - chernoffPower F t n) - exp (t • L)‖
      ≤ C / (n : ℝ) ^ 2

theorem StableTangentFamily.biasExpansion {F : ℝ → 𝔸} {L P : 𝔸} {δ K M : ℝ}
    (h : StableTangentFamily F L P δ K M) : ChernoffBiasExpansion F L P δ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht htδ
    exact exists_chernoff_power_duhamel_expansion F L P ht h.delta_pos h.tangent
      (h.stab_chernoff ht htδ)
  · intro hE
    obtain ⟨t₀, ht₀, H⟩ := ChernoffExactRate.exists_time_alpha_collapse_order_one F L P
      (C₀ := M) h.delta_pos h.tangent hE
    refine ⟨min t₀ δ, lt_min ht₀ h.delta_pos, fun t ht htt => ?_⟩
    exact H t ht (htt.trans_le (min_le_left _ _))
      (h.stab_chernoff ht (htt.le.trans (min_le_right _ _)))
  · intro hc t
    exact duhamelBias_of_commute L _ t hc
  · intro t ht htδ
    obtain ⟨C, hC, hexp⟩ := exists_chernoff_power_duhamel_expansion F L P ht h.delta_pos
      h.tangent (h.stab_chernoff ht htδ)
    refine ⟨3 * C / 2, by positivity, fun n hn => ?_⟩
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hx := hexp n hn
    have hy := hexp (2 * n) (by omega)
    push_cast at hy
    have := InverseChernoffBiasCorrection.richardson_error hn0 hx hy
    rw [div_div]
    exact this

/-! ### Exponential bounds used as glue -/

lemma norm_exp_smul_sub_one_le (L : 𝔸) {T r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) :
    ‖exp (r • L) - 1‖ ≤ (‖L‖ * Real.exp (T * ‖L‖)) * r := by
  have hr0 := hr.1
  have hn : ‖r • L‖ = r * ‖L‖ := by rw [norm_smul, Real.norm_of_nonneg hr0]
  have h1 := norm_exp_sub_one_le' (r • L)
  rw [hn] at h1
  have h2 : Real.exp (r * ‖L‖) ≤ Real.exp (T * ‖L‖) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr.2 (norm_nonneg _))
  calc _ ≤ r * ‖L‖ * Real.exp (r * ‖L‖) := h1
    _ ≤ r * ‖L‖ * Real.exp (T * ‖L‖) := by gcongr
    _ = _ := by ring

lemma norm_exp_smul_le' (L : 𝔸) {T r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) :
    ‖exp (r • L)‖ ≤ expBound L T :=
  norm_exp_smul_le L (by rw [abs_of_nonneg hr.1]; exact hr.2)

variable [NormOneClass 𝔸]

lemma norm_exp_smul_sub_one_sub_le (L : 𝔸) {T r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) :
    ‖exp (r • L) - 1 - r • L‖ ≤ (‖L‖ ^ 2 / 2 + T * ‖L‖ ^ 3 * Real.exp (T * ‖L‖)) * r ^ 2 := by
  have hr0 := hr.1
  have hn : ‖r • L‖ = r * ‖L‖ := by rw [norm_smul, Real.norm_of_nonneg hr0]
  have h1 := norm_exp_sub_quadratic_le (r • L)
  rw [hn] at h1
  have e : exp (r • L) - 1 - r • L =
      (exp (r • L) - 1 - r • L - (1 / 2 : ℝ) • (r • L) ^ 2) + (1 / 2 : ℝ) • (r • L) ^ 2 := by abel
  have h2 : ‖(1 / 2 : ℝ) • (r • L) ^ 2‖ ≤ ‖L‖ ^ 2 / 2 * r ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have := norm_pow_le (r • L) 2
    rw [hn] at this
    nlinarith
  have h3 : (r * ‖L‖) ^ 3 * Real.exp (r * ‖L‖) ≤ T * ‖L‖ ^ 3 * Real.exp (T * ‖L‖) * r ^ 2 := by
    have hL := norm_nonneg L
    have hT0 : 0 ≤ T := hr0.trans hr.2
    have he : Real.exp (r * ‖L‖) ≤ Real.exp (T * ‖L‖) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr.2 hL)
    have hT : r * r ^ 2 * ‖L‖ ^ 3 ≤ T * r ^ 2 * ‖L‖ ^ 3 := by
      have := mul_le_mul_of_nonneg_right hr.2 (mul_nonneg (sq_nonneg r) (pow_nonneg hL 3))
      nlinarith
    calc (r * ‖L‖) ^ 3 * Real.exp (r * ‖L‖) = (r * r ^ 2 * ‖L‖ ^ 3) * Real.exp (r * ‖L‖) := by
          ring
      _ ≤ (T * r ^ 2 * ‖L‖ ^ 3) * Real.exp (T * ‖L‖) := by
          gcongr
      _ = _ := by ring
  rw [e]
  calc _ ≤ ‖exp (r • L) - 1 - r • L - (1 / 2 : ℝ) • (r • L) ^ 2‖ + ‖(1 / 2 : ℝ) • (r • L) ^ 2‖ :=
        norm_add_le _ _
    _ ≤ T * ‖L‖ ^ 3 * Real.exp (T * ‖L‖) * r ^ 2 + ‖L‖ ^ 2 / 2 * r ^ 2 :=
        add_le_add (h1.trans h3) h2
    _ = _ := by ring

/-- (v-c) Quantitative Neklyudov: for a power-bounded family with `F(0) = 1`, the Chernoff rate
`O(1/j)` on `[0, T]` is equivalent to quadratic tangency to the semigroup on `[0, T]`, and the
rate forces quadratic tangency to the generator near `0`. -/
structure RateTangencyEquivalence (𝔸 : Type*) [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] : Prop where
  rate_iff_tangency : ∀ (F : ℝ → 𝔸) (L : 𝔸) (T M : ℝ), 0 < T → F 0 = 1 →
    (∀ τ ∈ Icc (0 : ℝ) T, ∀ k : ℕ, ‖F τ ^ k‖ ≤ M) →
    ((∃ C, 0 ≤ C ∧ ∀ j : ℕ, 0 < j → ∀ t ∈ Icc (0 : ℝ) T, ‖F (t / j) ^ j - exp (t • L)‖ ≤ C / j) ↔
      (∃ K, 0 ≤ K ∧ ∀ s ∈ Icc (0 : ℝ) T, ‖F s - exp (s • L)‖ ≤ K * s ^ 2))
  rate_forces_generator_tangency : ∀ (F : ℝ → 𝔸) (L : 𝔸) (T C : ℝ), 0 < T → 0 ≤ C →
    (∀ j : ℕ, 0 < j → ∀ t ∈ Icc (0 : ℝ) T, ‖F (t / j) ^ j - exp (t • L)‖ ≤ C / j) →
    ∃ K s₀ : ℝ, 0 ≤ K ∧ 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → ‖F s - 1 - s • L‖ ≤ K * s ^ 2

theorem rateTangencyEquivalence : RateTangencyEquivalence 𝔸 := by
  refine ⟨?_, ?_⟩
  · intro F L T M hT hF0 hpow
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hpow 0 ⟨le_rfl, hT.le⟩ 0)
    have hβ0 : 0 ≤ expBound L T := expBound_nonneg L hT.le
    have hS_pow : ∀ (m : ℕ) (r : ℝ), (fun r : ℝ => exp (r • L)) r ^ m =
        (fun r : ℝ => exp (r • L)) (m * r) := fun m r => exp_smul_pow L r m
    constructor
    · rintro ⟨C, hC, hrate⟩
      have hlam0 : 0 ≤ ‖L‖ * Real.exp (T * ‖L‖) := by positivity
      obtain ⟨K, s₀, hK, hs₀, hs₀T, hloc⟩ :=
        QuantitativeNeklyudov.chernoff_rate_forces_quadratic_tangency F
          (fun r : ℝ => exp (r • L)) hT hC hβ0 hlam0 hS_pow
          (fun r hr => norm_exp_smul_le' L hr) (fun r hr => norm_exp_smul_sub_one_le L hr) hrate
      refine ⟨K + (M + expBound L T) / s₀ ^ 2, by positivity, fun s hs => ?_⟩
      rcases hs.1.eq_or_lt with h0 | hpos
      · subst h0
        simp [hF0]
      rcases le_or_gt s s₀ with hle | hgt
      · calc _ ≤ K * s ^ 2 := hloc s hpos hle
          _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
      · have hF1 : ‖F s‖ ≤ M := by simpa using hpow s hs 1
        have hfar : ‖F s - exp (s • L)‖ ≤ M + expBound L T :=
          (norm_sub_le _ _).trans (add_le_add hF1 (norm_exp_smul_le' L hs))
        have hs2 : s₀ ^ 2 ≤ s ^ 2 := by gcongr
        have key : M + expBound L T ≤ (M + expBound L T) / s₀ ^ 2 * s ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left hs2 (by positivity)
        calc _ ≤ M + expBound L T := hfar
          _ ≤ (M + expBound L T) / s₀ ^ 2 * s ^ 2 := key
          _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hK
    · rintro ⟨K, hK, htan⟩
      refine ⟨M * expBound L T * K * T ^ 2, by positivity, fun j hj t ht => ?_⟩
      have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
      have hj0 : (0 : ℝ) < j := by linarith
      have htj : t / j ∈ Icc (0 : ℝ) T :=
        ⟨div_nonneg ht.1 hj0.le, (div_le_self ht.1 hj1).trans ht.2⟩
      have hM : ∀ i < j, ‖F (t / j) ^ i‖ ≤ M := fun i _ => hpow _ htj i
      have hβ : ∀ m < j, ‖(fun r : ℝ => exp (r • L)) (t / j) ^ m‖ ≤ expBound L T := by
        intro m hm
        rw [hS_pow]
        apply norm_exp_smul_le' L
        refine ⟨mul_nonneg (Nat.cast_nonneg _) htj.1, ?_⟩
        have : (m : ℝ) ≤ j := by exact_mod_cast hm.le
        calc (m : ℝ) * (t / j) ≤ j * (t / j) := mul_le_mul_of_nonneg_right this htj.1
          _ = t := by field_simp
          _ ≤ T := ht.2
      have h := QuantitativeNeklyudov.chernoff_rate_of_quadratic_tangency F
        (fun r : ℝ => exp (r • L)) hj hM0 hβ0 hS_pow hM hβ (htan _ htj)
      calc _ ≤ M * expBound L T * K * t ^ 2 / j := h
        _ ≤ M * expBound L T * K * T ^ 2 / j := by
          gcongr
          · exact ht.1
          · exact ht.2
  · intro F L T C hT hC hrate
    have hβ0 : 0 ≤ expBound L T := expBound_nonneg L hT.le
    have hlam0 : 0 ≤ ‖L‖ * Real.exp (T * ‖L‖) := by positivity
    have hμ0 : 0 ≤ ‖L‖ ^ 2 / 2 + T * ‖L‖ ^ 3 * Real.exp (T * ‖L‖) := by positivity
    exact QuantitativeNeklyudov.chernoff_rate_forces_generator_tangency F
      (fun r : ℝ => exp (r • L)) L hT hC hβ0 hlam0 hμ0 (fun m r => exp_smul_pow L r m)
      (fun r hr => norm_exp_smul_le' L hr) (fun r hr => norm_exp_smul_sub_one_le L hr)
      (fun r hr => norm_exp_smul_sub_one_sub_le L hr) hrate

end Bounded

section Aliasing

/-- (v-a) A single snapshot cannot identify the generator; the strip `|Im λ| < π/t` restores
uniqueness for diagonalizable matrix generators. -/
structure AliasingSharpness : Prop where
  single_time : ∃ L₁ L₂ : ℂ, L₁ ≠ L₂ ∧ ∀ n : ℕ, 0 < n →
    Complex.exp (((1 : ℝ) / n) • L₁) ^ n = Complex.exp (((1 : ℝ) / n) • L₂) ^ n ∧
    ‖Complex.exp (((1 : ℝ) / n) • L₂)‖ = 1
  every_matrix_generator_aliased : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (t : ℝ), t ≠ 0 → ∀ L : Matrix ι ι ℂ, ∃ L' : Matrix ι ι ℂ, L' ≠ L ∧ exp (t • L') = exp (t • L)
  strip_uniqueness : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (t : ℝ), 0 < t →
    ∀ (P Q : Matrix ι ι ℂ), IsUnit P → IsUnit Q → ∀ a b : ι → ℂ,
    (∀ i, |(a i).im| < Real.pi / t) → (∀ i, |(b i).im| < Real.pi / t) →
    exp (t • (P * diagonal a * P⁻¹)) = exp (t • (Q * diagonal b * Q⁻¹)) →
    P * diagonal a * P⁻¹ = Q * diagonal b * Q⁻¹

theorem aliasingSharpness : AliasingSharpness where
  single_time := InverseChernoff.chernoff_single_time_aliasing
  every_matrix_generator_aliased := fun _ _ _ _ _ ht L =>
    InverseChernoffAliasing.exists_aliased_generator ht L
  strip_uniqueness := fun _ _ _ _ ht P Q hP hQ a b ha hb h =>
    InverseChernoffAliasing.diagonalizable_generator_unique_of_strip ht P Q hP hQ a b ha hb h

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- (v-b) Zeros of the Duhamel coefficient: for diagonalizable `L = P diag(d) P⁻¹`, `B(t) = 0`
exactly when `E` (in the eigenbasis) lives on aliased pairs `d_i − d_j ∈ (2πi/t)(ℤ ∖ {0})`. -/
structure BiasZeroCharacterization : Prop where
  bias_zero_iff_aliased : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (t : ℝ), t ≠ 0 →
    ∀ (P : Matrix ι ι ℂ), IsUnit P → ∀ (d : ι → ℂ) (E : Matrix ι ι ℂ),
    duhamelBias (P * diagonal d * P⁻¹) E t = 0 ↔
      ∀ i j, (P⁻¹ * E * P) i j ≠ 0 →
        ∃ k : ℤ, k ≠ 0 ∧ d i - d j = k * (2 * Real.pi * Complex.I / t)

theorem biasZeroCharacterization : BiasZeroCharacterization where
  bias_zero_iff_aliased := by
    intro ι _ _ t ht P hP d E
    rw [InverseChernoffAliasing.duhamelBias_diagonalizable_eq_zero_iff ht P hP d E]
    refine forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ => ?_
    rw [← InverseChernoffAliasing.phiKernel_eq_zero_iff ht,
      InverseChernoffAliasing.phiKernel_eq_zero_iff_aliased ht]

end Aliasing

section BoundedMaster

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [NormOneClass 𝔸]

/-- **Theorem A** (conclusions). -/
structure BoundedInverseChernoffTheorem (F₁ F₂ : ℝ → 𝔸) (L₁ L₂ P₁ P₂ : 𝔸) (δ : ℝ) : Prop where
  /-- (i) Lipschitz stability of identification, uniform in `n`. -/
  stability : ∃ Q, 0 ≤ Q ∧ ∀ t, 0 < t → t ≤ δ → ∀ n : ℕ, 0 < n →
    ‖L₁ - L₂‖ ≤ ‖F₁ (t / n) ^ n - F₂ (t / n) ^ n‖ / t + t * Q
  /-- (ii) Uniqueness from Chernoff data at arbitrarily small times. -/
  uniqueness : (∀ ε > 0, ∃ t, 0 < t ∧ t < ε ∧ ∃ n : ℕ, 0 < n ∧
    F₁ (t / n) ^ n = F₂ (t / n) ^ n) → L₁ = L₂
  /-- (ii) Uniqueness from the Chernoff limits. -/
  uniqueness_of_limits : ∀ S₁ S₂ : ℝ → 𝔸,
    (∀ t, 0 < t → t ≤ δ → Tendsto (fun n : ℕ => F₁ (t / n) ^ n) atTop (𝓝 (S₁ t))) →
    (∀ t, 0 < t → t ≤ δ → Tendsto (fun n : ℕ => F₂ (t / n) ^ n) atTop (𝓝 (S₂ t))) →
    (∀ ε > 0, ∃ t, 0 < t ∧ t < ε ∧ S₁ t = S₂ t) → L₁ = L₂
  /-- (iii)–(iv) for `F₁`. -/
  bias₁ : ChernoffBiasExpansion F₁ L₁ P₁ δ
  /-- (iii)–(iv) for `F₂`. -/
  bias₂ : ChernoffBiasExpansion F₂ L₂ P₂ δ
  /-- (v-a) single-snapshot aliasing and strip uniqueness. -/
  aliasing : AliasingSharpness
  /-- (v-b) `B = 0` exactly on aliased pairs. -/
  bias_zeros : BiasZeroCharacterization
  /-- (v-c) rate ⇔ tangency. -/
  rate_tangency : RateTangencyEquivalence 𝔸

/-- **Theorem A (master theorem, bounded generators).** -/
theorem inverse_chernoff_master_bounded {F₁ F₂ : ℝ → 𝔸} {L₁ L₂ P₁ P₂ : 𝔸} {δ K M : ℝ}
    (h₁ : StableTangentFamily F₁ L₁ P₁ δ K M) (h₂ : StableTangentFamily F₂ L₂ P₂ δ K M) :
    BoundedInverseChernoffTheorem F₁ F₂ L₁ L₂ P₁ P₂ δ := by
  have hδ := h₁.delta_pos
  have hM := h₁.M_nonneg
  have hK := h₁.K_nonneg
  set C := ‖P₁‖ + ‖P₂‖ + K * δ with hCdef
  have hC0 : 0 ≤ C := by positivity
  have hC₁ : ∀ τ, 0 < τ → τ ≤ δ → ‖F₁ τ - 1 - τ • L₁‖ ≤ C * τ ^ 2 := fun τ hτ hτδ =>
    (h₁.first_order hτ hτδ).trans
      (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg P₂]) (sq_nonneg τ))
  have hC₂ : ∀ τ, 0 < τ → τ ≤ δ → ‖F₂ τ - 1 - τ • L₂‖ ≤ C * τ ^ 2 := fun τ hτ hτδ =>
    (h₂.first_order hτ hτδ).trans
      (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg P₁]) (sq_nonneg τ))
  refine ⟨?_, ?_, ?_, h₁.biasExpansion, h₂.biasExpansion, aliasingSharpness,
    biasZeroCharacterization, rateTangencyEquivalence⟩
  · refine ⟨M * (‖L₁‖ + C * δ) ^ 2 / 2 + M * (‖L₂‖ + C * δ) ^ 2 / 2 + 2 * C, by positivity, ?_⟩
    intro t ht htδ n hn
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hτ : 0 < t / n := div_pos ht (by positivity)
    have hτδ : t / n ≤ δ := (div_le_self ht.le hn1).trans htδ
    have hst := InverseChernoff.inverse_chernoff_stability (F₁ (t / n)) (F₂ (t / n)) L₁ L₂ hn ht
      (fun k _ => h₁.power_bound _ hτ hτδ k) (fun k _ => h₂.power_bound _ hτ hτδ k)
      (hC₁ _ hτ hτδ) (hC₂ _ hτ hτδ)
    exact hst.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (InverseChernoff.stability_remainder_le (L₁ := L₁) (L₂ := L₂) hn hC0 hM ht htδ) ht.le))
  · intro hdata
    exact InverseChernoff.inverse_chernoff_uniqueness F₁ F₂ L₁ L₂ hδ h₁.power_bound
      h₂.power_bound hC₁ hC₂ hdata
  · intro S₁ S₂ hl₁ hl₂ hdata
    exact InverseChernoff.inverse_chernoff_uniqueness_of_limits F₁ F₂ S₁ S₂ L₁ L₂ hδ
      h₁.power_bound h₂.power_bound hC₁ hC₂ hl₁ hl₂ hdata

end BoundedMaster

/-! ## Part B: unbounded generators (`C₀` contraction semigroups) -/

section Unbounded

open FracLap
open ChernoffProductNotes.ChernoffUnboundedRate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Conclusion (iii) of Theorem B for one pair `(S, F)` with power bound `M`. -/
structure UnboundedChernoffRate (S : StronglyContinuousContractionSemigroup E)
    (F : ℝ≥0 → E →L[ℝ] E) (M : ℝ) : Prop where
  /-- `‖F(t/n)ⁿ f − S(t) f‖ ≤ M K t²/n · ‖L² f‖`. -/
  rate : ∀ K : ℝ, 0 ≤ K →
    (∀ (τ : ℝ≥0) (g g₁ g₂ : E), IsGenStep S g g₁ → IsGenStep S g₁ g₂ →
      ‖F τ g - S τ g‖ ≤ K * (τ : ℝ) ^ 2 * ‖g₂‖) →
    ∀ (t : ℝ≥0) (n : ℕ), 0 < n → ∀ f f₁ f₂ : E, IsGenStep S f f₁ → IsGenStep S f₁ f₂ →
      ‖(F (t / (n : ℝ≥0)) ^ n) f - S t f‖ ≤ M * K * (t : ℝ) ^ 2 / n * ‖f₂‖
  /-- Duhamel leading term `(t/n) ∫₀ᵗ S(t−s) Q S(s) f ds` with an explicit `O(n⁻²)` remainder. -/
  duhamel_bias : ∀ (Q : E →L[ℝ] E) (K K₃ c₁ c₂ : ℝ), 0 ≤ K → 0 ≤ K₃ →
    (∀ (τ : ℝ≥0) (g g₁ g₂ : E), IsGenStep S g g₁ → IsGenStep S g₁ g₂ →
      ‖F τ g - S τ g‖ ≤ K * (τ : ℝ) ^ 2 * ‖g₂‖) →
    (∀ (τ : ℝ≥0) (g g₁ g₂ g₃ : E), IsGenStep S g g₁ → IsGenStep S g₁ g₂ →
      IsGenStep S g₂ g₃ → ‖F τ g - S τ g - (τ : ℝ) ^ 2 • Q g‖ ≤ K₃ * (τ : ℝ) ^ 3 * ‖g₃‖) →
    ∀ (t : ℝ≥0) (n : ℕ), 0 < n → ∀ f f₁ f₂ f₃ : E,
    IsGenStep S f f₁ → IsGenStep S f₁ f₂ → IsGenStep S f₂ f₃ →
    (∀ s ≤ t, ∃ u₁ u₂ : E, IsGenStep S (Q (S s f)) u₁ ∧ IsGenStep S u₁ u₂ ∧
      ‖u₁‖ ≤ c₁ ∧ ‖u₂‖ ≤ c₂) →
    ‖(F (t / (n : ℝ≥0)) ^ n) f - S t f - ((t : ℝ) / n) • ∫ s in (0 : ℝ)..(t : ℝ),
        S (Real.toNNReal ((t : ℝ) - s)) (Q (S (Real.toNNReal s) f))‖
      ≤ (M * K₃ * (t : ℝ) ^ 3 * ‖f₃‖ + M * K * c₂ * (t : ℝ) ^ 4
          + (t : ℝ) ^ 3 * (c₁ + ‖Q‖ * ‖f₁‖)) / (n : ℝ) ^ 2

theorem unboundedChernoffRate (S : StronglyContinuousContractionSemigroup E)
    (F : ℝ≥0 → E →L[ℝ] E) {M : ℝ} (hM : ∀ (τ : ℝ≥0) (k : ℕ), ‖F τ ^ k‖ ≤ M) :
    UnboundedChernoffRate S F M where
  rate := fun K hK hcons t _ hn _ _ _ h₁ h₂ =>
    chernoff_rate_family S F M K hK hM hcons t hn h₁ h₂
  duhamel_bias := fun Q K K₃ c₁ c₂ hK hK₃ hcons hcons₃ t _ hn _ _ _ _ h₁ h₂ h₃ hQ =>
    chernoff_duhamel_bias_family S F Q M K K₃ c₁ c₂ hK hK₃ hM hcons hcons₃ t hn h₁ h₂ h₃ hQ

/-- **Theorem B** (conclusions). Here `IsGenStep S f g` means `f ∈ D(L)` and `L f = g`. -/
structure UnboundedInverseChernoffTheorem (S₁ S₂ : StronglyContinuousContractionSemigroup E)
    (F₁ F₂ : ℝ≥0 → E →L[ℝ] E) (M : ℝ) (δ : ℝ≥0) : Prop where
  /-- (i) semigroup-level stability on `D(L₁²) ∩ D(L₂²)`. -/
  semigroup_stability : ∀ f g₁ g₂ h₁ h₂ : E, IsGenStep S₁ f g₁ → IsGenStep S₁ g₁ h₁ →
    IsGenStep S₂ f g₂ → IsGenStep S₂ g₂ h₂ → ∀ t : ℝ≥0, 0 < t →
    ‖g₁ - g₂‖ ≤ ‖S₁ t f - S₂ t f‖ / t + (t : ℝ) / 2 * (‖h₁‖ + ‖h₂‖)
  /-- (i) Chernoff-level stability with `Q = 2MK + MK'`, uniform in `n`. -/
  stability : ∀ (f g₁ g₂ : E) (K K' : ℝ), 0 ≤ K → 0 ≤ K' →
    IsGenStep S₁ f g₁ → IsGenStep S₂ f g₂ →
    (∀ τ : ℝ≥0, τ ≤ δ → ‖F₁ τ f - f - (τ : ℝ) • g₁‖ ≤ K * (τ : ℝ) ^ 2) →
    (∀ τ : ℝ≥0, τ ≤ δ → ‖F₂ τ f - f - (τ : ℝ) • g₂‖ ≤ K * (τ : ℝ) ^ 2) →
    (∀ τ : ℝ≥0, τ ≤ δ → ‖F₁ τ g₁ - g₁‖ ≤ K' * τ) →
    (∀ τ : ℝ≥0, τ ≤ δ → ‖F₂ τ g₂ - g₂‖ ≤ K' * τ) →
    ∀ t : ℝ≥0, 0 < t → ∀ n : ℕ, 1 ≤ n → (t : ℝ) ≤ n * δ →
    ‖g₁ - g₂‖ ≤ ‖(F₁ (t / n) ^ n) f - (F₂ (t / n) ^ n) f‖ / t + t * (2 * M * K + M * K')
  /-- (ii) Chernoff data determine `f ∈ D(L₁)` and `L₁ f`. -/
  generator_of_data₁ : ∀ (f g : E) (K K' : ℝ), 0 ≤ K → 0 ≤ K' →
    (∀ τ : ℝ≥0, τ ≤ δ → ‖F₁ τ f - f - (τ : ℝ) • g‖ ≤ K * (τ : ℝ) ^ 2) →
    (∀ τ : ℝ≥0, τ ≤ δ → ‖F₁ τ g - g‖ ≤ K' * τ) →
    (∀ᶠ t in 𝓝[>] (0 : ℝ≥0), Tendsto (fun n : ℕ => (F₁ (t / n) ^ n) f) atTop (𝓝 (S₁ t f))) →
    IsGenStep S₁ f g
  /-- (ii) Chernoff data determine `f ∈ D(L₂)` and `L₂ f`. -/
  generator_of_data₂ : ∀ (f g : E) (K K' : ℝ), 0 ≤ K → 0 ≤ K' →
    (∀ τ : ℝ≥0, τ ≤ δ → ‖F₂ τ f - f - (τ : ℝ) • g‖ ≤ K * (τ : ℝ) ^ 2) →
    (∀ τ : ℝ≥0, τ ≤ δ → ‖F₂ τ g - g‖ ≤ K' * τ) →
    (∀ᶠ t in 𝓝[>] (0 : ℝ≥0), Tendsto (fun n : ℕ => (F₂ (t / n) ^ n) f) atTop (𝓝 (S₂ t f))) →
    IsGenStep S₂ f g
  /-- (ii) Agreement of Chernoff data on `D(L₁²) ⊆ D(L₂)` forces `S₁ = S₂` (so `L₁ = L₂`). -/
  semigroup_determined :
    InverseChernoffUnboundedStability.Semigroup.sqDomain S₁ ⊆ S₂.generatorDomain →
    (∀ f ∈ InverseChernoffUnboundedStability.Semigroup.sqDomain S₁,
      ∀ (hf₁ : f ∈ S₁.generatorDomain) (hf₂ : f ∈ S₂.generatorDomain),
      ∃ K K' : ℝ, 0 ≤ K ∧ 0 ≤ K' ∧
        (∀ τ : ℝ≥0, τ ≤ δ →
          ‖F₁ τ f - f - (τ : ℝ) • S₁.generator ⟨f, hf₁⟩‖ ≤ K * (τ : ℝ) ^ 2) ∧
        (∀ τ : ℝ≥0, τ ≤ δ →
          ‖F₂ τ f - f - (τ : ℝ) • S₂.generator ⟨f, hf₂⟩‖ ≤ K * (τ : ℝ) ^ 2) ∧
        (∀ τ : ℝ≥0, τ ≤ δ →
          ‖F₁ τ (S₁.generator ⟨f, hf₁⟩) - S₁.generator ⟨f, hf₁⟩‖ ≤ K' * τ) ∧
        (∀ τ : ℝ≥0, τ ≤ δ →
          ‖F₂ τ (S₂.generator ⟨f, hf₂⟩) - S₂.generator ⟨f, hf₂⟩‖ ≤ K' * τ)) →
    (∀ f ∈ InverseChernoffUnboundedStability.Semigroup.sqDomain S₁, ∀ ε : ℝ, 0 < ε →
      ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < ε ∧ ∃ n : ℕ, 1 ≤ n ∧ (t : ℝ) ≤ n * δ ∧
        ‖(F₁ (t / n) ^ n) f - (F₂ (t / n) ^ n) f‖ ≤ ε * t) →
    S₁ = S₂
  /-- (iii) rate and Duhamel leading term for `F₁`. -/
  rate₁ : UnboundedChernoffRate S₁ F₁ M
  /-- (iii) rate and Duhamel leading term for `F₂`. -/
  rate₂ : UnboundedChernoffRate S₂ F₂ M
  /-- (iii) backward Euler: rate `(3/2) t²/n ‖L²f‖`. -/
  backward_euler_rate : ∀ (S : StronglyContinuousContractionSemigroup E) (t : ℝ≥0) (n : ℕ),
    0 < n → ∀ f f₁ f₂ : E, IsGenStep S f f₁ → IsGenStep S f₁ f₂ →
    ‖(backwardEulerFamily S (t / (n : ℝ≥0)) ^ n) f - S t f‖ ≤ 3 / 2 * (t : ℝ) ^ 2 / n * ‖f₂‖
  /-- (iii) backward Euler: exact leading term `(t²/2n) S(t) L² f`. -/
  backward_euler_leading_term : ∀ (S : StronglyContinuousContractionSemigroup E) (t : ℝ≥0)
    (n : ℕ), 0 < n → ∀ (hτ : 0 < t / (n : ℝ≥0)) (f f₁ f₂ f₃ f₄ : E),
    IsGenStep S f f₁ → IsGenStep S f₁ f₂ → IsGenStep S f₂ f₃ → IsGenStep S f₃ f₄ →
    ‖(backwardEuler S (t / (n : ℝ≥0)) hτ ^ n) f - S t f - ((t : ℝ) ^ 2 / (2 * n)) • S t f₂‖
      ≤ (13 / 6 * (t : ℝ) ^ 3 * ‖f₃‖ + 3 / 4 * (t : ℝ) ^ 4 * ‖f₄‖) / (n : ℝ) ^ 2
  /-- (iii) averaged converse (Cesàro tangency). -/
  cesaro_tangency : ∀ (S : StronglyContinuousContractionSemigroup E) (f : S.generatorDomain)
    (hLf : S.generator f ∈ S.generatorDomain) (G : E →L[ℝ] E) (n : ℕ), 0 < n →
    ∀ (t : ℝ≥0), 0 < (t : ℝ) → ∀ η : ℝ, ‖(G ^ n) f - S t f‖ ≤ η →
    ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, (G ^ k) (((t : ℝ) / n)⁻¹ • (G f - f))
        - S.generator f‖ ≤ η / t + t * ‖S.generator ⟨_, hLf⟩‖
  /-- (iv) stability (the uniform power bound) is necessary: an `ℓ²` example with `F(0) = 1`,
  tangency on a dense core, the orbit bound, equal data for `3 ∣ n`, `L₁ ≠ L₂`, and no uniform
  power bound. The orbit bound holds here, so this does not show the orbit bound is necessary. -/
  uniform_power_bound_necessary : ∃ (G₁ G₂ : ℝ → InverseChernoffOrbitBound.L2 →L[ℝ] InverseChernoffOrbitBound.L2)
    (A₁ A₂ : InverseChernoffOrbitBound.L2 →L[ℝ] InverseChernoffOrbitBound.L2)
    (D : Submodule ℝ InverseChernoffOrbitBound.L2),
    G₁ 0 = 1 ∧ G₂ 0 = 1 ∧ Dense (D : Set InverseChernoffOrbitBound.L2) ∧ A₁ ≠ A₂ ∧
    (∀ v ∈ D, ∃ ρ > 0, ∀ τ, 0 < τ → τ < ρ → ‖G₁ τ v - v - τ • A₁ v‖ ≤ τ ^ 2 * ‖v‖) ∧
    (∀ v ∈ D, ∀ τ : ℝ, G₂ τ v - v - τ • A₂ v = 0) ∧
    (∀ v, ∀ τ, 0 < τ → τ ≤ 1 → ‖G₁ τ (A₁ v) - A₁ v‖ ≤ τ * ‖v‖) ∧
    (∀ v, ∀ τ : ℝ, G₂ τ (A₂ v) - A₂ v = 0) ∧
    (∀ t, 0 < t → ∀ n : ℕ, 0 < n → 3 ∣ n → G₁ (t / n) ^ n = G₂ (t / n) ^ n) ∧
    (∀ τ, ∃ C, ∀ k : ℕ, ‖G₁ τ ^ k‖ ≤ C) ∧
    ¬ ∃ M : ℝ, ∀ τ, 0 < τ → τ ≤ 1 → ∀ k : ℕ, ‖G₁ τ ^ k‖ ≤ M
  /-- (iv) a strong `O(1/n)` rate on a vector does not give pointwise tangency (`ℓ^∞`). -/
  rate_without_pointwise_tangency : ∃ (w : ℝ → (ℕ →ᵇ ℝ)) (h : ℕ →ᵇ ℝ),
    (∀ τ : ℝ, ∀ j : ℕ, ‖w τ ^ j‖ ≤ 1) ∧
    (∀ n : ℕ, 0 < n → ∀ t : ℝ, 0 < t → ‖w (t / n) ^ n * h - h‖ ≤ 2 * t / n) ∧
    ¬ ∃ g : ℕ →ᵇ ℝ, Tendsto (fun τ : ℝ => τ⁻¹ • (w τ * h - h)) (𝓝[>] 0) (𝓝 g)

/-- **Theorem B (master theorem, unbounded generators).** -/
theorem inverse_chernoff_master_unbounded (S₁ S₂ : StronglyContinuousContractionSemigroup E)
    (F₁ F₂ : ℝ≥0 → E →L[ℝ] E) {M : ℝ} {δ : ℝ≥0} (hδ : 0 < δ)
    (hM₁ : ∀ (τ : ℝ≥0) (k : ℕ), ‖F₁ τ ^ k‖ ≤ M) (hM₂ : ∀ (τ : ℝ≥0) (k : ℕ), ‖F₂ τ ^ k‖ ≤ M) :
    UnboundedInverseChernoffTheorem S₁ S₂ F₁ F₂ M δ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM₁ 0 0)
  have hM₁' : ∀ τ : ℝ≥0, τ ≤ δ → ∀ k : ℕ, ‖F₁ τ ^ k‖ ≤ M := fun τ _ k => hM₁ τ k
  have hM₂' : ∀ τ : ℝ≥0, τ ≤ δ → ∀ k : ℕ, ‖F₂ τ ^ k‖ ≤ M := fun τ _ k => hM₂ τ k
  refine ⟨?_, ?_, ?_, ?_, ?_, unboundedChernoffRate S₁ F₁ hM₁, unboundedChernoffRate S₂ F₂ hM₂,
    ?_, ?_, ?_, ?_, ?_⟩
  · rintro f g₁ g₂ h₁ h₂ ⟨hf₁, e₁⟩ ⟨hg₁, e₁'⟩ ⟨hf₂, e₂⟩ ⟨hg₂, e₂'⟩ t ht
    exact InverseChernoffUnboundedStability.Semigroup.inverse_semigroup_stability S₁ S₂
      f g₁ g₂ h₁ h₂ hf₁ e₁ hg₁ e₁' hf₂ e₂ hg₂ e₂' ht
  · rintro f g₁ g₂ K K' hK hK' ⟨hf₁, rfl⟩ ⟨hf₂, rfl⟩ htan₁ htan₂ horb₁ horb₂ t ht n hn htn
    exact InverseChernoffUnboundedStability.Semigroup.inverse_chernoff_unbounded_stability
      S₁ S₂ F₁ F₂ hM₁' hM₂' hM0 hK hK' f hf₁ hf₂ htan₁ htan₂ horb₁ horb₂ ht hn htn
  · intro f g K K' hK hK' htan horb hconv
    exact InverseChernoffUnboundedStability.Semigroup.generator_eq_of_chernoff_tendsto S₁ F₁ hδ
      hM₁' hM0 hK hK' f g htan horb hconv
  · intro f g K K' hK hK' htan horb hconv
    exact InverseChernoffUnboundedStability.Semigroup.generator_eq_of_chernoff_tendsto S₂ F₂ hδ
      hM₂' hM0 hK hK' f g htan horb hconv
  · intro hD hdata hagree
    exact InverseChernoffUnboundedStability.Semigroup.semigroup_eq_of_chernoff_data_sqDomain
      S₁ S₂ F₁ F₂ hM₁' hM₂' hM0 hD hdata hagree
  · intro S t n hn _ _ _ h₁ h₂
    exact backward_euler_rate S t hn h₁ h₂
  · intro S t n hn hτ _ _ _ _ _ h₁ h₂ h₃ h₄
    exact backward_euler_duhamel_bias S t hn hτ h₁ h₂ h₃ h₄
  · intro S f hLf G n hn t ht η hη
    exact QuantitativeNeklyudov.cesaro_tangency_semigroup S f hLf G hn ht hη
  · obtain ⟨h01, h02, hdense, hne, -, htan₂, htan₁, horb₁, horb₂, hdata, -, -, hpw, -⟩ :=
      InverseChernoffOrbitBound.orbit_bound_necessary_strong
    exact ⟨InverseChernoffOrbitBound.F₁, InverseChernoffOrbitBound.F₂,
      InverseChernoffOrbitBound.L₁, InverseChernoffOrbitBound.L₂,
      InverseChernoffOrbitBound.finSupp, h01, h02, hdense, hne, htan₁, htan₂, horb₁, horb₂,
      hdata, hpw, InverseChernoffOrbitBound.no_uniform_power_bound_via_inverse_theorem⟩
  · obtain ⟨h1, h2, h3⟩ := QuantitativeNeklyudov.strong_rate_without_tangency
    exact ⟨QuantitativeNeklyudov.signFlip, QuantitativeNeklyudov.harmonicVec, h1, h2, h3⟩

end Unbounded

end ChernoffProductNotes.InverseChernoffMaster
