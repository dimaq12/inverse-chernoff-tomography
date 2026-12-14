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
* `QuantitativeNeklyudov.chernoff_rate_iff_quadratic_tangency_closed`: for `S(t) = e^{tL}` in a
  Banach algebra, `F(0) = 1` and `sup_{[0,T]} ‖F‖ < ∞`, the exact two-sided equivalence
  "`‖F(t/n)ⁿ − e^{tL}‖ ≤ C/n` for all `n ≥ 1` and all `t ∈ [0, T]`" ⇔
  "`‖F(s) − e^{sL}‖ ≤ K s²` on some `(0, s₀]`" (closed interval, every `n ≥ 1`).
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

/-! ### The closed-interval equivalence for `S(t) = e^{tL}` -/

section ExpBridge

variable [CompleteSpace R]

/-- `‖e^Z − 1‖ ≤ ‖Z‖ e^{‖Z‖}` (tail of the exponential series). -/
lemma norm_exp_sub_one_le_mul_exp (Z : R) :
    ‖NormedSpace.exp Z - 1‖ ≤ ‖Z‖ * Real.exp ‖Z‖ := by
  have hs : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ • Z ^ k) :=
    NormedSpace.expSeries_summable' Z
  have hexp : NormedSpace.exp Z = ∑' k : ℕ, (k.factorial : ℝ)⁻¹ • Z ^ k := by
    rw [NormedSpace.exp_eq_tsum ℝ]
  rw [hexp, ← hs.sum_add_tsum_nat_add 1, Finset.sum_range_one, Nat.factorial_zero,
    Nat.cast_one, inv_one, pow_zero, one_smul, add_sub_cancel_left]
  have hb : ∀ k : ℕ, ‖((k + 1).factorial : ℝ)⁻¹ • Z ^ (k + 1)‖
      ≤ ‖Z‖ * (‖Z‖ ^ k / k.factorial) := by
    intro k
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : ‖Z ^ (k + 1)‖ ≤ ‖Z‖ ^ (k + 1) := norm_pow_le' Z (by omega)
    have h2 : ((k + 1).factorial : ℝ)⁻¹ ≤ (k.factorial : ℝ)⁻¹ := by
      apply inv_anti₀ (by positivity)
      exact_mod_cast Nat.factorial_le (Nat.le_add_right k 1)
    calc ((k + 1).factorial : ℝ)⁻¹ * ‖Z ^ (k + 1)‖
        ≤ (k.factorial : ℝ)⁻¹ * ‖Z‖ ^ (k + 1) :=
          mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
      _ = ‖Z‖ * (‖Z‖ ^ k / k.factorial) := by rw [pow_succ]; ring
  have hg : Summable (fun k : ℕ => ‖Z‖ * (‖Z‖ ^ k / k.factorial)) :=
    (Real.summable_pow_div_factorial _).mul_left _
  have hn : Summable (fun k : ℕ => ‖((k + 1).factorial : ℝ)⁻¹ • Z ^ (k + 1)‖) :=
    hg.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  calc ‖∑' k : ℕ, ((k + 1).factorial : ℝ)⁻¹ • Z ^ (k + 1)‖
      ≤ ∑' k : ℕ, ‖((k + 1).factorial : ℝ)⁻¹ • Z ^ (k + 1)‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' k : ℕ, ‖Z‖ * (‖Z‖ ^ k / k.factorial) := Summable.tsum_le_tsum hb hn hg
    _ = ‖Z‖ * Real.exp ‖Z‖ := by
        rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
        simp only [div_eq_inv_mul, smul_eq_mul]

/-- `e^{rL}` is a one-parameter family: `(e^{rL})^m = e^{(mr)L}`. -/
lemma exp_smul_pow_natMul (L : R) (m : ℕ) (r : ℝ) :
    NormedSpace.exp (r • L) ^ m = NormedSpace.exp (((m : ℝ) * r) • L) := by
  have hr : ∀ w : R, w ∈ Metric.eball (0 : R) (NormedSpace.expSeries ℝ R).radius := fun w => by
    rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _
  induction m with
  | zero => simp [NormedSpace.exp_zero]
  | succ m ih =>
    have hc : Commute (((m : ℝ) * r) • L) (r • L) :=
      ((Commute.refl L).smul_left _).smul_right _
    rw [pow_succ, ih, ← NormedSpace.exp_add_of_commute_of_mem_ball hc (hr _) (hr _)]
    congr 1
    push_cast
    rw [← add_smul]
    ring_nf

/-- **Closed-interval Chernoff-rate criterion for `e^{tL}` (bounded `L`).** Let `L` be an
element of a Banach algebra, `T > 0`, `F(0) = 1` and `‖F(s)‖ ≤ M` on `[0, T]`. Then the uniform
rate `‖F(t/n)ⁿ − e^{tL}‖ ≤ C/n` for all `n ≥ 1` and all `t ∈ [0, T]` holds for some `C` if and
only if `‖F(s) − e^{sL}‖ ≤ K s²` on some interval `(0, s₀]`, `s₀ > 0`. (The forward implication
needs neither `F(0) = 1` nor the bound `M`; they are used only for the finitely many coarse
steps `T/n > s₀` of the converse.) -/
theorem chernoff_rate_iff_quadratic_tangency_closed (F : ℝ → R) (L : R) {T : ℝ} (hT : 0 < T)
    (hF0 : F 0 = 1) (hFbd : ∃ M, ∀ s ∈ Icc 0 T, ‖F s‖ ≤ M) :
    (∃ C, ∀ n : ℕ, 1 ≤ n → ∀ t ∈ Icc 0 T,
        ‖F (t / n) ^ n - NormedSpace.exp (t • L)‖ ≤ C / n) ↔
      (∃ K s₀ : ℝ, 0 < s₀ ∧ ∀ s ∈ Ioc 0 s₀, ‖F s - NormedSpace.exp (s • L)‖ ≤ K * s ^ 2) := by
  set S : ℝ → R := fun r => NormedSpace.exp (r • L) with hSdef
  set lam := ‖L‖ * Real.exp (T * ‖L‖) with hlamdef
  set β := 1 + lam * T with hβdef
  have hlam : 0 ≤ lam := by positivity
  have hS_pow : ∀ (m : ℕ) (r : ℝ), S r ^ m = S (m * r) := fun m r => exp_smul_pow_natMul L m r
  have hS_lip : ∀ r ∈ Icc 0 T, ‖S r - 1‖ ≤ lam * r := by
    intro r hr
    refine (norm_exp_sub_one_le_mul_exp _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hr.1]
    have : Real.exp (r * ‖L‖) ≤ Real.exp (T * ‖L‖) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr.2 (norm_nonneg _))
    calc r * ‖L‖ * Real.exp (r * ‖L‖) ≤ r * ‖L‖ * Real.exp (T * ‖L‖) := by
          gcongr; exact mul_nonneg hr.1 (norm_nonneg _)
      _ = lam * r := by rw [hlamdef]; ring
  have hS_bd : ∀ r ∈ Icc 0 T, ‖S r‖ ≤ β := by
    intro r hr
    calc ‖S r‖ = ‖(S r - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖S r - 1‖ + ‖(1 : R)‖ := norm_add_le _ _
      _ ≤ lam * r + 1 := by rw [norm_one]; linarith [hS_lip r hr]
      _ ≤ β := by rw [hβdef]; nlinarith [hr.2]
  constructor
  · rintro ⟨C, hC⟩
    have hC0 : 0 ≤ C := by
      have := hC 1 le_rfl 0 ⟨le_rfl, hT.le⟩
      simpa using (norm_nonneg _).trans this
    have hβ0 : 0 ≤ β := by positivity
    obtain ⟨K, s₀, -, hs₀, -, h⟩ := chernoff_rate_forces_quadratic_tangency F S hT hC0 hβ0 hlam
      hS_pow hS_bd hS_lip (fun j hj t ht => hC j hj t ht)
    exact ⟨K, s₀, hs₀, fun s hs => h s hs.1 hs.2⟩
  · rintro ⟨K, s₀, hs₀, htan⟩
    obtain ⟨M, hM⟩ := hFbd
    set K' := max K 0
    have hK' : 0 ≤ K' := le_max_right _ _
    have htan' : ∀ s : ℝ, 0 < s → s ≤ s₀ → ‖F s - S s‖ ≤ K' * s ^ 2 := fun s hs hss =>
      (htan s ⟨hs, hss⟩).trans (by gcongr; exact le_max_left _ _)
    set A := Real.exp ((lam + K' * s₀) * T) * Real.exp (lam * T) * K' * T ^ 2
    have hA : 0 ≤ A := by positivity
    have hfine := chernoff_uniform_rate_of_quadratic_tangency_bounded F S hK' hlam hs₀ hS_pow
      hS_lip htan'
    set M' := max M 1
    set n₁ := ⌈T / s₀⌉₊
    set B := (n₁ : ℝ) * (M' ^ n₁ + β)
    refine ⟨max A B, fun n hn t ht => ?_⟩
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    rcases eq_or_lt_of_le ht.1 with h0 | htpos
    · subst h0
      rw [zero_div, hF0, one_pow, zero_smul, NormedSpace.exp_zero, sub_self, norm_zero]
      exact div_nonneg (le_max_of_le_left hA) hnR.le
    by_cases hTn : T / n ≤ s₀
    · refine (hfine n hn hTn t ⟨htpos, ht.2⟩).trans ?_
      exact div_le_div_of_nonneg_right (le_max_left _ _) hnR.le
    · push Not at hTn
      have hnn₁ : n ≤ n₁ := by
        have : (n : ℝ) < T / s₀ := by
          rw [lt_div_iff₀ hs₀]
          rw [lt_div_iff₀ hnR] at hTn
          linarith
        exact_mod_cast (this.le.trans (Nat.le_ceil _))
      have htn : t / n ∈ Icc 0 T := by
        refine ⟨by positivity, (div_le_self ht.1 (by exact_mod_cast hn)).trans ht.2⟩
      have hM'1 : 1 ≤ M' := le_max_right _ _
      have hFn : ‖F (t / n) ^ n‖ ≤ M' ^ n₁ :=
        calc ‖F (t / n) ^ n‖ ≤ ‖F (t / n)‖ ^ n := norm_pow_le _ n
          _ ≤ M' ^ n := pow_le_pow_left₀ (norm_nonneg _) ((hM _ htn).trans (le_max_left _ _)) n
          _ ≤ M' ^ n₁ := pow_le_pow_right₀ hM'1 hnn₁
      have hcoarse : ‖F (t / n) ^ n - S t‖ ≤ M' ^ n₁ + β :=
        (norm_sub_le _ _).trans (add_le_add hFn (hS_bd t ht))
      have hn₁ : (n : ℝ) ≤ n₁ := by exact_mod_cast hnn₁
      have hβ0 : 0 ≤ M' ^ n₁ + β := by positivity
      calc ‖F (t / n) ^ n - NormedSpace.exp (t • L)‖ ≤ M' ^ n₁ + β := hcoarse
        _ = n * (M' ^ n₁ + β) / n := by field_simp
        _ ≤ B / n := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn₁ hβ0) hnR.le
        _ ≤ max A B / n := by gcongr; exact le_max_right _ _

end ExpBridge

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
