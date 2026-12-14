import Mathlib
import ChernoffProductNotes.InverseChernoffFullTheorem

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.deprecated false
set_option maxHeartbeats 4000000

/-!
# The Duhamel `1/n` term of Chernoff powers (bounded case)

Let `𝔸` be a complete normed `ℝ`-algebra, `L, M ∈ 𝔸`, and `F : ℝ → 𝔸` with
`‖F τ − (1 + τL + τ²M)‖ ≤ K τ³` for `0 < τ ≤ δ` and `‖F(t/n)^j‖ ≤ C₀` for `j < n`.
Put `E₂ = M − L²/2`. This module proves the second-order expansion

  `‖F(t/n)^n − e^{tL} − n⁻¹ B‖ ≤ C / n²`,   `B = t ∫₀ᵗ e^{(t−s)L} E₂ e^{sL} ds`,

with an explicit constant `C` (`chernoff_power_duhamel_expansion`).

* Part I: remainder estimates for the exponential series, `‖e^{sL}‖ ≤ ‖1‖ + t‖L‖e^{t‖L‖}` for
  `|s| ≤ t`, and a Lipschitz bound for `s ↦ e^{sL}`.
* Part II: the noncommutative telescope `F^n − G^n = ∑ F^{n−1−k}(F − G)G^k` and the second-order
  estimate `‖F^n − G^n − ∑ G^{n−1−k} D G^k‖ ≤ n² C₀ Γ² ε² + n Γ² ρ`.
* Part III: the Riemann sum `τ² ∑ e^{(n−1−k)τL} E e^{kτL}` differs from `n⁻¹ B` by `O(n⁻²)`.
* Part IV: the expansion theorem, its eventual form, and the unconditional `α`-collapse of the
  two-resolution defect ratio when `B ≠ 0`.
* Part V: if `L` and `E₂` commute then `B = t² e^{tL} E₂`; a `2 × 2` nilpotent example in
  `(ℝ × ℝ) →L[ℝ] (ℝ × ℝ)` shows that without commutation `B ≠ t² e^{tL} E₂` for every `t ≠ 0`.

Reference: P. R. Chernoff, J. Funct. Anal. 2 (1968) 238–242.
-/

open Filter Topology Finset NormedSpace

namespace ChernoffProductNotes.InverseChernoffDuhamel

/-! ## Part I. Exponential series estimates -/

section Exponential

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- Tail estimate of the exponential series: for `m ≥ 1`,
`‖e^Z − ∑_{k<m} Z^k / k!‖ ≤ ‖Z‖^m e^{‖Z‖}`. -/
theorem exp_sub_partialSum_le (Z : 𝔸) (m : ℕ) (hm : 1 ≤ m) :
    ‖exp Z - ∑ k ∈ range m, (k.factorial : ℝ)⁻¹ • Z ^ k‖ ≤ ‖Z‖ ^ m * Real.exp ‖Z‖ := by
  have hs : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ • Z ^ k) := expSeries_summable' Z
  have hexp : exp Z = ∑' k : ℕ, (k.factorial : ℝ)⁻¹ • Z ^ k := by rw [exp_eq_tsum ℝ]
  rw [hexp, ← hs.sum_add_tsum_nat_add m, add_sub_cancel_left]
  have hb : ∀ k : ℕ, ‖((k + m).factorial : ℝ)⁻¹ • Z ^ (k + m)‖
      ≤ ‖Z‖ ^ m * (‖Z‖ ^ k / k.factorial) := by
    intro k
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : ‖Z ^ (k + m)‖ ≤ ‖Z‖ ^ (k + m) := norm_pow_le' Z (by omega)
    have h2 : ((k + m).factorial : ℝ)⁻¹ ≤ (k.factorial : ℝ)⁻¹ := by
      apply inv_anti₀ (by positivity)
      exact_mod_cast Nat.factorial_le (Nat.le_add_right k m)
    calc ((k + m).factorial : ℝ)⁻¹ * ‖Z ^ (k + m)‖
        ≤ (k.factorial : ℝ)⁻¹ * ‖Z‖ ^ (k + m) :=
          mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
      _ = ‖Z‖ ^ m * (‖Z‖ ^ k / k.factorial) := by rw [pow_add]; ring
  have hg : Summable (fun k : ℕ => ‖Z‖ ^ m * (‖Z‖ ^ k / k.factorial)) :=
    (Real.summable_pow_div_factorial _).mul_left _
  have hn : Summable (fun k : ℕ => ‖((k + m).factorial : ℝ)⁻¹ • Z ^ (k + m)‖) :=
    hg.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  calc ‖∑' k : ℕ, ((k + m).factorial : ℝ)⁻¹ • Z ^ (k + m)‖
      ≤ ∑' k : ℕ, ‖((k + m).factorial : ℝ)⁻¹ • Z ^ (k + m)‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' k : ℕ, ‖Z‖ ^ m * (‖Z‖ ^ k / k.factorial) := Summable.tsum_le_tsum hb hn hg
    _ = ‖Z‖ ^ m * Real.exp ‖Z‖ := by
        rw [tsum_mul_left, Real.exp_eq_exp_ℝ, exp_eq_tsum ℝ]
        simp only [div_eq_inv_mul, smul_eq_mul]

/-- `‖e^Z − 1‖ ≤ ‖Z‖ e^{‖Z‖}`. -/
lemma norm_exp_sub_one_le' (Z : 𝔸) : ‖exp Z - 1‖ ≤ ‖Z‖ * Real.exp ‖Z‖ := by
  simpa using exp_sub_partialSum_le Z 1 le_rfl

/-- Third-order remainder: `‖e^Z − 1 − Z − Z²/2‖ ≤ ‖Z‖³ e^{‖Z‖}`. -/
lemma norm_exp_sub_quadratic_le (Z : 𝔸) :
    ‖exp Z - 1 - Z - (1 / 2 : ℝ) • Z ^ 2‖ ≤ ‖Z‖ ^ 3 * Real.exp ‖Z‖ := by
  have h := exp_sub_partialSum_le Z 3 (by norm_num)
  have e : ∑ k ∈ range 3, (k.factorial : ℝ)⁻¹ • Z ^ k = 1 + Z + (1 / 2 : ℝ) • Z ^ 2 := by
    norm_num [sum_range_succ, Nat.factorial]
  have e2 : exp Z - 1 - Z - (1 / 2 : ℝ) • Z ^ 2 = exp Z - (1 + Z + (1 / 2 : ℝ) • Z ^ 2) := by
    abel
  rw [e2, ← e]; exact h

lemma mem_eball_expSeries (Z : 𝔸) : Z ∈ Metric.eball (0 : 𝔸) (expSeries ℝ 𝔸).radius := by
  rw [expSeries_radius_eq_top]; exact edist_lt_top _ _

/-- `e^{(a+b)L} = e^{aL} e^{bL}`. -/
lemma exp_add_smul (L : 𝔸) (a b : ℝ) : exp ((a + b) • L) = exp (a • L) * exp (b • L) := by
  rw [add_smul]
  exact exp_add_of_commute_of_mem_ball (((Commute.refl L).smul_left a).smul_right b)
    (mem_eball_expSeries _) (mem_eball_expSeries _)

/-- `(e^{τL})^k = e^{kτL}`. -/
lemma exp_smul_pow (L : 𝔸) (τ : ℝ) (k : ℕ) : exp (τ • L) ^ k = exp (((k : ℝ) * τ) • L) := by
  induction k with
  | zero => simp [exp_zero]
  | succ k ih =>
    rw [pow_succ, ih, ← exp_add_smul]; congr 2; push_cast; ring

/-- The bound `‖1‖ + t‖L‖e^{t‖L‖}` for `‖e^{sL}‖`, `|s| ≤ t`. -/
noncomputable def expBound (L : 𝔸) (t : ℝ) : ℝ := ‖(1 : 𝔸)‖ + t * ‖L‖ * Real.exp (t * ‖L‖)

/-- The Lipschitz constant `‖L‖ e^{t‖L‖} · expBound L t` of `s ↦ e^{sL}` on `[-t, t]`. -/
noncomputable def lipBound (L : 𝔸) (t : ℝ) : ℝ := ‖L‖ * Real.exp (t * ‖L‖) * expBound L t

lemma expBound_nonneg (L : 𝔸) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ expBound L t := by
  unfold expBound; positivity

lemma lipBound_nonneg (L : 𝔸) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ lipBound L t := by
  unfold lipBound; have := expBound_nonneg L ht; positivity

lemma norm_exp_smul_le (L : 𝔸) {s t : ℝ} (hs : |s| ≤ t) : ‖exp (s • L)‖ ≤ expBound L t := by
  have h := norm_exp_sub_one_le' (s • L)
  have hn : ‖s • L‖ ≤ t * ‖L‖ := by rw [norm_smul, Real.norm_eq_abs]; gcongr
  have he : Real.exp ‖s • L‖ ≤ Real.exp (t * ‖L‖) := Real.exp_le_exp.mpr hn
  have : ‖s • L‖ * Real.exp ‖s • L‖ ≤ t * ‖L‖ * Real.exp (t * ‖L‖) :=
    mul_le_mul hn he (Real.exp_pos _).le ((norm_nonneg _).trans hn)
  calc ‖exp (s • L)‖ = ‖(exp (s • L) - 1) + 1‖ := by rw [sub_add_cancel]
    _ ≤ ‖exp (s • L) - 1‖ + ‖(1 : 𝔸)‖ := norm_add_le _ _
    _ ≤ expBound L t := by unfold expBound; linarith

/-- Lipschitz bound: `‖e^{aL} − e^{bL}‖ ≤ lipBound L t · |a − b|` for `|a − b| ≤ t`, `|b| ≤ t`. -/
lemma norm_exp_smul_sub_le (L : 𝔸) {a b t : ℝ} (hab : |a - b| ≤ t) (hb : |b| ≤ t) :
    ‖exp (a • L) - exp (b • L)‖ ≤ lipBound L t * |a - b| := by
  have e : exp (a • L) = exp ((a - b) • L) * exp (b • L) := by
    rw [← exp_add_smul, sub_add_cancel]
  have h1 := norm_exp_sub_one_le' ((a - b) • L)
  have hn : ‖(a - b) • L‖ = |a - b| * ‖L‖ := by rw [norm_smul, Real.norm_eq_abs]
  have h2 := norm_exp_smul_le L hb
  rw [e, ← sub_one_mul]
  calc ‖(exp ((a - b) • L) - 1) * exp (b • L)‖
      ≤ ‖exp ((a - b) • L) - 1‖ * ‖exp (b • L)‖ := norm_mul_le _ _
    _ ≤ (|a - b| * ‖L‖ * Real.exp (t * ‖L‖)) * expBound L t := by
        gcongr
        calc ‖exp ((a - b) • L) - 1‖ ≤ ‖(a - b) • L‖ * Real.exp ‖(a - b) • L‖ := h1
          _ ≤ |a - b| * ‖L‖ * Real.exp (t * ‖L‖) := by rw [hn]; gcongr
    _ = lipBound L t * |a - b| := by unfold lipBound; ring

end Exponential

/-! ## Part II. The noncommutative telescope (any normed ring) -/

section Telescope

variable {R : Type*} [NormedRing R]

/-- Noncommutative telescope: `F^n − G^n = ∑_{k<n} F^{n−1−k} (F − G) G^k`. -/
lemma pow_sub_pow_eq_sum (F G : R) (n : ℕ) :
    F ^ n - G ^ n = ∑ k ∈ range n, F ^ (n - 1 - k) * (F - G) * G ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h : ∑ k ∈ range n, F ^ (n + 1 - 1 - k) * (F - G) * G ^ k =
        F * ∑ k ∈ range n, F ^ (n - 1 - k) * (F - G) * G ^ k := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have hk := mem_range.mp hk
      rw [show n + 1 - 1 - k = (n - 1 - k) + 1 by omega, pow_succ', mul_assoc, mul_assoc,
        mul_assoc]
    rw [h, ← ih, show n + 1 - 1 - n = 0 by omega, pow_zero, one_mul, pow_succ' F, pow_succ' G,
      mul_sub, sub_mul]
    abel

/-- First-order telescope bound: `‖F^n − G^n‖ ≤ n C₀ Γ ‖F − G‖`. -/
lemma norm_pow_sub_pow_le (F G : R) {C₀ Γ : ℝ} (n : ℕ) (hF : ∀ j < n, ‖F ^ j‖ ≤ C₀)
    (hG : ∀ j < n, ‖G ^ j‖ ≤ Γ) :
    ‖F ^ n - G ^ n‖ ≤ n * (C₀ * ‖F - G‖ * Γ) := by
  rw [pow_sub_pow_eq_sum]
  calc ‖∑ k ∈ range n, F ^ (n - 1 - k) * (F - G) * G ^ k‖
      ≤ ∑ k ∈ range n, ‖F ^ (n - 1 - k) * (F - G) * G ^ k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ range n, C₀ * ‖F - G‖ * Γ := by
        refine sum_le_sum fun k hk => ?_
        have hk := mem_range.mp hk
        refine (norm_mul₃_le).trans ?_
        have h1 := hF (n - 1 - k) (by omega)
        have h2 := hG k hk
        have h0 : 0 ≤ C₀ := (norm_nonneg _).trans h1
        gcongr
    _ = n * (C₀ * ‖F - G‖ * Γ) := by simp

/-- **Second-order telescope estimate.** If `‖F^j‖ ≤ C₀`, `‖G^j‖ ≤ Γ` for `j < n`,
`‖F − G‖ ≤ ε` and `‖F − G − D‖ ≤ ρ`, then
`‖F^n − G^n − ∑_{k<n} G^{n−1−k} D G^k‖ ≤ n² C₀ Γ² ε² + n Γ² ρ`. -/
theorem norm_pow_sub_pow_sub_sum_le (F G D : R) {C₀ Γ ε ρ : ℝ} (n : ℕ)
    (hF : ∀ j < n, ‖F ^ j‖ ≤ C₀) (hG : ∀ j < n, ‖G ^ j‖ ≤ Γ) (hΓ : 0 ≤ Γ)
    (hε : ‖F - G‖ ≤ ε) (hρ : ‖F - G - D‖ ≤ ρ) :
    ‖F ^ n - G ^ n - ∑ k ∈ range n, G ^ (n - 1 - k) * D * G ^ k‖ ≤
      (n : ℝ) ^ 2 * (C₀ * Γ ^ 2 * ε ^ 2) + n * (Γ ^ 2 * ρ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hC₀ : 0 ≤ C₀ := (norm_nonneg _).trans (hF 0 hn)
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hρ
  have hdec : F ^ n - G ^ n - ∑ k ∈ range n, G ^ (n - 1 - k) * D * G ^ k =
      ∑ k ∈ range n, ((F ^ (n - 1 - k) - G ^ (n - 1 - k)) * (F - G) * G ^ k
        + G ^ (n - 1 - k) * (F - G - D) * G ^ k) := by
    rw [pow_sub_pow_eq_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp only [mul_sub, sub_mul]
    abel
  rw [hdec]
  calc ‖∑ k ∈ range n, ((F ^ (n - 1 - k) - G ^ (n - 1 - k)) * (F - G) * G ^ k
        + G ^ (n - 1 - k) * (F - G - D) * G ^ k)‖
      ≤ ∑ k ∈ range n, ‖(F ^ (n - 1 - k) - G ^ (n - 1 - k)) * (F - G) * G ^ k
        + G ^ (n - 1 - k) * (F - G - D) * G ^ k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ range n, ((n * (C₀ * ε * Γ)) * ε * Γ + Γ * ρ * Γ) := by
        refine sum_le_sum fun k hk => ?_
        have hk := mem_range.mp hk
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (norm_mul₃_le).trans ?_
          have h1 : ‖F ^ (n - 1 - k) - G ^ (n - 1 - k)‖ ≤ (n - 1 - k : ℕ) * (C₀ * ‖F - G‖ * Γ) :=
            norm_pow_sub_pow_le F G (n - 1 - k) (fun j hj => hF j (by omega))
              (fun j hj => hG j (by omega))
          have h1' : ((n - 1 - k : ℕ) : ℝ) * (C₀ * ‖F - G‖ * Γ) ≤ n * (C₀ * ε * Γ) := by
            have hc : ((n - 1 - k : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : n - 1 - k ≤ n)
            gcongr
          have h2 := hG k hk
          gcongr
          exact h1.trans h1'
        · refine (norm_mul₃_le).trans ?_
          have h2 := hG k hk
          have h3 := hG (n - 1 - k) (by omega)
          gcongr
    _ = (n : ℝ) ^ 2 * (C₀ * Γ ^ 2 * ε ^ 2) + n * (Γ ^ 2 * ρ) := by
        simp only [sum_const, card_range, nsmul_eq_mul]; ring

end Telescope


/-! ## Part III. The Duhamel coefficient and its Riemann sum -/

section Duhamel

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- The Duhamel integrand `s ↦ e^{(t−s)L} E e^{sL}`. -/
noncomputable def duhamelIntegrand (L E : 𝔸) (t s : ℝ) : 𝔸 :=
  exp ((t - s) • L) * E * exp (s • L)

/-- The Duhamel coefficient `B = t ∫₀ᵗ e^{(t−s)L} E e^{sL} ds`. -/
noncomputable def duhamelBias (L E : 𝔸) (t : ℝ) : 𝔸 :=
  t • ∫ s in (0 : ℝ)..t, duhamelIntegrand L E t s

lemma continuous_exp_smul (L : 𝔸) : Continuous fun s : ℝ => exp (s • L) :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_exp_smul_const (𝕂 := ℝ) L s).continuousAt

lemma continuous_duhamelIntegrand (L E : 𝔸) (t : ℝ) : Continuous (duhamelIntegrand L E t) := by
  unfold duhamelIntegrand
  exact (((continuous_exp_smul L).comp (continuous_const.sub continuous_id)).mul
    continuous_const).mul (continuous_exp_smul L)

/-- **Riemann sum versus Duhamel coefficient.** With `τ = t/n`,
`‖τ² ∑_{k<n} e^{(n−1−k)τL} E e^{kτL} − n⁻¹ B‖ ≤ 2 Λ Γ ‖E‖ t³ / n²`. -/
theorem norm_riemannSum_sub_duhamelBias_le (L E : 𝔸) {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 0 < n) :
    ‖(t / n) ^ 2 • ∑ k ∈ range n,
        exp ((((n - 1 - k : ℕ) : ℝ) * (t / n)) • L) * E * exp (((k : ℝ) * (t / n)) • L)
      - (n : ℝ)⁻¹ • duhamelBias L E t‖
      ≤ 2 * lipBound L t * expBound L t * ‖E‖ * t ^ 3 / n ^ 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnτ : (n : ℝ) * (t / n) = t := by field_simp
  have hτ0 : 0 < t / n := div_pos ht hnR
  have hτt : t / n ≤ t := div_le_self ht.le hn1
  set τ : ℝ := t / n with hτ
  set g := duhamelIntegrand L E t with hg
  set Λ := lipBound L t with hΛ
  set Γ := expBound L t with hΓ
  have hΓ0 : 0 ≤ Γ := expBound_nonneg L ht.le
  have hΛ0 : 0 ≤ Λ := lipBound_nonneg L ht.le
  set a : ℕ → 𝔸 := fun k =>
    exp ((((n - 1 - k : ℕ) : ℝ) * τ) • L) * E * exp (((k : ℝ) * τ) • L) with ha
  have hgc : Continuous g := continuous_duhamelIntegrand L E t
  have hint : ∀ k < n, IntervalIntegrable g MeasureTheory.volume ((k : ℝ) * τ)
      (((k + 1 : ℕ) : ℝ) * τ) := fun k _ => hgc.intervalIntegrable _ _
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ => (k : ℝ) * τ) hint
  simp only [Nat.cast_zero, zero_mul, hnτ] at hsum
  have hB : (n : ℝ)⁻¹ • duhamelBias L E t =
      τ • ∑ k ∈ range n, ∫ x in ((k : ℝ) * τ)..(((k + 1 : ℕ) : ℝ) * τ), g x := by
    rw [hsum, duhamelBias, smul_smul]; congr 1; rw [hτ]; field_simp
  have hterm : ∀ k ∈ range n, τ • a k - ∫ x in ((k : ℝ) * τ)..(((k + 1 : ℕ) : ℝ) * τ), g x
      = ∫ x in ((k : ℝ) * τ)..(((k + 1 : ℕ) : ℝ) * τ), (a k - g x) := by
    intro k _
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hgc.intervalIntegrable _ _),
      intervalIntegral.integral_const]
    congr 2; push_cast; ring
  have pointwise : ∀ k < n, ∀ s ∈ Set.uIoc ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ),
      ‖a k - g s‖ ≤ 2 * Λ * Γ * ‖E‖ * τ := by
    intro k hk s hs
    have hle : (k : ℝ) * τ ≤ ((k + 1 : ℕ) : ℝ) * τ := by push_cast; nlinarith
    rw [Set.uIoc_of_le hle] at hs
    obtain ⟨hs1, hs2⟩ := hs
    push_cast at hs2
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hk1 : ((k : ℝ) + 1) * τ ≤ t := by
      rw [← hnτ]; gcongr; exact_mod_cast hk
    have hc : ((n - 1 - k : ℕ) : ℝ) * τ = t - ((k : ℝ) + 1) * τ := by
      have : ((n - 1 - k : ℕ) : ℝ) + k + 1 = n := by norm_cast; omega
      rw [← hnτ, ← this]; ring
    have hkτ0 : 0 ≤ (k : ℝ) * τ := by positivity
    -- the four exponential factors
    have hX : ‖exp ((((n - 1 - k : ℕ) : ℝ) * τ) • L) - exp ((t - s) • L)‖ ≤ Λ * τ := by
      have hd : |((n - 1 - k : ℕ) : ℝ) * τ - (t - s)| ≤ τ := by
        rw [hc, abs_le]; constructor <;> nlinarith
      have hb : |t - s| ≤ t := by rw [abs_le]; constructor <;> nlinarith
      calc _ ≤ Λ * |((n - 1 - k : ℕ) : ℝ) * τ - (t - s)| :=
            norm_exp_smul_sub_le L (hd.trans hτt) hb
        _ ≤ Λ * τ := by gcongr
    have hY : ‖exp (((k : ℝ) * τ) • L) - exp (s • L)‖ ≤ Λ * τ := by
      have hd : |(k : ℝ) * τ - s| ≤ τ := by rw [abs_le]; constructor <;> nlinarith
      have hb : |s| ≤ t := by rw [abs_le]; constructor <;> nlinarith
      calc _ ≤ Λ * |(k : ℝ) * τ - s| := norm_exp_smul_sub_le L (hd.trans hτt) hb
        _ ≤ Λ * τ := by gcongr
    have hY0 : ‖exp (((k : ℝ) * τ) • L)‖ ≤ Γ := by
      apply norm_exp_smul_le; rw [abs_of_nonneg hkτ0]; nlinarith
    have hX0 : ‖exp ((t - s) • L)‖ ≤ Γ := by
      apply norm_exp_smul_le; rw [abs_le]; constructor <;> nlinarith
    have hid : a k - g s = (exp ((((n - 1 - k : ℕ) : ℝ) * τ) • L) - exp ((t - s) • L)) * E *
        exp (((k : ℝ) * τ) • L) + exp ((t - s) • L) * E *
        (exp (((k : ℝ) * τ) • L) - exp (s • L)) := by
      simp only [ha, hg, duhamelIntegrand, mul_sub, sub_mul]; abel
    rw [hid]
    calc _ ≤ ‖(exp ((((n - 1 - k : ℕ) : ℝ) * τ) • L) - exp ((t - s) • L)) * E *
          exp (((k : ℝ) * τ) • L)‖ + ‖exp ((t - s) • L) * E *
          (exp (((k : ℝ) * τ) • L) - exp (s • L))‖ := norm_add_le _ _
      _ ≤ (Λ * τ) * ‖E‖ * Γ + Γ * ‖E‖ * (Λ * τ) := by
          gcongr
          · exact norm_mul₃_le.trans (by gcongr)
          · exact norm_mul₃_le.trans (by gcongr)
      _ = 2 * Λ * Γ * ‖E‖ * τ := by ring
  have hbound : ∀ k ∈ range n,
      ‖∫ x in ((k : ℝ) * τ)..(((k + 1 : ℕ) : ℝ) * τ), (a k - g x)‖
        ≤ (2 * Λ * Γ * ‖E‖ * τ) * τ := by
    intro k hk
    have hk := mem_range.mp hk
    have hlen : |((k + 1 : ℕ) : ℝ) * τ - (k : ℝ) * τ| = τ := by
      push_cast; rw [show ((k : ℝ) + 1) * τ - k * τ = τ by ring, abs_of_pos hτ0]
    have key : ∀ s ∈ Set.uIoc ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ),
        ‖a k - g s‖ ≤ 2 * Λ * Γ * ‖E‖ * τ := by
      intro s hs
      exact pointwise k hk s hs
    have := intervalIntegral.norm_integral_le_of_norm_le_const key
    rwa [hlen] at this
  have hmain : τ ^ 2 • ∑ k ∈ range n, a k - (n : ℝ)⁻¹ • duhamelBias L E t
      = τ • ∑ k ∈ range n, ∫ x in ((k : ℝ) * τ)..(((k + 1 : ℕ) : ℝ) * τ), (a k - g x) := by
    rw [hB, ← sum_congr rfl hterm, sum_sub_distrib, ← smul_sum, smul_sub, sq, mul_smul]
  show ‖τ ^ 2 • ∑ k ∈ range n, a k - (n : ℝ)⁻¹ • duhamelBias L E t‖ ≤ _
  rw [hmain, norm_smul, Real.norm_of_nonneg hτ0.le]
  calc τ * ‖∑ k ∈ range n, ∫ x in ((k : ℝ) * τ)..(((k + 1 : ℕ) : ℝ) * τ), (a k - g x)‖
      ≤ τ * ∑ _k ∈ range n, (2 * Λ * Γ * ‖E‖ * τ) * τ := by
        gcongr; exact (norm_sum_le _ _).trans (sum_le_sum hbound)
    _ = 2 * Λ * Γ * ‖E‖ * t ^ 3 / n ^ 2 := by
        simp only [sum_const, card_range, nsmul_eq_mul]; rw [hτ]; field_simp

end Duhamel

/-! ## Part IV. The second-order expansion of Chernoff powers -/

section Expansion

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- The second-order defect `E₂ = M − L²/2` of `F τ = 1 + τL + τ²M + O(τ³)` against `e^{τL}`. -/
noncomputable def secondDefect (L M : 𝔸) : 𝔸 := M - (1 / 2 : ℝ) • L ^ 2

/-- The cubic constant `K + ‖L‖³ e^{t‖L‖}` of `‖F τ − e^{τL} − τ²E₂‖ ≤ K₁ τ³`. -/
noncomputable def cubicConst (L : 𝔸) (K t : ℝ) : ℝ := K + ‖L‖ ^ 3 * Real.exp (t * ‖L‖)

/-- The explicit constant of `chernoff_power_duhamel_expansion`. -/
noncomputable def duhamelConst (L M : 𝔸) (K δ C₀ t : ℝ) : ℝ :=
  C₀ * expBound L t ^ 2 * (‖secondDefect L M‖ + cubicConst L K t * δ) ^ 2 * t ^ 4
    + expBound L t ^ 2 * cubicConst L K t * t ^ 3
    + 2 * lipBound L t * expBound L t * ‖secondDefect L M‖ * t ^ 3

/-- One step: `‖F τ − e^{τL} − τ² E₂‖ ≤ K₁ τ³` for `0 < τ ≤ min δ t`. -/
lemma norm_step_sub_exp_sub_le (F : ℝ → 𝔸) (L M : 𝔸) {K δ t τ : ℝ}
    (hF : ∀ τ, 0 < τ → τ ≤ δ → ‖F τ - (1 + τ • L + τ ^ 2 • M)‖ ≤ K * τ ^ 3)
    (hτ0 : 0 < τ) (hτδ : τ ≤ δ) (hτt : τ ≤ t) :
    ‖F τ - exp (τ • L) - τ ^ 2 • secondDefect L M‖ ≤ cubicConst L K t * τ ^ 3 := by
  have hid : F τ - exp (τ • L) - τ ^ 2 • secondDefect L M =
      (F τ - (1 + τ • L + τ ^ 2 • M)) -
        (exp (τ • L) - 1 - τ • L - (1 / 2 : ℝ) • (τ • L) ^ 2) := by
    rw [smul_pow, secondDefect]; module
  rw [hid]
  have h1 := hF τ hτ0 hτδ
  have h2 := norm_exp_sub_quadratic_le (τ • L)
  have hn : ‖τ • L‖ = τ * ‖L‖ := by rw [norm_smul, Real.norm_of_nonneg hτ0.le]
  rw [hn] at h2
  have h3 : (τ * ‖L‖) ^ 3 * Real.exp (τ * ‖L‖) ≤ τ ^ 3 * (‖L‖ ^ 3 * Real.exp (t * ‖L‖)) := by
    rw [mul_pow, mul_assoc]; gcongr
  calc _ ≤ ‖F τ - (1 + τ • L + τ ^ 2 • M)‖ +
        ‖exp (τ • L) - 1 - τ • L - (1 / 2 : ℝ) • (τ • L) ^ 2‖ := norm_sub_le _ _
    _ ≤ K * τ ^ 3 + τ ^ 3 * (‖L‖ ^ 3 * Real.exp (t * ‖L‖)) := by linarith
    _ = cubicConst L K t * τ ^ 3 := by unfold cubicConst; ring

/-- **Second-order expansion of Chernoff powers (bounded case).**
If `‖F τ − (1 + τL + τ²M)‖ ≤ K τ³` for `0 < τ ≤ δ` and `‖F(t/n)^j‖ ≤ C₀` for `j < n`, then for
every `n ≥ 1` with `t/n ≤ δ`,
`‖F(t/n)^n − e^{tL} − n⁻¹ B‖ ≤ duhamelConst / n²`, `B = t ∫₀ᵗ e^{(t−s)L} E₂ e^{sL} ds`,
`E₂ = M − L²/2`. -/
theorem chernoff_power_duhamel_expansion (F : ℝ → 𝔸) (L M : 𝔸) {K δ C₀ t : ℝ} (ht : 0 < t)
    (hF : ∀ τ, 0 < τ → τ ≤ δ → ‖F τ - (1 + τ • L + τ ^ 2 • M)‖ ≤ K * τ ^ 3)
    {n : ℕ} (hn : 0 < n) (hnδ : t / n ≤ δ) (hstab : ∀ j < n, ‖F (t / n) ^ j‖ ≤ C₀) :
    ‖F (t / n) ^ n - exp (t • L) - (n : ℝ)⁻¹ • duhamelBias L (secondDefect L M) t‖
      ≤ duhamelConst L M K δ C₀ t / n ^ 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnτ : (n : ℝ) * (t / n) = t := by field_simp
  have hτ0 : 0 < t / n := div_pos ht hnR
  have hτt : t / n ≤ t := div_le_self ht.le hn1
  have hδ : 0 < δ := hτ0.trans_le hnδ
  set τ : ℝ := t / n with hτ
  set E := secondDefect L M with hE
  set Γ := expBound L t with hΓ
  set K₁ := cubicConst L K t with hK₁
  have hΓ0 : 0 ≤ Γ := expBound_nonneg L ht.le
  have hK0 : 0 ≤ K := by
    have h := (norm_nonneg _).trans (hF δ hδ le_rfl)
    by_contra hK
    replace hK := not_le.mp hK
    have : K * δ ^ 3 < 0 := mul_neg_of_neg_of_pos hK (by positivity)
    linarith
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁, cubicConst]; positivity
  set G := exp (τ • L) with hG
  have hGpow : ∀ j : ℕ, G ^ j = exp (((j : ℝ) * τ) • L) := fun j => exp_smul_pow L τ j
  have hGb : ∀ j < n, ‖G ^ j‖ ≤ Γ := by
    intro j hj
    rw [hGpow]
    apply norm_exp_smul_le
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [abs_of_nonneg (by positivity), ← hnτ]
    gcongr
  have hρ := norm_step_sub_exp_sub_le F L M hF hτ0 hnδ hτt
  have hε : ‖F τ - G‖ ≤ (‖E‖ + K₁ * δ) * τ ^ 2 := by
    have e : F τ - G = τ ^ 2 • E + (F τ - G - τ ^ 2 • E) := by abel
    rw [e]
    calc _ ≤ ‖τ ^ 2 • E‖ + ‖F τ - G - τ ^ 2 • E‖ := norm_add_le _ _
      _ ≤ τ ^ 2 * ‖E‖ + K₁ * τ ^ 3 := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]; linarith
      _ ≤ (‖E‖ + K₁ * δ) * τ ^ 2 := by
          have : K₁ * τ ^ 3 ≤ K₁ * δ * τ ^ 2 := by
            rw [pow_succ, mul_comm (τ ^ 2) τ, ← mul_assoc, mul_assoc K₁ δ]
            rw [mul_assoc]; gcongr
          nlinarith
  have htel := norm_pow_sub_pow_sub_sum_le (F τ) G (τ ^ 2 • E) n hstab hGb hΓ0 hε hρ
  have hGn : G ^ n = exp (t • L) := by rw [hGpow, hnτ]
  have hS : ∑ k ∈ range n, G ^ (n - 1 - k) * (τ ^ 2 • E) * G ^ k =
      τ ^ 2 • ∑ k ∈ range n,
        exp ((((n - 1 - k : ℕ) : ℝ) * τ) • L) * E * exp (((k : ℝ) * τ) • L) := by
    rw [smul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [hGpow, hGpow, mul_smul_comm, smul_mul_assoc]
  rw [hGn, hS] at htel
  have hR := norm_riemannSum_sub_duhamelBias_le L E ht hn
  rw [← hτ] at hR
  have hdec : F τ ^ n - exp (t • L) - (n : ℝ)⁻¹ • duhamelBias L E t =
      (F τ ^ n - exp (t • L) - τ ^ 2 • ∑ k ∈ range n,
        exp ((((n - 1 - k : ℕ) : ℝ) * τ) • L) * E * exp (((k : ℝ) * τ) • L)) +
      (τ ^ 2 • ∑ k ∈ range n,
        exp ((((n - 1 - k : ℕ) : ℝ) * τ) • L) * E * exp (((k : ℝ) * τ) • L)
        - (n : ℝ)⁻¹ • duhamelBias L E t) := by abel
  rw [hdec]
  refine (norm_add_le _ _).trans ?_
  have hfin : (n : ℝ) ^ 2 * (C₀ * Γ ^ 2 * ((‖E‖ + K₁ * δ) * τ ^ 2) ^ 2) +
      n * (Γ ^ 2 * (K₁ * τ ^ 3)) + 2 * lipBound L t * Γ * ‖E‖ * t ^ 3 / n ^ 2
      = duhamelConst L M K δ C₀ t / n ^ 2 := by
    rw [duhamelConst, ← hE, ← hΓ, ← hK₁, hτ]; field_simp
  rw [← hfin]
  linarith

lemma duhamelConst_nonneg (L M : 𝔸) {K δ C₀ t : ℝ} (hK : 0 ≤ K) (hC₀ : 0 ≤ C₀)
    (ht : 0 ≤ t) : 0 ≤ duhamelConst L M K δ C₀ t := by
  have h1 := expBound_nonneg L ht
  have h2 := lipBound_nonneg L ht
  have h3 : 0 ≤ cubicConst L K t := by unfold cubicConst; positivity
  unfold duhamelConst; positivity

/-- A bound `C/n²` valid for `n ≥ N` extends, with a larger constant, to all `n ≥ 1`. -/
lemma exists_bound_of_bound_ge {V : Type*} [SeminormedAddCommGroup V] (u : ℕ → V) {C : ℝ}
    (hC : 0 ≤ C) (N : ℕ) (h : ∀ n, N ≤ n → 0 < n → ‖u n‖ ≤ C / (n : ℝ) ^ 2) :
    ∃ C', 0 ≤ C' ∧ ∀ n, 0 < n → ‖u n‖ ≤ C' / (n : ℝ) ^ 2 := by
  set D := ∑ m ∈ range N, ‖u m‖ with hDdef
  have hD : 0 ≤ D := sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨C + D * (N : ℝ) ^ 2, by positivity, fun n hn => ?_⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rcases le_or_gt N n with hNn | hnN
  · calc ‖u n‖ ≤ C / (n : ℝ) ^ 2 := h n hNn hn
      _ ≤ (C + D * (N : ℝ) ^ 2) / (n : ℝ) ^ 2 := by
          gcongr; exact le_add_of_nonneg_right (by positivity)
  · have h1 : ‖u n‖ ≤ D :=
      single_le_sum (f := fun m => ‖u m‖) (fun _ _ => norm_nonneg _) (mem_range.mpr hnN)
    have h2 : (n : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by gcongr
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (n : ℝ)),
      mul_le_mul_of_nonneg_left h2 hD]

/-- The Chernoff power `F(t/n)^n`. -/
noncomputable def chernoffPower (F : ℝ → 𝔸) (t : ℝ) (n : ℕ) : 𝔸 := F (t / n) ^ n

/-- **Uniform form of the expansion.** Under uniform stability, there is `C ≥ 0` with
`‖F(t/n)^n − e^{tL} − n⁻¹ B‖ ≤ C / n²` for every `n ≥ 1`. -/
theorem exists_chernoff_power_duhamel_expansion (F : ℝ → 𝔸) (L M : 𝔸) {K δ C₀ t : ℝ}
    (ht : 0 < t) (hδ : 0 < δ)
    (hF : ∀ τ, 0 < τ → τ ≤ δ → ‖F τ - (1 + τ • L + τ ^ 2 • M)‖ ≤ K * τ ^ 3)
    (hstab : ∀ n : ℕ, 0 < n → ∀ j < n, ‖F (t / n) ^ j‖ ≤ C₀) :
    ∃ C, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      ‖chernoffPower F t n - exp (t • L) - (n : ℝ)⁻¹ • duhamelBias L (secondDefect L M) t‖
        ≤ C / (n : ℝ) ^ 2 := by
  have hK0 : 0 ≤ K := by
    have h := (norm_nonneg _).trans (hF δ hδ le_rfl)
    by_contra hK
    replace hK := not_le.mp hK
    have : K * δ ^ 3 < 0 := mul_neg_of_neg_of_pos hK (by positivity)
    linarith
  have hC₀ : 0 ≤ C₀ := (norm_nonneg _).trans (hstab 1 one_pos 0 one_pos)
  refine exists_bound_of_bound_ge _ (duhamelConst_nonneg L M (δ := δ) hK0 hC₀ ht.le)
    ⌈t / δ⌉₊ fun n hNn hn => ?_
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnδ : t / n ≤ δ := by
    have h1 : t / δ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hNn)
    rw [div_le_iff₀ hδ] at h1
    rw [div_le_iff₀ hnR]; linarith
  exact chernoff_power_duhamel_expansion F L M ht hF hn hnδ (hstab n hn)

/-- **Unconditional `α`-collapse for second-order consistent Chernoff functions.**
If the Duhamel coefficient `B` is nonzero, the two-resolution defect ratio of the Chernoff powers
tends to `2` and its `log₂` to `1`. -/
theorem alpha_collapse_of_duhamelBias_ne_zero (F : ℝ → 𝔸) (L M : 𝔸) {K δ C₀ t : ℝ}
    (ht : 0 < t) (hδ : 0 < δ)
    (hF : ∀ τ, 0 < τ → τ ≤ δ → ‖F τ - (1 + τ • L + τ ^ 2 • M)‖ ≤ K * τ ^ 3)
    (hstab : ∀ n : ℕ, 0 < n → ∀ j < n, ‖F (t / n) ^ j‖ ≤ C₀)
    (hB : duhamelBias L (secondDefect L M) t ≠ 0) :
    Tendsto (fun n : ℕ => ‖chernoffPower F t n - chernoffPower F t (2 * n)‖ /
      ‖chernoffPower F t (2 * n) - chernoffPower F t (4 * n)‖) atTop (𝓝 2) ∧
    Tendsto (fun n : ℕ => Real.logb 2 (‖chernoffPower F t n - chernoffPower F t (2 * n)‖ /
      ‖chernoffPower F t (2 * n) - chernoffPower F t (4 * n)‖)) atTop (𝓝 1) := by
  obtain ⟨C, -, hC⟩ := exists_chernoff_power_duhamel_expansion F L M ht hδ hF hstab
  exact ChernoffProductNotes.InverseChernoff.alpha_collapse (chernoffPower F t) (exp (t • L))
    _ hB hC

end Expansion

/-! ## Part V. The commuting case and a noncommuting example -/

section Commuting

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- If `L` and `E` commute, the Duhamel coefficient is `t² e^{tL} E`. -/
theorem duhamelBias_of_commute (L E : 𝔸) (t : ℝ) (h : Commute L E) :
    duhamelBias L E t = t ^ 2 • (exp (t • L) * E) := by
  have hg : ∀ s, duhamelIntegrand L E t s = exp (t • L) * E := by
    intro s
    have hc : Commute E (exp (s • L)) := ((h.symm).smul_right s).exp_right
    rw [duhamelIntegrand, mul_assoc, hc.eq, ← mul_assoc, ← exp_add_smul, sub_add_cancel]
  simp only [duhamelBias, hg, intervalIntegral.integral_const, sub_zero, smul_smul, sq]

/-- In the commuting case `B ≠ 0` as soon as `t ≠ 0` and `E ≠ 0`. -/
theorem duhamelBias_ne_zero_of_commute (L E : 𝔸) {t : ℝ} (ht : t ≠ 0) (h : Commute L E)
    (hE : E ≠ 0) : duhamelBias L E t ≠ 0 := by
  rw [duhamelBias_of_commute L E t h]
  intro h0
  rcases smul_eq_zero.mp h0 with h1 | h1
  · exact ht ((pow_eq_zero_iff two_ne_zero).mp h1)
  · apply hE
    have e : exp ((-t) • L) * (exp (t • L) * E) = E := by
      rw [← mul_assoc, ← exp_add_smul, neg_add_cancel, zero_smul, exp_zero, one_mul]
    rw [← e, h1, mul_zero]

/-- `e^Z = 1 + Z` when `Z² = 0`. -/
lemma exp_eq_one_add_of_sq_eq_zero (Z : 𝔸) (hZ : Z ^ 2 = 0) : exp Z = 1 + Z := by
  rw [exp_eq_tsum ℝ]
  dsimp only
  rw [tsum_eq_sum (s := range 2)]
  · simp [sum_range_succ]
  · intro k hk
    have : 2 ≤ k := by simp at hk; omega
    rw [show k = 2 + (k - 2) by omega, pow_add, hZ, zero_mul, smul_zero]

end Commuting

section Example

/-- The nilpotent operator `(x, y) ↦ (y, 0)` on `ℝ²`. -/
noncomputable def nilpotentShift : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The operator `(x, y) ↦ (0, x)` on `ℝ²`. -/
noncomputable def lowerShift : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)

lemma nilpotentShift_sq : nilpotentShift ^ 2 = 0 := by
  ext <;> simp [nilpotentShift, sq]

lemma exp_smul_nilpotentShift (s : ℝ) :
    exp (s • nilpotentShift) = 1 + s • nilpotentShift :=
  exp_eq_one_add_of_sq_eq_zero _ (by rw [smul_pow, nilpotentShift_sq, smul_zero])

/-- **The commutative formula fails without commutation.** For `L = (x, y) ↦ (y, 0)` and
`E = (x, y) ↦ (0, x)` on `ℝ²` one has `LE ≠ EL` and `B = t ∫₀ᵗ e^{(t−s)L} E e^{sL} ds ≠ t² e^{tL} E`
for every `t ≠ 0`: the first coordinate of `B (1, 0)` is `t³/2`, that of `t² e^{tL} E (1, 0)` is
`t³`. -/
theorem duhamelBias_ne_commutative_formula {t : ℝ} (ht : t ≠ 0) :
    nilpotentShift * lowerShift ≠ lowerShift * nilpotentShift ∧
    duhamelBias nilpotentShift lowerShift t ≠ t ^ 2 • (exp (t • nilpotentShift) * lowerShift) := by
  constructor
  · intro h
    have := congrArg (fun A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => (A ((1 : ℝ), (0 : ℝ))).1) h
    simp [nilpotentShift, lowerShift] at this
  · intro h
    set φ : ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((1 : ℝ), (0 : ℝ))) with hφ
    have hg : ∀ s, φ (duhamelIntegrand nilpotentShift lowerShift t s) = t - s := by
      intro s
      rw [duhamelIntegrand, exp_smul_nilpotentShift, exp_smul_nilpotentShift]
      simp [hφ, nilpotentShift, lowerShift]
    have hL : φ (duhamelBias nilpotentShift lowerShift t) = t ^ 3 / 2 := by
      rw [duhamelBias, map_smul, ← ContinuousLinearMap.intervalIntegral_comp_comm φ
        ((continuous_duhamelIntegrand _ _ t).intervalIntegrable 0 t)]
      simp only [hg, smul_eq_mul]
      rw [intervalIntegral.integral_sub intervalIntegrable_const (continuous_id'.intervalIntegrable _ _),
        intervalIntegral.integral_const, integral_id]
      simp; ring
    have hR : φ (t ^ 2 • (exp (t • nilpotentShift) * lowerShift)) = t ^ 3 := by
      rw [exp_smul_nilpotentShift]
      simp [hφ, nilpotentShift, lowerShift]; ring
    have := congrArg φ h
    rw [hL, hR] at this
    have ht3 : t ^ 3 ≠ 0 := pow_ne_zero 3 ht
    apply ht3; linarith

end Example

end ChernoffProductNotes.InverseChernoffDuhamel
