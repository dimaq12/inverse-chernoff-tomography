import Mathlib
import ChernoffProductNotes.InverseChernoffDuhamelBias
import ChernoffProductNotes.GalkinRemizovRateAndSaturation

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.deprecated false

/-!
# Exact leading term of Chernoff powers for tangency of order `k` (bounded case)

Let `𝔸` be a complete normed `ℝ`-algebra, `L, E ∈ 𝔸`, `k ≥ 1`, and `F : ℝ → 𝔸` with

  `‖F τ − e^{τL} − τ^{k+1} E‖ ≤ K τ^{k+2}`  for `0 < τ ≤ δ`,   `‖F(t/n)^j‖ ≤ C₀` for `j < n`.

Put `B_k = t^k ∫₀ᵗ e^{(t−s)L} E e^{sL} ds` (`exactBias`). This module proves

* `chernoff_power_exact_expansion`: `‖F(t/n)^n − e^{tL} − n^{−k} B_k‖ ≤ C / n^{k+1}` with an
  explicit constant `C` (`exactRateConst`);
* the sharp rate: `n^k ‖F(t/n)^n − e^{tL}‖ → ‖B_k‖`, two-sided bounds when `B_k ≠ 0`, and the
  observed order `log₂ (‖P_n − P_{2n}‖ / ‖P_{2n} − P_{4n}‖) → k` (`chernoff_exact_rate`);
* Richardson extrapolation of order `k`: `(2^k P_{2n} − P_n)/(2^k − 1) = e^{tL} + O(n^{−k−1})`
  (`chernoff_richardson_order_k`);
* nondegeneracy: in the commuting case `B_k = t^{k+1} e^{tL} E`, so `B_k ≠ 0 ↔ E ≠ 0`; in general
  `‖t^{−k−1} B_k − E‖ ≤ c(t) ‖E‖ t`, hence `B_k ≠ 0` for all small `t > 0` whenever `E ≠ 0`
  (`exists_exactBias_ne_zero`). For `k = 1` this removes the hypothesis `B ≠ 0` of the
  `α`-collapse theorem of `InverseChernoffDuhamelBias` for small times
  (`exists_time_alpha_collapse_order_one`).

The proof reuses the telescope and Riemann-sum estimates of `InverseChernoffDuhamelBias`.
-/

open Filter Topology Finset NormedSpace
open ChernoffProductNotes.InverseChernoffDuhamel

namespace ChernoffProductNotes.ChernoffExactRate

/-! ## Part A. Sequences with an expansion `P n = S + n^{−k} B + O(n^{−k−1})` -/

section Abstract

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A bound `C / n^p` valid for `n ≥ N` extends, with a larger constant, to all `n ≥ 1`. -/
lemma exists_bound_pow_of_bound_ge (u : ℕ → V) {C : ℝ} (hC : 0 ≤ C) (p N : ℕ)
    (h : ∀ n, N ≤ n → 0 < n → ‖u n‖ ≤ C / (n : ℝ) ^ p) :
    ∃ C', 0 ≤ C' ∧ ∀ n, 0 < n → ‖u n‖ ≤ C' / (n : ℝ) ^ p := by
  set D := ∑ m ∈ range N, ‖u m‖ with hDdef
  have hD : 0 ≤ D := sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨C + D * (N : ℝ) ^ p, by positivity, fun n hn => ?_⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rcases le_or_gt N n with hNn | hnN
  · calc ‖u n‖ ≤ C / (n : ℝ) ^ p := h n hNn hn
      _ ≤ (C + D * (N : ℝ) ^ p) / (n : ℝ) ^ p := by
          gcongr; exact le_add_of_nonneg_right (by positivity)
  · have h1 : ‖u n‖ ≤ D :=
      single_le_sum (f := fun m => ‖u m‖) (fun _ _ => norm_nonneg _) (mem_range.mpr hnN)
    have h2 : (n : ℝ) ^ p ≤ (N : ℝ) ^ p := by gcongr
    have hp : 0 < (n : ℝ) ^ p := by positivity
    rw [le_div_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_right h1 hp.le, mul_le_mul_of_nonneg_left h2 hD]

/-- If `‖P n − S − n^{−k} B‖ ≤ C / n^{k+1}`, then `n^k (P n − S) → B`. -/
theorem tendsto_rescaled_of_expansion (P : ℕ → V) (S B : V) (k : ℕ) {C : ℝ}
    (hexp : ∀ n : ℕ, 0 < n → ‖P n - S - ((n : ℝ) ^ k)⁻¹ • B‖ ≤ C / (n : ℝ) ^ (k + 1)) :
    Tendsto (fun n : ℕ => ((n : ℝ) ^ k) • (P n - S)) atTop (𝓝 B) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat C)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpk : (0 : ℝ) < (n : ℝ) ^ k := by positivity
  have hid : ((n : ℝ) ^ k) • (P n - S) - B =
      ((n : ℝ) ^ k) • (P n - S - ((n : ℝ) ^ k)⁻¹ • B) := by
    rw [smul_sub ((n : ℝ) ^ k) (P n - S), smul_smul, mul_inv_cancel₀ hpk.ne', one_smul]
  rw [hid, norm_smul, Real.norm_of_nonneg hpk.le]
  calc (n : ℝ) ^ k * ‖P n - S - ((n : ℝ) ^ k)⁻¹ • B‖
      ≤ (n : ℝ) ^ k * (C / (n : ℝ) ^ (k + 1)) :=
        mul_le_mul_of_nonneg_left (hexp n hn) hpk.le
    _ = C / n := by rw [pow_succ]; field_simp

/-- Norm form: `n^k ‖P n − S‖ → ‖B‖`. -/
theorem tendsto_norm_rescaled_of_expansion (P : ℕ → V) (S B : V) (k : ℕ) {C : ℝ}
    (hexp : ∀ n : ℕ, 0 < n → ‖P n - S - ((n : ℝ) ^ k)⁻¹ • B‖ ≤ C / (n : ℝ) ^ (k + 1)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ k * ‖P n - S‖) atTop (𝓝 ‖B‖) := by
  refine (tendsto_rescaled_of_expansion P S B k hexp).norm.congr fun n => ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]

/-- If `n^k ‖x n‖ → β ≠ 0`, then `‖x n‖ / ‖x (2n)‖ → 2^k`. -/
lemma tendsto_ratio_of_tendsto_rescaled (x : ℕ → V) (k : ℕ) {β : ℝ} (hβ : β ≠ 0)
    (h : Tendsto (fun n : ℕ => (n : ℝ) ^ k * ‖x n‖) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => ‖x n‖ / ‖x (2 * n)‖) atTop (𝓝 (2 ^ k)) := by
  have h2 : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ) ^ k * ‖x (2 * n)‖) atTop (𝓝 β) :=
    h.comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
  have hr : Tendsto (fun n : ℕ => (2 : ℝ) ^ k * (((n : ℝ) ^ k * ‖x n‖) /
      (((2 * n : ℕ) : ℝ) ^ k * ‖x (2 * n)‖))) atTop (𝓝 ((2 : ℝ) ^ k * (β / β))) :=
    (h.div h2 hβ).const_mul _
  rw [div_self hβ, mul_one] at hr
  refine hr.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  push_cast
  rcases eq_or_ne ‖x (2 * n)‖ 0 with hz | hz
  · rw [hz]; simp
  · rw [mul_pow]; field_simp

/-- `log₂` of a sequence tending to `2^k` tends to `k`. -/
lemma tendsto_logb_two_of_tendsto (f : ℕ → ℝ) (k : ℕ) (h : Tendsto f atTop (𝓝 (2 ^ k))) :
    Tendsto (fun n => Real.logb 2 (f n)) atTop (𝓝 k) := by
  have hlog := (h.log (by positivity : (2 : ℝ) ^ k ≠ 0)).div_const (Real.log 2)
  rw [Real.log_pow, mul_div_assoc, div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne',
    mul_one] at hlog
  exact hlog.congr fun n => by simp [Real.logb]

lemma one_ne_inv_two_pow {k : ℕ} (hk : 1 ≤ k) : (1 : ℝ) ≠ ((2 : ℝ) ^ k)⁻¹ := by
  intro h
  have h1 : (2 : ℝ) ^ k = 1 := by rw [← inv_inv ((2 : ℝ) ^ k), ← h, inv_one]
  have h2 : (2 : ℝ) ≤ 2 ^ k := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  linarith

/-- **Exact rate of a sequence with a nondegenerate leading term.** If
`‖P n − S − n^{−k} B‖ ≤ C / n^{k+1}` for `n ≥ 1`, `k ≥ 1`, and `B ≠ 0`, then
`n^k ‖P n − S‖ → ‖B‖`, eventually `‖B‖/(2n^k) ≤ ‖P n − S‖ ≤ 2‖B‖/n^k`, and the two-resolution
defect ratio tends to `2^k`, its `log₂` to `k`. -/
theorem exact_rate_of_expansion (P : ℕ → V) (S B : V) {k : ℕ} (hk : 1 ≤ k) (hB : B ≠ 0)
    {C : ℝ}
    (hexp : ∀ n : ℕ, 0 < n → ‖P n - S - ((n : ℝ) ^ k)⁻¹ • B‖ ≤ C / (n : ℝ) ^ (k + 1)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ k * ‖P n - S‖) atTop (𝓝 ‖B‖) ∧
    (∀ᶠ n : ℕ in atTop,
      ‖B‖ / 2 / (n : ℝ) ^ k ≤ ‖P n - S‖ ∧ ‖P n - S‖ ≤ 2 * ‖B‖ / (n : ℝ) ^ k) ∧
    Tendsto (fun n : ℕ => ‖P n - P (2 * n)‖ / ‖P (2 * n) - P (4 * n)‖) atTop (𝓝 (2 ^ k)) ∧
    Tendsto (fun n : ℕ => Real.logb 2 (‖P n - P (2 * n)‖ / ‖P (2 * n) - P (4 * n)‖))
      atTop (𝓝 k) := by
  have hnorm := tendsto_norm_rescaled_of_expansion P S B k hexp
  have hBpos : 0 < ‖B‖ := norm_pos_iff.mpr hB
  -- two-sided bounds
  have htwo : ∀ᶠ n : ℕ in atTop,
      ‖B‖ / 2 / (n : ℝ) ^ k ≤ ‖P n - S‖ ∧ ‖P n - S‖ ≤ 2 * ‖B‖ / (n : ℝ) ^ k := by
    have hmem : Set.Ioo (‖B‖ / 2) (2 * ‖B‖) ∈ 𝓝 ‖B‖ := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [hnorm.eventually hmem, eventually_gt_atTop 0] with n h1 hn
    have hp : (0 : ℝ) < (n : ℝ) ^ k := by positivity
    obtain ⟨ha, hb⟩ := h1
    refine ⟨?_, ?_⟩
    · rw [div_le_iff₀ hp]; linarith
    · rw [le_div_iff₀ hp]; linarith
  -- two-resolution defect
  have hc := tendsto_rescaled_of_expansion P S B k hexp
  have hc2 : Tendsto (fun n : ℕ => (((2 * n : ℕ) : ℝ) ^ k) • (P (2 * n) - S)) atTop (𝓝 B) :=
    hc.comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
  have hd := hc.sub (hc2.const_smul ((2 : ℝ) ^ k)⁻¹)
  have hd' : Tendsto (fun n : ℕ => (n : ℝ) ^ k * ‖P n - P (2 * n)‖) atTop
      (𝓝 ‖B - ((2 : ℝ) ^ k)⁻¹ • B‖) := by
    refine hd.norm.congr fun n => ?_
    have e : ((n : ℝ) ^ k) • (P n - S) - ((2 : ℝ) ^ k)⁻¹ • ((((2 * n : ℕ) : ℝ) ^ k) •
        (P (2 * n) - S)) = ((n : ℝ) ^ k) • (P n - P (2 * n)) := by
      push_cast
      rw [smul_smul, mul_pow, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul, ← smul_sub,
        sub_sub_sub_cancel_right]
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hβ : ‖B - ((2 : ℝ) ^ k)⁻¹ • B‖ ≠ 0 := by
    rw [norm_ne_zero_iff, show B - ((2 : ℝ) ^ k)⁻¹ • B = (1 - ((2 : ℝ) ^ k)⁻¹) • B by
      rw [sub_smul, one_smul]]
    exact smul_ne_zero (sub_ne_zero.mpr (one_ne_inv_two_pow hk)) hB
  have hratio : Tendsto (fun n : ℕ => ‖P n - P (2 * n)‖ / ‖P (2 * n) - P (4 * n)‖) atTop
      (𝓝 (2 ^ k)) := by
    refine (tendsto_ratio_of_tendsto_rescaled (fun n => P n - P (2 * n)) k hβ hd').congr
      fun n => ?_
    simp only [show 2 * (2 * n) = 4 * n by ring]
  exact ⟨hnorm, htwo, hratio, tendsto_logb_two_of_tendsto _ k hratio⟩

end Abstract

/-! ## Part B. The expansion of order `k` -/

section Expansion

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- The Duhamel integral `∫₀ᵗ e^{(t−s)L} E e^{sL} ds`. -/
noncomputable def duhamelIntegral (L E : 𝔸) (t : ℝ) : 𝔸 :=
  ∫ s in (0 : ℝ)..t, duhamelIntegrand L E t s

/-- The leading coefficient of order `k`: `B_k = t^k ∫₀ᵗ e^{(t−s)L} E e^{sL} ds`. -/
noncomputable def exactBias (k : ℕ) (L E : 𝔸) (t : ℝ) : 𝔸 :=
  t ^ k • duhamelIntegral L E t

/-- For `k = 1` the coefficient is the Duhamel coefficient of `InverseChernoffDuhamelBias`. -/
lemma exactBias_one (L E : 𝔸) (t : ℝ) : exactBias 1 L E t = duhamelBias L E t := by
  simp [exactBias, duhamelBias, duhamelIntegral]

/-- The explicit constant of `chernoff_power_exact_expansion`. -/
noncomputable def exactRateConst (k : ℕ) (L E : 𝔸) (K δ C₀ t : ℝ) : ℝ :=
  C₀ * expBound L t ^ 2 * (‖E‖ + K * δ) ^ 2 * t ^ (2 * k + 2)
    + expBound L t ^ 2 * K * t ^ (k + 2)
    + 2 * lipBound L t * expBound L t * ‖E‖ * t ^ (k + 2)

lemma exactRateConst_nonneg (k : ℕ) (L E : 𝔸) {K δ C₀ t : ℝ} (hK : 0 ≤ K)
    (hC₀ : 0 ≤ C₀) (ht : 0 ≤ t) : 0 ≤ exactRateConst k L E K δ C₀ t := by
  have h1 := expBound_nonneg L ht
  have h2 := lipBound_nonneg L ht
  unfold exactRateConst; positivity

/-- **Expansion of Chernoff powers for tangency of order `k` (bounded case).**
If `k ≥ 1`, `‖F τ − e^{τL} − τ^{k+1} E‖ ≤ K τ^{k+2}` for `0 < τ ≤ δ` and `‖F(t/n)^j‖ ≤ C₀` for
`j < n`, then for every `n ≥ 1` with `t/n ≤ δ`,
`‖F(t/n)^n − e^{tL} − n^{−k} B_k‖ ≤ exactRateConst / n^{k+1}`. -/
theorem chernoff_power_exact_expansion (F : ℝ → 𝔸) (L E : 𝔸) {k : ℕ} (hk : 1 ≤ k)
    {K δ C₀ t : ℝ} (ht : 0 < t)
    (hF : ∀ τ, 0 < τ → τ ≤ δ → ‖F τ - exp (τ • L) - τ ^ (k + 1) • E‖ ≤ K * τ ^ (k + 2))
    {n : ℕ} (hn : 0 < n) (hnδ : t / n ≤ δ) (hstab : ∀ j < n, ‖F (t / n) ^ j‖ ≤ C₀) :
    ‖F (t / n) ^ n - exp (t • L) - ((n : ℝ) ^ k)⁻¹ • exactBias k L E t‖
      ≤ exactRateConst k L E K δ C₀ t / (n : ℝ) ^ (k + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnτ : (n : ℝ) * (t / n) = t := by field_simp
  have hτ0 : 0 < t / n := div_pos ht hnR
  have hδ : 0 < δ := hτ0.trans_le hnδ
  have hC₀ : 0 ≤ C₀ := (norm_nonneg _).trans (hstab 0 hn)
  set τ : ℝ := t / n with hτ
  set Γ := expBound L t with hΓ
  set Λ := lipBound L t with hΛ
  have hΓ0 : 0 ≤ Γ := expBound_nonneg L ht.le
  have hΛ0 : 0 ≤ Λ := lipBound_nonneg L ht.le
  have hK0 : 0 ≤ K := by
    have h := (norm_nonneg _).trans (hF δ hδ le_rfl)
    by_contra hK
    have : K * δ ^ (m + 1 + 2) < 0 := mul_neg_of_neg_of_pos (not_le.mp hK) (by positivity)
    linarith
  set G := exp (τ • L) with hG
  have hGpow : ∀ j : ℕ, G ^ j = exp (((j : ℝ) * τ) • L) := fun j => exp_smul_pow L τ j
  have hGb : ∀ j < n, ‖G ^ j‖ ≤ Γ := by
    intro j hj
    rw [hGpow]
    apply norm_exp_smul_le
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [abs_of_nonneg (by positivity), ← hnτ]
    gcongr
  have hρ := hF τ hτ0 hnδ
  have hε : ‖F τ - G‖ ≤ (‖E‖ + K * δ) * τ ^ (m + 1 + 1) := by
    have e : F τ - G = τ ^ (m + 1 + 1) • E + (F τ - G - τ ^ (m + 1 + 1) • E) := by abel
    rw [e]
    have h1 : ‖τ ^ (m + 1 + 1) • E‖ = τ ^ (m + 1 + 1) * ‖E‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h2 : K * τ ^ (m + 1 + 2) ≤ K * δ * τ ^ (m + 1 + 1) := by
      calc K * τ ^ (m + 1 + 2) = K * τ * τ ^ (m + 1 + 1) := by ring
        _ ≤ K * δ * τ ^ (m + 1 + 1) := by gcongr
    calc ‖τ ^ (m + 1 + 1) • E + (F τ - G - τ ^ (m + 1 + 1) • E)‖
        ≤ ‖τ ^ (m + 1 + 1) • E‖ + ‖F τ - G - τ ^ (m + 1 + 1) • E‖ := norm_add_le _ _
      _ ≤ τ ^ (m + 1 + 1) * ‖E‖ + K * δ * τ ^ (m + 1 + 1) := by rw [h1]; linarith
      _ = (‖E‖ + K * δ) * τ ^ (m + 1 + 1) := by ring
  have htel := norm_pow_sub_pow_sub_sum_le (F τ) G (τ ^ (m + 1 + 1) • E) n hstab hGb hΓ0 hε hρ
  have hGn : G ^ n = exp (t • L) := by rw [hGpow, hnτ]
  set S : 𝔸 := ∑ j ∈ range n,
    exp ((((n - 1 - j : ℕ) : ℝ) * τ) • L) * E * exp (((j : ℝ) * τ) • L) with hSdef
  have hS : ∑ j ∈ range n, G ^ (n - 1 - j) * (τ ^ (m + 1 + 1) • E) * G ^ j =
      τ ^ (m + 1 + 1) • S := by
    rw [hSdef, smul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [hGpow, hGpow, mul_smul_comm, smul_mul_assoc]
  rw [hGn, hS] at htel
  have hR := norm_riemannSum_sub_duhamelBias_le L E ht hn
  rw [← hτ, ← hSdef] at hR
  -- rescaling the Riemann-sum estimate by `τ^m`
  have hid : τ ^ (m + 1 + 1) • S - ((n : ℝ) ^ (m + 1))⁻¹ • exactBias (m + 1) L E t =
      τ ^ m • (τ ^ 2 • S - (n : ℝ)⁻¹ • duhamelBias L E t) := by
    have hc1 : τ ^ m * τ ^ 2 = τ ^ (m + 1 + 1) := by ring
    have hc2 : τ ^ m * (n : ℝ)⁻¹ * t = ((n : ℝ) ^ (m + 1))⁻¹ * t ^ (m + 1) := by
      rw [hτ, div_pow]; field_simp; ring
    rw [exactBias, duhamelBias, ← duhamelIntegral, smul_sub, smul_smul, smul_smul, smul_smul,
      smul_smul, hc1, hc2]
  have hR' : ‖τ ^ (m + 1 + 1) • S - ((n : ℝ) ^ (m + 1))⁻¹ • exactBias (m + 1) L E t‖
      ≤ 2 * Λ * Γ * ‖E‖ * t ^ (m + 1 + 2) / (n : ℝ) ^ (m + 1 + 1) := by
    rw [hid, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc τ ^ m * ‖τ ^ 2 • S - (n : ℝ)⁻¹ • duhamelBias L E t‖
        ≤ τ ^ m * (2 * Λ * Γ * ‖E‖ * t ^ 3 / n ^ 2) :=
          mul_le_mul_of_nonneg_left hR (by positivity)
      _ = 2 * Λ * Γ * ‖E‖ * t ^ (m + 1 + 2) / (n : ℝ) ^ (m + 1 + 1) := by
          rw [hτ, div_pow]; field_simp; ring
  have hdec : F τ ^ n - exp (t • L) - ((n : ℝ) ^ (m + 1))⁻¹ • exactBias (m + 1) L E t =
      (F τ ^ n - exp (t • L) - τ ^ (m + 1 + 1) • S) +
      (τ ^ (m + 1 + 1) • S - ((n : ℝ) ^ (m + 1))⁻¹ • exactBias (m + 1) L E t) := by abel
  rw [hdec]
  refine (norm_add_le _ _).trans ?_
  set X : ℝ := C₀ * Γ ^ 2 * (‖E‖ + K * δ) ^ 2 * t ^ (2 * (m + 1) + 2) with hX
  have hX0 : 0 ≤ X := by positivity
  have e1 : (n : ℝ) ^ 2 * (C₀ * Γ ^ 2 * ((‖E‖ + K * δ) * τ ^ (m + 1 + 1)) ^ 2)
      = X / (n : ℝ) ^ (2 * m + 2) := by
    rw [hX, hτ, div_pow]; field_simp; ring
  have e1' : X / (n : ℝ) ^ (2 * m + 2) ≤ X / (n : ℝ) ^ (m + 1 + 1) :=
    div_le_div_of_nonneg_left hX0 (by positivity) (pow_le_pow_right₀ hn1 (by omega))
  have e2 : (n : ℝ) * (Γ ^ 2 * (K * τ ^ (m + 1 + 2)))
      = Γ ^ 2 * K * t ^ (m + 1 + 2) / (n : ℝ) ^ (m + 1 + 1) := by
    rw [hτ, div_pow]; field_simp; ring
  have hfin : exactRateConst (m + 1) L E K δ C₀ t / (n : ℝ) ^ (m + 1 + 1) =
      X / (n : ℝ) ^ (m + 1 + 1) + Γ ^ 2 * K * t ^ (m + 1 + 2) / (n : ℝ) ^ (m + 1 + 1)
        + 2 * Λ * Γ * ‖E‖ * t ^ (m + 1 + 2) / (n : ℝ) ^ (m + 1 + 1) := by
    rw [exactRateConst, ← hΓ, ← hΛ, hX]; ring
  rw [hfin]
  linarith

/-- The Chernoff power `F(t/n)^n` (same as `InverseChernoffDuhamel.chernoffPower`). -/
lemma chernoffPower_def (F : ℝ → 𝔸) (t : ℝ) (n : ℕ) : chernoffPower F t n = F (t / n) ^ n := rfl

/-- **Uniform form of the order-`k` expansion.** Under uniform stability there is `C ≥ 0` with
`‖F(t/n)^n − e^{tL} − n^{−k} B_k‖ ≤ C / n^{k+1}` for every `n ≥ 1`. -/
theorem exists_chernoff_power_exact_expansion (F : ℝ → 𝔸) (L E : 𝔸) {k : ℕ} (hk : 1 ≤ k)
    {K δ C₀ t : ℝ} (ht : 0 < t) (hδ : 0 < δ)
    (hF : ∀ τ, 0 < τ → τ ≤ δ → ‖F τ - exp (τ • L) - τ ^ (k + 1) • E‖ ≤ K * τ ^ (k + 2))
    (hstab : ∀ n : ℕ, 0 < n → ∀ j < n, ‖F (t / n) ^ j‖ ≤ C₀) :
    ∃ C, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      ‖chernoffPower F t n - exp (t • L) - ((n : ℝ) ^ k)⁻¹ • exactBias k L E t‖
        ≤ C / (n : ℝ) ^ (k + 1) := by
  have hK0 : 0 ≤ K := by
    have h := (norm_nonneg _).trans (hF δ hδ le_rfl)
    by_contra hK
    have : K * δ ^ (k + 2) < 0 := mul_neg_of_neg_of_pos (not_le.mp hK) (by positivity)
    linarith
  have hC₀ : 0 ≤ C₀ := (norm_nonneg _).trans (hstab 1 one_pos 0 one_pos)
  refine exists_bound_pow_of_bound_ge _ (exactRateConst_nonneg k L E (δ := δ) hK0 hC₀ ht.le)
    (k + 1) ⌈t / δ⌉₊ fun n hNn hn => ?_
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnδ : t / n ≤ δ := by
    have h1 : t / δ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hNn)
    rw [div_le_iff₀ hδ] at h1
    rw [div_le_iff₀ hnR]; linarith
  exact chernoff_power_exact_expansion F L E hk ht hF hn hnδ (hstab n hn)

/-- **Sharp rate `n^{−k}`.** Under the hypotheses of the uniform expansion,
`n^k (F(t/n)^n − e^{tL}) → B_k`; if `B_k ≠ 0` then `n^k ‖F(t/n)^n − e^{tL}‖ → ‖B_k‖ > 0`,
the error is eventually between `‖B_k‖/(2n^k)` and `2‖B_k‖/n^k`, and the two-resolution
defect ratio tends to `2^k` (observed order `log₂ → k`). -/
theorem chernoff_exact_rate (F : ℝ → 𝔸) (L E : 𝔸) {k : ℕ} (hk : 1 ≤ k)
    {K δ C₀ t : ℝ} (ht : 0 < t) (hδ : 0 < δ)
    (hF : ∀ τ, 0 < τ → τ ≤ δ → ‖F τ - exp (τ • L) - τ ^ (k + 1) • E‖ ≤ K * τ ^ (k + 2))
    (hstab : ∀ n : ℕ, 0 < n → ∀ j < n, ‖F (t / n) ^ j‖ ≤ C₀)
    (hB : exactBias k L E t ≠ 0) :
    Tendsto (fun n : ℕ => ((n : ℝ) ^ k) • (chernoffPower F t n - exp (t • L))) atTop
      (𝓝 (exactBias k L E t)) ∧
    Tendsto (fun n : ℕ => (n : ℝ) ^ k * ‖chernoffPower F t n - exp (t • L)‖) atTop
      (𝓝 ‖exactBias k L E t‖) ∧
    (∀ᶠ n : ℕ in atTop,
      ‖exactBias k L E t‖ / 2 / (n : ℝ) ^ k ≤ ‖chernoffPower F t n - exp (t • L)‖ ∧
      ‖chernoffPower F t n - exp (t • L)‖ ≤ 2 * ‖exactBias k L E t‖ / (n : ℝ) ^ k) ∧
    Tendsto (fun n : ℕ => ‖chernoffPower F t n - chernoffPower F t (2 * n)‖ /
      ‖chernoffPower F t (2 * n) - chernoffPower F t (4 * n)‖) atTop (𝓝 (2 ^ k)) ∧
    Tendsto (fun n : ℕ => Real.logb 2 (‖chernoffPower F t n - chernoffPower F t (2 * n)‖ /
      ‖chernoffPower F t (2 * n) - chernoffPower F t (4 * n)‖)) atTop (𝓝 k) := by
  obtain ⟨C, -, hC⟩ := exists_chernoff_power_exact_expansion F L E hk ht hδ hF hstab
  exact ⟨tendsto_rescaled_of_expansion _ _ _ k hC,
    exact_rate_of_expansion (chernoffPower F t) (exp (t • L)) _ hk hB hC⟩

/-- **Richardson extrapolation of order `k`.** If `t ≤ δ` (so that every step `t/n` lies in the
consistency range), then `(2^k P_{2n} − P_n)/(2^k − 1)` approximates `e^{tL}` to order
`n^{−k−1}` with the explicit constant `3 C / (2(2^k − 1))`, `C = exactRateConst`. -/
theorem chernoff_richardson_order_k (F : ℝ → 𝔸) (L E : 𝔸) {k : ℕ} (hk : 1 ≤ k)
    {K δ C₀ t : ℝ} (ht : 0 < t) (htδ : t ≤ δ)
    (hF : ∀ τ, 0 < τ → τ ≤ δ → ‖F τ - exp (τ • L) - τ ^ (k + 1) • E‖ ≤ K * τ ^ (k + 2))
    (hstab : ∀ n : ℕ, 0 < n → ∀ j < n, ‖F (t / n) ^ j‖ ≤ C₀) (n : ℕ) (hn : 1 ≤ n) :
    ‖((2 : ℝ) ^ k / ((2 : ℝ) ^ k - 1)) • chernoffPower F t (2 * n)
        - (1 / ((2 : ℝ) ^ k - 1)) • chernoffPower F t n - exp (t • L)‖
      ≤ 3 * exactRateConst k L E K δ C₀ t / (2 * ((2 : ℝ) ^ k - 1)) / (n : ℝ) ^ (k + 1) := by
  refine ChernoffProductNotes.GalkinRemizov.banach_richardson_order_upgrade (chernoffPower F t)
    (exp (t • L)) (exactBias k L E t) _ k hk (fun m hm => ?_) n hn
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact chernoff_power_exact_expansion F L E hk ht hF (by omega)
    ((div_le_self ht.le hmR).trans htδ) (hstab m (by omega))

/-- **Richardson extrapolation of order `k`, uniform form** (no restriction `t ≤ δ`). -/
theorem exists_chernoff_richardson_order_k (F : ℝ → 𝔸) (L E : 𝔸) {k : ℕ} (hk : 1 ≤ k)
    {K δ C₀ t : ℝ} (ht : 0 < t) (hδ : 0 < δ)
    (hF : ∀ τ, 0 < τ → τ ≤ δ → ‖F τ - exp (τ • L) - τ ^ (k + 1) • E‖ ≤ K * τ ^ (k + 2))
    (hstab : ∀ n : ℕ, 0 < n → ∀ j < n, ‖F (t / n) ^ j‖ ≤ C₀) :
    ∃ C, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖((2 : ℝ) ^ k / ((2 : ℝ) ^ k - 1)) • chernoffPower F t (2 * n)
        - (1 / ((2 : ℝ) ^ k - 1)) • chernoffPower F t n - exp (t • L)‖ ≤ C / (n : ℝ) ^ (k + 1) := by
  obtain ⟨C, hC0, hC⟩ := exists_chernoff_power_exact_expansion F L E hk ht hδ hF hstab
  have h2k : (1 : ℝ) < 2 ^ k := one_lt_pow₀ (by norm_num) (by omega)
  refine ⟨3 * C / (2 * ((2 : ℝ) ^ k - 1)), by have : (0 : ℝ) < 2 ^ k - 1 := by linarith
                                              positivity, fun n hn => ?_⟩
  exact ChernoffProductNotes.GalkinRemizov.banach_richardson_order_upgrade (chernoffPower F t)
    (exp (t • L)) (exactBias k L E t) C k hk (fun m hm => hC m (by omega)) n hn

end Expansion

/-! ## Part C. Nondegeneracy of the leading coefficient -/

section Nondegeneracy

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- In the commuting case the Duhamel integral is `t e^{tL} E`. -/
theorem duhamelIntegral_of_commute (L E : 𝔸) (t : ℝ) (h : Commute L E) :
    duhamelIntegral L E t = t • (exp (t • L) * E) := by
  have hg : ∀ s, duhamelIntegrand L E t s = exp (t • L) * E := by
    intro s
    have hc : Commute E (exp (s • L)) := ((h.symm).smul_right s).exp_right
    rw [duhamelIntegrand, mul_assoc, hc.eq, ← mul_assoc, ← exp_add_smul, sub_add_cancel]
  simp only [duhamelIntegral, hg, intervalIntegral.integral_const, sub_zero]

/-- In the commuting case `B_k = t^{k+1} e^{tL} E`. -/
theorem exactBias_of_commute (k : ℕ) (L E : 𝔸) (t : ℝ) (h : Commute L E) :
    exactBias k L E t = t ^ (k + 1) • (exp (t • L) * E) := by
  rw [exactBias, duhamelIntegral_of_commute L E t h, smul_smul, pow_succ]

/-- In the commuting case, for `t ≠ 0`: `B_k ≠ 0 ↔ E ≠ 0`. -/
theorem exactBias_ne_zero_iff_of_commute (k : ℕ) (L E : 𝔸) {t : ℝ} (ht : t ≠ 0)
    (h : Commute L E) : exactBias k L E t ≠ 0 ↔ E ≠ 0 := by
  rw [exactBias_of_commute k L E t h]
  constructor
  · intro hB hE; apply hB; rw [hE, mul_zero, smul_zero]
  · intro hE h0
    rcases smul_eq_zero.mp h0 with h1 | h1
    · exact ht (pow_eq_zero_iff (Nat.succ_ne_zero k) |>.mp h1)
    · apply hE
      have e : exp ((-t) • L) * (exp (t • L) * E) = E := by
        rw [← mul_assoc, ← exp_add_smul, neg_add_cancel, zero_smul, exp_zero, one_mul]
      rw [← e, h1, mul_zero]

/-- **Small-time estimate of the Duhamel integral.** For `t ≥ 0`,
`‖∫₀ᵗ e^{(t−s)L} E e^{sL} ds − t E‖ ≤ (Γ + 1) Λ ‖E‖ t²` with `Γ = expBound L t`,
`Λ = lipBound L t`. -/
theorem norm_duhamelIntegral_sub_smul_le (L E : 𝔸) {t : ℝ} (ht : 0 ≤ t) :
    ‖duhamelIntegral L E t - t • E‖
      ≤ (expBound L t + 1) * lipBound L t * ‖E‖ * t ^ 2 := by
  have hΛ0 := lipBound_nonneg L ht
  have hpt : ∀ s ∈ Set.uIoc 0 t, ‖duhamelIntegrand L E t s - E‖ ≤
      (expBound L t + 1) * lipBound L t * ‖E‖ * t := by
    intro s hs
    rw [Set.uIoc_of_le ht] at hs
    obtain ⟨hs1, hs2⟩ := hs
    have h0 : |(0 : ℝ)| ≤ t := by simp [ht]
    have hX : ‖exp ((t - s) • L) - 1‖ ≤ lipBound L t * t := by
      have h := norm_exp_smul_sub_le L (a := t - s) (b := 0) (t := t)
        (by rw [sub_zero, abs_le]; constructor <;> linarith) h0
      rw [zero_smul, exp_zero, sub_zero] at h
      refine h.trans (mul_le_mul_of_nonneg_left ?_ hΛ0)
      rw [abs_le]; constructor <;> linarith
    have hY : ‖exp (s • L) - 1‖ ≤ lipBound L t * t := by
      have h := norm_exp_smul_sub_le L (a := s) (b := 0) (t := t)
        (by rw [sub_zero, abs_le]; constructor <;> linarith) h0
      rw [zero_smul, exp_zero, sub_zero] at h
      refine h.trans (mul_le_mul_of_nonneg_left ?_ hΛ0)
      rw [abs_le]; constructor <;> linarith
    have hY0 : ‖exp (s • L)‖ ≤ expBound L t :=
      norm_exp_smul_le L (by rw [abs_le]; constructor <;> linarith)
    have hid : duhamelIntegrand L E t s - E =
        (exp ((t - s) • L) - 1) * E * exp (s • L) + E * (exp (s • L) - 1) := by
      simp only [duhamelIntegrand, sub_mul, mul_sub, one_mul, mul_one]; abel
    rw [hid]
    calc ‖(exp ((t - s) • L) - 1) * E * exp (s • L) + E * (exp (s • L) - 1)‖
        ≤ ‖(exp ((t - s) • L) - 1) * E * exp (s • L)‖ + ‖E * (exp (s • L) - 1)‖ :=
          norm_add_le _ _
      _ ≤ (lipBound L t * t) * ‖E‖ * expBound L t + ‖E‖ * (lipBound L t * t) := by
          gcongr
          · exact norm_mul₃_le.trans (by gcongr)
          · exact (norm_mul_le _ _).trans (by gcongr)
      _ = (expBound L t + 1) * lipBound L t * ‖E‖ * t := by ring
  have hint : duhamelIntegral L E t - t • E =
      ∫ s in (0 : ℝ)..t, (duhamelIntegrand L E t s - E) := by
    rw [intervalIntegral.integral_sub ((continuous_duhamelIntegrand L E t).intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const, sub_zero]
    rfl
  rw [hint]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [sub_zero, abs_of_nonneg ht] at h
  calc _ ≤ _ := h
    _ = (expBound L t + 1) * lipBound L t * ‖E‖ * t ^ 2 := by ring

/-- **Small-time asymptotics of the leading coefficient.** For `t > 0`,
`‖t^{−k−1} B_k − E‖ ≤ (Γ + 1) Λ ‖E‖ t`; in particular `B_k / t^{k+1} → E` as `t → 0⁺`. -/
theorem norm_exactBias_div_sub_le (k : ℕ) (L E : 𝔸) {t : ℝ} (ht : 0 < t) :
    ‖(t ^ (k + 1))⁻¹ • exactBias k L E t - E‖
      ≤ (expBound L t + 1) * lipBound L t * ‖E‖ * t := by
  have hid : (t ^ (k + 1))⁻¹ • exactBias k L E t - E =
      t⁻¹ • (duhamelIntegral L E t - t • E) := by
    have hc : (t ^ (k + 1))⁻¹ * t ^ k = t⁻¹ := by
      rw [pow_succ, mul_inv, mul_comm (t ^ k)⁻¹, mul_assoc, inv_mul_cancel₀ (by positivity),
        mul_one]
    rw [exactBias, smul_smul, hc, smul_sub, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  rw [hid, norm_smul, Real.norm_of_nonneg (inv_pos.mpr ht).le]
  calc t⁻¹ * ‖duhamelIntegral L E t - t • E‖
      ≤ t⁻¹ * ((expBound L t + 1) * lipBound L t * ‖E‖ * t ^ 2) :=
        mul_le_mul_of_nonneg_left (norm_duhamelIntegral_sub_smul_le L E ht.le)
          (inv_pos.mpr ht).le
    _ = (expBound L t + 1) * lipBound L t * ‖E‖ * t := by field_simp

/-- **Quantitative nondegeneracy.** If `E ≠ 0`, `t > 0` and `(Γ + 1) Λ t < 1`, then `B_k ≠ 0`. -/
theorem exactBias_ne_zero_of_small (k : ℕ) (L E : 𝔸) (hE : E ≠ 0) {t : ℝ} (ht : 0 < t)
    (hsmall : (expBound L t + 1) * lipBound L t * t < 1) : exactBias k L E t ≠ 0 := by
  intro h0
  have h := norm_exactBias_div_sub_le k L E ht
  rw [h0, smul_zero, zero_sub, norm_neg] at h
  have hEpos : 0 < ‖E‖ := norm_pos_iff.mpr hE
  have : (expBound L t + 1) * lipBound L t * ‖E‖ * t < ‖E‖ := by
    calc (expBound L t + 1) * lipBound L t * ‖E‖ * t
        = ((expBound L t + 1) * lipBound L t * t) * ‖E‖ := by ring
      _ < 1 * ‖E‖ := mul_lt_mul_of_pos_right hsmall hEpos
      _ = ‖E‖ := one_mul _
  linarith

lemma expBound_mono (L : 𝔸) {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) :
    expBound L t ≤ expBound L u := by
  unfold expBound; gcongr
  exact mul_nonneg (ht.trans htu) (norm_nonneg L)

lemma lipBound_mono (L : 𝔸) {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) :
    lipBound L t ≤ lipBound L u := by
  unfold lipBound
  exact mul_le_mul (by gcongr) (expBound_mono L ht htu) (expBound_nonneg L ht) (by positivity)

/-- **Nondegeneracy for small times.** If `E ≠ 0` there is `t₀ > 0` (depending only on `L`) such
that `B_k ≠ 0` for every `k` and every `0 < t < t₀`. -/
theorem exists_exactBias_ne_zero (L E : 𝔸) (hE : E ≠ 0) :
    ∃ t₀ > 0, ∀ k : ℕ, ∀ t, 0 < t → t < t₀ → exactBias k L E t ≠ 0 := by
  set c := (expBound L 1 + 1) * lipBound L 1 with hc
  have hc0 : 0 ≤ c := by
    have := expBound_nonneg L zero_le_one
    have := lipBound_nonneg L zero_le_one
    positivity
  refine ⟨min 1 (1 / (c + 1)), by positivity, fun k t ht htt => ?_⟩
  have ht1 : t ≤ 1 := (htt.trans_le (min_le_left _ _)).le
  have ht2 : t < 1 / (c + 1) := htt.trans_le (min_le_right _ _)
  apply exactBias_ne_zero_of_small k L E hE ht
  have hΓ := expBound_mono L ht.le ht1
  have hΛ := lipBound_mono L ht.le ht1
  have hΓ0 := expBound_nonneg L ht.le
  have hΛ0 := lipBound_nonneg L ht.le
  have h1 : (expBound L t + 1) * lipBound L t ≤ c := by
    rw [hc]; exact mul_le_mul (by linarith) hΛ hΛ0 (by linarith)
  calc (expBound L t + 1) * lipBound L t * t ≤ c * t := by gcongr
    _ ≤ c * (1 / (c + 1)) := by gcongr
    _ < 1 := by rw [mul_one_div, div_lt_one (by linarith)]; linarith

/-- **Exact rate `n^{−k}` for small times, unconditionally on `B_k`.** If `E ≠ 0`, there is
`t₀ > 0` such that for every `0 < t < t₀` with uniform stability, `B_k ≠ 0`,
`n^k ‖F(t/n)^n − e^{tL}‖ → ‖B_k‖ > 0` and the observed order tends to `k`. -/
theorem exists_time_exact_rate (F : ℝ → 𝔸) (L E : 𝔸) {k : ℕ} (hk : 1 ≤ k)
    {K δ C₀ : ℝ} (hδ : 0 < δ)
    (hF : ∀ τ, 0 < τ → τ ≤ δ → ‖F τ - exp (τ • L) - τ ^ (k + 1) • E‖ ≤ K * τ ^ (k + 2))
    (hE : E ≠ 0) :
    ∃ t₀ > 0, ∀ t, 0 < t → t < t₀ → (∀ n : ℕ, 0 < n → ∀ j < n, ‖F (t / n) ^ j‖ ≤ C₀) →
      exactBias k L E t ≠ 0 ∧
      Tendsto (fun n : ℕ => (n : ℝ) ^ k * ‖chernoffPower F t n - exp (t • L)‖) atTop
        (𝓝 ‖exactBias k L E t‖) ∧
      Tendsto (fun n : ℕ => Real.logb 2 (‖chernoffPower F t n - chernoffPower F t (2 * n)‖ /
        ‖chernoffPower F t (2 * n) - chernoffPower F t (4 * n)‖)) atTop (𝓝 k) := by
  obtain ⟨t₀, ht₀, hne⟩ := exists_exactBias_ne_zero L E hE
  refine ⟨t₀, ht₀, fun t ht htt hstab => ?_⟩
  have hB := hne k t ht htt
  obtain ⟨-, h2, -, -, h5⟩ := chernoff_exact_rate F L E hk ht hδ hF hstab hB
  exact ⟨hB, h2, h5⟩

/-- **Order one: the `α`-collapse without the hypothesis `B ≠ 0`, for small times.**
In the setting of `InverseChernoffDuhamel.alpha_collapse_of_duhamelBias_ne_zero`
(`‖F τ − (1 + τL + τ²M)‖ ≤ K τ³`), if `E₂ = M − L²/2 ≠ 0` there is `t₀ > 0` such that for every
`0 < t < t₀` with uniform stability: `B ≠ 0`, `n ‖F(t/n)^n − e^{tL}‖ → ‖B‖ > 0` (the rate `1/n`
is exact), and the defect ratio tends to `2` (observed order `1`). -/
theorem exists_time_alpha_collapse_order_one (F : ℝ → 𝔸) (L M : 𝔸) {K δ C₀ : ℝ}
    (hδ : 0 < δ)
    (hF : ∀ τ, 0 < τ → τ ≤ δ → ‖F τ - (1 + τ • L + τ ^ 2 • M)‖ ≤ K * τ ^ 3)
    (hE : secondDefect L M ≠ 0) :
    ∃ t₀ > 0, ∀ t, 0 < t → t < t₀ → (∀ n : ℕ, 0 < n → ∀ j < n, ‖F (t / n) ^ j‖ ≤ C₀) →
      duhamelBias L (secondDefect L M) t ≠ 0 ∧
      Tendsto (fun n : ℕ => (n : ℝ) * ‖chernoffPower F t n - exp (t • L)‖) atTop
        (𝓝 ‖duhamelBias L (secondDefect L M) t‖) ∧
      Tendsto (fun n : ℕ => ‖chernoffPower F t n - chernoffPower F t (2 * n)‖ /
        ‖chernoffPower F t (2 * n) - chernoffPower F t (4 * n)‖) atTop (𝓝 2) ∧
      Tendsto (fun n : ℕ => Real.logb 2 (‖chernoffPower F t n - chernoffPower F t (2 * n)‖ /
        ‖chernoffPower F t (2 * n) - chernoffPower F t (4 * n)‖)) atTop (𝓝 1) := by
  obtain ⟨t₀, ht₀, hne⟩ := exists_exactBias_ne_zero L (secondDefect L M) hE
  refine ⟨t₀, ht₀, fun t ht htt hstab => ?_⟩
  have hB : duhamelBias L (secondDefect L M) t ≠ 0 := by
    rw [← exactBias_one]; exact hne 1 t ht htt
  obtain ⟨C, -, hC⟩ := exists_chernoff_power_duhamel_expansion F L M ht hδ hF hstab
  have hC' : ∀ n : ℕ, 0 < n → ‖chernoffPower F t n - exp (t • L) -
      ((n : ℝ) ^ 1)⁻¹ • duhamelBias L (secondDefect L M) t‖ ≤ C / (n : ℝ) ^ (1 + 1) := by
    intro n hn; simpa using hC n hn
  have hrate := tendsto_norm_rescaled_of_expansion _ _ _ 1 hC'
  simp only [pow_one] at hrate
  obtain ⟨h1, h2⟩ := alpha_collapse_of_duhamelBias_ne_zero F L M ht hδ hF hstab hB
  exact ⟨hB, hrate, h1, h2⟩

end Nondegeneracy

/-! ## Part D. Nondegeneracy can fail at larger times -/

section Anticommuting

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- If `E X = −X E` then `E e^{X} = e^{−X} E`. -/
lemma mul_exp_of_anticommute (X E : 𝔸) (h : E * X = -X * E) : E * exp X = exp (-X) * E := by
  have hs : SemiconjBy E X (-X) := h
  have hX : Summable (fun n : ℕ => (n.factorial : ℝ)⁻¹ • X ^ n) := expSeries_summable' X
  have hX' : Summable (fun n : ℕ => (n.factorial : ℝ)⁻¹ • (-X) ^ n) := expSeries_summable' (-X)
  have e1 : exp X = ∑' n : ℕ, (n.factorial : ℝ)⁻¹ • X ^ n := by rw [exp_eq_tsum ℝ]
  have e2 : exp (-X) = ∑' n : ℕ, (n.factorial : ℝ)⁻¹ • (-X) ^ n := by rw [exp_eq_tsum ℝ]
  rw [e1, e2, ← hX.tsum_mul_left, ← hX'.tsum_mul_right]
  congr 1; funext n
  rw [mul_smul_comm, (hs.pow_right n).eq, smul_mul_assoc]

/-- Under anticommutation `E L = −L E` the Duhamel integrand is `e^{(t−2s)L} E`. -/
lemma duhamelIntegrand_of_anticommute (L E : 𝔸) (h : E * L = -L * E) (t s : ℝ) :
    duhamelIntegrand L E t s = exp ((t - 2 * s) • L) * E := by
  have hs : E * (s • L) = -(s • L) * E := by
    simp only [mul_smul_comm, smul_mul_assoc, h, neg_mul, smul_neg]
  rw [duhamelIntegrand, mul_assoc, mul_exp_of_anticommute _ _ hs, ← mul_assoc, ← neg_smul,
    ← exp_add_smul, show t - s + -s = t - 2 * s by ring]

/-- **Vanishing of the Duhamel integral.** If `E L = −L E`, `L² = −1` and `e^{tL} = e^{−tL}`,
then `∫₀ᵗ e^{(t−s)L} E e^{sL} ds = 0`, hence `B_k = 0` for every `k`. -/
theorem duhamelIntegral_eq_zero_of_anticommute (L E : 𝔸) (h : E * L = -L * E)
    (hL : L * L = -1) {t : ℝ} (hexp : exp (t • L) = exp ((-t) • L)) :
    duhamelIntegral L E t = 0 := by
  set φ : ℝ → 𝔸 := fun s => exp ((t - 2 * s) • L) with hφ
  have hφc : Continuous φ :=
    (continuous_exp_smul L).comp (continuous_const.sub (continuous_const.mul continuous_id))
  have hderiv : ∀ s, HasDerivAt φ ((-2 : ℝ) • (φ s * L)) s := by
    intro s
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) L (t - 2 * s)
    have h2 : HasDerivAt (fun s : ℝ => t - 2 * s) (-2) s := by
      simpa using ((hasDerivAt_id s).const_mul 2).const_sub t
    exact h1.scomp s h2
  have hcont : Continuous fun s => (-2 : ℝ) • (φ s * L) :=
    continuous_const.smul (hφc.mul continuous_const)
  have hFTC : ∫ s in (0 : ℝ)..t, (-2 : ℝ) • (φ s * L) = φ t - φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
      (hcont.intervalIntegrable _ _)
  have hφt : φ t - φ 0 = 0 := by
    simp only [hφ]
    rw [show t - 2 * t = -t by ring, mul_zero, sub_zero, ← hexp, sub_self]
  have hmulR : ∀ c : 𝔸, ∫ s in (0 : ℝ)..t, φ s * c = (∫ s in (0 : ℝ)..t, φ s) * c := by
    intro c
    have := ((ContinuousLinearMap.mul ℝ 𝔸).flip c).intervalIntegral_comp_comm
      (hφc.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
    simpa using this
  have hI : (∫ s in (0 : ℝ)..t, φ s) * L = 0 := by
    have h3 : ∫ s in (0 : ℝ)..t, (-2 : ℝ) • (φ s * L) = (-2 : ℝ) • ((∫ s in (0 : ℝ)..t, φ s) * L) := by
      rw [intervalIntegral.integral_smul, hmulR]
    rw [h3, hφt] at hFTC
    exact (smul_eq_zero.mp hFTC).resolve_left (by norm_num)
  have hI0 : ∫ s in (0 : ℝ)..t, φ s = 0 := by
    have : (∫ s in (0 : ℝ)..t, φ s) * L * L = -(∫ s in (0 : ℝ)..t, φ s) := by
      rw [mul_assoc, hL, mul_neg, mul_one]
    rw [hI, zero_mul] at this
    exact (neg_eq_zero.mp this.symm)
  have hD : duhamelIntegral L E t = ∫ s in (0 : ℝ)..t, φ s * E := by
    simp only [duhamelIntegral, duhamelIntegrand_of_anticommute L E h, hφ]
  rw [hD, hmulR, hI0, zero_mul]

end Anticommuting

section QuaternionExample

open Quaternion

/-- The quaternion unit `i`. -/
noncomputable def qI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

/-- The quaternion unit `j`. -/
noncomputable def qJ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

lemma qJ_mul_qI : qJ * qI = -qI * qJ := by ext <;> simp [qI, qJ]

lemma qI_mul_qI : qI * qI = -1 := by ext <;> simp [qI]

lemma qJ_ne_zero : qJ ≠ 0 := by
  intro h
  have := congrArg (fun q : ℍ[ℝ] => q.imJ) h
  simp [qJ] at this

lemma norm_qI : ‖qI‖ = 1 := by
  have h2 : ‖qI‖ * ‖qI‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self]; simp [Quaternion.normSq_def', qI]
  nlinarith [norm_nonneg qI]

lemma norm_qJ : ‖qJ‖ = 1 := by
  have h2 : ‖qJ‖ * ‖qJ‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self]; simp [Quaternion.normSq_def', qJ]
  nlinarith [norm_nonneg qJ]

lemma exp_smul_qI_eq (r : ℝ) : exp (r • qI) = ↑(Real.cos |r|) + (Real.sin |r| / |r|) • (r • qI) := by
  have hn : ‖r • qI‖ = |r| := by rw [norm_smul, norm_qI, mul_one, Real.norm_eq_abs]
  rw [Quaternion.exp_of_re_eq_zero _ (by simp [qI]), hn]

lemma exp_pi_smul_qI : exp (Real.pi • qI) = exp ((-Real.pi) • qI) := by
  rw [exp_smul_qI_eq, exp_smul_qI_eq, abs_neg, abs_of_pos Real.pi_pos, Real.sin_pi, zero_div,
    zero_smul, zero_smul]

/-- **The leading coefficient can vanish although `E ≠ 0`.** In the quaternions, with `L = i`,
`E = j` (so `E L = −L E`), one has `B_k(π) = 0` for every `k`. Thus the restriction to small times
in `exists_exactBias_ne_zero` cannot be removed. -/
theorem exactBias_quaternion_pi_eq_zero (k : ℕ) : exactBias k qI qJ Real.pi = 0 := by
  rw [exactBias, duhamelIntegral_eq_zero_of_anticommute qI qJ qJ_mul_qI qI_mul_qI exp_pi_smul_qI,
    smul_zero]

/-- The Chernoff function `F τ = e^{τ i} + τ^{k+1} j` in the quaternions. -/
noncomputable def quaternionChernoff (k : ℕ) (τ : ℝ) : ℍ[ℝ] := exp (τ • qI) + τ ^ (k + 1) • qJ

lemma norm_exp_smul_qI (r : ℝ) : ‖exp (r • qI)‖ = 1 := by
  rw [Quaternion.norm_exp]; simp [qI]

lemma quaternionChernoff_stab (k : ℕ) {t : ℝ} (ht : 0 < t) :
    ∀ n : ℕ, 0 < n → ∀ j < n, ‖quaternionChernoff k (t / n) ^ j‖ ≤ Real.exp (t ^ (k + 1)) := by
  intro n hn j hj
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set x : ℝ := (t / n) ^ (k + 1) with hx
  have hx0 : 0 ≤ x := by positivity
  have h1 : ‖quaternionChernoff k (t / n)‖ ≤ 1 + x := by
    unfold quaternionChernoff
    refine (norm_add_le _ _).trans ?_
    rw [norm_exp_smul_qI, norm_smul, norm_qJ, mul_one, Real.norm_of_nonneg hx0]
  have h2 : (1 + x) ^ j ≤ Real.exp (t ^ (k + 1)) := by
    calc (1 + x) ^ j ≤ Real.exp x ^ j := by
          gcongr; linarith [Real.add_one_le_exp x]
      _ = Real.exp (j * x) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (t ^ (k + 1)) := by
          apply Real.exp_le_exp.mpr
          have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj.le
          have e : (n : ℝ) * x = t ^ (k + 1) / (n : ℝ) ^ k := by
            rw [hx, div_pow]; field_simp; ring
          have h3 : t ^ (k + 1) / (n : ℝ) ^ k ≤ t ^ (k + 1) :=
            div_le_self (by positivity) (one_le_pow₀ hn1)
          nlinarith
  rw [norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 j).trans h2

/-- **Faster convergence at the degenerate time.** For `F τ = e^{τ i} + τ^{k+1} j` in the
quaternions (tangency of exact order `k` with `E = j ≠ 0`), at `t = π` the error of the Chernoff
powers is `O(n^{−k−1})`, so `n^k ‖F(π/n)^n − e^{πi}‖ → 0`: the rate `n^{−k}` is not attained. -/
theorem quaternion_chernoff_faster_at_pi {k : ℕ} (hk : 1 ≤ k) :
    (∀ τ, 0 < τ → τ ≤ 1 → ‖quaternionChernoff k τ - exp (τ • qI) - τ ^ (k + 1) • qJ‖
      ≤ 0 * τ ^ (k + 2)) ∧ qJ ≠ 0 ∧
    ∃ C, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      ‖chernoffPower (quaternionChernoff k) Real.pi n - exp (Real.pi • qI)‖
        ≤ C / (n : ℝ) ^ (k + 1) := by
  have hF : ∀ τ, 0 < τ → τ ≤ 1 → ‖quaternionChernoff k τ - exp (τ • qI) - τ ^ (k + 1) • qJ‖
      ≤ 0 * τ ^ (k + 2) := by
    intro τ _ _; simp [quaternionChernoff]
  refine ⟨hF, qJ_ne_zero, ?_⟩
  obtain ⟨C, hC0, hC⟩ := exists_chernoff_power_exact_expansion (quaternionChernoff k) qI qJ hk
    Real.pi_pos one_pos hF (quaternionChernoff_stab k Real.pi_pos)
  refine ⟨C, hC0, fun n hn => ?_⟩
  simpa [exactBias_quaternion_pi_eq_zero] using hC n hn

end QuaternionExample

end ChernoffProductNotes.ChernoffExactRate
