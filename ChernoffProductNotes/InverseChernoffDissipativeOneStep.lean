import Mathlib
import ChernoffProductNotes.InverseChernoffQuantitativeNeklyudov

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

/-!
# One-step consistency from commuting Chernoff data: `s` versus `s^{2/3}`

Scalar (spectral) form of the one-step consistency question behind the quantitative inversion of
Chernoff's theorem for normal and commuting families. Fix a spectral value `λ` of the generator
and a number `z` with `|z| ≤ 1` (the value of the Chernoff function `F(s)` on the corresponding
spectral component). The data are the product errors `|zⁿ − e^{nsλ}| ≤ CW/n` (`W` a weight such as
`1 + |λ|²`, standing for the graph norm `‖f‖_{D(L²)}`); the question is how small `|z − e^{sλ}|`
must be.

* `norm_sub_le_of_pow_sub_pow_le`: if `|z|, |w| ≤ 1`, `|w|ⁿ ≥ ρ > 0` and
  `|z^{n+1} − w^{n+1}|, |zⁿ − wⁿ| ≤ ε`, then `|z − w| ≤ 4ε/ρ` (from
  `(z − w) zⁿ = (z^{n+1} − w^{n+1}) − w (zⁿ − wⁿ)`).
* `commuting_skewAdjoint_oneStep_linear`: purely imaginary spectral value `λ = iω`
  (skew-adjoint generators). If the product errors at `N = ⌊T/s⌋` and `N − 1` are at most
  `CW/N`, `CW/(N−1)`, then `|z − e^{isω}| ≤ (8C/T) s W` for `0 < s ≤ T/4`.
* `commuting_dissipative_oneStep_twoThirds`: general dissipative spectral value (`Re λ ≤ 0`),
  `W ≥ 1 + (Re λ)²`. If `|zⁿ − e^{nsλ}| ≤ CW/n` for every `n ≥ 1` with `ns ≤ T`, then
  `|z − e^{sλ}| ≤ K s^{2/3} W` for `0 < s ≤ min(T/4, 1/8)`, with
  `K = max(2, 8eC, 8e²C/T^{2/3})` (three regimes: `−Re λ ≥ s^{−1/3}`, `2/T < −Re λ < s^{−1/3}`,
  `−Re λ ≤ 2/T`).
* `dissipative_twoThirds_sharp_counterexample`: the exponent `2/3` cannot be improved. For the
  self-adjoint modes `μ_k = k + 1`, `W_k = 1 + μ_k²`, `s_k = μ_k^{−3}`, the continuous functions
  `F_k(s) = e^{−sμ_k} φ(s/s_k)` with the cutoff `φ(u) = max(0, min(1, 2 − 2u))` satisfy
  `F_k(0) = 1`, `0 ≤ F_k ≤ 1` on `[0, ∞)`, and `|F_k(t/n)ⁿ − e^{−tμ_k}| ≤ W_k/n` for all `n ≥ 1`
  and `t ≥ 0`, while `|F_k(s_k) − e^{−s_kμ_k}| / (s_k^α W_k) → ∞` for every `α > 2/3`. In
  particular a one-step bound `O(s)·W` (the case `α = 1`) fails for dissipative self-adjoint
  generators, while it holds for skew-adjoint ones.
-/

open Filter Topology Set

namespace ChernoffProductNotes.QuantitativeNeklyudov

/-! ## The two-power lemma -/

/-- **Two consecutive powers control one step.** If `‖z‖, ‖w‖ ≤ 1`, `‖w‖ⁿ ≥ ρ > 0` and both
`‖z^{n+1} − w^{n+1}‖` and `‖zⁿ − wⁿ‖` are at most `ε`, then `‖z − w‖ ≤ 4ε/ρ`. -/
theorem norm_sub_le_of_pow_sub_pow_le {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) {n : ℕ}
    {ε ρ : ℝ} (hρ : 0 < ρ) (hwn : ρ ≤ ‖w‖ ^ n) (h1 : ‖z ^ (n + 1) - w ^ (n + 1)‖ ≤ ε)
    (h0 : ‖z ^ n - w ^ n‖ ≤ ε) : ‖z - w‖ ≤ 4 * ε / ρ := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans h0
  have h2 : ‖z - w‖ ≤ 2 := by
    calc ‖z - w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith
  rw [le_div_iff₀ hρ]
  by_cases hsmall : ε ≤ ρ / 2
  · have hzn : ρ / 2 ≤ ‖z‖ ^ n := by
      have : ‖w ^ n‖ - ‖z ^ n - w ^ n‖ ≤ ‖z ^ n‖ := by
        have := norm_sub_norm_le (w ^ n) (w ^ n - z ^ n)
        rw [sub_sub_cancel, norm_sub_rev] at this
        linarith
      rw [norm_pow, norm_pow] at this
      linarith
    have hid : (z - w) * z ^ n = (z ^ (n + 1) - w ^ (n + 1)) - w * (z ^ n - w ^ n) := by ring
    have hprod : ‖z - w‖ * ‖z‖ ^ n ≤ 2 * ε := by
      have := congrArg norm hid
      rw [norm_mul, norm_pow] at this
      rw [this]
      calc ‖(z ^ (n + 1) - w ^ (n + 1)) - w * (z ^ n - w ^ n)‖
          ≤ ‖z ^ (n + 1) - w ^ (n + 1)‖ + ‖w * (z ^ n - w ^ n)‖ := norm_sub_le _ _
        _ ≤ ε + 1 * ε := by
            rw [norm_mul]
            gcongr
        _ = 2 * ε := by ring
    have hd : 0 ≤ ‖z - w‖ := norm_nonneg _
    nlinarith
  · push Not at hsmall
    nlinarith

/-- `⌊x⌋₊ − 1 ≥ x/2` as reals when `x ≥ 4`. -/
lemma floor_sub_one_ge_half {x : ℝ} (hx : 4 ≤ x) :
    4 ≤ ⌊x⌋₊ ∧ x / 2 ≤ ((⌊x⌋₊ - 1 : ℕ) : ℝ) := by
  have h4 : 4 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  refine ⟨h4, ?_⟩
  have hlt := Nat.lt_floor_add_one x
  rw [Nat.cast_sub (by omega), Nat.cast_one]
  linarith

/-! ## Skew-adjoint spectral values: linear rate -/

/-- **One-step consistency, skew-adjoint case (linear in `s`).** Let `ω ∈ ℝ`, `C, W ≥ 0`,
`T > 0`, `0 < s ≤ T/4`, `N = ⌊T/s⌋`, and `‖z‖ ≤ 1`. If
`‖z^N − e^{iNsω}‖ ≤ CW/N` and `‖z^{N−1} − e^{i(N−1)sω}‖ ≤ CW/(N−1)`, then
`‖z − e^{isω}‖ ≤ (8C/T) s W`. -/
theorem commuting_skewAdjoint_oneStep_linear {ω W C T s : ℝ} (hW : 0 ≤ W) (hC : 0 ≤ C)
    (hT : 0 < T) (hs : 0 < s) (hsT : s ≤ T / 4) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hN : ‖z ^ ⌊T / s⌋₊ - Complex.exp (((⌊T / s⌋₊ * s * ω : ℝ) : ℂ) * Complex.I)‖
      ≤ C * W / ⌊T / s⌋₊)
    (hN1 : ‖z ^ (⌊T / s⌋₊ - 1)
        - Complex.exp (((((⌊T / s⌋₊ - 1 : ℕ) : ℝ) * s * ω : ℝ) : ℂ) * Complex.I)‖
      ≤ C * W / ((⌊T / s⌋₊ - 1 : ℕ) : ℝ)) :
    ‖z - Complex.exp (((s * ω : ℝ) : ℂ) * Complex.I)‖ ≤ 8 * C / T * s * W := by
  have hx : 4 ≤ T / s := by rw [le_div_iff₀ hs]; linarith
  obtain ⟨h4, hhalf⟩ := floor_sub_one_ge_half hx
  set N := ⌊T / s⌋₊ with hNdef
  set n := N - 1 with hndef
  have hNn : N = n + 1 := by omega
  have hnpos : (0 : ℝ) < n := by
    have : (0 : ℝ) < T / s / 2 := by positivity
    linarith
  set w := Complex.exp (((s * ω : ℝ) : ℂ) * Complex.I) with hwdef
  have hw1 : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hwpow : ∀ k : ℕ, w ^ k = Complex.exp ((((k : ℝ) * s * ω : ℝ) : ℂ) * Complex.I) := by
    intro k
    rw [hwdef, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hCW : 0 ≤ C * W := mul_nonneg hC hW
  have hε1 : ‖z ^ (n + 1) - w ^ (n + 1)‖ ≤ C * W / n := by
    rw [hwpow, ← hNn]
    refine hN.trans ?_
    rw [hNn]
    push_cast
    exact div_le_div_of_nonneg_left hCW hnpos (by linarith)
  have hε0 : ‖z ^ n - w ^ n‖ ≤ C * W / n := by
    rw [hwpow]; exact hN1
  have hmain := norm_sub_le_of_pow_sub_pow_le hz hw1.le one_pos
    (by rw [hw1, one_pow]) hε1 hε0
  refine hmain.trans ?_
  rw [div_one]
  have h1n : (1 : ℝ) / n ≤ 2 * s / T := by
    rw [div_le_div_iff₀ hnpos hT]
    have : T / s / 2 * s = T / 2 := by field_simp
    nlinarith
  calc 4 * (C * W / n) = 4 * (C * W) * (1 / n) := by ring
    _ ≤ 4 * (C * W) * (2 * s / T) := by gcongr
    _ = 8 * C / T * s * W := by ring

/-! ## Dissipative spectral values: the `s^{2/3}` rate -/

set_option maxHeartbeats 1600000 in
/-- **One-step consistency, dissipative case (rate `s^{2/3}`).** Let `λ ∈ ℂ` with `Re λ ≤ 0`,
`W ≥ 1 + (Re λ)²`, `C ≥ 0`, `T > 0`, `0 < s ≤ T/4`, `s ≤ 1/8` and `‖z‖ ≤ 1`. If
`‖zⁿ − e^{nsλ}‖ ≤ CW/n` for every integer `n ≥ 1` with `ns ≤ T`, then
`‖z − e^{sλ}‖ ≤ max(2, 8eC, 8e²C/T^{2/3}) · s^{2/3} · W`. -/
theorem commuting_dissipative_oneStep_twoThirds {W C T s : ℝ} {lam : ℂ} (hlam : lam.re ≤ 0)
    (hW : 1 + lam.re ^ 2 ≤ W) (hC : 0 ≤ C) (hT : 0 < T) (hs : 0 < s) (hsT : s ≤ T / 4)
    (hs8 : s ≤ 1 / 8) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hpow : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * s ≤ T →
      ‖z ^ n - Complex.exp ((((n : ℝ) * s : ℝ) : ℂ) * lam)‖ ≤ C * W / n) :
    ‖z - Complex.exp (((s : ℝ) : ℂ) * lam)‖
      ≤ max 2 (max (8 * Real.exp 1 * C) (8 * Real.exp 1 ^ 2 * C / T ^ ((2 : ℝ) / 3)))
        * s ^ ((2 : ℝ) / 3) * W := by
  set μ := -lam.re with hμdef
  have hμ : 0 ≤ μ := by rw [hμdef]; linarith
  have hW' : 1 + μ ^ 2 ≤ W := by rw [hμdef, neg_sq]; exact hW
  have hW0 : 0 ≤ W := by nlinarith
  have hCW : 0 ≤ C * W := mul_nonneg hC hW0
  set K := max 2 (max (8 * Real.exp 1 * C) (8 * Real.exp 1 ^ 2 * C / T ^ ((2 : ℝ) / 3)))
    with hKdef
  -- cube roots
  set r := s ^ ((1 : ℝ) / 3) with hrdef
  set τ := T ^ ((1 : ℝ) / 3) with hτdef
  have hr : 0 < r := Real.rpow_pos_of_pos hs _
  have hτ : 0 < τ := Real.rpow_pos_of_pos hT _
  have hr3 : r ^ 3 = s := by
    rw [hrdef, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num
  have hτ3 : τ ^ 3 = T := by
    rw [hτdef, ← Real.rpow_natCast, ← Real.rpow_mul hT.le]; norm_num
  have hr2 : s ^ ((2 : ℝ) / 3) = r ^ 2 := by
    rw [hrdef, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num
  have hτ2 : T ^ ((2 : ℝ) / 3) = τ ^ 2 := by
    rw [hτdef, ← Real.rpow_natCast, ← Real.rpow_mul hT.le]; norm_num
  rw [hr2]
  rw [hτ2] at hKdef
  have hrτ : r ≤ τ := Real.rpow_le_rpow hs.le (by linarith) (by norm_num)
  have hrhalf : r ≤ 1 / 2 := by
    by_contra h
    push Not at h
    have : (1 / 2 : ℝ) ^ 3 < r ^ 3 := by gcongr
    rw [hr3] at this
    norm_num at this
    linarith
  -- the comparison point
  set w := Complex.exp (((s : ℝ) : ℂ) * lam) with hwdef
  have hwnorm : ‖w‖ = Real.exp (-(s * μ)) := by
    rw [hwdef, Complex.norm_exp]
    congr 1
    simp [hμdef, Complex.mul_re]
  have hw1 : ‖w‖ ≤ 1 := by
    rw [hwnorm, Real.exp_le_one_iff]
    have : 0 ≤ s * μ := mul_nonneg hs.le hμ
    linarith
  have hwpow : ∀ k : ℕ, w ^ k = Complex.exp ((((k : ℝ) * s : ℝ) : ℂ) * lam) := by
    intro k
    rw [hwdef, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hwk : ∀ k : ℕ, ‖w‖ ^ k = Real.exp (-((k : ℝ) * s * μ)) := by
    intro k
    rw [hwnorm, ← Real.exp_nat_mul]
    congr 1
    ring
  have h2 : ‖z - w‖ ≤ 2 := by
    calc ‖z - w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith
  have hK2 : 2 ≤ K := le_max_left _ _
  have hKA : 8 * Real.exp 1 * C ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKB : 8 * Real.exp 1 ^ 2 * C / τ ^ 2 ≤ K := by
    rw [hKdef]; exact (le_max_right _ _).trans (le_max_right _ _)
  -- the generic step: from two consecutive powers
  have step : ∀ N : ℕ, 4 ≤ N → (N : ℝ) * s ≤ T → ∀ ρ : ℝ, 0 < ρ →
      ρ ≤ ‖w‖ ^ (N - 1) → ‖z - w‖ ≤ 4 * (C * W / ((N - 1 : ℕ) : ℝ)) / ρ := by
    intro N hN4 hNs ρ hρ hρw
    have hn1 : (N - 1) + 1 = N := by omega
    have hnpos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by
      have : 3 ≤ N - 1 := by omega
      exact_mod_cast (by omega : 0 < N - 1)
    have hnN : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
    have hε1 : ‖z ^ ((N - 1) + 1) - w ^ ((N - 1) + 1)‖ ≤ C * W / ((N - 1 : ℕ) : ℝ) := by
      rw [hn1, hwpow]
      exact (hpow N (by omega) hNs).trans (div_le_div_of_nonneg_left hCW hnpos hnN)
    have hε0 : ‖z ^ (N - 1) - w ^ (N - 1)‖ ≤ C * W / ((N - 1 : ℕ) : ℝ) := by
      rw [hwpow]
      exact hpow (N - 1) (by omega) (le_trans (by gcongr) hNs)
    exact norm_sub_le_of_pow_sub_pow_le hz hw1 hρ hρw hε1 hε0
  by_cases hA : 1 ≤ μ * r
  · -- Regime 1: large damping
    have h1 : 1 ≤ r ^ 2 * W := by
      have : 1 ≤ (μ * r) ^ 2 := by nlinarith
      nlinarith [sq_nonneg r]
    calc ‖z - w‖ ≤ 2 := h2
      _ ≤ 2 * (r ^ 2 * W) := by linarith
      _ ≤ K * (r ^ 2 * W) := by gcongr
      _ = K * r ^ 2 * W := by ring
  push Not at hA
  by_cases hB : 2 / T < μ
  · -- Regime 2: intermediate damping, horizon `1/(sμ)`
    have hμpos : 0 < μ := lt_trans (by positivity) hB
    have hsμ : s * μ < r ^ 2 := by
      rw [← hr3]; nlinarith [sq_nonneg r]
    have hr2q : r ^ 2 ≤ 1 / 4 := by nlinarith
    set x := 1 / (s * μ) with hxdef
    have hsμpos : 0 < s * μ := mul_pos hs hμpos
    have hx4 : 4 ≤ x := by
      rw [hxdef, le_div_iff₀ hsμpos]; linarith
    obtain ⟨h4, hhalf⟩ := floor_sub_one_ge_half hx4
    have hNle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hNs : (⌊x⌋₊ : ℝ) * s ≤ T := by
      have : x * s = 1 / μ := by rw [hxdef]; field_simp
      have h1μ : 1 / μ < T / 2 := by
        rw [div_lt_iff₀ hμpos]
        rw [div_lt_iff₀ hT] at hB
        linarith
      calc (⌊x⌋₊ : ℝ) * s ≤ x * s := mul_le_mul_of_nonneg_right hNle hs.le
        _ = 1 / μ := this
        _ ≤ T := by linarith
    have hρ : Real.exp (-1) ≤ ‖w‖ ^ (⌊x⌋₊ - 1) := by
      rw [hwk]
      apply Real.exp_le_exp.mpr
      have : ((⌊x⌋₊ - 1 : ℕ) : ℝ) ≤ x := by
        have : ((⌊x⌋₊ - 1 : ℕ) : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.sub_le _ 1
        linarith
      have hxs : x * s * μ = 1 := by rw [hxdef]; field_simp
      have : ((⌊x⌋₊ - 1 : ℕ) : ℝ) * s * μ ≤ x * s * μ := by gcongr
      linarith
    have hm := step ⌊x⌋₊ h4 hNs _ (Real.exp_pos _) hρ
    have hnpos : (0 : ℝ) < ((⌊x⌋₊ - 1 : ℕ) : ℝ) := by
      have : (0 : ℝ) < x / 2 := by positivity
      linarith
    have hinv : (1 : ℝ) / ((⌊x⌋₊ - 1 : ℕ) : ℝ) ≤ 2 * r ^ 2 := by
      rw [div_le_iff₀ hnpos]
      have : x * (s * μ) = 1 := by rw [hxdef]; field_simp
      nlinarith
    refine hm.trans ?_
    have he : 4 * (C * W / ((⌊x⌋₊ - 1 : ℕ) : ℝ)) / Real.exp (-1)
        = 4 * Real.exp 1 * (C * W) * (1 / ((⌊x⌋₊ - 1 : ℕ) : ℝ)) := by
      rw [Real.exp_neg]; field_simp
    rw [he]
    calc 4 * Real.exp 1 * (C * W) * (1 / ((⌊x⌋₊ - 1 : ℕ) : ℝ))
        ≤ 4 * Real.exp 1 * (C * W) * (2 * r ^ 2) := by gcongr
      _ = (8 * Real.exp 1 * C) * r ^ 2 * W := by ring
      _ ≤ K * r ^ 2 * W := by gcongr
  · -- Regime 3: small damping, horizon `T`
    push Not at hB
    have hx4 : 4 ≤ T / s := by rw [le_div_iff₀ hs]; linarith
    obtain ⟨h4, hhalf⟩ := floor_sub_one_ge_half hx4
    have hNs : (⌊T / s⌋₊ : ℝ) * s ≤ T := by
      have := Nat.floor_le (div_pos hT hs).le
      rwa [le_div_iff₀ hs] at this
    have hρ : Real.exp (-2) ≤ ‖w‖ ^ (⌊T / s⌋₊ - 1) := by
      rw [hwk]
      apply Real.exp_le_exp.mpr
      have h1 : ((⌊T / s⌋₊ - 1 : ℕ) : ℝ) * s ≤ T := by
        have : ((⌊T / s⌋₊ - 1 : ℕ) : ℝ) ≤ ⌊T / s⌋₊ := by exact_mod_cast Nat.sub_le _ 1
        nlinarith
      have h2' : ((⌊T / s⌋₊ - 1 : ℕ) : ℝ) * s * μ ≤ T * (2 / T) := by
        have h0 : 0 ≤ ((⌊T / s⌋₊ - 1 : ℕ) : ℝ) * s := by positivity
        calc ((⌊T / s⌋₊ - 1 : ℕ) : ℝ) * s * μ ≤ T * μ := by gcongr
          _ ≤ T * (2 / T) := by gcongr
      have : T * (2 / T) = 2 := by field_simp
      linarith
    have hm := step ⌊T / s⌋₊ h4 hNs _ (Real.exp_pos _) hρ
    have hnpos : (0 : ℝ) < ((⌊T / s⌋₊ - 1 : ℕ) : ℝ) := by
      have : (0 : ℝ) < T / s / 2 := by positivity
      linarith
    have hinv : (1 : ℝ) / ((⌊T / s⌋₊ - 1 : ℕ) : ℝ) ≤ 2 * r ^ 2 / τ ^ 2 := by
      rw [div_le_div_iff₀ hnpos (by positivity)]
      -- `τ² ≤ 2 r² (N − 1)` follows from `N − 1 ≥ T/(2s) = τ³/(2r³)` and `r ≤ τ`
      have hTs : T / s / 2 * (2 * r ^ 3) = τ ^ 3 := by
        rw [hr3, hτ3]; field_simp
      have h1 : τ ^ 3 ≤ ((⌊T / s⌋₊ - 1 : ℕ) : ℝ) * (2 * r ^ 3) := by
        rw [← hTs]; gcongr
      have h2' : τ ^ 2 * r ≤ τ ^ 3 := by
        have : τ ^ 2 * r ≤ τ ^ 2 * τ := by gcongr
        nlinarith
      have h3 : τ ^ 2 * r ≤ (2 * r ^ 2 * ((⌊T / s⌋₊ - 1 : ℕ) : ℝ)) * r := by nlinarith
      have := le_of_mul_le_mul_right h3 hr
      linarith
    refine hm.trans ?_
    have he : 4 * (C * W / ((⌊T / s⌋₊ - 1 : ℕ) : ℝ)) / Real.exp (-2)
        = 4 * Real.exp 1 ^ 2 * (C * W) * (1 / ((⌊T / s⌋₊ - 1 : ℕ) : ℝ)) := by
      have h2e : Real.exp (-2) = (Real.exp 1 ^ 2)⁻¹ := by
        rw [← Real.exp_nat_mul, ← Real.exp_neg]; norm_num
      rw [h2e]
      field_simp
    rw [he]
    calc 4 * Real.exp 1 ^ 2 * (C * W) * (1 / ((⌊T / s⌋₊ - 1 : ℕ) : ℝ))
        ≤ 4 * Real.exp 1 ^ 2 * (C * W) * (2 * r ^ 2 / τ ^ 2) := by gcongr
      _ = (8 * Real.exp 1 ^ 2 * C / τ ^ 2) * r ^ 2 * W := by ring
      _ ≤ K * r ^ 2 * W := by gcongr

/-! ## Sharpness of the exponent `2/3` -/

/-- The piecewise affine cutoff `φ(u) = max(0, min(1, 2 − 2u))`: `φ = 1` on `(−∞, 1/2]`,
`φ = 0` on `[1, ∞)`. -/
noncomputable def cutoff (u : ℝ) : ℝ := max 0 (min 1 (2 - 2 * u))

/-- The critical step `s_k = μ_k^{−3}`, `μ_k = k + 1`. -/
noncomputable def sharpStep (k : ℕ) : ℝ := (((k : ℝ) + 1) ^ 3)⁻¹

/-- The cut-off self-adjoint mode `F_k(s) = e^{−sμ_k} φ(s/s_k)`, `μ_k = k + 1`. -/
noncomputable def sharpMode (k : ℕ) (s : ℝ) : ℝ :=
  Real.exp (-(s * ((k : ℝ) + 1))) * cutoff (s / sharpStep k)

lemma cutoff_nonneg (u : ℝ) : 0 ≤ cutoff u := le_max_left _ _

lemma cutoff_le_one (u : ℝ) : cutoff u ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma cutoff_of_le_half {u : ℝ} (hu : u ≤ 1 / 2) : cutoff u = 1 := by
  unfold cutoff
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

lemma cutoff_one : cutoff 1 = 0 := by norm_num [cutoff]

lemma sharpStep_pos (k : ℕ) : 0 < sharpStep k := by unfold sharpStep; positivity

/-- `x e^{−x} ≤ e^{−1}`, i.e. `e^{−x} ≤ 1/(e x)`. -/
lemma mul_exp_neg_le (x : ℝ) : x * Real.exp (-x) ≤ Real.exp (-1) := by
  have h := Real.add_one_le_exp (x - 1)
  have h1 : x ≤ Real.exp (x - 1) := by linarith
  have hpos := Real.exp_pos (-x)
  calc x * Real.exp (-x) ≤ Real.exp (x - 1) * Real.exp (-x) := by gcongr
    _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf

/-- **The exponent `2/3` is sharp.** The cut-off modes `F_k(s) = e^{−sμ_k} φ(s/s_k)`
(`μ_k = k + 1`, `s_k = μ_k^{−3}`, `W_k = 1 + μ_k²`) are continuous, `F_k(0) = 1`,
`0 ≤ F_k(s) ≤ 1` for `s ≥ 0`, and satisfy the product bound
`|F_k(t/n)ⁿ − e^{−tμ_k}| ≤ W_k/n` for all `n ≥ 1`, `t ≥ 0`; yet for every `α > 2/3` the one-step
ratio `|F_k(s_k) − e^{−s_kμ_k}| / (s_k^α W_k)` tends to `+∞`. -/
theorem dissipative_twoThirds_sharp_counterexample :
    (∀ k : ℕ, sharpMode k 0 = 1) ∧
    (∀ k : ℕ, ∀ s : ℝ, 0 ≤ s → 0 ≤ sharpMode k s ∧ sharpMode k s ≤ 1) ∧
    (∀ k : ℕ, Continuous (sharpMode k)) ∧
    (∀ k n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 ≤ t →
      |sharpMode k (t / n) ^ n - Real.exp (-(t * ((k : ℝ) + 1)))| ≤ (1 + ((k : ℝ) + 1) ^ 2) / n) ∧
    (∀ α : ℝ, 2 / 3 < α →
      Tendsto (fun k : ℕ => |sharpMode k (sharpStep k) - Real.exp (-(sharpStep k * ((k : ℝ) + 1)))|
        / (sharpStep k ^ α * (1 + ((k : ℝ) + 1) ^ 2))) atTop atTop) := by
  refine ⟨fun k => ?_, fun k s hs => ?_, fun k => ?_, fun k n hn t ht => ?_, fun α hα => ?_⟩
  · simp [sharpMode, cutoff_of_le_half (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  · refine ⟨mul_nonneg (Real.exp_pos _).le (cutoff_nonneg _), ?_⟩
    have h1 : Real.exp (-(s * ((k : ℝ) + 1))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ s * ((k : ℝ) + 1) := by positivity
      linarith
    calc sharpMode k s ≤ 1 * 1 :=
          mul_le_mul h1 (cutoff_le_one _) (cutoff_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · unfold sharpMode cutoff
    fun_prop
  · set μ : ℝ := (k : ℝ) + 1 with hμdef
    have hμ1 : 1 ≤ μ := by rw [hμdef]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hμ : 0 < μ := by linarith
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hpow : Real.exp (-(t / n * μ)) ^ n = Real.exp (-(t * μ)) := by
      rw [← Real.exp_nat_mul]; congr 1; field_simp
    have hsk : sharpStep k = (μ ^ 3)⁻¹ := rfl
    by_cases hsmall : t / n / sharpStep k ≤ 1 / 2
    · rw [sharpMode, cutoff_of_le_half hsmall, mul_one, hpow, sub_self, abs_zero]
      positivity
    · push Not at hsmall
      set φ := cutoff (t / n / sharpStep k)
      have hφ0 : 0 ≤ φ := cutoff_nonneg _
      have hφ1 : φ ≤ 1 := cutoff_le_one _
      have heq : sharpMode k (t / n) ^ n - Real.exp (-(t * μ))
          = -(Real.exp (-(t * μ)) * (1 - φ ^ n)) := by
        rw [sharpMode, mul_pow, hpow]; ring
      rw [heq, abs_neg, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (sub_nonneg.mpr (pow_le_one₀ hφ0 hφ1)))]
      have hb1 : Real.exp (-(t * μ)) * (1 - φ ^ n) ≤ Real.exp (-(t * μ)) := by
        have := pow_nonneg hφ0 n
        have := (Real.exp_pos (-(t * μ))).le
        nlinarith
      refine hb1.trans ?_
      -- `tμ ≥ x := n/(2μ²)` and `e^{−x} ≤ 1/(e x)`
      set x := (n : ℝ) / (2 * μ ^ 2) with hxdef
      have hx : 0 < x := by positivity
      have htx : x ≤ t * μ := by
        rw [hsk, div_div, lt_div_iff₀ (by positivity)] at hsmall
        rw [hxdef, div_le_iff₀ (by positivity)]
        have h3 : 0 < μ ^ 3 := by positivity
        have h4 := mul_lt_mul_of_pos_right hsmall h3
        have h5 : 1 / 2 * ((n : ℝ) * (μ ^ 3)⁻¹) * μ ^ 3 = n / 2 := by field_simp
        rw [h5] at h4
        have h6 : t * μ * (2 * μ ^ 2) = 2 * (t * μ ^ 3) := by ring
        rw [h6]
        linarith
      have he : Real.exp (-(t * μ)) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
      have hex : Real.exp (-x) ≤ Real.exp (-1) / x := by
        rw [le_div_iff₀ hx, mul_comm]; exact mul_exp_neg_le x
      have hexp1 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg]
        have := Real.add_one_le_exp (1 : ℝ)
        rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith
      calc Real.exp (-(t * μ)) ≤ Real.exp (-1) / x := he.trans hex
        _ ≤ (1 / 2) / x := by gcongr
        _ = μ ^ 2 / n := by rw [hxdef]; field_simp
        _ ≤ (1 + μ ^ 2) / n := by gcongr; linarith
  · set μ : ℕ → ℝ := fun k => (k : ℝ) + 1 with hμdef
    have hμ1 : ∀ k, 1 ≤ μ k := fun k => by simp only [hμdef]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hγ : 0 < 3 * α - 2 := by linarith
    have hlim : Tendsto (fun k : ℕ => Real.exp (-1) / 2 * μ k ^ (3 * α - 2)) atTop atTop := by
      have h1 : Tendsto μ atTop atTop :=
        tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
      exact ((tendsto_rpow_atTop hγ).comp h1).const_mul_atTop (by positivity)
    refine tendsto_atTop_mono (fun k => ?_) hlim
    have hm1 := hμ1 k
    have hm : 0 < μ k := by linarith
    have hsk : sharpStep k = (μ k ^ 3)⁻¹ := rfl
    have hval : sharpMode k (sharpStep k) = 0 := by
      rw [sharpMode, div_self (sharpStep_pos k).ne', cutoff_one, mul_zero]
    change Real.exp (-1) / 2 * μ k ^ (3 * α - 2)
      ≤ |sharpMode k (sharpStep k) - Real.exp (-(sharpStep k * μ k))|
        / (sharpStep k ^ α * (1 + μ k ^ 2))
    rw [hval, zero_sub, abs_neg, abs_of_pos (Real.exp_pos _)]
    have hpowα : sharpStep k ^ α = (μ k ^ (3 * α))⁻¹ := by
      rw [hsk, Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hm.le]
      norm_num
    have hsplit : μ k ^ (3 * α - 2) = μ k ^ (3 * α) / μ k ^ 2 := by
      rw [Real.rpow_sub hm, Real.rpow_two]
    have he : Real.exp (-1) ≤ Real.exp (-(sharpStep k * μ k)) := by
      apply Real.exp_le_exp.mpr
      rw [hsk]
      have h3 : μ k ≤ μ k ^ 3 := by nlinarith
      have : (μ k ^ 3)⁻¹ * μ k ≤ 1 := by
        rw [inv_mul_le_iff₀ (by positivity)]; linarith
      linarith
    have hA : 0 < μ k ^ (3 * α) := Real.rpow_pos_of_pos hm _
    rw [hpowα, hsplit]
    rw [le_div_iff₀ (by positivity)]
    have h2 : 1 + μ k ^ 2 ≤ 2 * μ k ^ 2 := by nlinarith
    have : Real.exp (-1) / 2 * (μ k ^ (3 * α) / μ k ^ 2) * ((μ k ^ (3 * α))⁻¹ * (1 + μ k ^ 2))
        = Real.exp (-1) / 2 * ((1 + μ k ^ 2) / μ k ^ 2) := by
      field_simp
    rw [this]
    have h3 : (1 + μ k ^ 2) / μ k ^ 2 ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    calc Real.exp (-1) / 2 * ((1 + μ k ^ 2) / μ k ^ 2) ≤ Real.exp (-1) / 2 * 2 := by gcongr
      _ = Real.exp (-1) := by ring
      _ ≤ _ := he

end ChernoffProductNotes.QuantitativeNeklyudov
