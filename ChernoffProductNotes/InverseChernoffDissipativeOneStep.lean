import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

/-!
# One-step consistency from Chernoff rates: `s` versus `s^{2/3}`

The module has two parts. The first four results below are scalar (spectral) lemmas: they
concern one spectral value of a normal generator and are the formal core of the commuting case.
The last two results are Banach-space theorems without any commutativity assumption.

**Scalar spectral lemmas.** Scalar (spectral) form of the one-step consistency question behind the quantitative inversion of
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

**Banach-space theorems (no commutativity, `F(s)` need not be linear).** `X` is a real normed
space, `F s : X → X` has Lipschitz constant at most `1`, `Y` (a normed space with a bounded map
`ι : Y → X`) plays the role of `D(L²)` with a graph norm, and the strong rate
`‖F(t/n)ⁿ (ι y) − S t (ι y)‖ ≤ (C/n) ‖y‖` (`n ≥ 1`, `0 ≤ t ≤ T`) is assumed.
* `noncommuting_group_oneStep_linear`: for a group `S` restricting to `Y` with
  `‖S(−t)‖_{Y→Y} ≤ M` on `[0, T]`: `‖F s (ι y) − S s (ι y)‖ ≤ (4CM/T) s ‖y‖` for `0 < s ≤ T/4`.
* `yosida_precursor_defect`: for a strongly continuous contraction semigroup with generator data
  `S'(0⁺) f = f₁`, `S'(0⁺) f₁ = f₂` and a contractive resolvent `J = (I − rL)⁻¹`,
  `‖S r ((2I − J) f) − f‖ ≤ (3/2) r² ‖f₂‖`.
* `noncommuting_dissipative_oneStep_twoThirds`: for a contraction semigroup,
  `‖F s (ι y) − S s (ι y)‖ ≤ (3‖L₂‖ + 12 C max(1, T^{−2/3})) s^{2/3} ‖y‖` for
  `0 < s ≤ min(T/4, 1/8)`, where `L₂ = L² ∘ ι`.
By `dissipative_twoThirds_sharp_counterexample`, the exponent `2/3` cannot be improved even for
commuting self-adjoint data.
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

/-! ## Noncommuting Banach-space bounds

The scalar lemmas above concern a single spectral value. The two theorems below need neither
commutativity nor linearity of `F(s)`: they hold on an arbitrary real normed space `X` for maps
`F(s) : X → X` with Lipschitz constant at most `1`.

The domain `D(L²)` with a graph norm is modelled by a normed space `Y` with a bounded linear map
`ι : Y → X` (the inclusion); `L₁ = L ∘ ι` and `L₂ = L² ∘ ι` are bounded from `Y` to `X`. The
semigroup `S` enters only through its genuine properties: the semigroup law, `S 0 = id`, the
contraction bound, strong continuity, and the generator identity `S'(0⁺) v = L v` on the vectors
`ι y` and `L₁ y`; the resolvent `J_r = (I − rL)⁻¹` enters through `J_r (v − r L v) = v`, the
contraction bound `‖J_r‖ ≤ 1` and its restriction to `Y`. -/

section Banach

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma norm_apply_sub_apply_le_of_lipschitz {G : X → X} (hG : LipschitzWith 1 G) (a b : X) :
    ‖G a - G b‖ ≤ ‖a - b‖ := by
  have h := hG.dist_le_mul a b
  rw [dist_eq_norm, dist_eq_norm] at h
  simpa using h

/-- **One-step consistency for groups, linear rate, without commutativity.** Let `S` be a group of
bounded operators on `X` (`S 0 = id`, `S (a + b) = S a ∘ S b`) that restricts to `Y` (the domain
`D(L²)` with its graph norm), with `‖S(−t)‖_{Y→Y} ≤ M` for `0 ≤ t ≤ T`. Let `F s : X → X` have
Lipschitz constant at most `1`, and assume the strong rate
`‖F(t/n)ⁿ (ι y) − S t (ι y)‖ ≤ (C/n) ‖y‖` for all `n ≥ 1`, `0 ≤ t ≤ T`, `y ∈ Y`. Then for
`0 < s ≤ T/4`: `‖F s (ι y) − S s (ι y)‖ ≤ (4CM/T) s ‖y‖`. -/
theorem noncommuting_group_oneStep_linear (ι : Y →L[ℝ] X) (S : ℝ → X →L[ℝ] X)
    (SY : ℝ → Y →L[ℝ] Y) (hS0 : ∀ x, S 0 x = x) (hSadd : ∀ a b x, S (a + b) x = S a (S b x))
    (hSY : ∀ t y, ι (SY t y) = S t (ι y)) {T M C s : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (hs : 0 < s) (hsT : s ≤ T / 4) (hM : ∀ t, 0 ≤ t → t ≤ T → ∀ y, ‖SY (-t) y‖ ≤ M * ‖y‖)
    (F : ℝ → X → X) (hF : LipschitzWith 1 (F s))
    (hrate : ∀ n : ℕ, 1 ≤ n → ∀ t, 0 ≤ t → t ≤ T → ∀ y : Y,
      ‖(F (t / n))^[n] (ι y) - S t (ι y)‖ ≤ C / n * ‖y‖) (y : Y) :
    ‖F s (ι y) - S s (ι y)‖ ≤ 4 * C * M / T * s * ‖y‖ := by
  have hx : 4 ≤ T / s := by rw [le_div_iff₀ hs]; linarith
  obtain ⟨h4, hhalf⟩ := floor_sub_one_ge_half hx
  set N := ⌊T / s⌋₊ with hNdef
  set n := N - 1 with hndef
  have hNn : N = n + 1 := by omega
  have hnpos : (0 : ℝ) < n := by
    have : (0 : ℝ) < T / s / 2 := by positivity
    linarith
  have hNR : (N : ℝ) = n + 1 := by rw [hNn]; push_cast; ring
  have hNs : (N : ℝ) * s ≤ T := by
    have := Nat.floor_le (div_pos hT hs).le
    rw [← hNdef] at this
    rwa [le_div_iff₀ hs] at this
  have hns : (n : ℝ) * s ≤ T := by nlinarith
  set t₁ : ℝ := n * s with ht₁
  have ht₁0 : 0 ≤ t₁ := by positivity
  set g := SY (-t₁) y with hgdef
  have hg : ‖g‖ ≤ M * ‖y‖ := hM t₁ ht₁0 hns y
  have hιg : ι g = S (-t₁) (ι y) := hSY _ _
  have hback : S t₁ (ι g) = ι y := by
    rw [hιg, ← hSadd, add_neg_cancel, hS0]
  have hfwd : S ((N : ℝ) * s) (ι g) = S s (ι y) := by
    rw [hNR, show ((n : ℝ) + 1) * s = s + t₁ by rw [ht₁]; ring, hSadd, hback]
  have hiter : (F s)^[N] (ι g) = F s ((F s)^[n] (ι g)) := by
    rw [hNn, Function.iterate_succ_apply']
  have hr1 : ‖(F s)^[n] (ι g) - S t₁ (ι g)‖ ≤ C / n * ‖g‖ := by
    have h := hrate n (by omega) t₁ ht₁0 hns g
    rwa [show t₁ / n = s by rw [ht₁]; field_simp] at h
  have hr2 : ‖(F s)^[N] (ι g) - S ((N : ℝ) * s) (ι g)‖ ≤ C / N * ‖g‖ := by
    have h := hrate N (by omega) ((N : ℝ) * s) (by positivity) hNs g
    rwa [show (N : ℝ) * s / N = s by field_simp] at h
  have hCN : C / N ≤ C / n := div_le_div_of_nonneg_left hC hnpos (by rw [hNR]; linarith)
  have hgn : 0 ≤ ‖g‖ := norm_nonneg _
  have hdec : F s (ι y) - S s (ι y) = (F s (S t₁ (ι g)) - F s ((F s)^[n] (ι g)))
      + ((F s)^[N] (ι g) - S ((N : ℝ) * s) (ι g)) := by
    rw [hback, hiter, hfwd]; abel
  have h1 : ‖F s (S t₁ (ι g)) - F s ((F s)^[n] (ι g))‖ ≤ C / n * ‖g‖ := by
    refine (norm_apply_sub_apply_le_of_lipschitz hF _ _).trans ?_
    rw [norm_sub_rev]; exact hr1
  have hinv : (1 : ℝ) / n ≤ 2 * s / T := by
    rw [div_le_div_iff₀ hnpos hT]
    have : T / s / 2 * s = T / 2 := by field_simp
    nlinarith
  have hMy : 0 ≤ M * ‖y‖ := hgn.trans hg
  rw [hdec]
  calc ‖(F s (S t₁ (ι g)) - F s ((F s)^[n] (ι g)))
        + ((F s)^[N] (ι g) - S ((N : ℝ) * s) (ι g))‖
      ≤ C / n * ‖g‖ + C / N * ‖g‖ := (norm_add_le _ _).trans (add_le_add h1 hr2)
    _ ≤ C / n * ‖g‖ + C / n * ‖g‖ := by gcongr
    _ = 2 * C * (1 / n) * ‖g‖ := by ring
    _ ≤ 2 * C * (2 * s / T) * (M * ‖y‖) := by gcongr
    _ = 4 * C * M / T * s * ‖y‖ := by ring

/-- The orbit of a semigroup has the right derivative `S u v'` at every `u ≥ 0` once it has the
right derivative `v'` at `0`. -/
lemma hasDerivWithinAt_orbit (S : ℝ → X →L[ℝ] X)
    (hSadd : ∀ a b, 0 ≤ a → 0 ≤ b → ∀ x, S (a + b) x = S a (S b x)) {v v' : X}
    (hd : HasDerivWithinAt (fun u => S u v) v' (Ici 0) 0) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivWithinAt (fun x => S x v) (S u v') (Ici u) u := by
  have h1 : HasDerivWithinAt (fun h => S u (S h v)) (S u v') (Ici 0) 0 :=
    (S u).hasFDerivAt.comp_hasDerivWithinAt 0 hd
  have h2 : HasDerivWithinAt (fun h => S u (S h v)) (S u v') (Ici 0) (u - u) := by
    rwa [sub_self]
  have hh : HasDerivWithinAt (fun x : ℝ => x - u) 1 (Ici u) u :=
    (hasDerivWithinAt_id u (Ici u)).sub_const u
  have hmaps : MapsTo (fun x : ℝ => x - u) (Ici u) (Ici 0) :=
    fun x hx => by simp only [mem_Ici] at hx ⊢; linarith
  have h3 := HasDerivWithinAt.scomp (h := fun x : ℝ => x - u) u h2 hh hmaps
  rw [one_smul] at h3
  refine h3.congr_of_mem (fun x hx => ?_) (mem_Ici.2 le_rfl)
  simp only [Function.comp_apply, id]
  rw [← hSadd u (x - u) hu (by simp only [mem_Ici] at hx; linarith), add_sub_cancel]

/-- **Yosida precursor defect.** Let `S` be a contraction semigroup on `X` (`S 0 = id`, semigroup
law, `‖S u‖ ≤ 1`, strongly continuous), let `f` lie in `D(L²)` in the sense that the orbit of `f`
has right derivative `f₁ = L f` at `0` and the orbit of `f₁` has right derivative `f₂ = L² f`
at `0`, and let `J = (I − rL)⁻¹` (`r > 0`, `‖J‖ ≤ 1`) satisfy the resolvent identities
`J (f − r f₁) = f`, `J (f₁ − r f₂) = f₁`. Then the precursor `g = (2I − J) f` satisfies
`‖S r g − f‖ ≤ (3/2) r² ‖L² f‖`. -/
theorem yosida_precursor_defect (S : ℝ → X →L[ℝ] X) (hS0 : ∀ x, S 0 x = x)
    (hSadd : ∀ a b, 0 ≤ a → 0 ≤ b → ∀ x, S (a + b) x = S a (S b x))
    (hS : ∀ u, 0 ≤ u → ‖S u‖ ≤ 1) (hcont : ∀ x, ContinuousOn (fun u => S u x) (Ici 0))
    {f f₁ f₂ : X} (hd₀ : HasDerivWithinAt (fun u => S u f) f₁ (Ici 0) 0)
    (hd₁ : HasDerivWithinAt (fun u => S u f₁) f₂ (Ici 0) 0) (J : X →L[ℝ] X) (hJ : ‖J‖ ≤ 1)
    {r : ℝ} (hr : 0 < r) (hres₀ : J (f - r • f₁) = f) (hres₁ : J (f₁ - r • f₂) = f₁) :
    ‖S r ((2 : ℝ) • f - J f) - f‖ ≤ 3 / 2 * r ^ 2 * ‖f₂‖ := by
  -- Taylor remainder `ψ(x) = S x f − x S x f₁ − f`, `ψ'(x) = −x S x f₂`
  set ψ : ℝ → X := fun x => S x f - x • S x f₁ - f with hψ
  have hψd : ∀ x ∈ Ico (0 : ℝ) r, HasDerivWithinAt ψ (-(x • S x f₂)) (Ici x) x := by
    intro x hx
    have a := hasDerivWithinAt_orbit S hSadd hd₀ hx.1
    have b := hasDerivWithinAt_orbit S hSadd hd₁ hx.1
    have c : HasDerivWithinAt (fun y : ℝ => y • S y f₁) (x • S x f₂ + (1 : ℝ) • S x f₁)
        (Ici x) x := (hasDerivWithinAt_id x (Ici x)).smul b
    have d := (a.sub c).sub_const f
    have e : S x f₁ - (x • S x f₂ + (1 : ℝ) • S x f₁) = -(x • S x f₂) := by
      rw [one_smul]; abel
    rw [e] at d
    exact d
  have hψc : ContinuousOn ψ (Icc 0 r) := by
    have hs : Icc (0 : ℝ) r ⊆ Ici 0 := Icc_subset_Ici_self
    exact (((hcont f).mono hs).sub (continuousOn_id.smul ((hcont f₁).mono hs))).sub
      continuousOn_const
  have hψ0 : ‖ψ 0‖ ≤ (0 : ℝ) ^ 2 / 2 * ‖f₂‖ := by
    simp [hψ, hS0]
  have hB : ∀ x, HasDerivAt (fun x : ℝ => x ^ 2 / 2 * ‖f₂‖) (x * ‖f₂‖) x := by
    intro x
    have := ((hasDerivAt_pow 2 x).div_const 2).mul_const ‖f₂‖
    convert this using 1; push_cast; ring
  have hbound : ∀ x ∈ Ico (0 : ℝ) r, ‖-(x • S x f₂)‖ ≤ x * ‖f₂‖ := by
    intro x hx
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hx.1]
    refine mul_le_mul_of_nonneg_left ?_ hx.1
    calc ‖S x f₂‖ ≤ ‖S x‖ * ‖f₂‖ := (S x).le_opNorm f₂
      _ ≤ 1 * ‖f₂‖ := by gcongr; exact hS x hx.1
      _ = ‖f₂‖ := one_mul _
  have htaylor := image_norm_le_of_norm_deriv_right_le_deriv_boundary hψc hψd hψ0 hB hbound
    ⟨hr.le, le_rfl⟩
  -- algebra with the resolvent
  have hJf : J f = f + r • J f₁ := by
    have := hres₀; rw [map_sub, map_smul] at this
    exact sub_eq_iff_eq_add.mp this
  have hJf₁ : J f₁ = f₁ + r • J f₂ := by
    have := hres₁; rw [map_sub, map_smul] at this
    exact sub_eq_iff_eq_add.mp this
  have hg : (2 : ℝ) • f - J f = f - r • f₁ - (r ^ 2) • J f₂ := by
    rw [hJf, hJf₁, smul_add, smul_smul]; module
  have hdec : S r ((2 : ℝ) • f - J f) - f = ψ r - (r ^ 2) • S r (J f₂) := by
    rw [hg, hψ]; simp only [map_sub, map_smul]; abel
  have hJ2 : ‖S r (J f₂)‖ ≤ ‖f₂‖ := by
    calc ‖S r (J f₂)‖ ≤ ‖S r‖ * ‖J f₂‖ := (S r).le_opNorm _
      _ ≤ 1 * (‖J‖ * ‖f₂‖) := by
          gcongr
          · exact hS r hr.le
          · exact J.le_opNorm f₂
      _ ≤ 1 * (1 * ‖f₂‖) := by gcongr
      _ = ‖f₂‖ := by ring
  rw [hdec]
  calc ‖ψ r - (r ^ 2) • S r (J f₂)‖ ≤ ‖ψ r‖ + ‖(r ^ 2) • S r (J f₂)‖ := norm_sub_le _ _
    _ ≤ r ^ 2 / 2 * ‖f₂‖ + r ^ 2 * ‖f₂‖ := by
        gcongr
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        gcongr
    _ = 3 / 2 * r ^ 2 * ‖f₂‖ := by ring

set_option maxHeartbeats 1600000 in
/-- **One-step consistency for contraction semigroups, rate `s^{2/3}`, without commutativity.**
Hypotheses on the semigroup and resolvent as in `yosida_precursor_defect`, for every `y ∈ Y`
(with `f = ι y`, `f₁ = L₁ y`, `f₂ = L₂ y`), and `J_r` restricts to a contraction `JY r` of `Y`.
Let `F s : X → X` have Lipschitz constant at most `1` and satisfy the strong rate
`‖F(t/n)ⁿ (ι y) − S t (ι y)‖ ≤ (C/n) ‖y‖` (`n ≥ 1`, `0 ≤ t ≤ T`, `y ∈ Y`). Then for
`0 < s ≤ min(T/4, 1/8)`:
`‖F s (ι y) − S s (ι y)‖ ≤ (3‖L₂‖ + 12 C max(1, T^{−2/3})) s^{2/3} ‖y‖`.
The proof compares with `S((N−1)s)` applied to the precursor `(2I − J_r) ι y`, `r = (N−1)s`,
`N = ⌊min(T/s, s^{−2/3})⌋`. -/
theorem noncommuting_dissipative_oneStep_twoThirds (ι L₁ L₂ : Y →L[ℝ] X) (S : ℝ → X →L[ℝ] X)
    (J : ℝ → X →L[ℝ] X) (JY : ℝ → Y →L[ℝ] Y) (hS0 : ∀ x, S 0 x = x)
    (hSadd : ∀ a b, 0 ≤ a → 0 ≤ b → ∀ x, S (a + b) x = S a (S b x))
    (hS : ∀ u, 0 ≤ u → ‖S u‖ ≤ 1) (hcont : ∀ x, ContinuousOn (fun u => S u x) (Ici 0))
    (hgen₀ : ∀ y, HasDerivWithinAt (fun u => S u (ι y)) (L₁ y) (Ici 0) 0)
    (hgen₁ : ∀ y, HasDerivWithinAt (fun u => S u (L₁ y)) (L₂ y) (Ici 0) 0)
    (hJ : ∀ r, 0 < r → ‖J r‖ ≤ 1)
    (hres₀ : ∀ r, 0 < r → ∀ y, J r (ι y - r • L₁ y) = ι y)
    (hres₁ : ∀ r, 0 < r → ∀ y, J r (L₁ y - r • L₂ y) = L₁ y)
    (hJY : ∀ r, 0 < r → ∀ y, ι (JY r y) = J r (ι y)) (hJYn : ∀ r, 0 < r → ‖JY r‖ ≤ 1)
    (F : ℝ → X → X) {T C s : ℝ} (hT : 0 < T) (hC : 0 ≤ C) (hs : 0 < s) (hsT : s ≤ T / 4)
    (hs8 : s ≤ 1 / 8) (hF : LipschitzWith 1 (F s))
    (hrate : ∀ n : ℕ, 1 ≤ n → ∀ t, 0 ≤ t → t ≤ T → ∀ y : Y,
      ‖(F (t / n))^[n] (ι y) - S t (ι y)‖ ≤ C / n * ‖y‖) (y : Y) :
    ‖F s (ι y) - S s (ι y)‖
      ≤ (3 * ‖L₂‖ + 12 * C * max 1 (T ^ ((2 : ℝ) / 3))⁻¹) * s ^ ((2 : ℝ) / 3) * ‖y‖ := by
  -- cube roots
  set ρ := s ^ ((1 : ℝ) / 3) with hρdef
  set τ := T ^ ((1 : ℝ) / 3) with hτdef
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hs _
  have hτ : 0 < τ := Real.rpow_pos_of_pos hT _
  have hρ3 : ρ ^ 3 = s := by
    rw [hρdef, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num
  have hτ3 : τ ^ 3 = T := by
    rw [hτdef, ← Real.rpow_natCast, ← Real.rpow_mul hT.le]; norm_num
  have hρ2 : s ^ ((2 : ℝ) / 3) = ρ ^ 2 := by
    rw [hρdef, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num
  have hτ2 : T ^ ((2 : ℝ) / 3) = τ ^ 2 := by
    rw [hτdef, ← Real.rpow_natCast, ← Real.rpow_mul hT.le]; norm_num
  rw [hρ2, hτ2]
  have hρτ : ρ ≤ τ := Real.rpow_le_rpow hs.le (by linarith) (by norm_num)
  have hρhalf : ρ ≤ 1 / 2 := by
    by_contra h
    push Not at h
    have : (1 / 2 : ℝ) ^ 3 < ρ ^ 3 := by gcongr
    rw [hρ3] at this
    norm_num at this
    linarith
  -- the number of steps
  set x := min (T / s) (ρ ^ 2)⁻¹ with hxdef
  have hTs4 : 4 ≤ T / s := by rw [le_div_iff₀ hs]; linarith
  have hρ24 : 4 ≤ (ρ ^ 2)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (by positivity)]
    nlinarith
  have hx4 : 4 ≤ x := le_min hTs4 hρ24
  obtain ⟨h4, hhalf⟩ := floor_sub_one_ge_half hx4
  set N := ⌊x⌋₊ with hNdef
  set n := N - 1 with hndef
  have hNn : N = n + 1 := by omega
  have hNR : (N : ℝ) = n + 1 := by rw [hNn]; push_cast; ring
  have hxpos : 0 < x := by linarith
  have hnpos : (0 : ℝ) < n := by
    have : (0 : ℝ) < x / 2 := by positivity
    linarith
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hxpos.le
  have hNs : (N : ℝ) * s ≤ T := by
    have : x ≤ T / s := min_le_left _ _
    have h2 : (N : ℝ) ≤ T / s := hNx.trans this
    rwa [le_div_iff₀ hs] at h2
  have hns : (n : ℝ) * s ≤ T := by nlinarith
  set r : ℝ := n * s with hrdef
  have hr : 0 < r := by positivity
  have hrρ : r ≤ ρ := by
    have h1 : (n : ℝ) ≤ (ρ ^ 2)⁻¹ := by
      have : x ≤ (ρ ^ 2)⁻¹ := min_le_right _ _
      linarith
    have h2 : r ≤ (ρ ^ 2)⁻¹ * s := by rw [hrdef]; gcongr
    have h3 : (ρ ^ 2)⁻¹ * s = ρ := by rw [← hρ3]; field_simp
    linarith
  -- the precursor
  set g : Y := (2 : ℝ) • y - JY r y with hgdef
  have hιg : ι g = (2 : ℝ) • ι y - J r (ι y) := by
    rw [hgdef, map_sub, map_smul, hJY r hr]
  have hgn : ‖g‖ ≤ 3 * ‖y‖ := by
    calc ‖g‖ ≤ ‖(2 : ℝ) • y‖ + ‖JY r y‖ := norm_sub_le _ _
      _ ≤ 2 * ‖y‖ + 1 * ‖y‖ := by
          rw [norm_smul]; norm_num
          calc ‖JY r y‖ ≤ ‖JY r‖ * ‖y‖ := (JY r).le_opNorm y
            _ ≤ 1 * ‖y‖ := by gcongr; exact hJYn r hr
            _ = ‖y‖ := one_mul _
      _ = 3 * ‖y‖ := by ring
  have hdef : ‖S r (ι g) - ι y‖ ≤ 3 / 2 * r ^ 2 * ‖L₂ y‖ := by
    rw [hιg]
    exact yosida_precursor_defect S hS0 hSadd hS hcont (hgen₀ y) (hgen₁ y) (J r) (hJ r hr) hr
      (hres₀ r hr y) (hres₁ r hr y)
  set D := ‖S r (ι g) - ι y‖ with hDdef
  have hD : D ≤ 3 / 2 * ρ ^ 2 * (‖L₂‖ * ‖y‖) := by
    refine hdef.trans ?_
    have : r ^ 2 ≤ ρ ^ 2 := by gcongr
    gcongr
    exact L₂.le_opNorm y
  -- the four-term decomposition
  have hfwd : S ((N : ℝ) * s) (ι g) = S s (S r (ι g)) := by
    rw [hNR, show ((n : ℝ) + 1) * s = s + r by rw [hrdef]; ring, hSadd s r hs.le hr.le]
  have hiter : (F s)^[N] (ι g) = F s ((F s)^[n] (ι g)) := by
    rw [hNn, Function.iterate_succ_apply']
  have hr1 : ‖(F s)^[n] (ι g) - S r (ι g)‖ ≤ C / n * ‖g‖ := by
    have h := hrate n (by omega) r hr.le hns g
    rwa [show r / n = s by rw [hrdef]; field_simp] at h
  have hr2 : ‖(F s)^[N] (ι g) - S ((N : ℝ) * s) (ι g)‖ ≤ C / N * ‖g‖ := by
    have h := hrate N (by omega) ((N : ℝ) * s) (by positivity) hNs g
    rwa [show (N : ℝ) * s / N = s by field_simp] at h
  have hCN : C / N ≤ C / n := div_le_div_of_nonneg_left hC hnpos (by rw [hNR]; linarith)
  have hdec : F s (ι y) - S s (ι y) = (F s (ι y) - F s (S r (ι g)))
      + (F s (S r (ι g)) - F s ((F s)^[n] (ι g)))
      + ((F s)^[N] (ι g) - S ((N : ℝ) * s) (ι g)) + S s (S r (ι g) - ι y) := by
    have key : S s (S r (ι g) - ι y) = S s (S r (ι g)) - S s (ι y) := map_sub _ _ _
    rw [hiter, hfwd, key]; abel
  have t1 : ‖F s (ι y) - F s (S r (ι g))‖ ≤ D := by
    refine (norm_apply_sub_apply_le_of_lipschitz hF _ _).trans ?_
    rw [norm_sub_rev]
  have t2 : ‖F s (S r (ι g)) - F s ((F s)^[n] (ι g))‖ ≤ C / n * ‖g‖ := by
    refine (norm_apply_sub_apply_le_of_lipschitz hF _ _).trans ?_
    rw [norm_sub_rev]; exact hr1
  have t4 : ‖S s (S r (ι g) - ι y)‖ ≤ D := by
    calc ‖S s (S r (ι g) - ι y)‖ ≤ ‖S s‖ * D := (S s).le_opNorm _
      _ ≤ 1 * D := by gcongr; exact hS s hs.le
      _ = D := one_mul _
  -- `1/n ≤ 2/x ≤ 2 ρ² max(1, τ⁻²)`
  have hinvx : 1 / x ≤ ρ ^ 2 * max 1 (τ ^ 2)⁻¹ := by
    rcases min_choice (T / s) (ρ ^ 2)⁻¹ with h | h
    · rw [← hxdef] at h
      rw [h, one_div_div, ← hρ3, ← hτ3]
      calc ρ ^ 3 / τ ^ 3 = ρ ^ 2 * (τ ^ 2)⁻¹ * (ρ / τ) := by field_simp
        _ ≤ ρ ^ 2 * (τ ^ 2)⁻¹ * 1 := by
            gcongr
            rw [div_le_one hτ]; exact hρτ
        _ ≤ ρ ^ 2 * max 1 (τ ^ 2)⁻¹ := by rw [mul_one]; gcongr; exact le_max_right _ _
    · rw [← hxdef] at h
      rw [h, one_div, inv_inv]
      calc ρ ^ 2 = ρ ^ 2 * 1 := (mul_one _).symm
        _ ≤ ρ ^ 2 * max 1 (τ ^ 2)⁻¹ := by gcongr; exact le_max_left _ _
  have hinv : (1 : ℝ) / n ≤ 2 * (ρ ^ 2 * max 1 (τ ^ 2)⁻¹) := by
    have : (1 : ℝ) / n ≤ 2 * (1 / x) := by
      rw [div_le_iff₀ hnpos]
      have : 2 * (1 / x) * (x / 2) = 1 := by field_simp
      nlinarith
    linarith
  have hy0 := norm_nonneg y
  have hg0 := norm_nonneg g
  have hm0 : 0 ≤ max 1 (τ ^ 2)⁻¹ := (zero_le_one).trans (le_max_left _ _)
  rw [hdec]
  calc ‖(F s (ι y) - F s (S r (ι g))) + (F s (S r (ι g)) - F s ((F s)^[n] (ι g)))
        + ((F s)^[N] (ι g) - S ((N : ℝ) * s) (ι g)) + S s (S r (ι g) - ι y)‖
      ≤ D + C / n * ‖g‖ + C / N * ‖g‖ + D := by
        refine (norm_add_le _ _).trans (add_le_add ?_ t4)
        refine (norm_add_le _ _).trans (add_le_add ?_ hr2)
        exact (norm_add_le _ _).trans (add_le_add t1 t2)
    _ ≤ D + C / n * ‖g‖ + C / n * ‖g‖ + D := by gcongr
    _ = 2 * D + 2 * C * (1 / n) * ‖g‖ := by ring
    _ ≤ 2 * (3 / 2 * ρ ^ 2 * (‖L₂‖ * ‖y‖))
          + 2 * C * (2 * (ρ ^ 2 * max 1 (τ ^ 2)⁻¹)) * (3 * ‖y‖) := by gcongr
    _ = (3 * ‖L₂‖ + 12 * C * max 1 (τ ^ 2)⁻¹) * ρ ^ 2 * ‖y‖ := by ring

end Banach

end ChernoffProductNotes.QuantitativeNeklyudov
