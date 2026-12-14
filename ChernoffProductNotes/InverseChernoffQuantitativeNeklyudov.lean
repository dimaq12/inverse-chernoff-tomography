import Mathlib
import FracLap.Core.C0Semigroup

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.deprecated false

/-!
# A quantitative inversion of Chernoff's theorem

A. Yu. Neklyudov (Mat. Zametki 83:4 (2008), 581–589, "Inversion of Chernoff's theorem") proves:
if `F(0) = I`, `‖F(s)‖ ≤ e^{as}`, the limits `lim_k F(t/n_k)^{n_k p} f` exist for `f` in a dense
set and all `p ∈ ℚ₊` (`n_k` a subsequence of `n!`), and `D(F'(0))` is dense, then there is a
`C₀`-semigroup `T` whose generator `Z` extends `F'(0)` and `T_{tp} f = lim F(t/n_k)^{n_k p} f`.
Existence of `F'(0)` on a dense set is a hypothesis there; the result has no rates. This module
gives quantitative statements and shows where the naive quantitative converse fails.

**Part A. Bounded case, operator norm (any normed `ℝ`-algebra, no exponentials).**
* `pow_sub_pow_eq_sum`, `nsmul_norm_sub_le`: `n‖A − B‖ ≤ ‖Aⁿ − Bⁿ‖ + ‖A − B‖(β∑ε + nγ(β+1))`.
* `chernoff_rate_forces_quadratic_tangency_at`, `chernoff_rate_forces_quadratic_tangency`:
  if `‖F(t/n)ⁿ − S(t)‖ ≤ C/n` for all `n ≥ 1`, `t ∈ [0, T]`, where `S(r)^m = S(mr)`,
  `‖S(r)‖ ≤ β`, `‖S(r) − 1‖ ≤ λr`, then `‖F(s) − S(s)‖ ≤ K s²` for `0 < s ≤ s₀`, with explicit
  `K`, `s₀`. No power bound on `F` is needed.
* `chernoff_rate_forces_generator_tangency`: hence `‖F(s) − 1 − sL‖ ≤ K' s²`.
* `norm_pow_sub_pow_le_of_bounds`, `chernoff_rate_of_quadratic_tangency`: the converse (Chernoff
  with rate `MβK t²/n`). Together: uniform `O(1/n)` rate ⇔ `F(s) = S(s) + O(s²)`.

**Part B. Averaged tangency in the strong topology.**
* `sum_pow_apply_sub`, `cesaro_mean_eq`, `cesaro_tangency`: the Cesàro mean
  `n⁻¹∑_{k<n} F(τ)ᵏ τ⁻¹(F(τ) − 1) f` (`τ = t/n`) equals `t⁻¹(F(t/n)ⁿ f − f)`, so it is within
  `‖F(t/n)ⁿ f − S(t) f‖/t + ‖t⁻¹(S(t)f − f) − g‖` of any `g`.
* FracLap `C₀`-contraction semigroups: `semigroup_first_order`, `semigroup_second_order`
  (`‖S(t)f − f − tLf‖ ≤ t²‖L²f‖`), `cesaro_tangency_semigroup` (Cesàro mean within
  `δ/t + t‖L²f‖` of `Lf`), and `tangency_from_rate_at_one` (a rate `C t²/n` valid at `n = 1`
  already is pointwise tangency, so that rate form is degenerate).

**Part C. Counterexamples.**
* `strong_rate_without_tangency`: on `ℓ^∞(ℕ)` the sign-flip multipliers `w_τ` are power bounded,
  `‖w_{t/n}ⁿ h − h‖ ≤ 2t/n`, but `τ⁻¹(w_τ h − h)` has no limit (`signFlip_no_rate`:
  `‖w_τ h − h‖ ≥ τ`). A strong `O(1/n)` rate on a vector does not give pointwise tangency on it.
  `signFlip_pow_odd_far`: the operator-norm rate fails, consistent with Part A.
* `rational_sampling_without_derivative`: `F(τ) = ±1` (rational/irrational) reproduces exactly
  the data `F(p/n)ⁿ = 1` for all `p ∈ ℚ` while `F` is not differentiable at `0`: without the
  density of `D(F'(0))`, the conclusion of Neklyudov's theorem says nothing about `F` (his theorem
  itself still holds here, trivially).

References: P. R. Chernoff, J. Funct. Anal. 2 (1968) 238–242; A. Yu. Neklyudov, Math. Notes 83
(2008) 530–538.
-/

open Filter Topology Set

namespace ChernoffProductNotes.QuantitativeNeklyudov

section Algebra

variable {R : Type*} [NormedRing R] [NormOneClass R]

/-- Noncommutative telescoping: `Aⁿ − Bⁿ = ∑_{j<n} Aʲ (A − B) B^{n-1-j}`. -/
theorem pow_sub_pow_eq_sum (A B : R) (n : ℕ) :
    A ^ n - B ^ n = ∑ j ∈ Finset.range n, A ^ j * (A - B) * B ^ (n - 1 - j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : ∑ j ∈ Finset.range n, A ^ j * (A - B) * B ^ (n + 1 - 1 - j)
        = (∑ j ∈ Finset.range n, A ^ j * (A - B) * B ^ (n - 1 - j)) * B := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < n := Finset.mem_range.mp hj
      have : n + 1 - 1 - j = (n - 1 - j) + 1 := by omega
      rw [this, pow_succ, mul_assoc (A ^ j * (A - B))]
    rw [h1, ← ih, show n + 1 - 1 - n = 0 by omega, pow_zero, mul_one, pow_succ, pow_succ]
    noncomm_ring

/-- Each telescoping summand is `D` up to explicit errors. -/
lemma summand_sub_le (A B : R) {j m : ℕ} {e β γ : ℝ} (he : ‖A ^ j - B ^ j‖ ≤ e)
    (hβ : ‖B ^ m‖ ≤ β) (hγj : ‖B ^ j - 1‖ ≤ γ) (hγm : ‖B ^ m - 1‖ ≤ γ) :
    ‖A ^ j * (A - B) * B ^ m - (A - B)‖ ≤ ‖A - B‖ * (β * e + (γ * β + γ)) := by
  set D := A - B
  have hid : A ^ j * D * B ^ m - D
      = (A ^ j - B ^ j) * D * B ^ m + (B ^ j - 1) * D * B ^ m + D * (B ^ m - 1) := by
    noncomm_ring
  rw [hid]
  have h0 : 0 ≤ ‖D‖ := norm_nonneg _
  have hb0 : 0 ≤ β := (norm_nonneg _).trans hβ
  have t1 : ‖(A ^ j - B ^ j) * D * B ^ m‖ ≤ e * ‖D‖ * β := by
    refine (norm_mul_le _ _).trans ?_
    refine mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right he h0)) hβ
      (norm_nonneg _) ?_
    exact mul_nonneg ((norm_nonneg _).trans he) h0
  have t2 : ‖(B ^ j - 1) * D * B ^ m‖ ≤ γ * ‖D‖ * β := by
    refine (norm_mul_le _ _).trans ?_
    refine mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hγj h0)) hβ
      (norm_nonneg _) ?_
    exact mul_nonneg ((norm_nonneg _).trans hγj) h0
  have t3 : ‖D * (B ^ m - 1)‖ ≤ ‖D‖ * γ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hγm h0)
  calc _ ≤ ‖(A ^ j - B ^ j) * D * B ^ m‖ + ‖(B ^ j - 1) * D * B ^ m‖ + ‖D * (B ^ m - 1)‖ :=
        norm_add₃_le
    _ ≤ e * ‖D‖ * β + γ * ‖D‖ * β + ‖D‖ * γ := by gcongr
    _ = ‖D‖ * (β * e + (γ * β + γ)) := by ring

/-- **Key lower estimate.** If the powers of `A` shadow those of `B` up to `ε j`, and the powers
of `B` stay `β`-bounded and `γ`-close to `1`, then `Aⁿ − Bⁿ` is `n (A − B)` up to an error that is
*linear* in `‖A − B‖` with coefficient `β ∑ ε + n γ (β + 1)`. -/
theorem norm_pow_sub_pow_sub_nsmul_le (A B : R) (n : ℕ) (ε : ℕ → ℝ) {β γ : ℝ}
    (hε : ∀ j < n, ‖A ^ j - B ^ j‖ ≤ ε j) (hβ : ∀ m < n, ‖B ^ m‖ ≤ β)
    (hγ : ∀ m < n, ‖B ^ m - 1‖ ≤ γ) :
    ‖(A ^ n - B ^ n) - n • (A - B)‖
      ≤ ‖A - B‖ * (β * ∑ j ∈ Finset.range n, ε j + n * (γ * β + γ)) := by
  have hsum : n • (A - B) = ∑ _j ∈ Finset.range n, (A - B) := by
    rw [Finset.sum_const, Finset.card_range]
  rw [pow_sub_pow_eq_sum, hsum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j ∈ Finset.range n, ‖A ^ j * (A - B) * B ^ (n - 1 - j) - (A - B)‖
      ≤ ∑ j ∈ Finset.range n, ‖A - B‖ * (β * ε j + (γ * β + γ)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        exact summand_sub_le A B (hε j hj') (hβ _ (by omega)) (hγ j hj') (hγ _ (by omega))
    _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]

/-- **Lower bound.** `n ‖A − B‖ ≤ ‖Aⁿ − Bⁿ‖ + ‖A − B‖ (β ∑ ε + n γ (β + 1))`. -/
theorem nsmul_norm_sub_le [NormedAlgebra ℝ R] (A B : R) (n : ℕ) (ε : ℕ → ℝ) {β γ : ℝ}
    (hε : ∀ j < n, ‖A ^ j - B ^ j‖ ≤ ε j) (hβ : ∀ m < n, ‖B ^ m‖ ≤ β)
    (hγ : ∀ m < n, ‖B ^ m - 1‖ ≤ γ) :
    n * ‖A - B‖ ≤ ‖A ^ n - B ^ n‖
      + ‖A - B‖ * (β * ∑ j ∈ Finset.range n, ε j + n * (γ * β + γ)) := by
  have h := norm_pow_sub_pow_sub_nsmul_le A B n ε hε hβ hγ
  have h2 : ‖n • (A - B)‖ ≤ ‖A ^ n - B ^ n‖ + ‖(A ^ n - B ^ n) - n • (A - B)‖ := by
    have := norm_sub_le (A ^ n - B ^ n) ((A ^ n - B ^ n) - n • (A - B))
    simpa using this
  have h3 : ‖n • (A - B)‖ = n * ‖A - B‖ := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
  linarith

/-- Harmonic sums against `√n`: `∑_{j<n} 1/j ≤ 2√n` (the `j = 0` term is `1/0 = 0`). -/
lemma sum_range_one_div_le_two_sqrt (n : ℕ) :
    ∑ j ∈ Finset.range n, (1 : ℝ) / j ≤ 2 * Real.sqrt n := by
  have key : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), (1 : ℝ) / j ≤ 2 * Real.sqrt m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      set a := Real.sqrt ((m : ℝ) + 1)
      set b := Real.sqrt (m : ℝ)
      have ha2 : a ^ 2 = (m : ℝ) + 1 := Real.sq_sqrt (by positivity)
      have hb2 : b ^ 2 = (m : ℝ) := Real.sq_sqrt (by positivity)
      have hb0 : 0 ≤ b := Real.sqrt_nonneg _
      have ha1 : 1 ≤ a := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_le_sqrt (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
      have hba : b ≤ a := Real.sqrt_le_sqrt (by linarith)
      have hstep : (1 : ℝ) / ((m : ℝ) + 1) ≤ 2 * (a - b) := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr hba),
          mul_nonneg (sub_nonneg.mpr hba) hb0]
      push_cast
      linarith
  rcases n with _ | m
  · simp
  · refine (key m).trans ?_
    gcongr
    simp

variable [NormedAlgebra ℝ R]

/-- **Quantitative inversion, explicit form.** Let `S` be a reference family with
`S(r)^m = S(mr)`, `‖S(r)‖ ≤ β` and `‖S(r) − 1‖ ≤ λ r` on `[0, T]` (for instance `S(r) = e^{rL}`).
If the Chernoff products converge in operator norm at rate `C/j`, uniformly for `t ∈ [0, T]`,
then for any step `s` and any `n` with `ns ≤ T`, `4λ(β+1)ns ≤ 1`, `8βC√n ≤ n`:
`‖F(s) − S(s)‖ ≤ 2C/n²`. No power bound on `F` is assumed. -/
theorem chernoff_rate_forces_quadratic_tangency_at (F S : ℝ → R) {T C β lam s : ℝ} {n : ℕ}
    (hC : 0 ≤ C) (hβ : 0 ≤ β) (hlam : 0 ≤ lam)
    (hS_pow : ∀ (m : ℕ) (r : ℝ), S r ^ m = S (m * r))
    (hS_bd : ∀ r ∈ Icc 0 T, ‖S r‖ ≤ β)
    (hS_lip : ∀ r ∈ Icc 0 T, ‖S r - 1‖ ≤ lam * r)
    (hrate : ∀ j : ℕ, 0 < j → ∀ t ∈ Icc 0 T, ‖F (t / j) ^ j - S t‖ ≤ C / j)
    (hs : 0 < s) (hn : 0 < n) (hnT : n * s ≤ T) (hlip : 4 * lam * (β + 1) * (n * s) ≤ 1)
    (hsq : 8 * β * C * Real.sqrt n ≤ n) :
    ‖F s - S s‖ ≤ 2 * C / (n : ℝ) ^ 2 := by
  set A := F s
  set B := S s
  have hmem : ∀ m : ℕ, m ≤ n → (m : ℝ) * s ∈ Icc 0 T := fun m hm =>
    ⟨by positivity, le_trans (by gcongr) hnT⟩
  have hFj : ∀ j : ℕ, 0 < j → F ((j * s) / j) = A := by
    intro j hj
    congr 1
    field_simp
  have hε : ∀ j < n, ‖A ^ j - B ^ j‖ ≤ C / j := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; simp
    · have := hrate j hpos (j * s) (hmem j hj.le)
      rwa [hFj j hpos, ← hS_pow] at this
  have hβ' : ∀ m < n, ‖B ^ m‖ ≤ β := fun m hm => by
    rw [hS_pow]; exact hS_bd _ (hmem m hm.le)
  have hγ' : ∀ m < n, ‖B ^ m - 1‖ ≤ lam * (n * s) := fun m hm => by
    rw [hS_pow]
    refine (hS_lip _ (hmem m hm.le)).trans ?_
    gcongr
  have hmain := nsmul_norm_sub_le A B n (fun j => C / j) hε hβ' hγ'
  have hAn : ‖A ^ n - B ^ n‖ ≤ C / n := by
    have := hrate n hn (n * s) (hmem n le_rfl)
    rwa [hFj n hn, ← hS_pow] at this
  have hsum : β * ∑ j ∈ Finset.range n, C / (j : ℝ) ≤ n / 4 := by
    have h1 : ∑ j ∈ Finset.range n, C / (j : ℝ) = C * ∑ j ∈ Finset.range n, (1 : ℝ) / j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    have h2 := sum_range_one_div_le_two_sqrt n
    have h3 : β * (C * ∑ j ∈ Finset.range n, (1 : ℝ) / j) ≤ β * (C * (2 * Real.sqrt n)) := by
      gcongr
    nlinarith
  have hgam : (n : ℝ) * (lam * (n * s) * β + lam * (n * s)) ≤ n / 4 := by
    have : lam * (n * s) * β + lam * (n * s) ≤ 1 / 4 := by nlinarith
    have hn0 : (0 : ℝ) ≤ n := by positivity
    nlinarith
  have hD : 0 ≤ ‖A - B‖ := norm_nonneg _
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hcoef : ‖A - B‖ * (β * ∑ j ∈ Finset.range n, C / (j : ℝ)
      + n * (lam * (n * s) * β + lam * (n * s))) ≤ ‖A - B‖ * (n / 2) := by
    gcongr; linarith
  have hfin : (n : ℝ) / 2 * ‖A - B‖ ≤ C / n := by nlinarith
  rw [le_div_iff₀ (by positivity)]
  have : (n : ℝ) / 2 * ‖A - B‖ * n ≤ C / n * n := by gcongr
  rw [div_mul_cancel₀ _ hnpos.ne'] at this
  nlinarith

/-- **Quantitative inversion of Chernoff's theorem (bounded, operator norm).** A uniform `O(1/n)`
rate of `F(t/n)^n → S(t)` on `t ∈ [0, T]` forces second-order closeness
`‖F(s) − S(s)‖ ≤ K s²` for `0 < s ≤ s₀`, with explicit `K = 8C/c²`, `s₀ = c/(2(1 + (8βC)²))`,
`c = T/(1 + 4λ(β+1)T)`. -/
theorem chernoff_rate_forces_quadratic_tangency (F S : ℝ → R) {T C β lam : ℝ}
    (hT : 0 < T) (hC : 0 ≤ C) (hβ : 0 ≤ β) (hlam : 0 ≤ lam)
    (hS_pow : ∀ (m : ℕ) (r : ℝ), S r ^ m = S (m * r))
    (hS_bd : ∀ r ∈ Icc 0 T, ‖S r‖ ≤ β)
    (hS_lip : ∀ r ∈ Icc 0 T, ‖S r - 1‖ ≤ lam * r)
    (hrate : ∀ j : ℕ, 0 < j → ∀ t ∈ Icc 0 T, ‖F (t / j) ^ j - S t‖ ≤ C / j) :
    ∃ K s₀ : ℝ, 0 ≤ K ∧ 0 < s₀ ∧ s₀ ≤ T ∧
      ∀ s : ℝ, 0 < s → s ≤ s₀ → ‖F s - S s‖ ≤ K * s ^ 2 := by
  set a := 4 * lam * (β + 1)
  have ha : 0 ≤ a := by positivity
  set c := T / (1 + a * T)
  have hc : 0 < c := by positivity
  have hcT : c ≤ T := div_le_self hT.le (by nlinarith)
  have hac : a * c ≤ 1 := by
    rw [show a * c = a * T / (1 + a * T) by ring, div_le_one (by positivity)]; linarith
  set Q := 1 + (8 * β * C) ^ 2
  have hQ : 1 ≤ Q := le_add_of_nonneg_right (sq_nonneg _)
  refine ⟨8 * C / c ^ 2, c / (2 * Q), by positivity, by positivity, ?_, ?_⟩
  · calc c / (2 * Q) ≤ c / 1 := by gcongr; linarith
      _ ≤ T := by simpa using hcT
  intro s hs hs0
  set n := ⌊c / s⌋₊
  have hcs : 2 * Q ≤ c / s := by
    rw [le_div_iff₀ hs]; rw [le_div_iff₀ (by positivity)] at hs0; linarith
  have hnle : (n : ℝ) ≤ c / s := Nat.floor_le (by positivity)
  have hnlt : c / s < n + 1 := Nat.lt_floor_add_one _
  have hnge : c / (2 * s) ≤ n := by
    have : c / (2 * s) = c / s / 2 := by field_simp
    rw [this]; linarith
  have hnQ : Q ≤ n := by
    have : Q ≤ c / (2 * s) := by
      rw [show c / (2 * s) = c / s / 2 by field_simp]; linarith
    linarith
  have hnpos : 0 < n := by
    have : (0 : ℝ) < n := by linarith
    exact_mod_cast this
  have hns : (n : ℝ) * s ≤ c := by rwa [le_div_iff₀ hs] at hnle
  have hsq : 8 * β * C * Real.sqrt n ≤ n := by
    have h0 : 0 ≤ 8 * β * C := by positivity
    have h1 : 8 * β * C ≤ Real.sqrt n := (Real.le_sqrt h0 (by positivity)).mpr (by linarith)
    have h2 := Real.mul_self_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have hmain := chernoff_rate_forces_quadratic_tangency_at F S hC hβ hlam hS_pow hS_bd hS_lip
    hrate hs hnpos (hns.trans hcT) (le_trans (by gcongr) hac) hsq
  refine hmain.trans ?_
  have hpos2 : 0 < c / (2 * s) := by positivity
  have hsqle : (c / (2 * s)) ^ 2 ≤ (n : ℝ) ^ 2 := by gcongr
  calc 2 * C / (n : ℝ) ^ 2 ≤ 2 * C / (c / (2 * s)) ^ 2 := by gcongr
    _ = 8 * C / c ^ 2 * s ^ 2 := by field_simp; ring

/-- **Tangency to the generator with rate.** If moreover `‖S(r) − 1 − rL‖ ≤ μ r²` on `[0, T]`
(true for `S(r) = e^{rL}` with `μ = ‖L‖² e^{T‖L‖}/2`), then
`‖F(s) − 1 − sL‖ ≤ K' s²` for `0 < s ≤ s₀`: a uniform `O(1/n)` Chernoff rate is equivalent
to second-order tangency `F(s) = 1 + sL + O(s²)`. -/
theorem chernoff_rate_forces_generator_tangency (F S : ℝ → R) (L : R) {T C β lam μ : ℝ}
    (hT : 0 < T) (hC : 0 ≤ C) (hβ : 0 ≤ β) (hlam : 0 ≤ lam) (hμ : 0 ≤ μ)
    (hS_pow : ∀ (m : ℕ) (r : ℝ), S r ^ m = S (m * r))
    (hS_bd : ∀ r ∈ Icc 0 T, ‖S r‖ ≤ β)
    (hS_lip : ∀ r ∈ Icc 0 T, ‖S r - 1‖ ≤ lam * r)
    (hS_two : ∀ r ∈ Icc 0 T, ‖S r - 1 - r • L‖ ≤ μ * r ^ 2)
    (hrate : ∀ j : ℕ, 0 < j → ∀ t ∈ Icc 0 T, ‖F (t / j) ^ j - S t‖ ≤ C / j) :
    ∃ K s₀ : ℝ, 0 ≤ K ∧ 0 < s₀ ∧
      ∀ s : ℝ, 0 < s → s ≤ s₀ → ‖F s - 1 - s • L‖ ≤ K * s ^ 2 := by
  obtain ⟨K, s₀, hK, hs₀, hs₀T, h⟩ :=
    chernoff_rate_forces_quadratic_tangency F S hT hC hβ hlam hS_pow hS_bd hS_lip hrate
  refine ⟨K + μ, s₀, by positivity, hs₀, fun s hs hss => ?_⟩
  have e : F s - 1 - s • L = (F s - S s) + (S s - 1 - s • L) := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have := h s hs hss
  have := hS_two s ⟨hs.le, hss.trans hs₀T⟩
  linarith

/-- **Converse direction (Chernoff with rate).** `‖Aⁿ − Bⁿ‖ ≤ n M β ‖A − B‖` under power bounds.
With `A = F(t/n)`, `B = S(t/n)` and `‖F(s) − S(s)‖ ≤ K s²` this gives `‖F(t/n)^n − S(t)‖ ≤ MβKt²/n`,
so the rate hypothesis of `chernoff_rate_forces_quadratic_tangency` is also necessary. -/
theorem norm_pow_sub_pow_le_of_bounds (A B : R) (n : ℕ) {M β : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ j < n, ‖A ^ j‖ ≤ M) (hβ : ∀ m < n, ‖B ^ m‖ ≤ β) :
    ‖A ^ n - B ^ n‖ ≤ n * M * β * ‖A - B‖ := by
  rw [pow_sub_pow_eq_sum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j ∈ Finset.range n, ‖A ^ j * (A - B) * B ^ (n - 1 - j)‖
      ≤ ∑ _j ∈ Finset.range n, M * ‖A - B‖ * β := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (hM j hj') (norm_nonneg _))) (hβ _ (by omega))
          (norm_nonneg _) (by positivity))
    _ = n * M * β * ‖A - B‖ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Chernoff with rate, in the form matching the inversion theorem. -/
theorem chernoff_rate_of_quadratic_tangency (F S : ℝ → R) {K M β t : ℝ} {n : ℕ} (hn : 0 < n)
    (hM0 : 0 ≤ M) (hβ0 : 0 ≤ β)
    (hS_pow : ∀ (m : ℕ) (r : ℝ), S r ^ m = S (m * r))
    (hM : ∀ j < n, ‖F (t / n) ^ j‖ ≤ M) (hβ : ∀ m < n, ‖S (t / n) ^ m‖ ≤ β)
    (htan : ‖F (t / n) - S (t / n)‖ ≤ K * (t / n) ^ 2) :
    ‖F (t / n) ^ n - S t‖ ≤ M * β * K * t ^ 2 / n := by
  have hSt : S t = S (t / n) ^ n := by
    rw [hS_pow]; congr 1; field_simp
  rw [hSt]
  refine (norm_pow_sub_pow_le_of_bounds _ _ n hM0 hM hβ).trans ?_
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  calc (n : ℝ) * M * β * ‖F (t / n) - S (t / n)‖ ≤ n * M * β * (K * (t / n) ^ 2) := by
        gcongr
    _ = M * β * K * t ^ 2 / n := by field_simp

end Algebra

/-! ## Averaged (Cesàro) tangency in the strong topology -/

section Cesaro

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Telescoping: `∑_{k<n} Gᵏ (G f − f) = Gⁿ f − f`. -/
theorem sum_pow_apply_sub (G : E →L[ℝ] E) (f : E) (n : ℕ) :
    ∑ k ∈ Finset.range n, (G ^ k) (G f - f) = (G ^ n) f - f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, map_sub, pow_succ, ContinuousLinearMap.mul_apply]
    abel

/-- **Cesàro identity.** With `τ = t/n` and `A_τ = τ⁻¹(G − 1)`, the Cesàro mean of the orbit
`Gᵏ A_τ f` equals the averaged difference quotient `t⁻¹(Gⁿ f − f)` of the Chernoff product. -/
theorem cesaro_mean_eq (G : E →L[ℝ] E) (f : E) {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t ≠ 0) :
    (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, (G ^ k) ((t / n)⁻¹ • (G f - f))
      = t⁻¹ • ((G ^ n) f - f) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp_rw [map_smul]
  rw [← Finset.smul_sum, sum_pow_apply_sub, smul_smul]
  congr 1
  field_simp

/-- **Averaged quantitative converse.** For any vectors `f`, `g` and any target `S_t f`, the
Cesàro mean of `Gᵏ A_τ f` (with `G = F(t/n)`) is within
`‖Gⁿ f − S_t f‖/t + ‖t⁻¹(S_t f − f) − g‖` of `g`. With `g = Lf` and a Chernoff rate this is a
tangency statement that survives where pointwise tangency fails (`strong_rate_without_tangency`). -/
theorem cesaro_tangency (G : E →L[ℝ] E) (f g Stf : E) {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : 0 < t) :
    ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, (G ^ k) ((t / n)⁻¹ • (G f - f)) - g‖
      ≤ ‖(G ^ n) f - Stf‖ / t + ‖t⁻¹ • (Stf - f) - g‖ := by
  rw [cesaro_mean_eq G f hn ht.ne']
  have e : t⁻¹ • ((G ^ n) f - f) - g = t⁻¹ • ((G ^ n) f - Stf) + (t⁻¹ • (Stf - f) - g) := by
    rw [smul_sub, smul_sub, smul_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), inv_mul_eq_div]

end Cesaro

/-! ## The `C₀`-semigroup case (FracLap) -/

section Semigroup

open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable (S : FracLap.StronglyContinuousContractionSemigroup E)

/-- `‖S(r) g − g‖ ≤ r ‖L g‖` for `g ∈ D(L)`. -/
theorem semigroup_first_order (g : S.generatorDomain) (r : ℝ≥0) :
    ‖S r g - g‖ ≤ r * ‖S.generator g‖ := by
  rw [S.operator_sub_eq_integral g r]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (r : ℝ))
    (C := ‖S.generator g‖)
    (f := fun s : ℝ => S (Real.toNNReal s) (S.generator g))
    (fun x _ => S.norm_apply_le _ _)
  simpa [mul_comm] using this

/-- **Second-order Taylor bound.** For `f ∈ D(L)` with `Lf ∈ D(L)`:
`‖S(t) f − f − t Lf‖ ≤ t² ‖L² f‖`. -/
theorem semigroup_second_order (f : S.generatorDomain) (hLf : S.generator f ∈ S.generatorDomain)
    (t : ℝ≥0) :
    ‖S t f - f - (t : ℝ) • S.generator f‖ ≤ (t : ℝ) ^ 2 * ‖S.generator ⟨_, hLf⟩‖ := by
  have hint1 : IntervalIntegrable (fun s : ℝ => S (Real.toNNReal s) (S.generator f))
      MeasureTheory.volume 0 t :=
    (S.continuous_operator_toNNReal _).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun _ : ℝ => S.generator f) MeasureTheory.volume 0 t :=
    intervalIntegrable_const
  have e : S t f - f - (t : ℝ) • S.generator f
      = ∫ s in (0 : ℝ)..t, (S (Real.toNNReal s) (S.generator f) - S.generator f) := by
    rw [intervalIntegral.integral_sub hint1 hint2, ← S.operator_sub_eq_integral f t,
      intervalIntegral.integral_const, sub_zero]
  rw [e]
  have hb : ∀ x ∈ Set.uIoc (0 : ℝ) t,
      ‖S (Real.toNNReal x) (S.generator f) - S.generator f‖ ≤ t * ‖S.generator ⟨_, hLf⟩‖ := by
    intro x hx
    rw [Set.uIoc_of_le t.coe_nonneg] at hx
    have h1 := semigroup_first_order S ⟨_, hLf⟩ (Real.toNNReal x)
    refine h1.trans ?_
    gcongr
    exact Real.toNNReal_le_iff_le_coe.mpr hx.2
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [sub_zero, abs_of_nonneg t.coe_nonneg] at this
  linarith

/-- **Averaged quantitative converse for `C₀`-semigroups.** If one Chernoff product approximates
the semigroup on `f` within `δ`, `‖F(t/n)ⁿ f − S(t) f‖ ≤ δ`, then the Cesàro mean of
`F(t/n)ᵏ A_{t/n} f` is within `δ/t + t‖L²f‖` of `L f`. -/
theorem cesaro_tangency_semigroup (f : S.generatorDomain)
    (hLf : S.generator f ∈ S.generatorDomain) (G : E →L[ℝ] E) {n : ℕ} (hn : 0 < n)
    {t : ℝ≥0} (ht : 0 < (t : ℝ)) {δ : ℝ} (hδ : ‖(G ^ n) f - S t f‖ ≤ δ) :
    ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, (G ^ k) (((t : ℝ) / n)⁻¹ • (G f - f))
        - S.generator f‖ ≤ δ / t + t * ‖S.generator ⟨_, hLf⟩‖ := by
  refine (cesaro_tangency G f (S.generator f) (S t f) hn ht).trans ?_
  have h2 : ‖(t : ℝ)⁻¹ • (S t f - f) - S.generator f‖ ≤ t * ‖S.generator ⟨_, hLf⟩‖ := by
    have e : (t : ℝ)⁻¹ • (S t f - f) - S.generator f
        = (t : ℝ)⁻¹ • (S t f - f - (t : ℝ) • S.generator f) := by
      rw [smul_sub (t : ℝ)⁻¹ (S t f - f), smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    rw [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    have := semigroup_second_order S f hLf t
    rw [inv_mul_le_iff₀ ht]
    nlinarith
  have h1 : ‖(G ^ n) f - S t f‖ / t ≤ δ / t := by gcongr
  linarith

/-- **The `t²/n` rate is degenerate.** A rate of the form `‖F(t/n)ⁿ f − S(t) f‖ ≤ C t²/n` for all
`n ≥ 1` already contains, at `n = 1`, the pointwise tangency `‖F(t) f − f − tLf‖ ≤ (C + ‖L²f‖) t²`.
The nontrivial converse concerns rates without the `t²` factor (see Part A). -/
theorem tangency_from_rate_at_one (f : S.generatorDomain)
    (hLf : S.generator f ∈ S.generatorDomain) (F : ℝ → E →L[ℝ] E) {C : ℝ} (t : ℝ≥0)
    (hrate : ∀ n : ℕ, 0 < n → ‖(F ((t : ℝ) / n) ^ n) f - S t f‖ ≤ C * (t : ℝ) ^ 2 / n) :
    ‖F t f - f - (t : ℝ) • S.generator f‖ ≤ (C + ‖S.generator ⟨_, hLf⟩‖) * (t : ℝ) ^ 2 := by
  have h1 := hrate 1 one_pos
  simp only [Nat.cast_one, div_one, pow_one] at h1
  have h2 := semigroup_second_order S f hLf t
  have e : F t f - f - (t : ℝ) • S.generator f
      = (F t f - S t f) + (S t f - f - (t : ℝ) • S.generator f) := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  linarith

end Semigroup

/-! ## Counterexamples -/

section Counterexamples

open BoundedContinuousFunction

/-- The sign-flip multiplier `w_τ(k) = −1` if `(k+1)τ ≥ 1`, else `1`, on `ℓ^∞(ℕ) = ℕ →ᵇ ℝ`. -/
noncomputable def signFlip (τ : ℝ) : ℕ →ᵇ ℝ :=
  mkOfDiscrete (fun k : ℕ => if 1 ≤ ((k : ℝ) + 1) * τ then -1 else 1) 2 (by
    intro x y
    split_ifs <;> norm_num [Real.dist_eq])

/-- The vector `h(k) = 1/(k+1)` (it lies in `c₀`). -/
noncomputable def harmonicVec : ℕ →ᵇ ℝ :=
  mkOfDiscrete (fun k : ℕ => 1 / ((k : ℝ) + 1)) 1 (by
    intro x y
    rw [Real.dist_eq]
    have hx : 0 < 1 / ((x : ℝ) + 1) := by positivity
    have hy : 0 < 1 / ((y : ℝ) + 1) := by positivity
    have hx1 : 1 / ((x : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg x : (0 : ℝ) ≤ x)]
    have hy1 : 1 / ((y : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg y : (0 : ℝ) ≤ y)]
    rw [abs_le]; constructor <;> linarith)

lemma signFlip_apply (τ : ℝ) (k : ℕ) :
    signFlip τ k = if 1 ≤ ((k : ℝ) + 1) * τ then -1 else 1 := rfl

lemma harmonicVec_apply (k : ℕ) : harmonicVec k = 1 / ((k : ℝ) + 1) := rfl

/-- Stability: `‖w_τʲ‖ ≤ 1` for all `j`. -/
theorem norm_signFlip_pow_le (τ : ℝ) (j : ℕ) : ‖signFlip τ ^ j‖ ≤ 1 := by
  rw [norm_le zero_le_one]
  intro k
  rw [FunLike.coe_pow, Pi.pow_apply, signFlip_apply]
  split_ifs <;> simp

/-- The Chernoff products converge on `h` at rate `2t/n`, uniformly in `t > 0`:
`‖w_{t/n}ⁿ h − h‖ ≤ 2t/n`. (The limit semigroup is `S ≡ 1`, generator `L = 0`.) -/
theorem signFlip_rate (n : ℕ) (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    ‖signFlip (t / n) ^ n * harmonicVec - harmonicVec‖ ≤ 2 * t / n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [norm_le (by positivity)]
  intro k
  rw [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_mul, Pi.mul_apply,
    FunLike.coe_pow, Pi.pow_apply, signFlip_apply, harmonicVec_apply]
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  split_ifs with h
  · have hk' : (n : ℝ) / t ≤ (k : ℝ) + 1 := by
      rw [div_le_iff₀ ht]
      have : 1 ≤ ((k : ℝ) + 1) * t / n := by rwa [mul_div_assoc]
      rwa [le_div_iff₀ hnpos, one_mul] at this
    have hinv : 1 / ((k : ℝ) + 1) ≤ t / n := by
      rw [div_le_div_iff₀ hk hnpos]
      rw [div_le_iff₀ ht] at hk'
      linarith
    have hpos : 0 < 1 / ((k : ℝ) + 1) := by positivity
    rcases neg_one_pow_eq_or ℝ n with h1 | h1
    · rw [h1]; simp only [one_div, one_mul, sub_self, norm_zero, ge_iff_le]; positivity
    · rw [h1, Real.norm_eq_abs]
      rw [show (-1 : ℝ) * (1 / ((k : ℝ) + 1)) - 1 / ((k : ℝ) + 1) = -(2 * (1 / ((k : ℝ) + 1)))
        by ring, abs_neg, abs_of_pos (by positivity)]
      rw [mul_div_assoc]; linarith
  · simp only [one_pow, one_div, one_mul, sub_self, norm_zero, ge_iff_le]; positivity

/-- Yet pointwise tangency fails at every scale: `‖w_τ h − h‖ ≥ τ` for `0 < τ ≤ 1`. -/
theorem signFlip_no_rate (τ : ℝ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    τ ≤ ‖signFlip τ * harmonicVec - harmonicVec‖ := by
  set k := ⌊1 / τ⌋₊
  have hlt : 1 / τ < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hle : (k : ℝ) ≤ 1 / τ := Nat.floor_le (by positivity)
  have hflip : 1 ≤ ((k : ℝ) + 1) * τ := by
    rw [div_lt_iff₀ hτ] at hlt; linarith
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  refine le_trans ?_ (norm_coe_le_norm _ k)
  rw [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_mul, Pi.mul_apply,
    signFlip_apply, harmonicVec_apply, if_pos hflip, Real.norm_eq_abs,
    show (-1 : ℝ) * (1 / ((k : ℝ) + 1)) - 1 / ((k : ℝ) + 1) = -(2 / ((k : ℝ) + 1)) by ring,
    abs_neg, abs_of_pos (by positivity), le_div_iff₀ hk]
  have : (k : ℝ) * τ ≤ 1 := by rw [le_div_iff₀ hτ] at hle; linarith
  nlinarith

/-- The uniform (operator-norm) rate fails: `‖w_τⁿ − 1‖ ≥ 2` for odd `n` and every `τ > 0`.
So this example does not contradict `chernoff_rate_forces_quadratic_tangency`. -/
theorem signFlip_pow_odd_far (τ : ℝ) (hτ : 0 < τ) (n : ℕ) (hn : Odd n) :
    2 ≤ ‖signFlip τ ^ n - 1‖ := by
  set k := ⌊1 / τ⌋₊
  have hlt : 1 / τ < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hflip : 1 ≤ ((k : ℝ) + 1) * τ := by
    rw [div_lt_iff₀ hτ] at hlt; linarith
  refine le_trans ?_ (norm_coe_le_norm _ k)
  rw [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_pow, Pi.pow_apply,
    signFlip_apply, if_pos hflip, hn.neg_one_pow, FunLike.coe_one,
    Pi.one_apply]
  norm_num

/-- **Counterexample to the naive strong converse.** On `X = ℓ^∞(ℕ)` (all vectors involved lie
in `c₀`) the multipliers `F(τ) = w_τ` satisfy
* `‖F(τ)ʲ‖ ≤ 1` (stability),
* `‖F(t/n)ⁿ h − h‖ ≤ 2t/n` for all `n ≥ 1`, `t > 0` (Chernoff convergence to `S ≡ 1`, `L = 0`,
  with rate `O(1/n)` on `h`),
* but `τ⁻¹(F(τ)h − h)` has **no** limit as `τ → 0⁺`, so `h ∉ D(F'(0))` and neither
  `F(τ)h = h + τLh + O(τ²)` nor even `F(τ)h = h + τLh + o(τ)` holds. -/
theorem strong_rate_without_tangency :
    (∀ τ : ℝ, ∀ j : ℕ, ‖signFlip τ ^ j‖ ≤ 1) ∧
    (∀ n : ℕ, 0 < n → ∀ t : ℝ, 0 < t →
      ‖signFlip (t / n) ^ n * harmonicVec - harmonicVec‖ ≤ 2 * t / n) ∧
    ¬ ∃ g : ℕ →ᵇ ℝ, Tendsto (fun τ : ℝ => τ⁻¹ • (signFlip τ * harmonicVec - harmonicVec))
      (𝓝[>] 0) (𝓝 g) := by
  refine ⟨norm_signFlip_pow_le, fun n hn t ht => signFlip_rate n hn ht, ?_⟩
  rintro ⟨g, hg⟩
  -- every coordinate of the limit vanishes
  have hg0 : g = 0 := by
    ext k
    have hk := ((evalCLM ℝ k).continuous.tendsto g).comp hg
    have hev : (fun τ : ℝ => evalCLM ℝ k (τ⁻¹ • (signFlip τ * harmonicVec - harmonicVec)))
        =ᶠ[𝓝[>] 0] fun _ => 0 := by
      have hmem : Ioo (0 : ℝ) (1 / ((k : ℝ) + 1)) ∈ 𝓝[>] (0 : ℝ) :=
        Ioo_mem_nhdsGT (by positivity)
      filter_upwards [hmem] with τ hτ
      rw [evalCLM_apply, FunLike.coe_smul, Pi.smul_apply,
        FunLike.coe_sub, Pi.sub_apply, FunLike.coe_mul, Pi.mul_apply,
        signFlip_apply]
      have : ¬ (1 ≤ ((k : ℝ) + 1) * τ) := by
        have h2 := hτ.2
        rw [lt_div_iff₀ (by positivity)] at h2
        linarith
      rw [if_neg this]; simp
    have hk0 := tendsto_nhds_unique hk (tendsto_const_nhds.congr' hev.symm)
    simpa [evalCLM_apply] using hk0
  subst hg0
  have hnorm := hg.norm
  rw [norm_zero] at hnorm
  have hev1 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ‖τ⁻¹ • (signFlip τ * harmonicVec - harmonicVec)‖ < 1 :=
    hnorm.eventually (gt_mem_nhds one_pos)
  have hev2 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨τ, h1, h2⟩ := (hev1.and hev2).exists
  have hlow := signFlip_no_rate τ h2.1 h2.2.le
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h2.1.le), inv_mul_lt_iff₀ h2.1,
    mul_one] at h1
  linarith

/-- The Dirichlet-type family: `F(τ) = 1` for rational `τ`, `−1` otherwise. -/
noncomputable def rationalSampler (τ : ℝ) : ℝ := by
  classical exact if Irrational τ then -1 else 1

/-- **Without Neklyudov's density hypothesis on `D(F'(0))`, his conclusion says nothing about
`F`.** The data used in his
theorem (times `t·p`, `p ∈ ℚ₊`, here `t = 1`) are reproduced *exactly* by `F(τ) = ±1`
(`F(p/n)ⁿ = 1 = S(p)` with `S ≡ 1`, rate `0`), `|F| ≤ 1`, but `F` has no derivative at `0`
from the right: `D(F'(0)) = {0}`. -/
theorem rational_sampling_without_derivative :
    (∀ p : ℚ, ∀ n : ℕ, 0 < n → rationalSampler ((p : ℝ) / n) ^ n = 1) ∧
    (∀ τ : ℝ, |rationalSampler τ| ≤ 1) ∧
    ¬ ∃ g : ℝ, Tendsto (fun τ : ℝ => τ⁻¹ * (rationalSampler τ - 1)) (𝓝[>] 0) (𝓝 g) := by
  refine ⟨fun p n _ => ?_, fun τ => ?_, ?_⟩
  · have : ¬ Irrational ((p : ℝ) / n) := by
      have e : ((p : ℝ) / n) = ((p / n : ℚ) : ℝ) := by push_cast; ring
      rw [e]; exact Rat.not_irrational _
    simp only [rationalSampler, this, ite_false, one_pow]
  · unfold rationalSampler; split_ifs <;> simp
  · rintro ⟨g, hg⟩
    have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), |τ⁻¹ * (rationalSampler τ - 1) - g| < 1 := by
      have := (hg.sub_const g).abs
      simp only [sub_self, abs_zero] at this
      exact this.eventually (gt_mem_nhds one_pos)
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
    have hu0 : (0 : ℝ) < u := hu
    set v := min u (1 / (|g| + 2))
    have hv : 0 < v := lt_min hu0 (by positivity)
    obtain ⟨τ, hirr, hτ0, hτv⟩ := exists_irrational_btwn hv
    have hτ := hsub ⟨hτ0, lt_of_lt_of_le hτv (min_le_left _ _)⟩
    simp only [Set.mem_ofPred_eq, rationalSampler, hirr, ite_true] at hτ
    have hτg : τ < 1 / (|g| + 2) := lt_of_lt_of_le hτv (min_le_right _ _)
    have hbig : |g| + 2 < τ⁻¹ := by
      rw [lt_div_iff₀ (by positivity)] at hτg
      have := (lt_div_iff₀ hτ0).mpr (by linarith : (|g| + 2) * τ < 1)
      rwa [one_div] at this
    have e : τ⁻¹ * (-1 - 1) - g = -(2 * τ⁻¹ + g) := by ring
    rw [e, abs_neg] at hτ
    have : 2 * τ⁻¹ + g ≤ |2 * τ⁻¹ + g| := le_abs_self _
    have : -|g| ≤ g := neg_abs_le g
    linarith [abs_nonneg g]

end Counterexamples

end ChernoffProductNotes.QuantitativeNeklyudov
