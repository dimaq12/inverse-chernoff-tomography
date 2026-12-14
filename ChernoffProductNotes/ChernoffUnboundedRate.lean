/-
# Chernoff convergence rate and Duhamel bias for unbounded generators

Built on the frac-lap-lean `StronglyContinuousContractionSemigroup E`
(`FracLap.Core.C0Semigroup` / `FracLap.Core.HilleYosidaCorrespondence`,
Mathlib v4.36.0). It depends only on the standard axioms.

`S` is a `C₀` contraction semigroup with (unbounded) generator `L`; membership `g ∈ D(Lᵏ)` is
expressed by chains `IsGenStep S g g₁`, `IsGenStep S g₁ g₂`, … (`L gⱼ = gⱼ₊₁`).

Main results:
* `discrete_duhamel` — `Aⁿ f − S(nτ) f = ∑_{k<n} A^{n−1−k} (A − S(τ)) S(kτ) f`.
* `chernoff_rate_of_orbit_defect`, `chernoff_rate_unbounded_of_invariant`,
  `chernoff_rate_unbounded`, `chernoff_rate_family` — the `O(1/n)` rate
  `‖F(t/n)ⁿ f − S(t) f‖ ≤ M K t²/n ‖L² f‖` from second-order consistency
  `‖F(τ) g − S(τ) g‖ ≤ K τ² ‖L² g‖` and power bounds `‖F(τ)ᵏ‖ ≤ M`.
* `chernoff_leading_term_discrete` — the leading term `τ² ∑ S((n−1−k)τ) qₖ` with an
  `O(n⁻²)` remainder.
* `chernoff_leading_term_integral` — the leading term as the Duhamel integral
  `τ ∫₀^{nτ} S(nτ − s) q(s) ds`, remainder `n M δ₃ + n τ² ε + n τ³ (c₁ + ℓ)`.
* `chernoff_duhamel_bias_family` — for a bounded second-order defect `Q`,
  `F(t/n)ⁿ f = S(t) f + (t/n) ∫₀ᵗ S(t−s) Q S(s) f ds + O(n⁻²)` with an explicit constant.
* `backward_euler_rate`, `backward_euler_duhamel_bias` — the instance `J_τ = (I − τL)⁻¹`:
  `‖J_{t/n}ⁿ f − S(t) f‖ ≤ (3/2) t²/n ‖L² f‖` and
  `‖J_{t/n}ⁿ f − S(t) f − (t²/(2n)) S(t) L² f‖ ≤ ((13/6) t³ ‖L³ f‖ + (3/4) t⁴ ‖L⁴ f‖)/n²`.

References: P. R. Chernoff, J. Funct. Anal. 2 (1968) 238–242;
A. Gomilko, Yu. Tomilov, *On rates in Euler's formula for C₀-semigroups*, arXiv:1301.4406.
-/
module

public import FracLap.Core.HilleYosidaCorrespondence

set_option linter.style.header false
set_option linter.style.show false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.longLine false

open scoped NNReal
open FracLap

namespace ChernoffProductNotes.ChernoffUnboundedRate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-! ## 1. Generator chains -/

/-- `IsGenStep S g g'` : `g ∈ D(L)` and `L g = g'` for the generator `L` of `S`.
Chains `IsGenStep S f f₁`, `IsGenStep S f₁ f₂`, … encode `f ∈ D(Lᵏ)` with `Lʲ f = fⱼ`. -/
public def IsGenStep (S : StronglyContinuousContractionSemigroup E) (g g' : E) : Prop :=
  ∃ hg : g ∈ S.generatorDomain, S.generator ⟨g, hg⟩ = g'

namespace IsGenStep

variable {S : StronglyContinuousContractionSemigroup E} {g g' : E}

/-- `S(s)` maps the chain step `L g = g'` to `L (S s g) = S s g'`. -/
public theorem operator (h : IsGenStep S g g') (s : ℝ≥0) : IsGenStep S (S s g) (S s g') := by
  obtain ⟨hg, rfl⟩ := h
  exact ⟨S.operator_mem_generatorDomain ⟨g, hg⟩ s, S.generator_operator ⟨g, hg⟩ s⟩

/-- Scalar multiples of chain steps. -/
public theorem smul (h : IsGenStep S g g') (c : ℝ) : IsGenStep S (c • g) (c • g') := by
  obtain ⟨hg, rfl⟩ := h
  refine ⟨S.generatorDomain.smul_mem c hg, ?_⟩
  have := S.generator.map_smul c ⟨g, hg⟩
  exact this

/-- `S s g − g = ∫₀ˢ S(r) g' dr`, the orbit integral of `g' = L g`. -/
public theorem operator_sub_self (h : IsGenStep S g g') (s : ℝ≥0) :
    S s g - g = S.orbitIntegral g' s := by
  obtain ⟨hg, rfl⟩ := h
  rw [S.orbitIntegral_apply]
  exact S.operator_sub_eq_integral ⟨g, hg⟩ s

/-- First-order bound `‖S s g − g‖ ≤ s ‖L g‖`. -/
public theorem norm_operator_sub_self_le (h : IsGenStep S g g') (s : ℝ≥0) :
    ‖S s g - g‖ ≤ (s : ℝ) * ‖g'‖ := by
  rw [h.operator_sub_self s, mul_comm]
  exact S.norm_orbitIntegral_le g' s

/-- Lipschitz bound of the orbit `‖S a g − S b g‖ ≤ |a − b| ‖L g‖`. -/
public theorem norm_operator_sub_le (h : IsGenStep S g g') (a b : ℝ≥0) :
    ‖S a g - S b g‖ ≤ |(a : ℝ) - b| * ‖g'‖ := by
  rcases le_total a b with hab | hab
  · obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, (add_tsub_cancel_of_le hab).symm⟩
    have e : S a g - S (a + d) g = - S a (S d g - g) := by
      rw [S.add_apply, map_sub]; abel
    rw [e, norm_neg]
    refine (S.norm_apply_le a _).trans ?_
    refine (h.norm_operator_sub_self_le d).trans (le_of_eq ?_)
    congr 1
    rw [NNReal.coe_add, abs_of_nonpos (by simp)]; ring
  · obtain ⟨d, rfl⟩ : ∃ d, a = b + d := ⟨a - b, (add_tsub_cancel_of_le hab).symm⟩
    have e : S (b + d) g - S b g = S b (S d g - g) := by
      rw [S.add_apply, map_sub]
    rw [e]
    refine (S.norm_apply_le b _).trans ?_
    refine (h.norm_operator_sub_self_le d).trans (le_of_eq ?_)
    congr 1
    rw [NNReal.coe_add, abs_of_nonneg (by simp)]; ring

end IsGenStep

/-- Second-order Taylor bound on `D(L²)`: `‖S s g − g − s g₁‖ ≤ (s²/2) ‖g₂‖`. -/
public theorem norm_taylor_two_le {S : StronglyContinuousContractionSemigroup E}
    {g g₁ g₂ : E} (h₁ : IsGenStep S g g₁) (h₂ : IsGenStep S g₁ g₂) (s : ℝ≥0) :
    ‖S s g - g - (s : ℝ) • g₁‖ ≤ (s : ℝ) ^ 2 / 2 * ‖g₂‖ := by
  have hII_S : IntervalIntegrable (fun r => S (Real.toNNReal r) g₁)
      MeasureTheory.volume 0 (s : ℝ) :=
    (S.continuous_operator_toNNReal g₁).intervalIntegrable _ _
  have hrw : S s g - g - (s : ℝ) • g₁
      = ∫ r in (0 : ℝ)..(s : ℝ), (S (Real.toNNReal r) g₁ - g₁) := by
    rw [intervalIntegral.integral_sub hII_S intervalIntegrable_const, h₁.operator_sub_self s,
      S.orbitIntegral_apply, intervalIntegral.integral_const, sub_zero]
  rw [hrw]
  have hbound_pt : ∀ r ∈ Set.Ioc (0 : ℝ) (s : ℝ),
      ‖S (Real.toNNReal r) g₁ - g₁‖ ≤ ‖g₂‖ * r := by
    intro r hr
    have h := h₂.norm_operator_sub_self_le (Real.toNNReal r)
    rw [Real.coe_toNNReal r hr.1.le] at h
    linarith
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le
    (f := fun r => S (Real.toNNReal r) g₁ - g₁) (g := fun r => ‖g₂‖ * r)
    (a := 0) (b := (s : ℝ)) s.coe_nonneg
    (Filter.Eventually.of_forall hbound_pt)
    ((continuous_const.mul continuous_id).intervalIntegrable (μ := MeasureTheory.volume) _ _)
  have hcalc : ∫ r in (0 : ℝ)..(s : ℝ), ‖g₂‖ * r = (s : ℝ) ^ 2 / 2 * ‖g₂‖ := by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  rwa [hcalc] at hnorm_le

/-- Third-order Taylor bound on `D(L³)`:
`‖S s g − g − s g₁ − (s²/2) g₂‖ ≤ (s³/6) ‖g₃‖`. -/
public theorem norm_taylor_three_le {S : StronglyContinuousContractionSemigroup E}
    {g g₁ g₂ g₃ : E} (h₁ : IsGenStep S g g₁) (h₂ : IsGenStep S g₁ g₂) (h₃ : IsGenStep S g₂ g₃)
    (s : ℝ≥0) :
    ‖S s g - g - (s : ℝ) • g₁ - ((s : ℝ) ^ 2 / 2) • g₂‖ ≤ (s : ℝ) ^ 3 / 6 * ‖g₃‖ := by
  have hII_S : IntervalIntegrable (fun r => S (Real.toNNReal r) g₁)
      MeasureTheory.volume 0 (s : ℝ) :=
    (S.continuous_operator_toNNReal g₁).intervalIntegrable _ _
  have hcl : Continuous (fun r : ℝ => r • g₂) := continuous_id.smul continuous_const
  have hII_lin : IntervalIntegrable (fun r : ℝ => g₁ + r • g₂) MeasureTheory.volume 0 (s : ℝ) :=
    (continuous_const.add hcl).intervalIntegrable _ _
  have hlin : ∫ r in (0 : ℝ)..(s : ℝ), (g₁ + r • g₂) = (s : ℝ) • g₁ + ((s : ℝ) ^ 2 / 2) • g₂ := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
      (hcl.intervalIntegrable 0 (s : ℝ)),
      intervalIntegral.integral_const, intervalIntegral.integral_smul_const, integral_id]
    simp
  have hrw : S s g - g - (s : ℝ) • g₁ - ((s : ℝ) ^ 2 / 2) • g₂
      = ∫ r in (0 : ℝ)..(s : ℝ), (S (Real.toNNReal r) g₁ - g₁ - r • g₂) := by
    have : (fun r : ℝ => S (Real.toNNReal r) g₁ - g₁ - r • g₂)
        = fun r => S (Real.toNNReal r) g₁ - (g₁ + r • g₂) := by
      funext r; abel
    rw [this, intervalIntegral.integral_sub hII_S hII_lin, hlin, h₁.operator_sub_self s,
      S.orbitIntegral_apply]
    abel
  rw [hrw]
  have hbound_pt : ∀ r ∈ Set.Ioc (0 : ℝ) (s : ℝ),
      ‖S (Real.toNNReal r) g₁ - g₁ - r • g₂‖ ≤ ‖g₃‖ / 2 * r ^ 2 := by
    intro r hr
    have h := norm_taylor_two_le h₂ h₃ (Real.toNNReal r)
    rw [Real.coe_toNNReal r hr.1.le] at h
    linarith
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le
    (f := fun r => S (Real.toNNReal r) g₁ - g₁ - r • g₂) (g := fun r => ‖g₃‖ / 2 * r ^ 2)
    (a := 0) (b := (s : ℝ)) s.coe_nonneg
    (Filter.Eventually.of_forall hbound_pt)
    ((continuous_const.mul (continuous_pow 2)).intervalIntegrable (μ := MeasureTheory.volume) _ _)
  have hcalc : ∫ r in (0 : ℝ)..(s : ℝ), ‖g₃‖ / 2 * r ^ 2 = (s : ℝ) ^ 3 / 6 * ‖g₃‖ := by
    rw [intervalIntegral.integral_const_mul, integral_pow]; ring
  rwa [hcalc] at hnorm_le

/-! ## 2. The discrete Duhamel formula -/

/-- `S (k • τ)` applied after one more step. -/
public theorem operator_succ_nsmul (S : StronglyContinuousContractionSemigroup E)
    (τ : ℝ≥0) (k : ℕ) (x : E) : S ((k + 1) • τ) x = S τ (S (k • τ) x) := by
  rw [succ_nsmul', S.add_apply]

/-- **Discrete Duhamel formula.** For any bounded operator `A` and `τ ≥ 0`,
`Aⁿ f − S(nτ) f = ∑_{k<n} A^{n−1−k} (A − S(τ)) S(kτ) f`. -/
public theorem discrete_duhamel (S : StronglyContinuousContractionSemigroup E)
    (A : E →L[ℝ] E) (τ : ℝ≥0) (n : ℕ) (f : E) :
    (A ^ n) f - S (n • τ) f
      = ∑ k ∈ Finset.range n,
          (A ^ (n - 1 - k)) (A (S (k • τ) f) - S τ (S (k • τ) f)) := by
  set G : ℕ → E := fun k => (A ^ (n - k)) (S (k • τ) f) with hG
  have hG0 : G 0 = (A ^ n) f := by simp [hG]
  have hGn : G n = S (n • τ) f := by simp [hG]
  have htele : (A ^ n) f - S (n • τ) f = ∑ k ∈ Finset.range n, (G k - G (k + 1)) := by
    rw [← hG0, ← hGn]; exact (Finset.sum_range_sub' G n).symm
  rw [htele]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk := Finset.mem_range.mp hk
  have hnk : n - k = (n - 1 - k) + 1 := by omega
  have hnk' : n - (k + 1) = n - 1 - k := by omega
  simp only [hG]
  rw [hnk, hnk', pow_succ, ContinuousLinearMap.mul_apply, operator_succ_nsmul, ← map_sub]

/-- Nonnegativity of a power bound. -/
theorem power_bound_nonneg {A : E →L[ℝ] E} {n : ℕ} {M : ℝ} (hn : 0 < n)
    (hpow : ∀ k < n, ‖A ^ k‖ ≤ M) : 0 ≤ M :=
  (norm_nonneg _).trans (hpow 0 hn)

/-! ## 3. The rate theorem -/

/-- **Rate from orbit defects.** If `‖Aᵏ‖ ≤ M` for `k < n` and the one-step defect along the
orbit satisfies `‖A (S(kτ) f) − S(τ) S(kτ) f‖ ≤ δ`, then `‖Aⁿ f − S(nτ) f‖ ≤ n M δ`. -/
public theorem chernoff_rate_of_orbit_defect (S : StronglyContinuousContractionSemigroup E)
    (A : E →L[ℝ] E) (τ : ℝ≥0) (n : ℕ) (f : E) (M δ : ℝ)
    (hpow : ∀ k < n, ‖A ^ k‖ ≤ M)
    (hdef : ∀ k < n, ‖A (S (k • τ) f) - S τ (S (k • τ) f)‖ ≤ δ) :
    ‖(A ^ n) f - S (n • τ) f‖ ≤ n * (M * δ) := by
  rw [discrete_duhamel]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k ∈ Finset.range n,
      ‖(A ^ (n - 1 - k)) (A (S (k • τ) f) - S τ (S (k • τ) f))‖ ≤ M * δ := by
    intro k hk
    have hk := Finset.mem_range.mp hk
    have hM := power_bound_nonneg (by omega) hpow
    calc _ ≤ ‖A ^ (n - 1 - k)‖ * ‖A (S (k • τ) f) - S τ (S (k • τ) f)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * δ := mul_le_mul (hpow _ (by omega)) (hdef k hk) (norm_nonneg _) hM
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Unbounded Chernoff rate on an invariant subspace.** Let `D₀` be an `S`-invariant set
containing `f`, on which `A` is second-order consistent with `S(τ)`:
`‖A g − S(τ) g‖ ≤ K τ² ‖L² g‖` for `g ∈ D₀ ∩ D(L²)`. If `‖Aᵏ‖ ≤ M` for `k < n` and
`f ∈ D(L²)` with `L f = f₁`, `L f₁ = f₂`, then
`‖Aⁿ f − S(nτ) f‖ ≤ M K n τ² ‖L² f‖`. -/
public theorem chernoff_rate_unbounded_of_invariant
    (S : StronglyContinuousContractionSemigroup E)
    (A : E →L[ℝ] E) (τ : ℝ≥0) (n : ℕ) (M K : ℝ) (hK : 0 ≤ K) (D₀ : Set E)
    (hinv : ∀ s : ℝ≥0, ∀ g ∈ D₀, S s g ∈ D₀)
    (hpow : ∀ k < n, ‖A ^ k‖ ≤ M)
    (hcons : ∀ g ∈ D₀, ∀ g₁ g₂ : E, IsGenStep S g g₁ → IsGenStep S g₁ g₂ →
      ‖A g - S τ g‖ ≤ K * (τ : ℝ) ^ 2 * ‖g₂‖)
    {f f₁ f₂ : E} (hf : f ∈ D₀) (h₁ : IsGenStep S f f₁) (h₂ : IsGenStep S f₁ f₂) :
    ‖(A ^ n) f - S (n • τ) f‖ ≤ M * K * n * (τ : ℝ) ^ 2 * ‖f₂‖ := by
  have h := chernoff_rate_of_orbit_defect S A τ n f M (K * (τ : ℝ) ^ 2 * ‖f₂‖) hpow
    (fun k _ => (hcons _ (hinv _ f hf) _ _ (h₁.operator _) (h₂.operator _)).trans
      (mul_le_mul_of_nonneg_left (S.norm_apply_le _ f₂) (by positivity)))
  linarith

/-- **Unbounded Chernoff rate on `D(L²)`.** Consistency on all of `D(L²)`:
`‖Aⁿ f − S(nτ) f‖ ≤ M K n τ² ‖L² f‖`. -/
public theorem chernoff_rate_unbounded (S : StronglyContinuousContractionSemigroup E)
    (A : E →L[ℝ] E) (τ : ℝ≥0) (n : ℕ) (M K : ℝ) (hK : 0 ≤ K)
    (hpow : ∀ k < n, ‖A ^ k‖ ≤ M)
    (hcons : ∀ g g₁ g₂ : E, IsGenStep S g g₁ → IsGenStep S g₁ g₂ →
      ‖A g - S τ g‖ ≤ K * (τ : ℝ) ^ 2 * ‖g₂‖)
    {f f₁ f₂ : E} (h₁ : IsGenStep S f f₁) (h₂ : IsGenStep S f₁ f₂) :
    ‖(A ^ n) f - S (n • τ) f‖ ≤ M * K * n * (τ : ℝ) ^ 2 * ‖f₂‖ :=
  chernoff_rate_unbounded_of_invariant S A τ n M K hK Set.univ (fun _ _ _ => trivial) hpow
    (fun g _ => hcons g) trivial h₁ h₂

/-- `n • (t / n) = t` in `ℝ≥0`. -/
theorem nsmul_div_self (t : ℝ≥0) {n : ℕ} (hn : 0 < n) : n • (t / (n : ℝ≥0)) = t := by
  have hn0 : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
  rw [nsmul_eq_mul, mul_comm]; exact div_mul_cancel₀ t hn0

/-- **Chernoff rate for a Chernoff family, unbounded generator.** For `F : ℝ≥0 → (E →L E)` with
`‖F(τ)ᵏ‖ ≤ M` and `‖F(τ) g − S(τ) g‖ ≤ K τ² ‖L² g‖` on `D(L²)`,
`‖F(t/n)ⁿ f − S(t) f‖ ≤ M K t²/n ‖L² f‖`. -/
public theorem chernoff_rate_family (S : StronglyContinuousContractionSemigroup E)
    (F : ℝ≥0 → E →L[ℝ] E) (M K : ℝ) (hK : 0 ≤ K)
    (hpow : ∀ (τ : ℝ≥0) (k : ℕ), ‖F τ ^ k‖ ≤ M)
    (hcons : ∀ (τ : ℝ≥0) (g g₁ g₂ : E), IsGenStep S g g₁ → IsGenStep S g₁ g₂ →
      ‖F τ g - S τ g‖ ≤ K * (τ : ℝ) ^ 2 * ‖g₂‖)
    (t : ℝ≥0) {n : ℕ} (hn : 0 < n)
    {f f₁ f₂ : E} (h₁ : IsGenStep S f f₁) (h₂ : IsGenStep S f₁ f₂) :
    ‖(F (t / (n : ℝ≥0)) ^ n) f - S t f‖ ≤ M * K * (t : ℝ) ^ 2 / n * ‖f₂‖ := by
  have h := chernoff_rate_unbounded S (F (t / (n : ℝ≥0))) (t / (n : ℝ≥0)) n M K hK
    (fun k _ => hpow _ k) (hcons _) h₁ h₂
  rw [nsmul_div_self t hn] at h
  refine h.trans (le_of_eq ?_)
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [NNReal.coe_div, NNReal.coe_natCast]
  field_simp

/-! ## 4. The leading `1/n` term: discrete form -/

/-- **Discrete leading-term expansion.** Suppose `‖Aᵏ‖ ≤ M` for `k < n`, the one-step defect
along the orbit has a second-order leading part `τ² qₖ`,
`‖A (S(kτ) f) − S(τ) S(kτ) f − τ² qₖ‖ ≤ δ₃`, and the powers of `A` approximate `S` on the
leading parts, `‖A^{n−1−k} qₖ − S((n−1−k)τ) qₖ‖ ≤ ε`. Then
`‖Aⁿ f − S(nτ) f − τ² ∑_{k<n} S((n−1−k)τ) qₖ‖ ≤ n M δ₃ + n τ² ε`. -/
public theorem chernoff_leading_term_discrete (S : StronglyContinuousContractionSemigroup E)
    (A : E →L[ℝ] E) (τ : ℝ≥0) (n : ℕ) (f : E) (q : ℕ → E) (M δ₃ ε : ℝ)
    (hpow : ∀ k < n, ‖A ^ k‖ ≤ M)
    (h3 : ∀ k < n, ‖A (S (k • τ) f) - S τ (S (k • τ) f) - (τ : ℝ) ^ 2 • q k‖ ≤ δ₃)
    (hq : ∀ k < n, ‖(A ^ (n - 1 - k)) (q k) - S ((n - 1 - k) • τ) (q k)‖ ≤ ε) :
    ‖(A ^ n) f - S (n • τ) f - (τ : ℝ) ^ 2 • ∑ k ∈ Finset.range n, S ((n - 1 - k) • τ) (q k)‖
      ≤ n * (M * δ₃) + n * ((τ : ℝ) ^ 2 * ε) := by
  rw [discrete_duhamel, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k ∈ Finset.range n,
      ‖(A ^ (n - 1 - k)) (A (S (k • τ) f) - S τ (S (k • τ) f))
          - (τ : ℝ) ^ 2 • S ((n - 1 - k) • τ) (q k)‖ ≤ M * δ₃ + (τ : ℝ) ^ 2 * ε := by
    intro k hk
    have hk := Finset.mem_range.mp hk
    have hM := power_bound_nonneg (by omega) hpow
    have e : (A ^ (n - 1 - k)) (A (S (k • τ) f) - S τ (S (k • τ) f))
          - (τ : ℝ) ^ 2 • S ((n - 1 - k) • τ) (q k)
        = (A ^ (n - 1 - k)) (A (S (k • τ) f) - S τ (S (k • τ) f) - (τ : ℝ) ^ 2 • q k)
          + (τ : ℝ) ^ 2 • ((A ^ (n - 1 - k)) (q k) - S ((n - 1 - k) • τ) (q k)) := by
      rw [map_sub _ (A (S (k • τ) f) - S τ (S (k • τ) f)), map_smul, smul_sub]; abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · calc _ ≤ ‖A ^ (n - 1 - k)‖ * ‖A (S (k • τ) f) - S τ (S (k • τ) f) - (τ : ℝ) ^ 2 • q k‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * δ₃ := mul_le_mul (hpow _ (by omega)) (h3 k hk) (norm_nonneg _) hM
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hq k hk) (by positivity)
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-! ## 5. The leading term as a Duhamel integral -/

/-- `((k • τ : ℝ≥0) : ℝ) = k τ`. -/
theorem coe_nsmul_eq (k : ℕ) (τ : ℝ≥0) : ((k • τ : ℝ≥0) : ℝ) = k * τ := by
  rw [NNReal.coe_nsmul, nsmul_eq_mul]

/-- Two-parameter Lipschitz bound for `(a, b) ↦ S(a) q(b)`. -/
public theorem norm_operator_apply_sub_le (S : StronglyContinuousContractionSemigroup E)
    (q : ℝ≥0 → E) (T : ℝ≥0) (c₁ ℓ : ℝ)
    (hgen : ∀ s ≤ T, ∃ u, IsGenStep S (q s) u ∧ ‖u‖ ≤ c₁)
    (hlip : ∀ a ≤ T, ∀ b ≤ T, ‖q a - q b‖ ≤ ℓ * |(a : ℝ) - b|)
    {a a' b b' : ℝ≥0} (hb : b ≤ T) (hb' : b' ≤ T) :
    ‖S a (q b) - S a' (q b')‖ ≤ c₁ * |(a : ℝ) - a'| + ℓ * |(b : ℝ) - b'| := by
  obtain ⟨u, hu, hu'⟩ := hgen b hb
  have e : S a (q b) - S a' (q b') = (S a (q b) - S a' (q b)) + S a' (q b - q b') := by
    rw [map_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (hu.norm_operator_sub_le a a').trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hu' (abs_nonneg _)
  · exact (S.norm_apply_le _ _).trans (hlip b hb b' hb')

/-- **Leading term as a Duhamel integral, `O(n⁻²)` remainder.** Under the hypotheses of
`chernoff_leading_term_discrete` with `qₖ = q(kτ)`, where on `[0, nτ]` the path `q` is
`ℓ`-Lipschitz and lies in `D(L)` with `‖L q(s)‖ ≤ c₁`,
`‖Aⁿ f − S(nτ) f − τ ∫₀^{nτ} S(nτ − s) q(s) ds‖ ≤ n M δ₃ + n τ² ε + n τ³ (c₁ + ℓ)`. -/
public theorem chernoff_leading_term_integral (S : StronglyContinuousContractionSemigroup E)
    (A : E →L[ℝ] E) (τ : ℝ≥0) (n : ℕ) (f : E) (q : ℝ≥0 → E) (M δ₃ ε c₁ ℓ : ℝ)
    (hc₁ : 0 ≤ c₁) (hℓ : 0 ≤ ℓ)
    (hpow : ∀ k < n, ‖A ^ k‖ ≤ M)
    (h3 : ∀ k < n, ‖A (S (k • τ) f) - S τ (S (k • τ) f) - (τ : ℝ) ^ 2 • q (k • τ)‖ ≤ δ₃)
    (hq : ∀ k < n, ‖(A ^ (n - 1 - k)) (q (k • τ)) - S ((n - 1 - k) • τ) (q (k • τ))‖ ≤ ε)
    (hgen : ∀ s ≤ n • τ, ∃ u, IsGenStep S (q s) u ∧ ‖u‖ ≤ c₁)
    (hlip : ∀ a ≤ n • τ, ∀ b ≤ n • τ, ‖q a - q b‖ ≤ ℓ * |(a : ℝ) - b|) :
    ‖(A ^ n) f - S (n • τ) f - (τ : ℝ) • ∫ s in (0 : ℝ)..((n • τ : ℝ≥0) : ℝ),
        S (Real.toNNReal (((n • τ : ℝ≥0) : ℝ) - s)) (q (Real.toNNReal s))‖
      ≤ n * (M * δ₃) + n * ((τ : ℝ) ^ 2 * ε) + n * ((τ : ℝ) ^ 3 * (c₁ + ℓ)) := by
  set T : ℝ≥0 := n • τ with hT
  set φ : ℝ → E := fun s => S (Real.toNNReal ((T : ℝ) - s)) (q (Real.toNNReal s)) with hφ
  set ψ : ℕ → E := fun k => S ((n - 1 - k) • τ) (q (k • τ)) with hψ
  have hτ0 : (0 : ℝ) ≤ τ := τ.coe_nonneg
  have hTR : (T : ℝ) = n * τ := coe_nsmul_eq n τ
  have hlipφ : ∀ x ∈ Set.Icc (0 : ℝ) T, ∀ y ∈ Set.Icc (0 : ℝ) T,
      dist (φ x) (φ y) ≤ (c₁ + ℓ) * dist x y := by
    intro x hx y hy
    rw [dist_eq_norm, Real.dist_eq]
    have hxT : Real.toNNReal x ≤ T := Real.toNNReal_le_iff_le_coe.mpr hx.2
    have hyT : Real.toNNReal y ≤ T := Real.toNNReal_le_iff_le_coe.mpr hy.2
    refine (norm_operator_apply_sub_le S q T c₁ ℓ hgen hlip hxT hyT).trans (le_of_eq ?_)
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hx.2), Real.coe_toNNReal _ (sub_nonneg.mpr hy.2),
      Real.coe_toNNReal _ hx.1, Real.coe_toNNReal _ hy.1,
      show (T : ℝ) - x - (T - y) = -(x - y) by ring, abs_neg]
    ring
  have hcont : ContinuousOn φ (Set.Icc 0 T) :=
    (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal (c₁ + ℓ)) (fun x hx y hy => by
      rw [Real.coe_toNNReal _ (by positivity)]; exact hlipφ x hx y hy)).continuousOn
  have hle : ∀ k : ℕ, (k : ℝ) * τ ≤ ((k + 1 : ℕ) : ℝ) * τ := by
    intro k; push_cast; nlinarith
  have hint : ∀ k < n, IntervalIntegrable φ MeasureTheory.volume
      ((fun j : ℕ => (j : ℝ) * τ) k) ((fun j : ℕ => (j : ℝ) * τ) (k + 1)) := by
    intro k hk
    apply ContinuousOn.intervalIntegrable
    refine hcont.mono ?_
    simp only
    rw [Set.uIcc_of_le (hle k)]
    apply Set.Icc_subset_Icc (by positivity)
    rw [hTR]
    have : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hk
    nlinarith
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  simp only [Nat.cast_zero, zero_mul] at hsum
  rw [← hTR] at hsum
  have hpiece : ∀ k < n, ‖(τ : ℝ) • ψ k - ∫ s in ((k : ℝ) * τ)..(((k + 1 : ℕ) : ℝ) * τ), φ s‖
      ≤ (τ : ℝ) ^ 2 * (c₁ + ℓ) := by
    intro k hk
    have hI : ∫ s in ((k : ℝ) * τ)..(((k + 1 : ℕ) : ℝ) * τ), (φ s - ψ k)
        = (∫ s in ((k : ℝ) * τ)..(((k + 1 : ℕ) : ℝ) * τ), φ s) - (τ : ℝ) • ψ k := by
      rw [intervalIntegral.integral_sub (hint k hk) intervalIntegrable_const,
        intervalIntegral.integral_const]
      congr 2; push_cast; ring
    rw [norm_sub_rev, ← hI]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (k : ℝ) * τ)
      (b := ((k + 1 : ℕ) : ℝ) * τ) (C := (c₁ + ℓ) * τ) (f := fun s => φ s - ψ k)
      ?_
    · refine hb.trans (le_of_eq ?_)
      rw [abs_of_nonneg (by linarith [hle k])]; push_cast; ring
    · intro s hs
      rw [Set.uIoc_of_le (hle k)] at hs
      push_cast at hs
      have hs0 : 0 ≤ s := le_trans (by positivity) hs.1.le
      have hkn : ((k : ℝ) + 1) ≤ n := by exact_mod_cast hk
      have hsT : s ≤ T := by rw [hTR]; nlinarith [hs.2]
      have hk' : k • τ ≤ T := by
        rw [← NNReal.coe_le_coe, coe_nsmul_eq, hTR]
        have : (k : ℝ) ≤ n := by exact_mod_cast hk.le
        nlinarith
      have hmain := norm_operator_apply_sub_le S q T c₁ ℓ hgen hlip
        (a := Real.toNNReal ((T : ℝ) - s)) (a' := (n - 1 - k) • τ)
        (Real.toNNReal_le_iff_le_coe.mpr hsT) hk'
      refine hmain.trans ?_
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr hsT), Real.coe_toNNReal _ hs0, hTR]
      have hcast : ((n - 1 - k : ℕ) : ℝ) = n - 1 - k := by
        have h' : n - 1 - k + k + 1 = n := by omega
        have h'' : ((n - 1 - k : ℕ) : ℝ) + k + 1 = n := by exact_mod_cast h'
        linarith
      simp only [coe_nsmul_eq, hcast]
      rw [show (n : ℝ) * τ - s - (n - 1 - k) * τ = ((k : ℝ) + 1) * τ - s by ring]
      have h1 : |((k : ℝ) + 1) * τ - s| ≤ τ := by
        rw [abs_le]; constructor <;> nlinarith [hs.1, hs.2]
      have h2 : |s - k * τ| ≤ τ := by
        rw [abs_le]; constructor <;> nlinarith [hs.1, hs.2]
      nlinarith [mul_le_mul_of_nonneg_left h1 hc₁, mul_le_mul_of_nonneg_left h2 hℓ]
  have hD : ‖(A ^ n) f - S T f - (τ : ℝ) ^ 2 • ∑ k ∈ Finset.range n, ψ k‖
      ≤ n * (M * δ₃) + n * ((τ : ℝ) ^ 2 * ε) :=
    chernoff_leading_term_discrete S A τ n f (fun k => q (k • τ)) M δ₃ ε hpow h3 hq
  have hR : ‖(τ : ℝ) • ∑ k ∈ Finset.range n, ψ k - ∫ s in (0 : ℝ)..(T : ℝ), φ s‖
      ≤ n * ((τ : ℝ) ^ 2 * (c₁ + ℓ)) := by
    rw [← hsum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun k hk => hpiece k (Finset.mem_range.mp hk)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsplit : (A ^ n) f - S T f - (τ : ℝ) • ∫ s in (0 : ℝ)..(T : ℝ), φ s
      = ((A ^ n) f - S T f - (τ : ℝ) ^ 2 • ∑ k ∈ Finset.range n, ψ k)
        + (τ : ℝ) • ((τ : ℝ) • ∑ k ∈ Finset.range n, ψ k - ∫ s in (0 : ℝ)..(T : ℝ), φ s) := by
    rw [smul_sub, smul_smul, ← pow_two]; abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ0]
  have h4 := mul_le_mul_of_nonneg_left hR hτ0
  have h5 : (τ : ℝ) * (n * ((τ : ℝ) ^ 2 * (c₁ + ℓ))) = n * ((τ : ℝ) ^ 3 * (c₁ + ℓ)) := by ring
  linarith

/-! ## 6. Chernoff families with a bounded second-order defect -/

/-- **Duhamel bias of a Chernoff family, unbounded generator.** Let `F : ℝ≥0 → (E →L E)` with
`‖F(τ)ᵏ‖ ≤ M`, second-order consistency `‖F(τ) g − S(τ) g‖ ≤ K τ² ‖L² g‖` on `D(L²)` and the
third-order expansion `‖F(τ) g − S(τ) g − τ² Q g‖ ≤ K₃ τ³ ‖L³ g‖` on `D(L³)`, with `Q` bounded.
For `f ∈ D(L³)` such that `Q S(s) f ∈ D(L²)` with `‖L Q S(s) f‖ ≤ c₁`, `‖L² Q S(s) f‖ ≤ c₂`
for `s ≤ t`,
`‖F(t/n)ⁿ f − S(t) f − (t/n) ∫₀ᵗ S(t−s) Q S(s) f ds‖
   ≤ (M K₃ t³ ‖L³f‖ + M K c₂ t⁴ + t³ (c₁ + ‖Q‖ ‖L f‖)) / n²`. -/
public theorem chernoff_duhamel_bias_family (S : StronglyContinuousContractionSemigroup E)
    (F : ℝ≥0 → E →L[ℝ] E) (Q : E →L[ℝ] E) (M K K₃ c₁ c₂ : ℝ) (hK : 0 ≤ K) (hK₃ : 0 ≤ K₃)
    (hpow : ∀ (τ : ℝ≥0) (k : ℕ), ‖F τ ^ k‖ ≤ M)
    (hcons : ∀ (τ : ℝ≥0) (g g₁ g₂ : E), IsGenStep S g g₁ → IsGenStep S g₁ g₂ →
      ‖F τ g - S τ g‖ ≤ K * (τ : ℝ) ^ 2 * ‖g₂‖)
    (hcons₃ : ∀ (τ : ℝ≥0) (g g₁ g₂ g₃ : E), IsGenStep S g g₁ → IsGenStep S g₁ g₂ →
      IsGenStep S g₂ g₃ → ‖F τ g - S τ g - (τ : ℝ) ^ 2 • Q g‖ ≤ K₃ * (τ : ℝ) ^ 3 * ‖g₃‖)
    (t : ℝ≥0) {n : ℕ} (hn : 0 < n) {f f₁ f₂ f₃ : E}
    (h₁ : IsGenStep S f f₁) (h₂ : IsGenStep S f₁ f₂) (h₃ : IsGenStep S f₂ f₃)
    (hQ : ∀ s ≤ t, ∃ u₁ u₂ : E, IsGenStep S (Q (S s f)) u₁ ∧ IsGenStep S u₁ u₂ ∧
      ‖u₁‖ ≤ c₁ ∧ ‖u₂‖ ≤ c₂) :
    ‖(F (t / (n : ℝ≥0)) ^ n) f - S t f - ((t : ℝ) / n) • ∫ s in (0 : ℝ)..(t : ℝ),
        S (Real.toNNReal ((t : ℝ) - s)) (Q (S (Real.toNNReal s) f))‖
      ≤ (M * K₃ * (t : ℝ) ^ 3 * ‖f₃‖ + M * K * c₂ * (t : ℝ) ^ 4
          + (t : ℝ) ^ 3 * (c₁ + ‖Q‖ * ‖f₁‖)) / (n : ℝ) ^ 2 := by
  set τ : ℝ≥0 := t / (n : ℝ≥0) with hτ
  have hnτ : n • τ = t := nsmul_div_self t hn
  have hM : 0 ≤ M := (norm_nonneg _).trans (hpow 0 0)
  have hc₁ : 0 ≤ c₁ := by
    obtain ⟨u₁, _, _, _, hu, _⟩ := hQ 0 zero_le
    exact (norm_nonneg _).trans hu
  have hc₂ : 0 ≤ c₂ := by
    obtain ⟨u₁, u₂, _, _, _, hu⟩ := hQ 0 zero_le
    exact (norm_nonneg _).trans hu
  have hkt : ∀ k < n, k • τ ≤ t := by
    intro k hk
    rw [← hnτ]
    exact nsmul_le_nsmul_left zero_le hk.le
  have h := chernoff_leading_term_integral S (F τ) τ n f (fun s => Q (S s f)) M
    (K₃ * (τ : ℝ) ^ 3 * ‖f₃‖) (M * K * n * (τ : ℝ) ^ 2 * c₂) c₁ (‖Q‖ * ‖f₁‖) hc₁
    (by positivity) (fun k _ => hpow τ k)
    (fun k _ => (hcons₃ τ _ _ _ _ (h₁.operator _) (h₂.operator _) (h₃.operator _)).trans
      (mul_le_mul_of_nonneg_left (S.norm_apply_le _ f₃) (by positivity)))
    (fun k hk => by
      obtain ⟨u₁, u₂, hu₁, hu₂, -, hu₂'⟩ := hQ (k • τ) (hkt k hk)
      refine (chernoff_rate_unbounded S (F τ) τ (n - 1 - k) M K hK (fun j _ => hpow τ j)
        (hcons τ) hu₁ hu₂).trans ?_
      have hm : ((n - 1 - k : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : n - 1 - k ≤ n)
      have hMK : 0 ≤ M * K := mul_nonneg hM hK
      calc M * K * ((n - 1 - k : ℕ) : ℝ) * (τ : ℝ) ^ 2 * ‖u₂‖
          = (M * K) * (τ : ℝ) ^ 2 * (((n - 1 - k : ℕ) : ℝ) * ‖u₂‖) := by ring
        _ ≤ (M * K) * (τ : ℝ) ^ 2 * (n * c₂) := by
            gcongr
        _ = M * K * n * (τ : ℝ) ^ 2 * c₂ := by ring)
    (fun s hs => by
      obtain ⟨u₁, u₂, hu₁, -, hu₁', -⟩ := hQ s (hnτ ▸ hs)
      exact ⟨u₁, hu₁, hu₁'⟩)
    (fun a _ b _ => by
      calc ‖Q (S a f) - Q (S b f)‖ = ‖Q (S a f - S b f)‖ := by rw [map_sub]
        _ ≤ ‖Q‖ * ‖S a f - S b f‖ := Q.le_opNorm _
        _ ≤ ‖Q‖ * (|(a : ℝ) - b| * ‖f₁‖) :=
            mul_le_mul_of_nonneg_left (h₁.norm_operator_sub_le a b) (norm_nonneg _)
        _ = ‖Q‖ * ‖f₁‖ * |(a : ℝ) - b| := by ring)
  rw [hnτ] at h
  have hτR : (τ : ℝ) = (t : ℝ) / n := by rw [hτ, NNReal.coe_div, NNReal.coe_natCast]
  rw [hτR] at h
  refine h.trans (le_of_eq ?_)
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-! ## 7. Instance: backward Euler -/

/-- The positive Hille–Yosida shift `μ = τ⁻¹` attached to a step size `τ > 0`. -/
noncomputable def invShift (τ : ℝ≥0) (hτ : 0 < τ) : PositiveShift :=
  ⟨(τ : ℝ)⁻¹, Set.mem_Ioi.mpr (inv_pos.mpr (NNReal.coe_pos.mpr hτ))⟩

/-- **Backward Euler step** `J_τ = (I − τ L)⁻¹ = τ⁻¹ R(τ⁻¹, L)`. -/
public noncomputable def backwardEuler (S : StronglyContinuousContractionSemigroup E)
    (τ : ℝ≥0) (hτ : 0 < τ) : E →L[ℝ] E :=
  (τ : ℝ)⁻¹ • S.resolvent (invShift τ hτ)

/-- `‖J_τ‖ ≤ 1`. -/
public theorem backwardEuler_norm_le (S : StronglyContinuousContractionSemigroup E)
    (τ : ℝ≥0) (hτ : 0 < τ) : ‖backwardEuler S τ hτ‖ ≤ 1 := by
  have hτR : (0 : ℝ) < (τ : ℝ) := by exact_mod_cast hτ
  rw [backwardEuler, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (τ : ℝ)⁻¹)]
  have hop := S.opNorm_resolvent_le (invShift τ hτ)
  change ‖S.resolvent (invShift τ hτ)‖ ≤ ((τ : ℝ)⁻¹)⁻¹ at hop
  rw [inv_inv] at hop
  calc (τ : ℝ)⁻¹ * ‖S.resolvent (invShift τ hτ)‖
      ≤ (τ : ℝ)⁻¹ * (τ : ℝ) := mul_le_mul_of_nonneg_left hop (by positivity)
    _ = 1 := inv_mul_cancel₀ hτR.ne'

/-- `‖J_τᵏ‖ ≤ 1`. -/
public theorem backwardEuler_pow_norm_le (S : StronglyContinuousContractionSemigroup E)
    (τ : ℝ≥0) (hτ : 0 < τ) (k : ℕ) : ‖backwardEuler S τ hτ ^ k‖ ≤ 1 := by
  induction k with
  | zero => rw [pow_zero, ContinuousLinearMap.one_def]; exact ContinuousLinearMap.norm_id_le
  | succ k ih =>
      rw [pow_succ]
      refine le_trans (norm_mul_le _ _) ?_
      nlinarith [ih, backwardEuler_norm_le S τ hτ, norm_nonneg (backwardEuler S τ hτ ^ k),
        norm_nonneg (backwardEuler S τ hτ)]

/-- Resolvent identity: `J_τ p − p = τ J_τ (L p)`. -/
public theorem backwardEuler_sub_self (S : StronglyContinuousContractionSemigroup E)
    (τ : ℝ≥0) (hτ : 0 < τ) {p p' : E} (h : IsGenStep S p p') :
    backwardEuler S τ hτ p - p = (τ : ℝ) • backwardEuler S τ hτ p' := by
  obtain ⟨hp, hpq⟩ := h
  have hτR : (0 : ℝ) < (τ : ℝ) := by exact_mod_cast hτ
  have h0 := S.resolvent_smul_sub_generator (invShift τ hτ) ⟨p, hp⟩
  change S.resolvent (invShift τ hτ) ((τ : ℝ)⁻¹ • p - S.generator ⟨p, hp⟩) = p at h0
  rw [hpq, map_sub, map_smul] at h0
  simp only [backwardEuler, ContinuousLinearMap.smul_apply, smul_smul,
    mul_inv_cancel₀ hτR.ne', one_smul]
  rw [sub_eq_iff_eq_add] at h0 ⊢
  rw [h0]; abel

/-- Backward Euler Taylor identity on `D(L³)`:
`J_τ g = g + τ g₁ + τ² g₂ + τ³ J_τ g₃`. -/
public theorem backwardEuler_expand_three (S : StronglyContinuousContractionSemigroup E)
    (τ : ℝ≥0) (hτ : 0 < τ) {g g₁ g₂ g₃ : E}
    (h₁ : IsGenStep S g g₁) (h₂ : IsGenStep S g₁ g₂) (h₃ : IsGenStep S g₂ g₃) :
    backwardEuler S τ hτ g
      = g + (τ : ℝ) • g₁ + (τ : ℝ) ^ 2 • g₂ + (τ : ℝ) ^ 3 • backwardEuler S τ hτ g₃ := by
  have e1 := backwardEuler_sub_self S τ hτ h₁
  have e2 := backwardEuler_sub_self S τ hτ h₂
  have e3 := backwardEuler_sub_self S τ hτ h₃
  rw [sub_eq_iff_eq_add] at e1 e2 e3
  rw [e1, e2, e3]
  module

/-- **Second-order consistency of backward Euler**: `‖J_τ g − S(τ) g‖ ≤ (3/2) τ² ‖L² g‖`. -/
public theorem backwardEuler_consistency_two (S : StronglyContinuousContractionSemigroup E)
    (τ : ℝ≥0) (hτ : 0 < τ) {g g₁ g₂ : E} (h₁ : IsGenStep S g g₁) (h₂ : IsGenStep S g₁ g₂) :
    ‖backwardEuler S τ hτ g - S τ g‖ ≤ 3 / 2 * (τ : ℝ) ^ 2 * ‖g₂‖ := by
  have e1 := backwardEuler_sub_self S τ hτ h₁
  have e2 := backwardEuler_sub_self S τ hτ h₂
  rw [sub_eq_iff_eq_add] at e1 e2
  have hsplit : backwardEuler S τ hτ g - S τ g
      = (τ : ℝ) ^ 2 • backwardEuler S τ hτ g₂ - (S τ g - g - (τ : ℝ) • g₁) := by
    rw [e1, e2]; module
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  have hJ : ‖(τ : ℝ) ^ 2 • backwardEuler S τ hτ g₂‖ ≤ (τ : ℝ) ^ 2 * ‖g₂‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖backwardEuler S τ hτ g₂‖ ≤ ‖backwardEuler S τ hτ‖ * ‖g₂‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖g₂‖ := mul_le_mul_of_nonneg_right (backwardEuler_norm_le S τ hτ) (norm_nonneg _)
      _ = ‖g₂‖ := one_mul _
  have hT := norm_taylor_two_le h₁ h₂ τ
  linarith

/-- **Third-order expansion of backward Euler**:
`‖J_τ g − S(τ) g − (τ²/2) L² g‖ ≤ (7/6) τ³ ‖L³ g‖`. -/
public theorem backwardEuler_consistency_three (S : StronglyContinuousContractionSemigroup E)
    (τ : ℝ≥0) (hτ : 0 < τ) {g g₁ g₂ g₃ : E}
    (h₁ : IsGenStep S g g₁) (h₂ : IsGenStep S g₁ g₂) (h₃ : IsGenStep S g₂ g₃) :
    ‖backwardEuler S τ hτ g - S τ g - ((τ : ℝ) ^ 2 / 2) • g₂‖ ≤ 7 / 6 * (τ : ℝ) ^ 3 * ‖g₃‖ := by
  have hsplit : backwardEuler S τ hτ g - S τ g - ((τ : ℝ) ^ 2 / 2) • g₂
      = (τ : ℝ) ^ 3 • backwardEuler S τ hτ g₃
        - (S τ g - g - (τ : ℝ) • g₁ - ((τ : ℝ) ^ 2 / 2) • g₂) := by
    rw [backwardEuler_expand_three S τ hτ h₁ h₂ h₃]; module
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  have hJ : ‖(τ : ℝ) ^ 3 • backwardEuler S τ hτ g₃‖ ≤ (τ : ℝ) ^ 3 * ‖g₃‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖backwardEuler S τ hτ g₃‖ ≤ ‖backwardEuler S τ hτ‖ * ‖g₃‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖g₃‖ := mul_le_mul_of_nonneg_right (backwardEuler_norm_le S τ hτ) (norm_nonneg _)
      _ = ‖g₃‖ := one_mul _
  have hT := norm_taylor_three_le h₁ h₂ h₃ τ
  linarith

/-- Backward Euler as a Chernoff family on `ℝ≥0` (`J_0 = I`). -/
public noncomputable def backwardEulerFamily (S : StronglyContinuousContractionSemigroup E)
    (τ : ℝ≥0) : E →L[ℝ] E :=
  if h : 0 < τ then backwardEuler S τ h else 1

/-- **Backward Euler rate, recovered from `chernoff_rate_family`**:
`‖J_{t/n}ⁿ f − S(t) f‖ ≤ (3/2) t²/n ‖L² f‖`. -/
public theorem backward_euler_rate (S : StronglyContinuousContractionSemigroup E)
    (t : ℝ≥0) {n : ℕ} (hn : 0 < n) {f f₁ f₂ : E}
    (h₁ : IsGenStep S f f₁) (h₂ : IsGenStep S f₁ f₂) :
    ‖(backwardEulerFamily S (t / (n : ℝ≥0)) ^ n) f - S t f‖
      ≤ 3 / 2 * (t : ℝ) ^ 2 / n * ‖f₂‖ := by
  have h := chernoff_rate_family S (backwardEulerFamily S) 1 (3 / 2) (by norm_num)
    (fun τ k => by
      unfold backwardEulerFamily
      split_ifs with hτ
      · exact backwardEuler_pow_norm_le S τ hτ k
      · rw [one_pow]; exact ContinuousLinearMap.norm_id_le)
    (fun τ g g₁ g₂ hg₁ hg₂ => by
      unfold backwardEulerFamily
      split_ifs with hτ
      · exact backwardEuler_consistency_two S τ hτ hg₁ hg₂
      · have hτ0 : τ = 0 := le_antisymm (not_lt.mp hτ) zero_le
        subst hτ0
        simp)
    t hn h₁ h₂
  linarith

/-- **Duhamel bias of backward Euler (unbounded generator).** For `f ∈ D(L⁴)`,
`‖J_{t/n}ⁿ f − S(t) f − (t²/(2n)) S(t) L² f‖ ≤ ((13/6) t³ ‖L³ f‖ + (3/4) t⁴ ‖L⁴ f‖) / n²`.
Here `Q = L²/2` is unbounded, so this uses `chernoff_leading_term_integral` with
`q(s) = ½ S(s) L² f`; the Duhamel integral `(t/n) ∫₀ᵗ S(t−s) q(s) ds` equals
`(t²/(2n)) S(t) L² f`. -/
public theorem backward_euler_duhamel_bias (S : StronglyContinuousContractionSemigroup E)
    (t : ℝ≥0) {n : ℕ} (hn : 0 < n) (hτ : 0 < t / (n : ℝ≥0)) {f f₁ f₂ f₃ f₄ : E}
    (h₁ : IsGenStep S f f₁) (h₂ : IsGenStep S f₁ f₂) (h₃ : IsGenStep S f₂ f₃)
    (h₄ : IsGenStep S f₃ f₄) :
    ‖(backwardEuler S (t / (n : ℝ≥0)) hτ ^ n) f - S t f
        - ((t : ℝ) ^ 2 / (2 * n)) • S t f₂‖
      ≤ (13 / 6 * (t : ℝ) ^ 3 * ‖f₃‖ + 3 / 4 * (t : ℝ) ^ 4 * ‖f₄‖) / (n : ℝ) ^ 2 := by
  set τ : ℝ≥0 := t / (n : ℝ≥0) with hτdef
  have hnτ : n • τ = t := nsmul_div_self t hn
  set J := backwardEuler S τ hτ with hJ
  have h := chernoff_leading_term_integral S J τ n f (fun s => (1 / 2 : ℝ) • S s f₂) 1
    (7 / 6 * (τ : ℝ) ^ 3 * ‖f₃‖) (3 / 4 * n * (τ : ℝ) ^ 2 * ‖f₄‖) (‖f₃‖ / 2) (‖f₃‖ / 2)
    (by positivity) (by positivity) (fun k _ => backwardEuler_pow_norm_le S τ hτ k)
    (fun k _ => by
      have e : (τ : ℝ) ^ 2 • ((1 / 2 : ℝ) • S (k • τ) f₂) = ((τ : ℝ) ^ 2 / 2) • S (k • τ) f₂ := by
        rw [smul_smul]; congr 1; ring
      rw [e]
      refine (backwardEuler_consistency_three S τ hτ (h₁.operator _) (h₂.operator _)
        (h₃.operator _)).trans ?_
      exact mul_le_mul_of_nonneg_left (S.norm_apply_le _ f₃) (by positivity))
    (fun k hk => by
      refine (chernoff_rate_unbounded S J τ (n - 1 - k) 1 (3 / 2) (by norm_num)
        (fun j _ => backwardEuler_pow_norm_le S τ hτ j)
        (fun g g₁ g₂ hg₁ hg₂ => backwardEuler_consistency_two S τ hτ hg₁ hg₂)
        ((h₃.operator (k • τ)).smul (1 / 2)) ((h₄.operator (k • τ)).smul (1 / 2))).trans ?_
      have hm : ((n - 1 - k : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : n - 1 - k ≤ n)
      have hf4 : ‖(1 / 2 : ℝ) • S (k • τ) f₄‖ ≤ ‖f₄‖ / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
        linarith [S.norm_apply_le (k • τ) f₄]
      calc 1 * (3 / 2) * ((n - 1 - k : ℕ) : ℝ) * (τ : ℝ) ^ 2 * ‖(1 / 2 : ℝ) • S (k • τ) f₄‖
          = 3 / 2 * (τ : ℝ) ^ 2 * (((n - 1 - k : ℕ) : ℝ) * ‖(1 / 2 : ℝ) • S (k • τ) f₄‖) := by
            ring
        _ ≤ 3 / 2 * (τ : ℝ) ^ 2 * (n * (‖f₄‖ / 2)) := by gcongr
        _ = 3 / 4 * n * (τ : ℝ) ^ 2 * ‖f₄‖ := by ring)
    (fun s _ => ⟨(1 / 2 : ℝ) • S s f₃, (h₃.operator s).smul (1 / 2), by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
      linarith [S.norm_apply_le s f₃]⟩)
    (fun a _ b _ => by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
      have := h₃.norm_operator_sub_le a b
      nlinarith [abs_nonneg ((a : ℝ) - b), norm_nonneg f₃])
  rw [hnτ] at h
  -- evaluate the Duhamel integral
  have hint : ∫ s in (0 : ℝ)..(t : ℝ),
      S (Real.toNNReal ((t : ℝ) - s)) ((fun s => (1 / 2 : ℝ) • S s f₂) (Real.toNNReal s))
      = (t : ℝ) • ((1 / 2 : ℝ) • S t f₂) := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 / 2 : ℝ) • S t f₂), intervalIntegral.integral_const, sub_zero]
    intro s hs
    rw [Set.uIcc_of_le t.coe_nonneg] at hs
    simp only
    rw [map_smul, ← S.add_apply]
    congr 3
    rw [← NNReal.coe_inj, NNReal.coe_add, Real.coe_toNNReal _ (sub_nonneg.mpr hs.2),
      Real.coe_toNNReal _ hs.1]
    ring
  rw [hint] at h
  have hτR : (τ : ℝ) = (t : ℝ) / n := by rw [hτdef, NNReal.coe_div, NNReal.coe_natCast]
  have hlead : (τ : ℝ) • ((t : ℝ) • ((1 / 2 : ℝ) • S t f₂)) = ((t : ℝ) ^ 2 / (2 * n)) • S t f₂ := by
    rw [smul_smul, smul_smul, hτR]; congr 1; ring
  rw [hlead, hτR] at h
  refine h.trans (le_of_eq ?_)
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

end ChernoffProductNotes.ChernoffUnboundedRate
