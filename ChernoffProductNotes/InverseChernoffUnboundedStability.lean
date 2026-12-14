/-
# Quantitative inverse Chernoff stability for unbounded generators

Built on the frac-lap-lean `StronglyContinuousContractionSemigroup E`
(`FracLap.Core.C0Semigroup` / `FracLap.Core.HilleYosidaCorrespondence`,
Mathlib v4.36.0). It depends only on the standard axioms.

Throughout, `S` is a contraction `C₀`-semigroup on a real Banach space `E` with (unbounded)
generator `L = S.generator : D(L) → E`, and `F : ℝ≥0 → (E →L[ℝ] E)` is a Chernoff family.
For `f ∈ D(L)` with `L f ∈ D(L)` we write `g = L f`, `h = L² f`.

Main results:
* `taylor_remainder_le` — `‖S(τ) f − f − τ L f‖ ≤ (τ²/2) ‖L² f‖` on `D(L²)`.
* `inverse_semigroup_stability` — semigroup level: for `f ∈ D(L₁²) ∩ D(L₂²)` and `t > 0`,
  `‖L₁f − L₂f‖ ≤ ‖S₁(t)f − S₂(t)f‖ / t + (t/2)(‖L₁²f‖ + ‖L₂²f‖)`.
* `pow_apply_sub_sub_smul_le` — the telescoping core `Cⁿ f − f = ∑_{k<n} Cᵏ (C − 1) f`:
  `‖Cⁿ f − f − nτ g‖ ≤ n M K τ² + M K' (nτ)² / 2`.
* `chernoff_expansion` / `chernoff_expansion_uniform` — `‖F(t/n)ⁿ f − f − t g‖ ≤
  (M K / n + M K' / 2) t² ≤ (M K + M K'/2) t²` for every `n ≥ 1` with `t ≤ n δ`.
* `inverse_chernoff_vector_stability` (vectors `g_i`) and `inverse_chernoff_unbounded_stability`
  (generators `L_i`): uniformly in `n ≥ 1`,
  `‖L₁f − L₂f‖ ≤ ‖F₁(t/n)ⁿ f − F₂(t/n)ⁿ f‖ / t + t (2 M K + M K')`.
* `semigroup_chernoff_hypotheses` — non-vacuity: `F = S` satisfies all hypotheses on `D(L²)`.
* `generator_eq_of_chernoff_tendsto` — identification of limits: if `F` is tangent at `f` to a
  vector `g` (with the orbit bound) and `F(t/n)ⁿ f → S(t) f` for small `t`, then `f ∈ D(L)` and
  `L f = g`; no a priori domain assumption on `f`.
* `chernoff_vector_eq`, `generator_apply_eq_of_chernoff_agree` — uniqueness of the vector `L f`
  from finite-`n` Chernoff data at arbitrarily small times, agreeing up to `o(t)`;
  `agree_of_agree_on` reduces exact agreement on a set of times accumulating at `0` to this.
* `IsGeneratorCore`, `isGeneratorCore_sqDomain` (`D(L²)` is a core of `L`),
  `generator_extends_of_core`, `generatorDomain_le_of_extends` (maximality of generators via the
  resolvent), `semigroup_eq_of_core`, and `semigroup_eq_of_chernoff_data`: if the Chernoff data
  of `F₁, F₂` agree on a core `D₀` of `L₁` with `D₀ ⊆ D(L₂)`, then `S₁ = S₂`, hence `L₁ = L₂`
  with equal domains. `semigroup_eq_of_chernoff_data_sqDomain` takes `D₀ = D(L₁²)`;
  `semigroup_eq_of_trajectories_agree_sqDomain` is the semigroup-level analogue.

The orbit bound `‖F(τ) g − g‖ ≤ K' τ` at `g = L f` cannot be dropped: see the two-dimensional
counterexample `tangency_without_orbit_bound_not_unique` in `InverseChernoffUnbounded`.
-/
module

public import FracLap.Core.HilleYosidaCorrespondence

set_option linter.style.header false
set_option linter.style.show false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.longLine false

open scoped NNReal
open FracLap Filter Topology

namespace ChernoffProductNotes.InverseChernoffUnboundedStability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## 1. Abstract telescoping estimates for a single bounded operator -/

/-- Telescoping orbit bound: `‖Cⁿ g − g‖ ≤ n M ‖C g − g‖` when `‖Cᵏ‖ ≤ M` for all `k`. -/
public theorem norm_pow_apply_sub_le (C : E →L[ℝ] E) {M : ℝ} (hM : ∀ k : ℕ, ‖C ^ k‖ ≤ M)
    (g : E) (n : ℕ) : ‖(C ^ n) g - g‖ ≤ n * M * ‖C g - g‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hdecomp : (C ^ (n + 1)) g - g = (C ^ n) (C g - g) + ((C ^ n) g - g) := by
      rw [pow_succ, ContinuousLinearMap.mul_apply, map_sub]; abel
    rw [hdecomp]
    calc _ ≤ ‖(C ^ n) (C g - g)‖ + ‖(C ^ n) g - g‖ := norm_add_le _ _
      _ ≤ M * ‖C g - g‖ + n * M * ‖C g - g‖ :=
          add_le_add (((C ^ n).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hM n) (norm_nonneg _))) ih
      _ = _ := by push_cast; ring

/-- **Telescoping core.** If `‖Cᵏ‖ ≤ M`, `‖C f − f − τ g‖ ≤ K τ²` and `‖C g − g‖ ≤ K' τ`, then
`‖Cⁿ f − f − (nτ) g‖ ≤ n M K τ² + M K' (nτ)² / 2`. It rests on
`Cⁿ⁺¹ f − f − (n+1)τ g = Cⁿ (C f − f − τ g) + (Cⁿ f − f − nτ g) + τ (Cⁿ g − g)`. -/
public theorem pow_apply_sub_sub_smul_le (C : E →L[ℝ] E) {M K K' τ : ℝ}
    (hM : ∀ k : ℕ, ‖C ^ k‖ ≤ M) (hM0 : 0 ≤ M) (hK' : 0 ≤ K') (hτ : 0 ≤ τ) (f g : E)
    (htan : ‖C f - f - τ • g‖ ≤ K * τ ^ 2) (horb : ‖C g - g‖ ≤ K' * τ) (n : ℕ) :
    ‖(C ^ n) f - f - ((n : ℝ) * τ) • g‖ ≤ n * M * K * τ ^ 2 + M * K' * ((n : ℝ) * τ) ^ 2 / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hdecomp : (C ^ (n + 1)) f - f - (((n + 1 : ℕ) : ℝ) * τ) • g =
        (C ^ n) (C f - f - τ • g) + ((C ^ n) f - f - ((n : ℝ) * τ) • g) +
          τ • ((C ^ n) g - g) := by
      rw [pow_succ, ContinuousLinearMap.mul_apply, map_sub, map_sub, map_smul]
      push_cast
      module
    have horbn : ‖(C ^ n) g - g‖ ≤ n * M * (K' * τ) :=
      (norm_pow_apply_sub_le C hM g n).trans
        (mul_le_mul_of_nonneg_left horb (by positivity))
    have h1 : ‖(C ^ n) (C f - f - τ • g)‖ ≤ M * (K * τ ^ 2) :=
      ((C ^ n).le_opNorm _).trans
        (mul_le_mul (hM n) htan (norm_nonneg _) hM0)
    have h3 : ‖τ • ((C ^ n) g - g)‖ ≤ τ * (n * M * (K' * τ)) := by
      rw [norm_smul, Real.norm_of_nonneg hτ]
      exact mul_le_mul_of_nonneg_left horbn hτ
    rw [hdecomp]
    calc _ ≤ ‖(C ^ n) (C f - f - τ • g) + ((C ^ n) f - f - ((n : ℝ) * τ) • g)‖ +
          ‖τ • ((C ^ n) g - g)‖ := norm_add_le _ _
      _ ≤ ‖(C ^ n) (C f - f - τ • g)‖ + ‖(C ^ n) f - f - ((n : ℝ) * τ) • g‖ +
          ‖τ • ((C ^ n) g - g)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ M * (K * τ ^ 2) + (n * M * K * τ ^ 2 + M * K' * ((n : ℝ) * τ) ^ 2 / 2) +
          τ * (n * M * (K' * τ)) := by gcongr
      _ ≤ _ := by
          push_cast
          have : 0 ≤ M * K' * τ ^ 2 := by positivity
          nlinarith

/-- **Two expansions give a stability bound.** If `‖A − f − t g₁‖ ≤ Q₁ t²` and
`‖B − f − t g₂‖ ≤ Q₂ t²` with `t > 0`, then `‖g₁ − g₂‖ ≤ ‖A − B‖ / t + t (Q₁ + Q₂)`. -/
public theorem norm_sub_le_of_expansions {A B f g₁ g₂ : E} {t Q₁ Q₂ : ℝ} (ht : 0 < t)
    (h₁ : ‖A - f - t • g₁‖ ≤ Q₁ * t ^ 2) (h₂ : ‖B - f - t • g₂‖ ≤ Q₂ * t ^ 2) :
    ‖g₁ - g₂‖ ≤ ‖A - B‖ / t + t * (Q₁ + Q₂) := by
  have hid : t • (g₁ - g₂) = (A - B) - (A - f - t • g₁) + (B - f - t • g₂) := by module
  have key : t * ‖g₁ - g₂‖ ≤ ‖A - B‖ + (Q₁ + Q₂) * t ^ 2 := by
    have := norm_smul t (g₁ - g₂)
    rw [Real.norm_of_nonneg ht.le, hid] at this
    rw [← this]
    calc _ ≤ ‖(A - B) - (A - f - t • g₁)‖ + ‖B - f - t • g₂‖ := norm_add_le _ _
      _ ≤ ‖A - B‖ + ‖A - f - t • g₁‖ + ‖B - f - t • g₂‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ _ := by nlinarith
  rw [div_add' _ _ _ ht.ne', le_div_iff₀ ht]
  nlinarith

/-! ## 2. Chernoff-level expansion, uniform in `n` -/

theorem coe_div_natCast (t : ℝ≥0) (n : ℕ) : ((t / n : ℝ≥0) : ℝ) = (t : ℝ) / n := by
  rw [NNReal.coe_div, NNReal.coe_natCast]

/-- **Chernoff expansion with the sharp `1/n` term.** Assume, for all `τ ≤ δ`, stability
`‖F(τ)ᵏ‖ ≤ M`, tangency `‖F(τ) f − f − τ g‖ ≤ K τ²` and the orbit bound
`‖F(τ) g − g‖ ≤ K' τ`. Then for `n ≥ 1` and `t ≤ n δ`,
`‖F(t/n)ⁿ f − f − t g‖ ≤ (M K / n + M K' / 2) t²`. -/
public theorem chernoff_expansion (F : ℝ≥0 → E →L[ℝ] E) {M K K' : ℝ} {δ : ℝ≥0}
    (hM : ∀ τ : ℝ≥0, τ ≤ δ → ∀ k : ℕ, ‖F τ ^ k‖ ≤ M) (hM0 : 0 ≤ M) (hK' : 0 ≤ K')
    (f g : E)
    (htan : ∀ τ : ℝ≥0, τ ≤ δ → ‖F τ f - f - (τ : ℝ) • g‖ ≤ K * (τ : ℝ) ^ 2)
    (horb : ∀ τ : ℝ≥0, τ ≤ δ → ‖F τ g - g‖ ≤ K' * τ)
    (t : ℝ≥0) {n : ℕ} (hn : 1 ≤ n) (htn : (t : ℝ) ≤ n * δ) :
    ‖(F (t / n) ^ n) f - f - (t : ℝ) • g‖ ≤ (M * K / n + M * K' / 2) * (t : ℝ) ^ 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hτδ : t / (n : ℝ≥0) ≤ δ := by
    rw [← NNReal.coe_le_coe, coe_div_natCast, div_le_iff₀ hnR, mul_comm]; exact htn
  have h := pow_apply_sub_sub_smul_le (F (t / n)) (hM _ hτδ) hM0 hK'
    (t / (n : ℝ≥0)).coe_nonneg f g (htan _ hτδ) (horb _ hτδ) n
  rw [coe_div_natCast] at h
  have hnt : (n : ℝ) * ((t : ℝ) / n) = t := by field_simp
  rw [hnt] at h
  refine h.trans (le_of_eq ?_)
  field_simp

/-- **Chernoff expansion, uniform in `n`**: `‖F(t/n)ⁿ f − f − t g‖ ≤ (M K + M K'/2) t²`. -/
public theorem chernoff_expansion_uniform (F : ℝ≥0 → E →L[ℝ] E) {M K K' : ℝ} {δ : ℝ≥0}
    (hM : ∀ τ : ℝ≥0, τ ≤ δ → ∀ k : ℕ, ‖F τ ^ k‖ ≤ M) (hM0 : 0 ≤ M) (hK : 0 ≤ K)
    (hK' : 0 ≤ K') (f g : E)
    (htan : ∀ τ : ℝ≥0, τ ≤ δ → ‖F τ f - f - (τ : ℝ) • g‖ ≤ K * (τ : ℝ) ^ 2)
    (horb : ∀ τ : ℝ≥0, τ ≤ δ → ‖F τ g - g‖ ≤ K' * τ)
    (t : ℝ≥0) {n : ℕ} (hn : 1 ≤ n) (htn : (t : ℝ) ≤ n * δ) :
    ‖(F (t / n) ^ n) f - f - (t : ℝ) • g‖ ≤ (M * K + M * K' / 2) * (t : ℝ) ^ 2 := by
  refine (chernoff_expansion F hM hM0 hK' f g htan horb t hn htn).trans ?_
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : M * K / n ≤ M * K := div_le_self (by positivity) hnR
  gcongr

/-- **Quantitative inverse Chernoff stability (vector form)**, uniformly in `n ≥ 1`:
`‖g₁ − g₂‖ ≤ ‖F₁(t/n)ⁿ f − F₂(t/n)ⁿ f‖ / t + t (2 M K + M K')`. -/
public theorem inverse_chernoff_vector_stability (F₁ F₂ : ℝ≥0 → E →L[ℝ] E) {M K K' : ℝ}
    {δ : ℝ≥0}
    (hM₁ : ∀ τ : ℝ≥0, τ ≤ δ → ∀ k : ℕ, ‖F₁ τ ^ k‖ ≤ M)
    (hM₂ : ∀ τ : ℝ≥0, τ ≤ δ → ∀ k : ℕ, ‖F₂ τ ^ k‖ ≤ M)
    (hM0 : 0 ≤ M) (hK : 0 ≤ K) (hK' : 0 ≤ K') (f g₁ g₂ : E)
    (htan₁ : ∀ τ : ℝ≥0, τ ≤ δ → ‖F₁ τ f - f - (τ : ℝ) • g₁‖ ≤ K * (τ : ℝ) ^ 2)
    (htan₂ : ∀ τ : ℝ≥0, τ ≤ δ → ‖F₂ τ f - f - (τ : ℝ) • g₂‖ ≤ K * (τ : ℝ) ^ 2)
    (horb₁ : ∀ τ : ℝ≥0, τ ≤ δ → ‖F₁ τ g₁ - g₁‖ ≤ K' * τ)
    (horb₂ : ∀ τ : ℝ≥0, τ ≤ δ → ‖F₂ τ g₂ - g₂‖ ≤ K' * τ)
    {t : ℝ≥0} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) (htn : (t : ℝ) ≤ n * δ) :
    ‖g₁ - g₂‖ ≤ ‖(F₁ (t / n) ^ n) f - (F₂ (t / n) ^ n) f‖ / t + t * (2 * M * K + M * K') := by
  have h := norm_sub_le_of_expansions (NNReal.coe_pos.mpr ht)
    (chernoff_expansion_uniform F₁ hM₁ hM0 hK hK' f g₁ htan₁ horb₁ t hn htn)
    (chernoff_expansion_uniform F₂ hM₂ hM0 hK hK' f g₂ htan₂ horb₂ t hn htn)
  refine h.trans (le_of_eq ?_)
  ring

/-! ## 3. Semigroup level -/

namespace Semigroup

variable [CompleteSpace E] (S : StronglyContinuousContractionSemigroup E)

/-- First-order orbit bound on `D(L)`: `‖S(τ) g − g‖ ≤ τ ‖L g‖`. -/
public theorem orbit_sub_le (g h : E) (hg : g ∈ S.generatorDomain)
    (hh : S.generator ⟨g, hg⟩ = h) (τ : ℝ≥0) : ‖S τ g - g‖ ≤ ‖h‖ * τ := by
  have h0 := S.operator_sub_eq_integral ⟨g, hg⟩ τ
  rw [hh] at h0
  change S τ g - g = _ at h0
  rw [h0, ← S.orbitIntegral_apply]
  exact S.norm_orbitIntegral_le h τ

/-- **Second-order Taylor remainder on `D(L²)`**:
`‖S(τ) f − f − τ L f‖ ≤ (τ²/2) ‖L² f‖`, via `operator_sub_eq_integral` applied twice. -/
public theorem taylor_remainder_le (f g h : E) (hf : f ∈ S.generatorDomain)
    (hg_eq : S.generator ⟨f, hf⟩ = g) (hg : g ∈ S.generatorDomain)
    (hh_eq : S.generator ⟨g, hg⟩ = h) (τ : ℝ≥0) :
    ‖S τ f - f - (τ : ℝ) • g‖ ≤ ‖h‖ / 2 * (τ : ℝ) ^ 2 := by
  have hII_S : IntervalIntegrable (fun s => S (Real.toNNReal s) g)
      MeasureTheory.volume 0 (τ : ℝ) :=
    (S.continuous_operator_toNNReal g).intervalIntegrable _ _
  have hII_c : IntervalIntegrable (fun _ : ℝ => g) MeasureTheory.volume 0 (τ : ℝ) :=
    intervalIntegrable_const
  have hint1 : S τ f - f = ∫ s in (0 : ℝ)..(τ : ℝ), S (Real.toNNReal s) g := by
    have h0 := S.operator_sub_eq_integral ⟨f, hf⟩ τ
    rw [hg_eq] at h0
    exact h0
  have hint2 : ∫ _s in (0 : ℝ)..(τ : ℝ), (g : E) = (τ : ℝ) • g := by
    rw [intervalIntegral.integral_const, sub_zero]
  have hrw : S τ f - f - (τ : ℝ) • g
      = ∫ s in (0 : ℝ)..(τ : ℝ), (S (Real.toNNReal s) g - g) := by
    rw [intervalIntegral.integral_sub hII_S hII_c, ← hint1, hint2]
  rw [hrw]
  have hbound_pt : ∀ s ∈ Set.Ioc (0 : ℝ) (τ : ℝ),
      ‖S (Real.toNNReal s) g - g‖ ≤ ‖h‖ * s := by
    intro s hs
    refine (orbit_sub_le S g h hg hh_eq (Real.toNNReal s)).trans (le_of_eq ?_)
    rw [Real.coe_toNNReal s hs.1.le]
  have hbound_int : IntervalIntegrable (fun s => ‖h‖ * s) MeasureTheory.volume 0 (τ : ℝ) :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le
    (f := fun s => S (Real.toNNReal s) g - g) (g := fun s => ‖h‖ * s)
    (a := 0) (b := (τ : ℝ)) (by positivity)
    (Filter.Eventually.of_forall hbound_pt) hbound_int
  have hcalc : ∫ s in (0 : ℝ)..(τ : ℝ), ‖h‖ * s = ‖h‖ / 2 * (τ : ℝ) ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  rw [hcalc] at hnorm_le
  exact hnorm_le

/-- **Semigroup-level inverse stability on `D(L₁²) ∩ D(L₂²)`**: for `t > 0`,
`‖L₁f − L₂f‖ ≤ ‖S₁(t)f − S₂(t)f‖ / t + (t/2)(‖L₁²f‖ + ‖L₂²f‖)`. -/
public theorem inverse_semigroup_stability (S₁ S₂ : StronglyContinuousContractionSemigroup E)
    (f g₁ g₂ h₁ h₂ : E)
    (hf₁ : f ∈ S₁.generatorDomain) (hg₁_eq : S₁.generator ⟨f, hf₁⟩ = g₁)
    (hg₁ : g₁ ∈ S₁.generatorDomain) (hh₁_eq : S₁.generator ⟨g₁, hg₁⟩ = h₁)
    (hf₂ : f ∈ S₂.generatorDomain) (hg₂_eq : S₂.generator ⟨f, hf₂⟩ = g₂)
    (hg₂ : g₂ ∈ S₂.generatorDomain) (hh₂_eq : S₂.generator ⟨g₂, hg₂⟩ = h₂)
    {t : ℝ≥0} (ht : 0 < t) :
    ‖g₁ - g₂‖ ≤ ‖S₁ t f - S₂ t f‖ / t + (t : ℝ) / 2 * (‖h₁‖ + ‖h₂‖) := by
  have h := norm_sub_le_of_expansions (NNReal.coe_pos.mpr ht)
    (taylor_remainder_le S₁ f g₁ h₁ hf₁ hg₁_eq hg₁ hh₁_eq t)
    (taylor_remainder_le S₂ f g₂ h₂ hf₂ hg₂_eq hg₂ hh₂_eq t)
  refine h.trans (le_of_eq ?_)
  ring

/-- Powers of the semigroup operators are contractions. -/
public theorem norm_operator_pow_le_one (τ : ℝ≥0) (k : ℕ) : ‖S τ ^ k‖ ≤ 1 := by
  induction k with
  | zero => rw [pow_zero, ContinuousLinearMap.one_def]; exact ContinuousLinearMap.norm_id_le
  | succ k ih =>
    rw [pow_succ]
    refine le_trans (norm_mul_le _ _) ?_
    nlinarith [ih, S.norm_operator_le_one τ, norm_nonneg (S τ ^ k), norm_nonneg (S τ)]

/-- **Non-vacuity.** On `D(L²)` the family `F = S` satisfies every hypothesis of the Chernoff
stability theorem, with `M = 1`, `K = ‖L² f‖ / 2`, `K' = ‖L² f‖`, for every `δ`. -/
public theorem semigroup_chernoff_hypotheses (f g h : E) (hf : f ∈ S.generatorDomain)
    (hg_eq : S.generator ⟨f, hf⟩ = g) (hg : g ∈ S.generatorDomain)
    (hh_eq : S.generator ⟨g, hg⟩ = h) :
    (∀ τ : ℝ≥0, ∀ k : ℕ, ‖S τ ^ k‖ ≤ 1) ∧
      (∀ τ : ℝ≥0, ‖S τ f - f - (τ : ℝ) • g‖ ≤ ‖h‖ / 2 * (τ : ℝ) ^ 2) ∧
      (∀ τ : ℝ≥0, ‖S τ g - g‖ ≤ ‖h‖ * τ) :=
  ⟨norm_operator_pow_le_one S, taylor_remainder_le S f g h hf hg_eq hg hh_eq,
    orbit_sub_le S g h hg hh_eq⟩

/-- **Quantitative inverse Chernoff stability for unbounded generators**, uniformly in `n ≥ 1`:
if `F_i` are stable (`‖F_i(τ)ᵏ‖ ≤ M`), tangent to `L_i` at `f` with quadratic remainder
(`‖F_i(τ) f − f − τ L_i f‖ ≤ K τ²`) and satisfy the orbit bound at `L_i f`
(`‖F_i(τ) L_i f − L_i f‖ ≤ K' τ`) for `τ ≤ δ`, then for `t > 0`, `n ≥ 1`, `t ≤ n δ`,
`‖L₁f − L₂f‖ ≤ ‖F₁(t/n)ⁿ f − F₂(t/n)ⁿ f‖ / t + t (2 M K + M K')`. -/
public theorem inverse_chernoff_unbounded_stability
    (S₁ S₂ : StronglyContinuousContractionSemigroup E) (F₁ F₂ : ℝ≥0 → E →L[ℝ] E)
    {M K K' : ℝ} {δ : ℝ≥0}
    (hM₁ : ∀ τ : ℝ≥0, τ ≤ δ → ∀ k : ℕ, ‖F₁ τ ^ k‖ ≤ M)
    (hM₂ : ∀ τ : ℝ≥0, τ ≤ δ → ∀ k : ℕ, ‖F₂ τ ^ k‖ ≤ M)
    (hM0 : 0 ≤ M) (hK : 0 ≤ K) (hK' : 0 ≤ K') (f : E)
    (hf₁ : f ∈ S₁.generatorDomain) (hf₂ : f ∈ S₂.generatorDomain)
    (htan₁ : ∀ τ : ℝ≥0, τ ≤ δ →
      ‖F₁ τ f - f - (τ : ℝ) • S₁.generator ⟨f, hf₁⟩‖ ≤ K * (τ : ℝ) ^ 2)
    (htan₂ : ∀ τ : ℝ≥0, τ ≤ δ →
      ‖F₂ τ f - f - (τ : ℝ) • S₂.generator ⟨f, hf₂⟩‖ ≤ K * (τ : ℝ) ^ 2)
    (horb₁ : ∀ τ : ℝ≥0, τ ≤ δ →
      ‖F₁ τ (S₁.generator ⟨f, hf₁⟩) - S₁.generator ⟨f, hf₁⟩‖ ≤ K' * τ)
    (horb₂ : ∀ τ : ℝ≥0, τ ≤ δ →
      ‖F₂ τ (S₂.generator ⟨f, hf₂⟩) - S₂.generator ⟨f, hf₂⟩‖ ≤ K' * τ)
    {t : ℝ≥0} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) (htn : (t : ℝ) ≤ n * δ) :
    ‖S₁.generator ⟨f, hf₁⟩ - S₂.generator ⟨f, hf₂⟩‖ ≤
      ‖(F₁ (t / n) ^ n) f - (F₂ (t / n) ^ n) f‖ / t + t * (2 * M * K + M * K') :=
  inverse_chernoff_vector_stability F₁ F₂ hM₁ hM₂ hM0 hK hK' f _ _ htan₁ htan₂ horb₁ horb₂
    ht hn htn

/-- Eventually in `n`, `n ≥ 1` and `t ≤ n δ` (for `δ > 0`). -/
theorem eventually_admissible (t : ℝ≥0) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ (t : ℝ) ≤ n * δ := by
  have hδR : (0 : ℝ) < δ := NNReal.coe_pos.mpr hδ
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((t : ℝ) / δ)] with n hn hn'
  exact ⟨hn, (div_le_iff₀ hδR).mp hn'⟩

/-- **Identification of limits: the Chernoff data determine `L f` exactly.** Suppose `F` is
stable, tangent at `f` to a vector `g` with quadratic remainder, satisfies the orbit bound at `g`
(all for `τ ≤ δ`, `δ > 0`), and `F(t/n)ⁿ f → S(t) f` for all sufficiently small `t > 0`. Then
`f ∈ D(L)` and `L f = g`. No a priori domain assumption on `f` is made. -/
public theorem generator_eq_of_chernoff_tendsto (F : ℝ≥0 → E →L[ℝ] E) {M K K' : ℝ}
    {δ : ℝ≥0} (hδ : 0 < δ)
    (hM : ∀ τ : ℝ≥0, τ ≤ δ → ∀ k : ℕ, ‖F τ ^ k‖ ≤ M) (hM0 : 0 ≤ M) (hK : 0 ≤ K)
    (hK' : 0 ≤ K') (f g : E)
    (htan : ∀ τ : ℝ≥0, τ ≤ δ → ‖F τ f - f - (τ : ℝ) • g‖ ≤ K * (τ : ℝ) ^ 2)
    (horb : ∀ τ : ℝ≥0, τ ≤ δ → ‖F τ g - g‖ ≤ K' * τ)
    (hconv : ∀ᶠ t in 𝓝[>] (0 : ℝ≥0),
      Tendsto (fun n : ℕ => (F (t / n) ^ n) f) atTop (𝓝 (S t f))) :
    ∃ hf : f ∈ S.generatorDomain, S.generator ⟨f, hf⟩ = g := by
  set Q := M * K + M * K' / 2 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  -- the closed expansion of the semigroup itself
  have hexp : ∀ᶠ t in 𝓝[>] (0 : ℝ≥0), ‖S t f - f - (t : ℝ) • g‖ ≤ Q * (t : ℝ) ^ 2 := by
    filter_upwards [hconv] with t ht
    have hlim : Tendsto (fun n : ℕ => ‖(F (t / n) ^ n) f - f - (t : ℝ) • g‖) atTop
        (𝓝 ‖S t f - f - (t : ℝ) • g‖) := ((ht.sub_const f).sub_const _).norm
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_admissible t hδ] with n hn
    exact chernoff_expansion_uniform F hM hM0 hK hK' f g htan horb t hn.1 hn.2
  have hquot : Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ • (S t f - f)) (𝓝[>] 0) (𝓝 g) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hzero : Tendsto (fun t : ℝ≥0 => Q * (t : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ≥0 => Q * (t : ℝ)) (𝓝 0) (𝓝 (Q * ((0 : ℝ≥0) : ℝ))) :=
        (continuous_const.mul NNReal.continuous_coe).tendsto _
      rw [NNReal.coe_zero, mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hzero
    filter_upwards [hexp, self_mem_nhdsWithin] with t ht htpos
    have htR : (0 : ℝ) < t := NNReal.coe_pos.mpr htpos
    have hid : (t : ℝ)⁻¹ • (S t f - f) - g = (t : ℝ)⁻¹ • (S t f - f - (t : ℝ) • g) := by
      rw [smul_sub (t : ℝ)⁻¹ (S t f - f), smul_smul, inv_mul_cancel₀ htR.ne', one_smul]
    rw [hid, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htR.le)]
    calc (t : ℝ)⁻¹ * ‖S t f - f - (t : ℝ) • g‖ ≤ (t : ℝ)⁻¹ * (Q * (t : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr htR.le)
      _ = Q * t := by field_simp
  exact ⟨S.mem_generatorDomain_of_tendsto hquot, S.generator_eq_of_tendsto _ hquot⟩

end Semigroup

/-! ## 4. Uniqueness from Chernoff data at arbitrarily small times -/

/-- **Uniqueness of the tangent vector.** Under the hypotheses of
`inverse_chernoff_vector_stability`, if for every `ε > 0` there are `0 < t < ε` and `n ≥ 1`
with `t ≤ n δ` and `‖F₁(t/n)ⁿ f − F₂(t/n)ⁿ f‖ ≤ ε t`, then `g₁ = g₂`. -/
public theorem chernoff_vector_eq (F₁ F₂ : ℝ≥0 → E →L[ℝ] E) {M K K' : ℝ} {δ : ℝ≥0}
    (hM₁ : ∀ τ : ℝ≥0, τ ≤ δ → ∀ k : ℕ, ‖F₁ τ ^ k‖ ≤ M)
    (hM₂ : ∀ τ : ℝ≥0, τ ≤ δ → ∀ k : ℕ, ‖F₂ τ ^ k‖ ≤ M)
    (hM0 : 0 ≤ M) (hK : 0 ≤ K) (hK' : 0 ≤ K') (f g₁ g₂ : E)
    (htan₁ : ∀ τ : ℝ≥0, τ ≤ δ → ‖F₁ τ f - f - (τ : ℝ) • g₁‖ ≤ K * (τ : ℝ) ^ 2)
    (htan₂ : ∀ τ : ℝ≥0, τ ≤ δ → ‖F₂ τ f - f - (τ : ℝ) • g₂‖ ≤ K * (τ : ℝ) ^ 2)
    (horb₁ : ∀ τ : ℝ≥0, τ ≤ δ → ‖F₁ τ g₁ - g₁‖ ≤ K' * τ)
    (horb₂ : ∀ τ : ℝ≥0, τ ≤ δ → ‖F₂ τ g₂ - g₂‖ ≤ K' * τ)
    (hagree : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < ε ∧ ∃ n : ℕ, 1 ≤ n ∧
      (t : ℝ) ≤ n * δ ∧ ‖(F₁ (t / n) ^ n) f - (F₂ (t / n) ^ n) f‖ ≤ ε * t) :
    g₁ = g₂ := by
  set Q := 2 * M * K + M * K' with hQ
  have hQ0 : 0 ≤ Q := by positivity
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε' : 0 < ε / (1 + Q) := by positivity
  obtain ⟨t, ht, htε, n, hn, htn, hclose⟩ := hagree _ hε'
  have htR : (0 : ℝ) < t := NNReal.coe_pos.mpr ht
  have hstab := inverse_chernoff_vector_stability F₁ F₂ hM₁ hM₂ hM0 hK hK' f g₁ g₂
    htan₁ htan₂ horb₁ horb₂ ht hn htn
  have h1 : ‖(F₁ (t / n) ^ n) f - (F₂ (t / n) ^ n) f‖ / t ≤ ε / (1 + Q) := by
    rw [div_le_iff₀ htR]; exact hclose
  have h2 : (t : ℝ) * Q ≤ ε / (1 + Q) * Q := mul_le_mul_of_nonneg_right htε.le hQ0
  have h3 : ε / (1 + Q) + ε / (1 + Q) * Q = ε := by field_simp
  linarith

/-- **Uniqueness of `L f` from Chernoff data**: generator form of `chernoff_vector_eq`. -/
public theorem generator_apply_eq_of_chernoff_agree [CompleteSpace E]
    (S₁ S₂ : StronglyContinuousContractionSemigroup E) (F₁ F₂ : ℝ≥0 → E →L[ℝ] E)
    {M K K' : ℝ} {δ : ℝ≥0}
    (hM₁ : ∀ τ : ℝ≥0, τ ≤ δ → ∀ k : ℕ, ‖F₁ τ ^ k‖ ≤ M)
    (hM₂ : ∀ τ : ℝ≥0, τ ≤ δ → ∀ k : ℕ, ‖F₂ τ ^ k‖ ≤ M)
    (hM0 : 0 ≤ M) (hK : 0 ≤ K) (hK' : 0 ≤ K') (f : E)
    (hf₁ : f ∈ S₁.generatorDomain) (hf₂ : f ∈ S₂.generatorDomain)
    (htan₁ : ∀ τ : ℝ≥0, τ ≤ δ →
      ‖F₁ τ f - f - (τ : ℝ) • S₁.generator ⟨f, hf₁⟩‖ ≤ K * (τ : ℝ) ^ 2)
    (htan₂ : ∀ τ : ℝ≥0, τ ≤ δ →
      ‖F₂ τ f - f - (τ : ℝ) • S₂.generator ⟨f, hf₂⟩‖ ≤ K * (τ : ℝ) ^ 2)
    (horb₁ : ∀ τ : ℝ≥0, τ ≤ δ →
      ‖F₁ τ (S₁.generator ⟨f, hf₁⟩) - S₁.generator ⟨f, hf₁⟩‖ ≤ K' * τ)
    (horb₂ : ∀ τ : ℝ≥0, τ ≤ δ →
      ‖F₂ τ (S₂.generator ⟨f, hf₂⟩) - S₂.generator ⟨f, hf₂⟩‖ ≤ K' * τ)
    (hagree : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < ε ∧ ∃ n : ℕ, 1 ≤ n ∧
      (t : ℝ) ≤ n * δ ∧ ‖(F₁ (t / n) ^ n) f - (F₂ (t / n) ^ n) f‖ ≤ ε * t) :
    S₁.generator ⟨f, hf₁⟩ = S₂.generator ⟨f, hf₂⟩ :=
  chernoff_vector_eq F₁ F₂ hM₁ hM₂ hM0 hK hK' f _ _ htan₁ htan₂ horb₁ horb₂ hagree

/-- From exact agreement `F₁(t/n)ⁿ f = F₂(t/n)ⁿ f` for all `n ≥ 1` and all `t` in a set `T`
accumulating at `0`, to the approximate-agreement hypothesis of `chernoff_vector_eq`. -/
public theorem agree_of_agree_on (F₁ F₂ : ℝ≥0 → E →L[ℝ] E) (f : E) {δ : ℝ≥0} (hδ : 0 < δ)
    (T : Set ℝ≥0) (hT : ∀ ε : ℝ, 0 < ε → ∃ t ∈ T, 0 < t ∧ (t : ℝ) < ε)
    (hagree : ∀ t ∈ T, ∀ n : ℕ, 1 ≤ n → (F₁ (t / n) ^ n) f = (F₂ (t / n) ^ n) f) :
    ∀ ε : ℝ, 0 < ε → ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < ε ∧ ∃ n : ℕ, 1 ≤ n ∧
      (t : ℝ) ≤ n * δ ∧ ‖(F₁ (t / n) ^ n) f - (F₂ (t / n) ^ n) f‖ ≤ ε * t := by
  intro ε hε
  obtain ⟨t, htT, ht, htε⟩ := hT ε hε
  obtain ⟨n, hn, htn⟩ := (Semigroup.eventually_admissible t hδ).exists
  refine ⟨t, ht, htε, n, hn, htn, ?_⟩
  rw [hagree t htT n hn, sub_self, norm_zero]
  exact mul_nonneg hε.le t.coe_nonneg

/-! ## 5. Cores, closedness and equality of generators -/

namespace Semigroup

variable [CompleteSpace E]

/-- `D₀` is a core of the generator `L` of `S`: `D₀ ⊆ D(L)` and every `f ∈ D(L)` is a graph-norm
limit of a sequence from `D₀`. -/
@[expose] public def IsGeneratorCore (S : StronglyContinuousContractionSemigroup E)
    (D₀ : Set E) : Prop :=
  ∃ hD : D₀ ⊆ S.generatorDomain, ∀ (f : E) (hf : f ∈ S.generatorDomain), ∃ u : ℕ → D₀,
    Tendsto (fun k => (u k : E)) atTop (𝓝 f) ∧
      Tendsto (fun k => S.generator ⟨u k, hD (u k).2⟩) atTop (𝓝 (S.generator ⟨f, hf⟩))

/-- The second-power domain `D(L²) = {f ∈ D(L) | L f ∈ D(L)}`. -/
@[expose] public def sqDomain (S : StronglyContinuousContractionSemigroup E) : Set E :=
  {f | ∃ hf : f ∈ S.generatorDomain, S.generator ⟨f, hf⟩ ∈ S.generatorDomain}

theorem generator_smul_mk (S : StronglyContinuousContractionSemigroup E) (c : ℝ) (x : E)
    (hx : x ∈ S.generatorDomain) :
    S.generator ⟨c • x, S.generatorDomain.smul_mem c hx⟩ = c • S.generator ⟨x, hx⟩ :=
  S.generator.map_smul c ⟨x, hx⟩

/-- **`D(L²)` is a core of `L`.** For `f ∈ D(L)` the time averages
`u_k = τ_k⁻¹ ∫₀^{τ_k} S(s) f ds`, `τ_k = 1/(k+1)`, lie in `D(L²)`, converge to `f`, and
`L u_k = τ_k⁻¹ (S(τ_k) f − f) → L f`. -/
public theorem isGeneratorCore_sqDomain (S : StronglyContinuousContractionSemigroup E) :
    IsGeneratorCore S (sqDomain S) := by
  refine ⟨fun f hf => hf.1, fun f hf => ?_⟩
  set τ : ℕ → ℝ≥0 := fun k => ((k + 1 : ℕ) : ℝ≥0)⁻¹ with hτ
  have hτpos : ∀ k, 0 < τ k := fun k => by
    simp only [hτ]; exact inv_pos.mpr (by exact_mod_cast Nat.succ_pos k)
  have hτlim : Tendsto τ atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hτpos⟩
    exact (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).comp (tendsto_add_atTop_nat 1)
  have hmem : ∀ k, (τ k : ℝ)⁻¹ • S.orbitIntegral f (τ k) ∈ S.generatorDomain := fun k =>
    S.generatorDomain.smul_mem _ (S.orbitIntegral_mem_generatorDomain f (τ k))
  have hgen : ∀ k, S.generator ⟨_, hmem k⟩ = (τ k : ℝ)⁻¹ • (S (τ k) f - f) := fun k => by
    rw [generator_smul_mk S _ _ (S.orbitIntegral_mem_generatorDomain f (τ k)),
      S.generator_orbitIntegral]
  have hsq : ∀ k, (τ k : ℝ)⁻¹ • S.orbitIntegral f (τ k) ∈ sqDomain S := fun k => by
    refine ⟨hmem k, ?_⟩
    rw [hgen k]
    exact S.generatorDomain.smul_mem _
      (S.generatorDomain.sub_mem (S.operator_mem_generatorDomain ⟨f, hf⟩ (τ k)) hf)
  refine ⟨fun k => ⟨_, hsq k⟩, (S.tendsto_inv_smul_orbitIntegral f).comp hτlim, ?_⟩
  refine ((S.tendsto_generator ⟨f, hf⟩).comp hτlim).congr fun k => ?_
  change S.differenceQuotient f (τ k) = S.generator ⟨_, hmem k⟩
  rw [hgen k]
  rfl

/-- **Closedness transfers the identity from a core.** If `D₀` is a core of `L₁`,
`D₀ ⊆ D(L₂)` and `L₁ = L₂` on `D₀`, then `L₂` extends `L₁`. -/
public theorem generator_extends_of_core (S₁ S₂ : StronglyContinuousContractionSemigroup E)
    {D₀ : Set E} (hcore : IsGeneratorCore S₁ D₀) (hD₂ : D₀ ⊆ S₂.generatorDomain)
    (heq : ∀ (f : E) (h₁ : f ∈ S₁.generatorDomain) (h₂ : f ∈ S₂.generatorDomain), f ∈ D₀ →
      S₁.generator ⟨f, h₁⟩ = S₂.generator ⟨f, h₂⟩)
    (f : E) (hf : f ∈ S₁.generatorDomain) :
    ∃ h₂ : f ∈ S₂.generatorDomain, S₂.generator ⟨f, h₂⟩ = S₁.generator ⟨f, hf⟩ := by
  obtain ⟨hD, hseq⟩ := hcore
  obtain ⟨u, hu, hLu⟩ := hseq f hf
  let v : ℕ → S₂.generatorDomain := fun k => ⟨u k, hD₂ (u k).2⟩
  have hv : Tendsto (fun k => (v k : E)) atTop (𝓝 f) := hu
  have hLv : Tendsto (fun k => S₂.generator (v k)) atTop (𝓝 (S₁.generator ⟨f, hf⟩)) :=
    hLu.congr fun k => heq _ _ _ (u k).2
  exact ⟨_, S₂.generator_eq_of_tendsto_generator hv hLv⟩

/-- **Maximality of generators.** If `L₂` extends `L₁` (both generators of contraction
`C₀`-semigroups), then `D(L₂) ⊆ D(L₁)`: `1 − L₁` is onto (resolvent) and `1 − L₂` is one-to-one. -/
public theorem generatorDomain_le_of_extends (S₁ S₂ : StronglyContinuousContractionSemigroup E)
    (hext : ∀ (f : E) (hf : f ∈ S₁.generatorDomain),
      ∃ h₂ : f ∈ S₂.generatorDomain, S₂.generator ⟨f, h₂⟩ = S₁.generator ⟨f, hf⟩)
    (f : E) (hf : f ∈ S₂.generatorDomain) : f ∈ S₁.generatorDomain := by
  let μ : PositiveShift := ⟨1, Set.mem_Ioi.mpr one_pos⟩
  set x := f - S₂.generator ⟨f, hf⟩ with hx
  have hr := S₁.resolvent_mem_generatorDomain μ x
  have hLr := S₁.generator_resolvent μ x
  obtain ⟨hr₂, hL₂r⟩ := hext _ hr
  have heq : S₁.resolvent μ x = f := by
    refine S₂.eq_of_smul_sub_generator_eq (μ := 1) one_pos ⟨_, hr₂⟩ ⟨f, hf⟩ ?_
    change (1 : ℝ) • S₁.resolvent μ x - S₂.generator ⟨_, hr₂⟩ = (1 : ℝ) • f - S₂.generator ⟨f, hf⟩
    rw [hL₂r, hLr]
    change (1 : ℝ) • S₁.resolvent μ x - ((1 : ℝ) • S₁.resolvent μ x - x) = _
    rw [hx]
    module
  rw [← heq]; exact hr

/-- **Equality of semigroups from a core.** If `D₀` is a core of `L₁`, `D₀ ⊆ D(L₂)` and
`L₁ = L₂` on `D₀`, then `S₁ = S₂` (hence `D(L₁) = D(L₂)` and `L₁ = L₂`). -/
public theorem semigroup_eq_of_core (S₁ S₂ : StronglyContinuousContractionSemigroup E)
    {D₀ : Set E} (hcore : IsGeneratorCore S₁ D₀) (hD₂ : D₀ ⊆ S₂.generatorDomain)
    (heq : ∀ (f : E) (h₁ : f ∈ S₁.generatorDomain) (h₂ : f ∈ S₂.generatorDomain), f ∈ D₀ →
      S₁.generator ⟨f, h₁⟩ = S₂.generator ⟨f, h₂⟩) :
    S₁ = S₂ := by
  have hext := generator_extends_of_core S₁ S₂ hcore hD₂ heq
  have hdom : S₁.generatorDomain = S₂.generatorDomain :=
    le_antisymm (fun f hf => (hext f hf).1)
      (fun f hf => generatorDomain_le_of_extends S₁ S₂ hext f hf)
  refine S₁.ext_of_generator S₂ hdom fun f h₁ h₂ => ?_
  obtain ⟨h₂', e⟩ := hext f h₁
  exact e.symm

/-- **Generator equality from Chernoff data on a core.** Let `F₁, F₂` be stable Chernoff
families (`‖F_i(τ)ᵏ‖ ≤ M` for `τ ≤ δ`). Let `D₀` be a core of `L₁` with `D₀ ⊆ D(L₂)` such that
every `f ∈ D₀` satisfies the quadratic tangency and orbit bounds for both families (constants
`K f, K' f`), and the finite-`n` Chernoff data of `F₁, F₂` at `f` agree up to `o(t)` along times
`t → 0`. Then `S₁ = S₂`; in particular `D(L₁) = D(L₂)` and `L₁ = L₂`. -/
public theorem semigroup_eq_of_chernoff_data
    (S₁ S₂ : StronglyContinuousContractionSemigroup E) (F₁ F₂ : ℝ≥0 → E →L[ℝ] E)
    {M : ℝ} {δ : ℝ≥0}
    (hM₁ : ∀ τ : ℝ≥0, τ ≤ δ → ∀ k : ℕ, ‖F₁ τ ^ k‖ ≤ M)
    (hM₂ : ∀ τ : ℝ≥0, τ ≤ δ → ∀ k : ℕ, ‖F₂ τ ^ k‖ ≤ M) (hM0 : 0 ≤ M)
    {D₀ : Set E} (hcore : IsGeneratorCore S₁ D₀) (hD₂ : D₀ ⊆ S₂.generatorDomain)
    (hdata : ∀ f ∈ D₀, ∀ (hf₁ : f ∈ S₁.generatorDomain) (hf₂ : f ∈ S₂.generatorDomain),
      ∃ K K' : ℝ, 0 ≤ K ∧ 0 ≤ K' ∧
        (∀ τ : ℝ≥0, τ ≤ δ →
          ‖F₁ τ f - f - (τ : ℝ) • S₁.generator ⟨f, hf₁⟩‖ ≤ K * (τ : ℝ) ^ 2) ∧
        (∀ τ : ℝ≥0, τ ≤ δ →
          ‖F₂ τ f - f - (τ : ℝ) • S₂.generator ⟨f, hf₂⟩‖ ≤ K * (τ : ℝ) ^ 2) ∧
        (∀ τ : ℝ≥0, τ ≤ δ →
          ‖F₁ τ (S₁.generator ⟨f, hf₁⟩) - S₁.generator ⟨f, hf₁⟩‖ ≤ K' * τ) ∧
        (∀ τ : ℝ≥0, τ ≤ δ →
          ‖F₂ τ (S₂.generator ⟨f, hf₂⟩) - S₂.generator ⟨f, hf₂⟩‖ ≤ K' * τ))
    (hagree : ∀ f ∈ D₀, ∀ ε : ℝ, 0 < ε → ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < ε ∧ ∃ n : ℕ, 1 ≤ n ∧
      (t : ℝ) ≤ n * δ ∧ ‖(F₁ (t / n) ^ n) f - (F₂ (t / n) ^ n) f‖ ≤ ε * t) :
    S₁ = S₂ := by
  refine semigroup_eq_of_core S₁ S₂ hcore hD₂ fun f h₁ h₂ hf => ?_
  obtain ⟨K, K', hK, hK', htan₁, htan₂, horb₁, horb₂⟩ := hdata f hf h₁ h₂
  exact generator_apply_eq_of_chernoff_agree S₁ S₂ F₁ F₂ hM₁ hM₂ hM0 hK hK' f h₁ h₂
    htan₁ htan₂ horb₁ horb₂ (hagree f hf)

/-- `semigroup_eq_of_chernoff_data` with the core `D₀ = D(L₁²)` (`isGeneratorCore_sqDomain`):
if `D(L₁²) ⊆ D(L₂)` and the Chernoff data agree on `D(L₁²)`, then `S₁ = S₂`. -/
public theorem semigroup_eq_of_chernoff_data_sqDomain
    (S₁ S₂ : StronglyContinuousContractionSemigroup E) (F₁ F₂ : ℝ≥0 → E →L[ℝ] E)
    {M : ℝ} {δ : ℝ≥0}
    (hM₁ : ∀ τ : ℝ≥0, τ ≤ δ → ∀ k : ℕ, ‖F₁ τ ^ k‖ ≤ M)
    (hM₂ : ∀ τ : ℝ≥0, τ ≤ δ → ∀ k : ℕ, ‖F₂ τ ^ k‖ ≤ M) (hM0 : 0 ≤ M)
    (hD₂ : sqDomain S₁ ⊆ S₂.generatorDomain)
    (hdata : ∀ f ∈ sqDomain S₁, ∀ (hf₁ : f ∈ S₁.generatorDomain)
      (hf₂ : f ∈ S₂.generatorDomain),
      ∃ K K' : ℝ, 0 ≤ K ∧ 0 ≤ K' ∧
        (∀ τ : ℝ≥0, τ ≤ δ →
          ‖F₁ τ f - f - (τ : ℝ) • S₁.generator ⟨f, hf₁⟩‖ ≤ K * (τ : ℝ) ^ 2) ∧
        (∀ τ : ℝ≥0, τ ≤ δ →
          ‖F₂ τ f - f - (τ : ℝ) • S₂.generator ⟨f, hf₂⟩‖ ≤ K * (τ : ℝ) ^ 2) ∧
        (∀ τ : ℝ≥0, τ ≤ δ →
          ‖F₁ τ (S₁.generator ⟨f, hf₁⟩) - S₁.generator ⟨f, hf₁⟩‖ ≤ K' * τ) ∧
        (∀ τ : ℝ≥0, τ ≤ δ →
          ‖F₂ τ (S₂.generator ⟨f, hf₂⟩) - S₂.generator ⟨f, hf₂⟩‖ ≤ K' * τ))
    (hagree : ∀ f ∈ sqDomain S₁, ∀ ε : ℝ, 0 < ε → ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < ε ∧
      ∃ n : ℕ, 1 ≤ n ∧ (t : ℝ) ≤ n * δ ∧
        ‖(F₁ (t / n) ^ n) f - (F₂ (t / n) ^ n) f‖ ≤ ε * t) :
    S₁ = S₂ :=
  semigroup_eq_of_chernoff_data S₁ S₂ F₁ F₂ hM₁ hM₂ hM0 (isGeneratorCore_sqDomain S₁) hD₂
    hdata hagree

/-- **Semigroup-level uniqueness on `D(L²)`.** If `D(L₁²) ⊆ D(L₂²)` and, for every
`f ∈ D(L₁²)`, `S₁(t) f = S₂(t) f` for `t` in a set accumulating at `0`, then `S₁ = S₂`.
(Here the quantitative bound `inverse_semigroup_stability` gives `L₁ f = L₂ f`.) -/
public theorem semigroup_eq_of_trajectories_agree_sqDomain
    (S₁ S₂ : StronglyContinuousContractionSemigroup E)
    (hD₂ : sqDomain S₁ ⊆ sqDomain S₂)
    (hagree : ∀ f ∈ sqDomain S₁, ∀ ε : ℝ, 0 < ε → ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < ε ∧
      S₁ t f = S₂ t f) :
    S₁ = S₂ := by
  refine semigroup_eq_of_core S₁ S₂ (isGeneratorCore_sqDomain S₁)
    (fun f hf => (hD₂ hf).1) fun f h₁ h₂ hf => ?_
  obtain ⟨h₁', hg₁⟩ := hf
  obtain ⟨h₂', hg₂⟩ := hD₂ ⟨h₁', hg₁⟩
  set C := (‖S₁.generator ⟨_, hg₁⟩‖ + ‖S₂.generator ⟨_, hg₂⟩‖) / 2 with hC
  have hC0 : 0 ≤ C := by positivity
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨t, ht, htε, heq⟩ := hagree f ⟨h₁', hg₁⟩ (ε / (1 + C)) (by positivity)
  have hstab := inverse_semigroup_stability S₁ S₂ f _ _ _ _ h₁ rfl hg₁ rfl h₂ rfl hg₂ rfl ht
  rw [heq, sub_self, norm_zero, zero_div, zero_add] at hstab
  have h2 : (t : ℝ) * C ≤ ε / (1 + C) * C := mul_le_mul_of_nonneg_right htε.le hC0
  have h3 : ε / (1 + C) * C ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  have h4 : (t : ℝ) / 2 * (‖S₁.generator ⟨_, hg₁⟩‖ + ‖S₂.generator ⟨_, hg₂⟩‖) = t * C := by
    rw [hC]; ring
  linarith

end Semigroup

end ChernoffProductNotes.InverseChernoffUnboundedStability
