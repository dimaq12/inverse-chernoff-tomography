import Mathlib
import ChernoffProductNotes.InverseChernoffFullTheorem

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.deprecated false
set_option maxHeartbeats 4000000

/-!
# The inverse Chernoff theorem for unbounded generators

`ChernoffProductNotes.InverseChernoff` recovers a *bounded* generator `L` from Chernoff data
`F(t/n)^n`. Here the generator is an unbounded operator `L : X →ₗ.[ℝ] X` on a normed space `X`,
known only on a core `D ≤ L.domain`, and `F(τ)` are bounded operators. Everything is vector-wise.

**Hypotheses** (for `u ∈ D`, `0 < τ ≤ δ`):
* stability: `‖F(τ)^k‖ ≤ M` for all `k`;
* tangency on the core: `‖F(τ)u − u − τ L u‖ ≤ τ ε_u(τ)` with `ε_u(τ) → 0` as `τ → 0⁺`
  (or `ε_u(τ) = C τ`, the quantitative case);
* orbit bound on the vector `L u`: `‖F(τ)(L u) − L u‖ ≤ τ K_u`.

The orbit bound is the only addition to Chernoff's hypotheses. It holds when `L u` lies again in
the domain and `F` is tangent to `L` there (`orbit_bound_of_tangent`), i.e. on cores with
`D ⊆ D(L²)`, `L D ⊆ dom L`.

**Results.**
* `chernoff_orbit_first_order`: `‖F^n u − u − t L u‖ ≤ t² M K / 2 + t (M + 2) e` when
  `‖F u − u − (t/n) L u‖ ≤ (t/n) e`, `‖F (L u) − L u‖ ≤ (t/n) K`, `‖F^k‖ ≤ M` (`k < n`).
* `inverse_chernoff_vector_stability`: `‖L₁u − L₂u‖ ≤ ‖F₁^n u − F₂^n u‖ / t + t M K + 2(M+2)e`;
  `inverse_chernoff_vector_stability_sq` is the case `e = C t / n`.
* `inverse_chernoff_vector_uniqueness` (finite-`n` data at arbitrarily small `t`) and
  `inverse_chernoff_vector_uniqueness_of_limits` (equal limits `S₁(t) = S₂(t)`).
* `inverse_chernoff_core_uniqueness`: `L₁ = L₂` on the core, as `LinearPMap`s restricted to `D`;
  `inverse_chernoff_closure_eq`: if `D` is a core of both (`L_i = closure (L_i|_D)`), `L₁ = L₂`.
* `tangency_without_orbit_bound_not_unique`: the orbit bound cannot be dropped. On `ℝ × ℝ`,
  `F₁(τ)(x, y) = (x, τx − y)`, `F₂ = 1`, `u = (1, 0)`: both are stable (`‖F^k‖ ≤ 2`), both are
  exactly tangent at `u` with `L₁u = (0, 1) ≠ 0 = L₂u`, the data `F_i(t/2m)^{2m} u` coincide for all
  `t, m`, and both sequences `F_i(t/n)^n u` converge to the same limit `u`.
* `implicitEuler_*`: the hypotheses hold for the unbounded multiplication operator
  `(L u)_j = −j u_j` on `ℓ^∞ = ℕ →ᵇ ℝ` with the implicit Euler Chernoff function
  `(F(τ)u)_j = u_j / (1 + τ j)`, with `C = K = ‖(j² u_j)‖`, for every `u` with `(j² u_j)` bounded.

**Relation to prior work.** A. Yu. Neklyudov, Mat. Zametki 83:4 (2008) 581–589, proves the
qualitative converse: if the Chernoff limits exist, `‖F(s)‖ ≤ e^{as}` and `D(F'(0))` is dense, then
a `C₀`-generator `Z` exists with `Z = F'(0)` on `D(F'(0))`. The qualitative determination of the
generator on the core is therefore not new. The content here is quantitative: the vector-wise
Lipschitz estimate with explicit remainder, uniform in `n` (so diagonal data `n = n(t)` are
allowed), and the counterexample showing the orbit bound is needed for finite-`n` data.

References: P. R. Chernoff, J. Funct. Anal. 2 (1968) 238–242;
A. Yu. Neklyudov, Mat. Zametki 83:4 (2008) 581–589.
-/

open Filter Topology Set
open scoped BoundedContinuousFunction

namespace ChernoffProductNotes.InverseChernoffUnbounded

open ChernoffProductNotes.InverseChernoff (sum_range_cast_id)

section Vector

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Vector-wise power bound: `‖F^k v − v‖ ≤ k M ‖F v − v‖`. -/
lemma norm_pow_apply_sub_le (F : X →L[ℝ] X) {M : ℝ} (v : X) (k : ℕ)
    (hM : ∀ j < k, ‖F ^ j‖ ≤ M) : ‖(F ^ k) v - v‖ ≤ k * M * ‖F v - v‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ih' := ih fun j hj => hM j (by omega)
    have e : (F ^ (k + 1)) v - v = (F ^ k) (F v - v) + ((F ^ k) v - v) := by
      rw [pow_succ, ContinuousLinearMap.mul_apply, map_sub]; abel
    have h1 : ‖(F ^ k) (F v - v)‖ ≤ M * ‖F v - v‖ :=
      ((F ^ k).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM k (by omega)) (norm_nonneg _))
    rw [e]
    calc ‖(F ^ k) (F v - v) + ((F ^ k) v - v)‖
        ≤ ‖(F ^ k) (F v - v)‖ + ‖(F ^ k) v - v‖ := norm_add_le _ _
      _ ≤ M * ‖F v - v‖ + k * M * ‖F v - v‖ := add_le_add h1 ih'
      _ = ((k + 1 : ℕ) : ℝ) * M * ‖F v - v‖ := by push_cast; ring

/-- Vector-wise telescoping identity. -/
lemma pow_apply_sub_sub_nsmul (F : X →L[ℝ] X) (u : X) (n : ℕ) :
    (F ^ n) u - u - n • (F u - u) =
      ∑ k ∈ Finset.range n, ((F ^ k) (F u - u) - (F u - u)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, pow_succ, ContinuousLinearMap.mul_apply, map_sub,
      succ_nsmul]
    abel

/-- **First-order Chernoff estimate on a vector of the core.** Only the vector `u` and the
vector `w = L u` enter; `L` itself may be unbounded. -/
theorem chernoff_orbit_first_order (F : X →L[ℝ] X) (u w : X) {n : ℕ} (hn : 0 < n)
    {t e K M : ℝ} (ht : 0 < t) (hM : ∀ k < n, ‖F ^ k‖ ≤ M)
    (hT : ‖F u - u - (t / n) • w‖ ≤ (t / n) * e) (hO : ‖F w - w‖ ≤ (t / n) * K) :
    ‖(F ^ n) u - u - t • w‖ ≤ t ^ 2 * (M * K / 2) + t * ((M + 2) * e) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set τ : ℝ := t / n with hτ
  have hτ0 : 0 < τ := div_pos ht hnR
  have hnτ : (n : ℝ) * τ = t := by rw [hτ]; field_simp
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 hn)
  have hK0 : 0 ≤ K := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hO) hτ0
  set r := F u - u - τ • w with hr
  have hsplit : ∀ k : ℕ, (F ^ k) (F u - u) - (F u - u) = τ • ((F ^ k) w - w) + ((F ^ k) r - r) := by
    intro k
    have : F u - u = τ • w + r := by rw [hr]; abel
    rw [this, map_add, map_smul, smul_sub]; abel
  have hterm : ∀ k < n, ‖(F ^ k) (F u - u) - (F u - u)‖ ≤
      (τ ^ 2 * M * K) * (k : ℝ) + (M + 1) * (τ * e) := by
    intro k hk
    rw [hsplit]
    have h1 : ‖(F ^ k) w - w‖ ≤ k * M * (τ * K) :=
      (norm_pow_apply_sub_le F w k fun j hj => hM j (by omega)).trans
        (mul_le_mul_of_nonneg_left hO (by positivity))
    have h2 : ‖(F ^ k) r - r‖ ≤ (M + 1) * (τ * e) := by
      have h3 : ‖(F ^ k) r‖ ≤ M * ‖r‖ :=
        ((F ^ k).le_opNorm r).trans (mul_le_mul_of_nonneg_right (hM k hk) (norm_nonneg _))
      calc ‖(F ^ k) r - r‖ ≤ ‖(F ^ k) r‖ + ‖r‖ := norm_sub_le _ _
        _ ≤ M * ‖r‖ + ‖r‖ := by linarith
        _ = (M + 1) * ‖r‖ := by ring
        _ ≤ (M + 1) * (τ * e) := mul_le_mul_of_nonneg_left hT (by linarith)
    calc ‖τ • ((F ^ k) w - w) + ((F ^ k) r - r)‖
        ≤ ‖τ • ((F ^ k) w - w)‖ + ‖(F ^ k) r - r‖ := norm_add_le _ _
      _ = τ * ‖(F ^ k) w - w‖ + ‖(F ^ k) r - r‖ := by
          rw [norm_smul, Real.norm_of_nonneg hτ0.le]
      _ ≤ τ * (k * M * (τ * K)) + (M + 1) * (τ * e) := by
          have := mul_le_mul_of_nonneg_left h1 hτ0.le
          linarith
      _ = (τ ^ 2 * M * K) * (k : ℝ) + (M + 1) * (τ * e) := by ring
  have hA : ‖(F ^ n) u - u - n • (F u - u)‖ ≤ t ^ 2 * (M * K / 2) + t * ((M + 1) * e) := by
    rw [pow_apply_sub_sub_nsmul]
    have hMK : 0 ≤ τ ^ 2 * M * K := by positivity
    have hnn : (n : ℝ) * (n - 1) / 2 ≤ (n : ℝ) ^ 2 / 2 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left hnn hMK
    have h5 : t ^ 2 * (M * K / 2) + t * ((M + 1) * e) =
        (τ ^ 2 * M * K) * ((n : ℝ) ^ 2 / 2) + n * ((M + 1) * (τ * e)) := by
      rw [← hnτ]; ring
    calc ‖∑ k ∈ Finset.range n, ((F ^ k) (F u - u) - (F u - u))‖
        ≤ ∑ k ∈ Finset.range n, ‖(F ^ k) (F u - u) - (F u - u)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range n, ((τ ^ 2 * M * K) * (k : ℝ) + (M + 1) * (τ * e)) :=
          Finset.sum_le_sum fun k hk => hterm k (Finset.mem_range.mp hk)
      _ = (τ ^ 2 * M * K) * ((n : ℝ) * (n - 1) / 2) + n * ((M + 1) * (τ * e)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_range_cast_id, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul]
      _ ≤ t ^ 2 * (M * K / 2) + t * ((M + 1) * e) := by rw [h5]; linarith
  have hB : ‖n • (F u - u) - t • w‖ ≤ t * e := by
    have h2 : (n : ℝ) • r = n • (F u - u) - t • w := by
      rw [hr, smul_sub (n : ℝ) (F u - u) (τ • w), smul_smul, hnτ, Nat.cast_smul_eq_nsmul]
    rw [← h2, norm_smul, Real.norm_of_nonneg hnR.le]
    calc (n : ℝ) * ‖r‖ ≤ n * (τ * e) := mul_le_mul_of_nonneg_left hT hnR.le
      _ = t * e := by rw [← hnτ]; ring
  have hdec : (F ^ n) u - u - t • w = ((F ^ n) u - u - n • (F u - u)) + (n • (F u - u) - t • w) := by
    abel
  rw [hdec]
  calc ‖((F ^ n) u - u - n • (F u - u)) + (n • (F u - u) - t • w)‖
      ≤ ‖(F ^ n) u - u - n • (F u - u)‖ + ‖n • (F u - u) - t • w‖ := norm_add_le _ _
    _ ≤ t ^ 2 * (M * K / 2) + t * ((M + 1) * e) + t * e := add_le_add hA hB
    _ = t ^ 2 * (M * K / 2) + t * ((M + 2) * e) := by ring

/-- **Vector-wise inverse Chernoff stability.** For `u` in a common core, the generator values
`w_i = L_i u` are Lipschitz in the Chernoff data `F_i(t/n)^n u`, uniformly in `n`. -/
theorem inverse_chernoff_vector_stability (F₁ F₂ : X →L[ℝ] X) (u w₁ w₂ : X) {n : ℕ} (hn : 0 < n)
    {t e K M : ℝ} (ht : 0 < t) (hM₁ : ∀ k < n, ‖F₁ ^ k‖ ≤ M) (hM₂ : ∀ k < n, ‖F₂ ^ k‖ ≤ M)
    (hT₁ : ‖F₁ u - u - (t / n) • w₁‖ ≤ (t / n) * e) (hT₂ : ‖F₂ u - u - (t / n) • w₂‖ ≤ (t / n) * e)
    (hO₁ : ‖F₁ w₁ - w₁‖ ≤ (t / n) * K) (hO₂ : ‖F₂ w₂ - w₂‖ ≤ (t / n) * K) :
    ‖w₁ - w₂‖ ≤ ‖(F₁ ^ n) u - (F₂ ^ n) u‖ / t + t * (M * K) + 2 * (M + 2) * e := by
  have e₁ := chernoff_orbit_first_order F₁ u w₁ hn ht hM₁ hT₁ hO₁
  have e₂ := chernoff_orbit_first_order F₂ u w₂ hn ht hM₂ hT₂ hO₂
  have hdec : t • (w₁ - w₂) =
      ((F₁ ^ n) u - (F₂ ^ n) u) - ((F₁ ^ n) u - u - t • w₁) + ((F₂ ^ n) u - u - t • w₂) := by
    rw [smul_sub]; abel
  have key : t * ‖w₁ - w₂‖ ≤ ‖(F₁ ^ n) u - (F₂ ^ n) u‖ +
      2 * (t ^ 2 * (M * K / 2) + t * ((M + 2) * e)) := by
    have : ‖t • (w₁ - w₂)‖ = t * ‖w₁ - w₂‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
    rw [← this, hdec]
    have h3 := norm_add_le (((F₁ ^ n) u - (F₂ ^ n) u) - ((F₁ ^ n) u - u - t • w₁))
      ((F₂ ^ n) u - u - t • w₂)
    have h4 := norm_sub_le ((F₁ ^ n) u - (F₂ ^ n) u) ((F₁ ^ n) u - u - t • w₁)
    linarith
  rw [div_add' _ _ _ ht.ne', div_add' _ _ _ ht.ne', le_div_iff₀ ht]
  nlinarith

/-- Quantitative case `ε(τ) = C τ` of `inverse_chernoff_vector_stability`. -/
theorem inverse_chernoff_vector_stability_sq (F₁ F₂ : X →L[ℝ] X) (u w₁ w₂ : X) {n : ℕ}
    (hn : 0 < n) {t C K M : ℝ} (ht : 0 < t) (hM₁ : ∀ k < n, ‖F₁ ^ k‖ ≤ M)
    (hM₂ : ∀ k < n, ‖F₂ ^ k‖ ≤ M)
    (hT₁ : ‖F₁ u - u - (t / n) • w₁‖ ≤ C * (t / n) ^ 2)
    (hT₂ : ‖F₂ u - u - (t / n) • w₂‖ ≤ C * (t / n) ^ 2)
    (hO₁ : ‖F₁ w₁ - w₁‖ ≤ (t / n) * K) (hO₂ : ‖F₂ w₂ - w₂‖ ≤ (t / n) * K) :
    ‖w₁ - w₂‖ ≤ ‖(F₁ ^ n) u - (F₂ ^ n) u‖ / t + t * (M * K + 2 * (M + 2) * C / n) := by
  have h := inverse_chernoff_vector_stability F₁ F₂ u w₁ w₂ hn (e := C * (t / n)) ht hM₁ hM₂
    (by rw [show (t / n) * (C * (t / n)) = C * (t / n) ^ 2 by ring]; exact hT₁)
    (by rw [show (t / n) * (C * (t / n)) = C * (t / n) ^ 2 by ring]; exact hT₂) hO₁ hO₂
  have e : t * (M * K) + 2 * (M + 2) * (C * (t / n)) = t * (M * K + 2 * (M + 2) * C / n) := by
    ring
  linarith

/-- The orbit bound follows from tangency at the vector `w = L u` itself, when `L u` lies again
in the domain with `L (L u) = z`. -/
lemma orbit_bound_of_tangent (F : X →L[ℝ] X) (w z : X) {τ e : ℝ} (hτ : 0 ≤ τ)
    (h : ‖F w - w - τ • z‖ ≤ τ * e) : ‖F w - w‖ ≤ τ * (‖z‖ + e) := by
  have : F w - w = (F w - w - τ • z) + τ • z := by abel
  rw [this]
  calc ‖(F w - w - τ • z) + τ • z‖ ≤ ‖F w - w - τ • z‖ + ‖τ • z‖ := norm_add_le _ _
    _ ≤ τ * e + τ * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hτ]; linarith
    _ = τ * (‖z‖ + e) := by ring

/-- Uniform smallness of the tangency defect: from `ε(τ) → 0` as `τ → 0⁺`. -/
lemma exists_tangency_radius {ε : ℝ → ℝ} (hε : Tendsto ε (𝓝[>] 0) (𝓝 0)) {a : ℝ} (ha : 0 < a) :
    ∃ ρ > 0, ∀ τ, 0 < τ → τ < ρ → ε τ < a := by
  have h : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ε τ < a := hε (Iio_mem_nhds ha)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨ρ, hρ, h⟩ := h
  refine ⟨ρ, hρ, fun τ hτ hτρ => h ?_ hτ⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hτ]; exact hτρ

/-- **Vector-wise inverse Chernoff uniqueness from finite-`n` data.** Stability, `o(τ)` tangency at
`u` and the orbit bound at `w_i`, together with equal data `F₁(t/n)^n u = F₂(t/n)^n u` at
arbitrarily small `t` (any `n = n(t)`), force `w₁ = w₂`. -/
theorem inverse_chernoff_vector_uniqueness (F₁ F₂ : ℝ → X →L[ℝ] X) (u w₁ w₂ : X) (ε : ℝ → ℝ)
    {δ K M : ℝ} (hδ : 0 < δ) (hε : Tendsto ε (𝓝[>] 0) (𝓝 0))
    (hM₁ : ∀ τ, 0 < τ → τ ≤ δ → ∀ k : ℕ, ‖F₁ τ ^ k‖ ≤ M)
    (hM₂ : ∀ τ, 0 < τ → τ ≤ δ → ∀ k : ℕ, ‖F₂ τ ^ k‖ ≤ M)
    (hT₁ : ∀ τ, 0 < τ → τ ≤ δ → ‖F₁ τ u - u - τ • w₁‖ ≤ τ * ε τ)
    (hT₂ : ∀ τ, 0 < τ → τ ≤ δ → ‖F₂ τ u - u - τ • w₂‖ ≤ τ * ε τ)
    (hO₁ : ∀ τ, 0 < τ → τ ≤ δ → ‖F₁ τ w₁ - w₁‖ ≤ τ * K)
    (hO₂ : ∀ τ, 0 < τ → τ ≤ δ → ‖F₂ τ w₂ - w₂‖ ≤ τ * K)
    (hdata : ∀ η > 0, ∃ t, 0 < t ∧ t < η ∧ ∃ n : ℕ, 0 < n ∧ (F₁ (t / n) ^ n) u = (F₂ (t / n) ^ n) u) :
    w₁ = w₂ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM₁ δ hδ le_rfl 0)
  have hK0 : 0 ≤ K := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (hO₁ δ hδ le_rfl)) hδ
  refine eq_of_forall_dist_le fun d hd => ?_
  rw [dist_eq_norm]
  obtain ⟨ρ, hρ, hερ⟩ := exists_tangency_radius hε (a := d / (4 * (M + 2))) (by positivity)
  obtain ⟨t, ht0, htη, n, hn, heq⟩ :=
    hdata (min (min ρ δ) (d / (2 * (M * K + 1)))) (by positivity)
  have htρ : t < ρ := htη.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have htδ : t ≤ δ := (htη.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
  have htd : t < d / (2 * (M * K + 1)) := htη.trans_le (min_le_right _ _)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hτ0 : 0 < t / n := by positivity
  have hτt : t / n ≤ t := div_le_self ht0.le hn1
  have hs := inverse_chernoff_vector_stability (F₁ (t / n)) (F₂ (t / n)) u w₁ w₂ hn
    (e := ε (t / n)) (K := K) ht0 (fun k _ => hM₁ _ hτ0 (hτt.trans htδ) k)
    (fun k _ => hM₂ _ hτ0 (hτt.trans htδ) k) (hT₁ _ hτ0 (hτt.trans htδ))
    (hT₂ _ hτ0 (hτt.trans htδ)) (hO₁ _ hτ0 (hτt.trans htδ)) (hO₂ _ hτ0 (hτt.trans htδ))
  rw [heq, sub_self, norm_zero, zero_div, zero_add] at hs
  have hε' : ε (t / n) < d / (4 * (M + 2)) := hερ _ hτ0 (hτt.trans_lt htρ)
  have h1 : 2 * (M + 2) * ε (t / n) ≤ d / 2 := by
    have := mul_lt_mul_of_pos_left hε' (show (0 : ℝ) < 2 * (M + 2) by positivity)
    have e : 2 * (M + 2) * (d / (4 * (M + 2))) = d / 2 := by field_simp; ring
    linarith
  have h2 : t * (M * K) ≤ d / 2 := by
    have h3 : t * (M * K + 1) < d / 2 := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (M * K + 1))] at htd
      nlinarith
    nlinarith
  linarith

/-- **Vector-wise inverse Chernoff uniqueness from the Chernoff limits** `S_i(t) = lim F_i(t/n)^n u`. -/
theorem inverse_chernoff_vector_uniqueness_of_limits (F₁ F₂ : ℝ → X →L[ℝ] X) (S₁ S₂ : ℝ → X)
    (u w₁ w₂ : X) (ε : ℝ → ℝ) {δ K M : ℝ} (hδ : 0 < δ) (hε : Tendsto ε (𝓝[>] 0) (𝓝 0))
    (hM₁ : ∀ τ, 0 < τ → τ ≤ δ → ∀ k : ℕ, ‖F₁ τ ^ k‖ ≤ M)
    (hM₂ : ∀ τ, 0 < τ → τ ≤ δ → ∀ k : ℕ, ‖F₂ τ ^ k‖ ≤ M)
    (hT₁ : ∀ τ, 0 < τ → τ ≤ δ → ‖F₁ τ u - u - τ • w₁‖ ≤ τ * ε τ)
    (hT₂ : ∀ τ, 0 < τ → τ ≤ δ → ‖F₂ τ u - u - τ • w₂‖ ≤ τ * ε τ)
    (hO₁ : ∀ τ, 0 < τ → τ ≤ δ → ‖F₁ τ w₁ - w₁‖ ≤ τ * K)
    (hO₂ : ∀ τ, 0 < τ → τ ≤ δ → ‖F₂ τ w₂ - w₂‖ ≤ τ * K)
    (hlim₁ : ∀ t, 0 < t → t ≤ δ → Tendsto (fun n : ℕ => (F₁ (t / n) ^ n) u) atTop (𝓝 (S₁ t)))
    (hlim₂ : ∀ t, 0 < t → t ≤ δ → Tendsto (fun n : ℕ => (F₂ (t / n) ^ n) u) atTop (𝓝 (S₂ t)))
    (hdata : ∀ η > 0, ∃ t, 0 < t ∧ t < η ∧ S₁ t = S₂ t) :
    w₁ = w₂ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM₁ δ hδ le_rfl 0)
  have hK0 : 0 ≤ K := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (hO₁ δ hδ le_rfl)) hδ
  refine eq_of_forall_dist_le fun d hd => ?_
  rw [dist_eq_norm]
  obtain ⟨ρ, hρ, hερ⟩ := exists_tangency_radius hε (a := d / (6 * (M + 2))) (by positivity)
  obtain ⟨t, ht0, htη, heq⟩ := hdata (min (min ρ δ) (d / (3 * (M * K + 1)))) (by positivity)
  have htρ : t < ρ := htη.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have htδ : t ≤ δ := (htη.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
  have htd : t < d / (3 * (M * K + 1)) := htη.trans_le (min_le_right _ _)
  have hT : Tendsto (fun n : ℕ => ‖(F₁ (t / n) ^ n) u - (F₂ (t / n) ^ n) u‖) atTop (𝓝 0) := by
    have := ((hlim₁ t ht0 htδ).sub (hlim₂ t ht0 htδ)).norm
    rwa [heq, sub_self, norm_zero] at this
  obtain ⟨n, hnd, hn⟩ :=
    ((hT.eventually (gt_mem_nhds (show (0 : ℝ) < t * (d / 3) by positivity))).and
      (eventually_ge_atTop 1)).exists
  have hn' : 0 < n := hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hτ0 : 0 < t / n := by positivity
  have hτt : t / n ≤ t := div_le_self ht0.le hn1
  have hs := inverse_chernoff_vector_stability (F₁ (t / n)) (F₂ (t / n)) u w₁ w₂ hn'
    (e := ε (t / n)) (K := K) ht0 (fun k _ => hM₁ _ hτ0 (hτt.trans htδ) k)
    (fun k _ => hM₂ _ hτ0 (hτt.trans htδ) k) (hT₁ _ hτ0 (hτt.trans htδ))
    (hT₂ _ hτ0 (hτt.trans htδ)) (hO₁ _ hτ0 (hτt.trans htδ)) (hO₂ _ hτ0 (hτt.trans htδ))
  have hε' : ε (t / n) < d / (6 * (M + 2)) := hερ _ hτ0 (hτt.trans_lt htρ)
  have h0 : ‖(F₁ (t / n) ^ n) u - (F₂ (t / n) ^ n) u‖ / t ≤ d / 3 := by
    rw [div_le_iff₀ ht0]; have : _ < t * (d / 3) := hnd; linarith
  have h1 : 2 * (M + 2) * ε (t / n) ≤ d / 3 := by
    have := mul_lt_mul_of_pos_left hε' (show (0 : ℝ) < 2 * (M + 2) by positivity)
    have e : 2 * (M + 2) * (d / (6 * (M + 2))) = d / 3 := by field_simp; ring
    linarith
  have h2 : t * (M * K) ≤ d / 3 := by
    have h3 : t * (M * K + 1) < d / 3 := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 3 * (M * K + 1))] at htd
      nlinarith
    nlinarith
  linarith

end Vector

/-! ## Operators on a core -/

section Core

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Inverse Chernoff uniqueness on a core.** Two unbounded operators `L₁, L₂` whose Chernoff
functions are stable, tangent on a common core `D` and satisfy the orbit bound on `L_i u`, and
whose Chernoff data agree on `D` at arbitrarily small times, coincide on `D`. -/
theorem inverse_chernoff_core_uniqueness (F₁ F₂ : ℝ → X →L[ℝ] X) (L₁ L₂ : X →ₗ.[ℝ] X)
    (D : Submodule ℝ X) (hD₁ : D ≤ L₁.domain) (hD₂ : D ≤ L₂.domain)
    (ε : X → ℝ → ℝ) (K : X → ℝ) {δ M : ℝ} (hδ : 0 < δ)
    (hε : ∀ u ∈ D, Tendsto (ε u) (𝓝[>] 0) (𝓝 0))
    (hM₁ : ∀ τ, 0 < τ → τ ≤ δ → ∀ k : ℕ, ‖F₁ τ ^ k‖ ≤ M)
    (hM₂ : ∀ τ, 0 < τ → τ ≤ δ → ∀ k : ℕ, ‖F₂ τ ^ k‖ ≤ M)
    (hT₁ : ∀ u (hu : u ∈ D), ∀ τ, 0 < τ → τ ≤ δ →
      ‖F₁ τ u - u - τ • L₁ ⟨u, hD₁ hu⟩‖ ≤ τ * ε u τ)
    (hT₂ : ∀ u (hu : u ∈ D), ∀ τ, 0 < τ → τ ≤ δ →
      ‖F₂ τ u - u - τ • L₂ ⟨u, hD₂ hu⟩‖ ≤ τ * ε u τ)
    (hO₁ : ∀ u (hu : u ∈ D), ∀ τ, 0 < τ → τ ≤ δ →
      ‖F₁ τ (L₁ ⟨u, hD₁ hu⟩) - L₁ ⟨u, hD₁ hu⟩‖ ≤ τ * K u)
    (hO₂ : ∀ u (hu : u ∈ D), ∀ τ, 0 < τ → τ ≤ δ →
      ‖F₂ τ (L₂ ⟨u, hD₂ hu⟩) - L₂ ⟨u, hD₂ hu⟩‖ ≤ τ * K u)
    (hdata : ∀ u ∈ D, ∀ η > 0, ∃ t, 0 < t ∧ t < η ∧ ∃ n : ℕ, 0 < n ∧
      (F₁ (t / n) ^ n) u = (F₂ (t / n) ^ n) u) :
    L₁.domRestrict D = L₂.domRestrict D := by
  have hvec : ∀ u (hu : u ∈ D), L₁ ⟨u, hD₁ hu⟩ = L₂ ⟨u, hD₂ hu⟩ := fun u hu =>
    inverse_chernoff_vector_uniqueness F₁ F₂ u _ _ (ε u) hδ (hε u hu) hM₁ hM₂ (hT₁ u hu)
      (hT₂ u hu) (hO₁ u hu) (hO₂ u hu) (hdata u hu)
  refine LinearPMap.ext ?_ ?_
  · simp only [LinearPMap.domRestrict_domain, inf_eq_left.mpr hD₁, inf_eq_left.mpr hD₂]
  · intro x hf hg
    have hxD : x ∈ D := (Submodule.mem_inf.mp hf).1
    exact (LinearPMap.domRestrict_apply (x := ⟨x, hf⟩) (y := ⟨x, hD₁ hxD⟩) rfl).trans
      ((hvec x hxD).trans
        (LinearPMap.domRestrict_apply (x := ⟨x, hg⟩) (y := ⟨x, hD₂ hxD⟩) rfl).symm)

/-- **Closed operators with a common core.** If `D` is a core of both `L₁` and `L₂`
(`L_i = closure (L_i|_D)`), then equal small-time Chernoff data on `D` force `L₁ = L₂`. -/
theorem inverse_chernoff_closure_eq (F₁ F₂ : ℝ → X →L[ℝ] X) (L₁ L₂ : X →ₗ.[ℝ] X)
    (D : Submodule ℝ X) (hD₁ : D ≤ L₁.domain) (hD₂ : D ≤ L₂.domain)
    (hcore₁ : L₁ = (L₁.domRestrict D).closure) (hcore₂ : L₂ = (L₂.domRestrict D).closure)
    (ε : X → ℝ → ℝ) (K : X → ℝ) {δ M : ℝ} (hδ : 0 < δ)
    (hε : ∀ u ∈ D, Tendsto (ε u) (𝓝[>] 0) (𝓝 0))
    (hM₁ : ∀ τ, 0 < τ → τ ≤ δ → ∀ k : ℕ, ‖F₁ τ ^ k‖ ≤ M)
    (hM₂ : ∀ τ, 0 < τ → τ ≤ δ → ∀ k : ℕ, ‖F₂ τ ^ k‖ ≤ M)
    (hT₁ : ∀ u (hu : u ∈ D), ∀ τ, 0 < τ → τ ≤ δ →
      ‖F₁ τ u - u - τ • L₁ ⟨u, hD₁ hu⟩‖ ≤ τ * ε u τ)
    (hT₂ : ∀ u (hu : u ∈ D), ∀ τ, 0 < τ → τ ≤ δ →
      ‖F₂ τ u - u - τ • L₂ ⟨u, hD₂ hu⟩‖ ≤ τ * ε u τ)
    (hO₁ : ∀ u (hu : u ∈ D), ∀ τ, 0 < τ → τ ≤ δ →
      ‖F₁ τ (L₁ ⟨u, hD₁ hu⟩) - L₁ ⟨u, hD₁ hu⟩‖ ≤ τ * K u)
    (hO₂ : ∀ u (hu : u ∈ D), ∀ τ, 0 < τ → τ ≤ δ →
      ‖F₂ τ (L₂ ⟨u, hD₂ hu⟩) - L₂ ⟨u, hD₂ hu⟩‖ ≤ τ * K u)
    (hdata : ∀ u ∈ D, ∀ η > 0, ∃ t, 0 < t ∧ t < η ∧ ∃ n : ℕ, 0 < n ∧
      (F₁ (t / n) ^ n) u = (F₂ (t / n) ^ n) u) :
    L₁ = L₂ := by
  rw [hcore₁, hcore₂, inverse_chernoff_core_uniqueness F₁ F₂ L₁ L₂ D hD₁ hD₂ ε K hδ hε hM₁ hM₂
    hT₁ hT₂ hO₁ hO₂ hdata]

end Core

/-! ## The orbit bound cannot be dropped -/

section Counterexample

/-- The involution `(x, y) ↦ (x, τ x − y)` on `ℝ × ℝ`. -/
noncomputable def flipShear (τ : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (τ • ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma flipShear_apply (τ : ℝ) (x : ℝ × ℝ) : flipShear τ x = (x.1, τ * x.1 - x.2) := rfl

lemma flipShear_mul_self (τ : ℝ) : flipShear τ * flipShear τ = 1 := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [ContinuousLinearMap.mul_apply, flipShear_apply, flipShear_apply]
  refine Prod.ext rfl ?_
  simp only [ContinuousLinearMap.one_apply]; ring

lemma flipShear_pow (τ : ℝ) (k : ℕ) : flipShear τ ^ k = 1 ∨ flipShear τ ^ k = flipShear τ := by
  induction k with
  | zero => left; rfl
  | succ k ih =>
    rw [pow_succ]
    rcases ih with h | h
    · right; rw [h, one_mul]
    · left; rw [h, flipShear_mul_self]

lemma norm_flipShear_le {τ : ℝ} (hτ : |τ| ≤ 1) : ‖flipShear τ‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
  rw [flipShear_apply, Prod.norm_def]
  have h1 : ‖x.1‖ ≤ ‖x‖ := norm_fst_le x
  have h2 : ‖x.2‖ ≤ ‖x‖ := norm_snd_le x
  rw [Real.norm_eq_abs] at h1 h2 ⊢
  rw [Real.norm_eq_abs]
  have h3 : |τ * x.1 - x.2| ≤ |τ| * |x.1| + |x.2| := by
    rw [← abs_mul]; exact abs_sub _ _
  have h4 : |τ| * |x.1| ≤ ‖x‖ := by
    calc |τ| * |x.1| ≤ 1 * ‖x‖ := mul_le_mul hτ h1 (abs_nonneg _) (by norm_num)
      _ = ‖x‖ := one_mul _
  refine max_le ?_ ?_ <;> linarith [norm_nonneg x]

lemma norm_flipShear_pow_le {τ : ℝ} (hτ : |τ| ≤ 1) (k : ℕ) : ‖flipShear τ ^ k‖ ≤ 2 := by
  rcases flipShear_pow τ k with h | h
  · rw [h]; exact (ContinuousLinearMap.norm_id_le).trans (by norm_num)
  · rw [h]; exact norm_flipShear_le hτ

lemma flipShear_pow_apply_sub_norm_le (τ : ℝ) (k : ℕ) :
    ‖(flipShear τ ^ k) (1, 0) - (1, 0)‖ ≤ |τ| := by
  rcases flipShear_pow τ k with h | h
  · rw [h, ContinuousLinearMap.one_apply, sub_self, norm_zero]; exact abs_nonneg _
  · rw [h, flipShear_apply]
    simp [Prod.norm_def]

/-- **The orbit bound cannot be dropped.** Two stable Chernoff functions on `ℝ × ℝ`, both exactly
tangent at `u = (1, 0)` but with different generator values `w₁ = (0, 1)`, `w₂ = 0`, have equal
data `F_i(t/2m)^{2m} u` for every `t` and `m` and the same Chernoff limits. The orbit bound fails
for `F₁`: `‖F₁(τ) w₁ − w₁‖ = 2` for every `τ`. -/
theorem tangency_without_orbit_bound_not_unique :
    ∃ (F₁ F₂ : ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ) (u w₁ w₂ : ℝ × ℝ), w₁ ≠ w₂ ∧
      (∀ τ, |τ| ≤ 1 → ∀ k : ℕ, ‖F₁ τ ^ k‖ ≤ 2 ∧ ‖F₂ τ ^ k‖ ≤ 2) ∧
      (∀ τ : ℝ, F₁ τ u - u - τ • w₁ = 0 ∧ F₂ τ u - u - τ • w₂ = 0) ∧
      (∀ τ : ℝ, F₂ τ w₂ - w₂ = 0) ∧
      (∀ τ : ℝ, ‖F₁ τ w₁ - w₁‖ = 2) ∧
      (∀ (t : ℝ) (m : ℕ), (F₁ (t / (2 * m : ℕ)) ^ (2 * m)) u = (F₂ (t / (2 * m : ℕ)) ^ (2 * m)) u) ∧
      (∀ t : ℝ, Tendsto (fun n : ℕ => (F₁ (t / n) ^ n) u) atTop (𝓝 u)) ∧
      (∀ t : ℝ, Tendsto (fun n : ℕ => (F₂ (t / n) ^ n) u) atTop (𝓝 u)) := by
  refine ⟨flipShear, fun _ => 1, (1, 0), (0, 1), 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · intro τ hτ k
    refine ⟨norm_flipShear_pow_le hτ k, ?_⟩
    rw [one_pow]; exact (ContinuousLinearMap.norm_id_le).trans (by norm_num)
  · intro τ
    refine ⟨?_, by simp⟩
    rw [flipShear_apply]; ext <;> simp
  · intro τ; simp
  · intro τ
    rw [flipShear_apply]
    simp [Prod.norm_def]
    norm_num
  · intro t m
    rw [pow_mul, sq, flipShear_mul_self, one_pow, one_pow]
  · intro t
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => flipShear_pow_apply_sub_norm_le _ n) ?_
    have : Tendsto (fun n : ℕ => |t| / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat |t|
    refine this.congr fun n => ?_
    rw [abs_div, Nat.abs_cast]
  · intro t
    simp

end Counterexample

/-! ## An unbounded example: implicit Euler for `(L u)_j = −j u_j` on `ℓ^∞` -/

section ImplicitEuler

/-- The implicit Euler multiplier `j ↦ 1 / (1 + |τ| j)` as a bounded function on `ℕ`. -/
noncomputable def implicitEulerSymbol (τ : ℝ) : ℕ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun j : ℕ => 1 / (1 + |τ| * j)) 1
    (fun j => by
      have h : (1 : ℝ) ≤ 1 + |τ| * j := by have := abs_nonneg τ; have := j.cast_nonneg (α := ℝ); nlinarith
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [div_le_one (by linarith)]; exact h)

/-- The implicit Euler Chernoff function `F(τ) u = (1 + τ(−L))⁻¹ u`, `(F(τ)u)_j = u_j / (1 + |τ| j)`. -/
noncomputable def implicitEuler (τ : ℝ) : (ℕ →ᵇ ℝ) →L[ℝ] (ℕ →ᵇ ℝ) :=
  ContinuousLinearMap.mul ℝ (ℕ →ᵇ ℝ) (implicitEulerSymbol τ)

lemma implicitEuler_apply (τ : ℝ) (u : ℕ →ᵇ ℝ) (j : ℕ) :
    implicitEuler τ u j = u j / (1 + |τ| * j) := by
  simp [implicitEuler, implicitEulerSymbol, div_eq_inv_mul]

lemma implicitEuler_pow_apply (τ : ℝ) (k : ℕ) (u : ℕ →ᵇ ℝ) (j : ℕ) :
    (implicitEuler τ ^ k) u j = u j / (1 + |τ| * j) ^ k := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ContinuousLinearMap.mul_apply, ih, implicitEuler_apply, pow_succ]
    rw [div_div, mul_comm]

/-- Stability of implicit Euler: `‖F(τ)^k‖ ≤ 1`. -/
theorem implicitEuler_pow_norm_le (τ : ℝ) (k : ℕ) : ‖implicitEuler τ ^ k‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg _)]
  intro j
  rw [implicitEuler_pow_apply]
  have h : (1 : ℝ) ≤ (1 + |τ| * j) ^ k := one_le_pow₀ (by have := abs_nonneg τ; have := j.cast_nonneg (α := ℝ); nlinarith)
  rw [norm_div, Real.norm_of_nonneg (show (0 : ℝ) ≤ (1 + |τ| * j) ^ k by linarith)]
  calc ‖u j‖ / (1 + |τ| * j) ^ k ≤ ‖u j‖ / 1 := div_le_div_of_nonneg_left (norm_nonneg _) one_pos h
    _ = ‖u j‖ := div_one _
    _ ≤ ‖u‖ := u.norm_coe_le_norm j

/-- Tangency of implicit Euler: for `w_j = −j u_j` and `z_j = j² u_j`,
`‖F(τ)u − u − τ w‖ ≤ τ² ‖z‖` (`τ ≥ 0`). -/
theorem implicitEuler_tangency (u w z : ℕ →ᵇ ℝ) (hw : ∀ j : ℕ, w j = -(j * u j))
    (hz : ∀ j : ℕ, z j = (j : ℝ) ^ 2 * u j) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖implicitEuler τ u - u - τ • w‖ ≤ τ * (‖z‖ * τ) := by
  rw [BoundedContinuousFunction.norm_le (by positivity)]
  intro j
  have hd : (0 : ℝ) < 1 + τ * j := by positivity
  have e : (implicitEuler τ u - u - τ • w) j = τ ^ 2 * z j / (1 + τ * j) := by
    simp only [BoundedContinuousFunction.coe_sub, BoundedContinuousFunction.coe_smul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, implicitEuler_apply, abs_of_nonneg hτ, hw, hz]
    field_simp; ring
  rw [e, norm_div, norm_mul, Real.norm_of_nonneg hd.le, Real.norm_of_nonneg (by positivity)]
  have h1 : ‖z j‖ ≤ ‖z‖ := z.norm_coe_le_norm j
  have h2 : 1 ≤ 1 + τ * j := by have := j.cast_nonneg (α := ℝ); nlinarith
  calc τ ^ 2 * ‖z j‖ / (1 + τ * j) ≤ τ ^ 2 * ‖z j‖ / 1 :=
        div_le_div_of_nonneg_left (by positivity) one_pos h2
    _ ≤ τ * (‖z‖ * τ) := by rw [div_one]; nlinarith [sq_nonneg τ]

/-- Orbit bound for implicit Euler: `‖F(τ)w − w‖ ≤ τ ‖z‖` for `w_j = −j u_j`, `z_j = j² u_j`. -/
theorem implicitEuler_orbit (u w z : ℕ →ᵇ ℝ) (hw : ∀ j : ℕ, w j = -(j * u j))
    (hz : ∀ j : ℕ, z j = (j : ℝ) ^ 2 * u j) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖implicitEuler τ w - w‖ ≤ τ * ‖z‖ := by
  rw [BoundedContinuousFunction.norm_le (by positivity)]
  intro j
  have hd : (0 : ℝ) < 1 + τ * j := by positivity
  have e : (implicitEuler τ w - w) j = τ * z j / (1 + τ * j) := by
    simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply, implicitEuler_apply,
      abs_of_nonneg hτ, hw, hz]
    field_simp; ring
  rw [e, norm_div, norm_mul, Real.norm_of_nonneg hd.le, Real.norm_of_nonneg hτ]
  have h1 : ‖z j‖ ≤ ‖z‖ := z.norm_coe_le_norm j
  have h2 : 1 ≤ 1 + τ * j := by have := j.cast_nonneg (α := ℝ); nlinarith
  calc τ * ‖z j‖ / (1 + τ * j) ≤ τ * ‖z j‖ / 1 :=
        div_le_div_of_nonneg_left (by positivity) one_pos h2
    _ ≤ τ * ‖z‖ := by rw [div_one]; exact mul_le_mul_of_nonneg_left h1 hτ

/-- The generator `(L u)_j = −j u_j` is unbounded: the unit vectors `e_N` have `‖L e_N‖ = N`. -/
theorem implicitEuler_generator_unbounded (N : ℕ) :
    ∃ u w : ℕ →ᵇ ℝ, ‖u‖ ≤ 1 ∧ (∀ j : ℕ, w j = -(j * u j)) ∧ (N : ℝ) ≤ ‖w‖ := by
  classical
  let f : ℕ → ℝ := fun j => if j = N then 1 else 0
  let g : ℕ → ℝ := fun j => -(j * f j)
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroupDiscrete f 1 (fun j => by
      simp only [f]; split_ifs <;> simp),
    BoundedContinuousFunction.ofNormedAddCommGroupDiscrete g N (fun j => by
      simp only [g, f]; split_ifs with h <;> simp [h]), ?_, fun j => rfl, ?_⟩
  · rw [BoundedContinuousFunction.norm_le zero_le_one]
    intro j
    simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete, f]
    split_ifs <;> simp
  · have := (BoundedContinuousFunction.ofNormedAddCommGroupDiscrete g N (fun j => by
      simp only [g, f]; split_ifs with h <;> simp [h])).norm_coe_le_norm N
    simpa [g, f] using this

/-- **Inverse Chernoff uniqueness for implicit Euler.** If a stable Chernoff function `G`
satisfies the tangency and orbit hypotheses at `u` with some generator value `w'`, and its data
coincide with the implicit Euler data at arbitrarily small times, then `w' = (−j u_j)_j`. -/
theorem implicitEuler_inverse_uniqueness (G : ℝ → (ℕ →ᵇ ℝ) →L[ℝ] (ℕ →ᵇ ℝ)) (u w w' z : ℕ →ᵇ ℝ)
    (hw : ∀ j : ℕ, w j = -(j * u j)) (hz : ∀ j : ℕ, z j = (j : ℝ) ^ 2 * u j)
    (ε : ℝ → ℝ) {δ K M : ℝ} (hδ : 0 < δ) (hε : Tendsto ε (𝓝[>] 0) (𝓝 0)) (hM : 1 ≤ M)
    (hKz : ‖z‖ ≤ K) (hεz : ∀ τ, 0 < τ → τ ≤ δ → ‖z‖ * τ ≤ ε τ)
    (hMG : ∀ τ, 0 < τ → τ ≤ δ → ∀ k : ℕ, ‖G τ ^ k‖ ≤ M)
    (hTG : ∀ τ, 0 < τ → τ ≤ δ → ‖G τ u - u - τ • w'‖ ≤ τ * ε τ)
    (hOG : ∀ τ, 0 < τ → τ ≤ δ → ‖G τ w' - w'‖ ≤ τ * K)
    (hdata : ∀ η > 0, ∃ t, 0 < t ∧ t < η ∧ ∃ n : ℕ, 0 < n ∧
      (implicitEuler (t / n) ^ n) u = (G (t / n) ^ n) u) :
    w = w' :=
  inverse_chernoff_vector_uniqueness implicitEuler G u w w' ε hδ hε
    (fun τ _ _ k => (implicitEuler_pow_norm_le τ k).trans hM) hMG
    (fun τ hτ hτδ => (implicitEuler_tangency u w z hw hz hτ.le).trans
      (mul_le_mul_of_nonneg_left (hεz τ hτ hτδ) hτ.le)) hTG
    (fun _ hτ _ => (implicitEuler_orbit u w z hw hz hτ.le).trans
      (mul_le_mul_of_nonneg_left hKz hτ.le)) hOG hdata

end ImplicitEuler

end ChernoffProductNotes.InverseChernoffUnbounded
