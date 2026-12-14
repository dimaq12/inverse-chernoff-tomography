import Mathlib
import ChernoffProductNotes.InverseChernoffOneProbeConditioning
import ChernoffProductNotes.InverseChernoffFullTheorem

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

/-!
# One-probe identification: two-sided Krylov conditioning, and noisy minimax rates

This module sharpens `InverseChernoffOneProbeConditioning` (which shows that one trajectory
identifies `L` iff the probe is cyclic, plus a one-sided instability mechanism) in two directions.

## Part I. Two-sided conditioning, governed by the scaled Krylov frame

Write `w_k = γ_k L₁^k u` (weighted Krylov vectors) and `ε_k = γ_k (L₁^k u − L₂^k u)` (weighted
moment discrepancies). With Taylor weights `γ_k = T^k/k!` these are the natural coordinates of
the trajectory on the window `[0, T]`.

* `krylov_stability` (all `L₂`): if `(w_k)_{k<m}` is a frame of `E` with lower `ℓ¹` bound `s`
  (every `v = ∑ c_k w_k` with `s ∑|c_k| ≤ ‖v‖`), `γ_k ≤ q γ_{k+1}` and `‖L₂‖ ≤ R`, then
  `s ‖L₁ − L₂‖ ≤ (q + R) max_{k≤m} ‖ε_k‖`.
* `krylov_instability` (a specific `L₂`): if a norm-one functional `ψ` has `|ψ(w_k)| ≤ s'` for
  `k < m`, then `L₂ = L₁ + δ ψ(·) x` has `‖L₂ − L₁‖ = δ` and `‖ε_k‖ ≤ δ s' ρ (1 + ρR)^k`, where
  `γ_{k+1} ≤ ρ γ_k`.
  For `γ_k = T^k/k!`: `q = m/T`, `ρ = T`. In a Euclidean space one may take `s ≥ σ_min/√m` and
  `s' = σ_min` (left singular vector), where `σ_min` is the smallest singular value of the scaled
  Krylov matrix `K_T = [u, T L u, …, T^{m−1} L^{m−1} u/(m−1)!]`. So, up to the factor
  `√m (m + TR)(1 + TR)^m`, the moment-level conditioning is exactly `σ_min(K_T)`.
* `exists_krylov_frame_bound`: a cyclic probe (`w_0, …, w_{m−1}` span `E`, `dim E = m`) has
  some `s > 0`.
* `exists_universal_krylov_instability`, `exists_traj_universal_instability`: in dimension
  `m + 1` every one-probe problem is ill-conditioned: some `L₂` at distance `δ` has trajectory
  gap on `[0, T]` at most
  `δ T ‖u‖ ((m + 2)(1 + TR)^{m+1} (T‖L₁‖)^m/m! + (TR)^{m+1} e^{TR}/(m+1)!)`.
* `traj_instability`: trajectory gap for the `ψ`-perturbation,
  `sup_{|t|≤T} ‖e^{tL₁}u − e^{tL₂}u‖ ≤ δ ((m + 1) s' T (1 + TR)^m + ‖u‖ T (TR)^m e^{TR}/m!)`.
* `traj_sample_stability`: from `m + 1` samples `t_j = τ_j T` (`τ_j ∈ [0, 1]` distinct, Vandermonde
  left inverse `W`, `Λ = max_k ∑_j |W_{kj}|`; `exists_vandermonde_left_inverse`), under the
  short-window condition `(m/T + R) Λ T (TR)^m e^{TR} ‖u‖/m! ≤ s/2`,
  `‖L₁ − L₂‖ ≤ 2 (m/T + R) Λ max_j ‖e^{t_j L₁}u − e^{t_j L₂}u‖ / s`.

What is left between the two trajectory-level sides: the node constant `Λ` of the monomial
Vandermonde on `[0, 1]` (exponential in `m`) and the absorption condition. These come from the
passage from samples to moments, not from the Krylov geometry.

## Part II. Deterministic minimax rates for the generator action with noisy data

Data `y = e^{tL}u + η` (or Chernoff data `F(t/n)^n u + η`), `‖η‖ ≤ σ`; target `L u`.

* `two_point_lower_bound`: deterministic Le Cam two-point bound on normed spaces.
* `norm_traj_le_of_dissipative`: dissipative `L` gives a contraction semigroup;
  `norm_traj_sub_taylor_le_of_contraction`: `‖e^{tL}v − ∑_{j<k} t^j L^j v/j!‖ ≤ t^k ‖L^k v‖/k!`.
* `minimax_lower_sqrt`: for every observation time `t ≥ 0` and every estimator, the worst-case
  error over `{L dissipative, ‖L²u‖ ≤ Λ}` is at least `√(2σΛ)/2` (rank-one dissipative
  generator `−μ P_w` with `⟪w, u⟫ = 2σ`). `minimax_lower_pow`: under `‖L^k u‖ ≤ Λ` the floor is
  `σ (Λ/(2σ))^{1/k}`. `minimax_lower_pow_two_time`: the same floor for estimators that see data
  at two times `t₁, t₂` with separate noises `‖η₁‖, ‖η₂‖ ≤ σ` (the class of the Richardson
  quotient). `minimax_lower_noise_floor`: at a fixed time `t` the floor `σ/t`.
* `minimax_upper_difference_quotient`: `‖(y − u)/t − Lu‖ ≤ σ/t + Λt/2`;
  `minimax_upper_sqrt`: at `t = √(2σ/Λ)` the error is at most `√(2σΛ)`, i.e. the minimax
  rate is `√(σΛ)` up to the factor 2.
* `richardson_quotient_error`: `‖2D_{h/2} − D_h − Lu‖ ≤ 5σ/h + Λ₃h²/4`;
  `richardson_quotient_balanced`: at `Λ₃h³ = 10σ` the error is `≤ 15σ/(2h)`, of order
  `σ^{2/3}Λ₃^{1/3}`, matching `minimax_lower_pow_two_time` with `k = 3`, `t₁ = h`, `t₂ = h/2`, up to
  a constant (≈ 4.4).
* `chernoff_quotient_error`: the same for Chernoff data, with bias constant from
  `chernoff_power_first_order`.

Not proved: a fixed-time lower bound of order `tΛ` (the bias of the difference quotient) valid
for all estimators. The time-free floor `√(σΛ)` is what the two-point argument gives.
-/

open Filter Topology Set NormedSpace
open scoped Nat

namespace ChernoffProductNotes.InverseChernoffConditioning

open ChernoffProductNotes.InverseChernoffOneProbe

section Krylov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Weighted Krylov vector `w_k = γ_k L^k u`. -/
def kvec (γ : ℕ → ℝ) (L : E →L[ℝ] E) (u : E) (k : ℕ) : E := γ k • (L ^ k) u

/-- Weighted moment discrepancy `ε_k = γ_k (L₁^k u − L₂^k u)`. -/
def kgap (γ : ℕ → ℝ) (L₁ L₂ : E →L[ℝ] E) (u : E) (k : ℕ) : E :=
  γ k • ((L₁ ^ k) u - (L₂ ^ k) u)

lemma pow_succ_apply'' (L : E →L[ℝ] E) (u : E) (k : ℕ) : (L ^ (k + 1)) u = L ((L ^ k) u) := by
  rw [pow_succ']; rfl

/-- Key identity: `γ_k (L₁ − L₂) L₁^k u = (γ_k/γ_{k+1}) ε_{k+1} − L₂ ε_k`. -/
lemma sub_apply_kvec (γ : ℕ → ℝ) (L₁ L₂ : E →L[ℝ] E) (u : E) (k : ℕ) (hγ : γ (k + 1) ≠ 0) :
    (L₁ - L₂) (kvec γ L₁ u k) =
      (γ k / γ (k + 1)) • kgap γ L₁ L₂ u (k + 1) - L₂ (kgap γ L₁ L₂ u k) := by
  simp only [kvec, kgap, map_smul, smul_smul, pow_succ_apply'', sub_apply,
    map_sub]
  rw [div_mul_cancel₀ _ hγ]
  module

/-- **Krylov stability (moment level).** Let `w_k = γ_k L₁^k u`, `k < m`, be a frame of `E`
with lower `ℓ¹` bound `s > 0`: every `v` is `∑ c_k w_k` with `s ∑ |c_k| ≤ ‖v‖`. If
`γ_k ≤ q γ_{k+1}` for `k < m`, `‖L₂‖ ≤ R`, and the weighted moment discrepancies satisfy
`‖γ_k (L₁^k u − L₂^k u)‖ ≤ D` for `k ≤ m`, then `s ‖L₁ − L₂‖ ≤ (q + R) D`. -/
theorem krylov_stability {γ : ℕ → ℝ} {L₁ L₂ : E →L[ℝ] E} {u : E} {m : ℕ} {s q R D : ℝ}
    (hs : 0 < s) (hq0 : 0 ≤ q) (hγ : ∀ k, 0 < γ k) (hq : ∀ k < m, γ k ≤ q * γ (k + 1)) (hR : ‖L₂‖ ≤ R)
    (hframe : ∀ v : E, ∃ c : ℕ → ℝ, v = ∑ k ∈ Finset.range m, c k • kvec γ L₁ u k ∧
      s * ∑ k ∈ Finset.range m, |c k| ≤ ‖v‖)
    (hD : ∀ k ≤ m, ‖kgap γ L₁ L₂ u k‖ ≤ D) :
    s * ‖L₁ - L₂‖ ≤ (q + R) * D := by
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0 (Nat.zero_le _))
  have hcol : ∀ k < m, ‖(L₁ - L₂) (kvec γ L₁ u k)‖ ≤ (q + R) * D := by
    intro k hk
    rw [sub_apply_kvec γ L₁ L₂ u k (hγ (k + 1)).ne']
    have hratio : 0 ≤ γ k / γ (k + 1) := div_nonneg (hγ k).le (hγ (k + 1)).le
    have hratio' : γ k / γ (k + 1) ≤ q := by
      rw [div_le_iff₀ (hγ (k + 1))]; exact hq k hk
    calc ‖(γ k / γ (k + 1)) • kgap γ L₁ L₂ u (k + 1) - L₂ (kgap γ L₁ L₂ u k)‖
        ≤ (γ k / γ (k + 1)) * ‖kgap γ L₁ L₂ u (k + 1)‖ + ‖L₂‖ * ‖kgap γ L₁ L₂ u k‖ := by
          refine (norm_sub_le _ _).trans (add_le_add ?_ (L₂.le_opNorm _))
          rw [norm_smul, Real.norm_of_nonneg hratio]
      _ ≤ q * D + R * D := by
          exact add_le_add (mul_le_mul hratio' (hD (k + 1) hk) (norm_nonneg _) hq0)
            (mul_le_mul hR (hD k hk.le) (norm_nonneg _) ((norm_nonneg _).trans hR))
      _ = (q + R) * D := by ring
  have hqR : 0 ≤ (q + R) * D :=
    mul_nonneg (add_nonneg hq0 ((norm_nonneg _).trans hR)) hD0
  have hbound : ∀ v : E, ‖(L₁ - L₂) v‖ ≤ ((q + R) * D / s) * ‖v‖ := by
    intro v
    obtain ⟨c, hv, hc⟩ := hframe v
    have h1 : ‖(L₁ - L₂) v‖ ≤ (q + R) * D * ∑ k ∈ Finset.range m, |c k| := by
      rw [hv, map_sum, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      rw [map_smul, norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hcol k (Finset.mem_range.1 hk)) (abs_nonneg _)
    calc ‖(L₁ - L₂) v‖ ≤ (q + R) * D * ∑ k ∈ Finset.range m, |c k| := h1
      _ = ((q + R) * D / s) * (s * ∑ k ∈ Finset.range m, |c k|) := by field_simp
      _ ≤ ((q + R) * D / s) * ‖v‖ := by gcongr
  have hop := ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hqR hs.le) hbound
  calc s * ‖L₁ - L₂‖ ≤ s * ((q + R) * D / s) := by gcongr
    _ = (q + R) * D := by field_simp

/-- The rank-one perturbation `L₁ + δ ψ(·) x`. -/
noncomputable def rankOnePert (L₁ : E →L[ℝ] E) (δ : ℝ) (ψ : StrongDual ℝ E) (x : E) : E →L[ℝ] E :=
  L₁ + δ • ψ.smulRight x

lemma rankOnePert_apply (L₁ : E →L[ℝ] E) (δ : ℝ) (ψ : StrongDual ℝ E) (x v : E) :
    rankOnePert L₁ δ ψ x v = L₁ v + (δ * ψ v) • x := by
  simp [rankOnePert, smul_smul]

lemma norm_rankOnePert_sub {L₁ : E →L[ℝ] E} {δ : ℝ} (hδ : 0 ≤ δ) {ψ : StrongDual ℝ E} {x : E}
    (hψ : ‖ψ‖ = 1) (hx : ‖x‖ = 1) : ‖rankOnePert L₁ δ ψ x - L₁‖ = δ := by
  rw [rankOnePert, add_sub_cancel_left, norm_smul, ContinuousLinearMap.norm_smulRight_apply, hψ,
    hx, Real.norm_of_nonneg hδ, mul_one, mul_one]

/-- **Krylov instability (moment level).** Let `ψ` be a norm-one functional that is small on the
weighted Krylov vectors, `|ψ(γ_k L₁^k u)| ≤ s'` for `k < m`, and `x` a unit vector. Then the
rank-one perturbation `L₂ = L₁ + δ ψ(·) x` satisfies `‖L₂ − L₁‖ = δ`, `‖L₂‖ ≤ ‖L₁‖ + δ`, and
`‖γ_k (L₁^k u − L₂^k u)‖ ≤ δ s' ρ (1 + ρR)^k` for `k ≤ m`, whenever `γ_{k+1} ≤ ρ γ_k` and
`‖L₁‖ + δ ≤ R`. -/
theorem krylov_instability {γ : ℕ → ℝ} {L₁ : E →L[ℝ] E} {u : E} {m : ℕ} {s' ρ R δ : ℝ}
    (hγ : ∀ k, 0 < γ k) (hρ0 : 0 ≤ ρ) (hρ : ∀ k, γ (k + 1) ≤ ρ * γ k) (hδ : 0 ≤ δ)
    (hs'0 : 0 ≤ s') (hR : ‖L₁‖ + δ ≤ R) {ψ : StrongDual ℝ E} {x : E} (hψ : ‖ψ‖ = 1)
    (hx : ‖x‖ = 1) (hs' : ∀ k < m, |ψ (kvec γ L₁ u k)| ≤ s') :
    ‖rankOnePert L₁ δ ψ x - L₁‖ = δ ∧ ‖rankOnePert L₁ δ ψ x‖ ≤ R ∧
      ∀ k ≤ m, ‖kgap γ L₁ (rankOnePert L₁ δ ψ x) u k‖ ≤ δ * s' * ρ * (1 + ρ * R) ^ k := by
  set L₂ := rankOnePert L₁ δ ψ x with hL₂
  have hdiff : ‖L₂ - L₁‖ = δ := norm_rankOnePert_sub hδ hψ hx
  have hnorm : ‖L₂‖ ≤ R := by
    have : L₂ = L₁ + (L₂ - L₁) := by abel
    rw [this]; exact (norm_add_le _ _).trans (by rw [hdiff]; exact hR)
  refine ⟨hdiff, hnorm, fun k hk => ?_⟩
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hnorm
  induction k with
  | zero =>
    simp only [kgap, pow_zero, sub_self, smul_zero, norm_zero, mul_one]
    positivity
  | succ k ih =>
    have ih := ih (Nat.le_of_succ_le hk)
    have hkm : k < m := hk
    have e : kgap γ L₁ L₂ u (k + 1) =
        (γ (k + 1) / γ k) • (L₂ (kgap γ L₁ L₂ u k) - (δ * ψ (kvec γ L₁ u k)) • x) := by
      simp only [kgap, kvec, pow_succ_apply'', hL₂, rankOnePert_apply, map_sub, map_smul,
        smul_eq_mul, smul_smul, smul_sub]
      rw [show γ (k + 1) / γ k * γ k = γ (k + 1) by field_simp [(hγ k).ne']]
      rw [show γ (k + 1) / γ k * (δ * (γ k * ψ ((L₁ ^ k) u))) = γ (k + 1) * (δ * ψ ((L₁ ^ k) u)) by
        field_simp [(hγ k).ne']]
      module
    rw [e, norm_smul, Real.norm_of_nonneg (div_nonneg (hγ _).le (hγ _).le)]
    have hr : γ (k + 1) / γ k ≤ ρ := by rw [div_le_iff₀ (hγ k)]; exact hρ k
    have h2 : ‖L₂ (kgap γ L₁ L₂ u k) - (δ * ψ (kvec γ L₁ u k)) • x‖ ≤
        R * (δ * s' * ρ * (1 + ρ * R) ^ k) + δ * s' := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · exact (L₂.le_opNorm _).trans (mul_le_mul hnorm ih (norm_nonneg _) hR0)
      · rw [norm_smul, hx, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg hδ]
        exact mul_le_mul_of_nonneg_left (hs' k hkm) hδ
    have h1 : (1 : ℝ) ≤ (1 + ρ * R) ^ k := one_le_pow₀ (by nlinarith)
    calc γ (k + 1) / γ k * ‖L₂ (kgap γ L₁ L₂ u k) - (δ * ψ (kvec γ L₁ u k)) • x‖
        ≤ ρ * (R * (δ * s' * ρ * (1 + ρ * R) ^ k) + δ * s') :=
          mul_le_mul hr h2 (norm_nonneg _) hρ0
      _ ≤ ρ * (R * (δ * s' * ρ * (1 + ρ * R) ^ k) + δ * s' * (1 + ρ * R) ^ k) := by
          have h0 : 0 ≤ δ * s' := mul_nonneg hδ hs'0
          exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_mul_of_one_le_right h0 h1)) hρ0
      _ = δ * s' * ρ * (1 + ρ * R) ^ (k + 1) := by ring

/-- In dimension `m + 1` some norm-one functional annihilates the first `m` weighted Krylov
vectors. -/
lemma exists_normOne_dual_vanishing [FiniteDimensional ℝ E] {m : ℕ}
    (hdim : Module.finrank ℝ E = m + 1) (γ : ℕ → ℝ) (L : E →L[ℝ] E) (u : E) :
    ∃ ψ : StrongDual ℝ E, ‖ψ‖ = 1 ∧ ∀ k < m, ψ (kvec γ L u k) = 0 := by
  set S : Submodule ℝ E := Submodule.span ℝ (Set.range fun k : Fin m => kvec γ L u k)
  have hS : S ≠ ⊤ := by
    intro h
    have h1 : Module.finrank ℝ S ≤ m := by
      have := finrank_range_le_card (R := ℝ) (fun k : Fin m => kvec γ L u k)
      simpa [Set.finrank, Fintype.card_fin] using this
    rw [h, finrank_top, hdim] at h1
    omega
  obtain ⟨ψ₀, hψ₀, hle⟩ := S.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hS)
  let ψc : StrongDual ℝ E := LinearMap.toContinuousLinearMap ψ₀
  have hψc : ψc ≠ 0 := by
    intro h; apply hψ₀; ext v
    have := congrArg (fun f : StrongDual ℝ E => f v) h
    simpa [ψc] using this
  have hn : 0 < ‖ψc‖ := norm_pos_iff.2 hψc
  refine ⟨‖ψc‖⁻¹ • ψc, ?_, fun k hk => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  · have hmem : kvec γ L u k ∈ S := Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
    have : ψ₀ (kvec γ L u k) = 0 := hle hmem
    simp [ψc, this]

lemma norm_pow_apply_le' (L : E →L[ℝ] E) (u : E) (k : ℕ) : ‖(L ^ k) u‖ ≤ ‖L‖ ^ k * ‖u‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ_apply'', pow_succ]
    calc ‖L ((L ^ k) u)‖ ≤ ‖L‖ * ‖(L ^ k) u‖ := L.le_opNorm _
      _ ≤ ‖L‖ * (‖L‖ ^ k * ‖u‖) := by gcongr
      _ = ‖L‖ ^ k * ‖L‖ * ‖u‖ := by ring

lemma norm_kvec_le (γ : ℕ → ℝ) (hγ : ∀ k, 0 < γ k) (L : E →L[ℝ] E) (u : E) (k : ℕ) :
    ‖kvec γ L u k‖ ≤ γ k * ‖L‖ ^ k * ‖u‖ := by
  rw [kvec, norm_smul, Real.norm_of_nonneg (hγ k).le, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_pow_apply_le' L u k) (hγ k).le

/-- **Universal instability in dimension `m + 1`.** For every operator `L₁`, every probe `u` and
every `δ ≥ 0` there is `L₂` with `‖L₂ − L₁‖ = δ` whose weighted moments satisfy
`‖γ_k (L₁^k u − L₂^k u)‖ ≤ δ · γ_m ‖L₁‖^m ‖u‖ · ρ (1 + ρR)^k` for all `k ≤ m + 1`. With the
factorial weights `γ_k = T^k/k!` the right side carries the factor `T^m ‖L₁‖^m/m!`. -/
theorem exists_universal_krylov_instability [FiniteDimensional ℝ E] {m : ℕ}
    (hdim : Module.finrank ℝ E = m + 1) {γ : ℕ → ℝ} (L₁ : E →L[ℝ] E) (u : E) {ρ R δ : ℝ}
    (hγ : ∀ k, 0 < γ k) (hρ0 : 0 ≤ ρ) (hρ : ∀ k, γ (k + 1) ≤ ρ * γ k) (hδ : 0 ≤ δ)
    (hR : ‖L₁‖ + δ ≤ R) :
    ∃ L₂ : E →L[ℝ] E, ‖L₂ - L₁‖ = δ ∧ ‖L₂‖ ≤ R ∧
      ∀ k ≤ m + 1, ‖kgap γ L₁ L₂ u k‖ ≤
        δ * (γ m * ‖L₁‖ ^ m * ‖u‖) * ρ * (1 + ρ * R) ^ k := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨ψ, hψ, hvan⟩ := exists_normOne_dual_vanishing hdim γ L₁ u
  obtain ⟨x, hx⟩ := exists_norm_eq E (zero_le_one (α := ℝ))
  have hs'0 : 0 ≤ γ m * ‖L₁‖ ^ m * ‖u‖ := by have := hγ m; positivity
  have hs' : ∀ k < m + 1, |ψ (kvec γ L₁ u k)| ≤ γ m * ‖L₁‖ ^ m * ‖u‖ := by
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
    · rw [hvan k hk, abs_zero]; exact hs'0
    · subst hk
      calc |ψ (kvec γ L₁ u k)| = ‖ψ (kvec γ L₁ u k)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖ψ‖ * ‖kvec γ L₁ u k‖ := ψ.le_opNorm _
        _ ≤ γ k * ‖L₁‖ ^ k * ‖u‖ := by rw [hψ, one_mul]; exact norm_kvec_le γ hγ L₁ u k
  exact ⟨_, krylov_instability hγ hρ0 hρ hδ hs'0 hR hψ hx hs'⟩

/-- **A cyclic probe has a positive Krylov frame bound** (finite dimension `m`). If the weighted
Krylov vectors `w_k`, `k < m`, span `E` and `dim E = m`, there is `s > 0` with the `ℓ¹` frame
property used in `krylov_stability`. -/
theorem exists_krylov_frame_bound [FiniteDimensional ℝ E] {m : ℕ} (hdim : Module.finrank ℝ E = m)
    (γ : ℕ → ℝ) (L : E →L[ℝ] E) (u : E)
    (hspan : Submodule.span ℝ (Set.range fun k : Fin m => kvec γ L u k) = ⊤) :
    ∃ s : ℝ, 0 < s ∧ ∀ v : E, ∃ c : ℕ → ℝ, v = ∑ k ∈ Finset.range m, c k • kvec γ L u k ∧
      s * ∑ k ∈ Finset.range m, |c k| ≤ ‖v‖ := by
  let b : Module.Basis (Fin m) ℝ E := basisOfTopLeSpanOfCardEqFinrank
    (fun k : Fin m => kvec γ L u k) hspan.ge (by rw [Fintype.card_fin, hdim])
  have hb : ∀ i, b i = kvec γ L u i := fun i => by
    simp [b]
  let e : E →L[ℝ] (Fin m → ℝ) := LinearMap.toContinuousLinearMap b.equivFun.toLinearMap
  set C := ‖e‖
  have hC : 0 ≤ C := norm_nonneg _
  refine ⟨1 / (m * C + 1), by positivity, fun v => ?_⟩
  refine ⟨fun k => if h : k < m then b.equivFun v ⟨k, h⟩ else 0, ?_, ?_⟩
  · rw [Finset.sum_range (fun k => (if h : k < m then b.equivFun v ⟨k, h⟩ else 0) • kvec γ L u k)]
    conv_lhs => rw [← b.sum_equivFun v]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hb, i.isLt]
  · have hsum : ∑ k ∈ Finset.range m, |(if h : k < m then b.equivFun v ⟨k, h⟩ else 0)| ≤
        m * (C * ‖v‖) := by
      rw [Finset.sum_range (fun k => |(if h : k < m then b.equivFun v ⟨k, h⟩ else 0)|)]
      have : ∀ i : Fin m, |(if h : (i : ℕ) < m then b.equivFun v ⟨i, h⟩ else 0)| ≤ C * ‖v‖ := by
        intro i
        simp only [i.isLt, dite_true]
        calc |b.equivFun v ⟨i, i.isLt⟩| = ‖e v ⟨i, i.isLt⟩‖ := by
              rw [Real.norm_eq_abs]; rfl
          _ ≤ ‖e v‖ := norm_le_pi_norm (e v) _
          _ ≤ C * ‖v‖ := e.le_opNorm v
      refine (Finset.sum_le_sum fun i _ => this i).trans ?_
      simp
    have hv : 0 ≤ ‖v‖ := norm_nonneg v
    calc 1 / (m * C + 1) * ∑ k ∈ Finset.range m, |(if h : k < m then b.equivFun v ⟨k, h⟩ else 0)|
        ≤ 1 / (m * C + 1) * (m * (C * ‖v‖)) := by gcongr
      _ ≤ ‖v‖ := by
          rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
          nlinarith [mul_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m) hC]

end Krylov

section TrajectoryLevel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Factorial (Taylor) weights `γ_k = T^k/k!` adapted to the window `[0, T]`. -/
noncomputable def fw (T : ℝ) (k : ℕ) : ℝ := T ^ k / k !

lemma fw_pos {T : ℝ} (hT : 0 < T) (k : ℕ) : 0 < fw T k := by unfold fw; positivity

lemma fw_succ_le {T : ℝ} (hT : 0 ≤ T) (k : ℕ) : fw T (k + 1) ≤ T * fw T k := by
  unfold fw
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  rw [mul_comm (T ^ k) T, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hT
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have : (1 : ℝ) ≤ k + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  nlinarith [(Nat.cast_pos.2 (Nat.factorial_pos k) : (0 : ℝ) < k !)]

lemma fw_le_succ {T : ℝ} (hT : 0 < T) {m k : ℕ} (hk : k < m) :
    fw T k ≤ (m / T) * fw T (k + 1) := by
  unfold fw
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  have hk' : ((k : ℝ) + 1) ≤ m := by exact_mod_cast hk
  have hf : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  rw [show (m : ℝ) / T * (T ^ k * T / ((k + 1) * k !)) = (m / (k + 1)) * (T ^ k / k !) by
    field_simp]
  have : (1 : ℝ) ≤ m / (k + 1) := by rw [le_div_iff₀ (by positivity)]; linarith
  have h0 : 0 ≤ T ^ k / k ! := by positivity
  nlinarith

/-- Remainder of the two-trajectory Taylor expansion of order `m`. -/
theorem norm_traj_sub_traj_sub_sum_le {L₁ L₂ : E →L[ℝ] E} {R : ℝ} (h₁ : ‖L₁‖ ≤ R)
    (h₂ : ‖L₂‖ ≤ R) (u : E) (t : ℝ) (m : ℕ) :
    ‖(traj L₁ u t - traj L₂ u t) -
        ∑ k ∈ Finset.range (m + 1), (term L₁ u t k - term L₂ u t k)‖ ≤
      |t| ^ (m + 1) * R ^ m / m ! * Real.exp (|t| * R) * ‖L₁ - L₂‖ * ‖u‖ := by
  have hR : 0 ≤ R := (norm_nonneg _).trans h₁
  have hs := ((summable_term L₁ u t).sub (summable_term L₂ u t))
  have hsplit : traj L₁ u t - traj L₂ u t =
      ∑ k ∈ Finset.range (m + 1), (term L₁ u t k - term L₂ u t k) +
        ∑' k, (term L₁ u t (k + (m + 1)) - term L₂ u t (k + (m + 1))) := by
    rw [traj_eq_tsum, traj_eq_tsum, ← (summable_term L₁ u t).tsum_sub (summable_term L₂ u t),
      ← hs.sum_add_tsum_nat_add (m + 1)]
  rw [hsplit, add_sub_cancel_left]
  have hx : 0 ≤ |t| * R := by positivity
  refine (tsum_of_norm_bounded
    (((hasSum_pow_div_factorial (|t| * R)).mul_left (|t| * (|t| * R) ^ m / m !)).mul_right
      (‖L₁ - L₂‖ * ‖u‖)) fun k => ?_).trans (le_of_eq (by ring))
  rw [term_sub_term, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_pow, Nat.abs_cast,
    show k + (m + 1) = (k + m) + 1 by ring]
  have hb := norm_pow_succ_apply_sub_le h₁ h₂ u (k + m)
  have hf := pow_div_factorial_add_le hx k m
  have hfac : ((k + m + 1)! : ℝ) = (k + m + 1) * (k + m)! := by
    push_cast [Nat.factorial_succ]; ring
  calc ((k + m + 1)! : ℝ)⁻¹ * |t| ^ (k + m + 1) * ‖(L₁ ^ (k + m + 1)) u - (L₂ ^ (k + m + 1)) u‖
      ≤ ((k + m + 1)! : ℝ)⁻¹ * |t| ^ (k + m + 1) *
          ((↑(k + m) + 1) * R ^ (k + m) * ‖L₁ - L₂‖ * ‖u‖) := by gcongr
    _ = |t| * ((|t| * R) ^ (k + m) / (k + m)!) * (‖L₁ - L₂‖ * ‖u‖) := by
        rw [hfac]; push_cast; field_simp; ring
    _ ≤ |t| * ((|t| * R) ^ m / m ! * ((|t| * R) ^ k / k !)) * (‖L₁ - L₂‖ * ‖u‖) := by
        gcongr
    _ = |t| * (|t| * R) ^ m / m ! * ((|t| * R) ^ k / k !) * (‖L₁ - L₂‖ * ‖u‖) := by ring

lemma term_sub_term_eq_kgap {T : ℝ} (hT : T ≠ 0) (L₁ L₂ : E →L[ℝ] E) (u : E) (τ : ℝ) (k : ℕ) :
    term L₁ u (τ * T) k - term L₂ u (τ * T) k = τ ^ k • kgap (fw T) L₁ L₂ u k := by
  rw [term_sub_term, kgap, fw, smul_smul]
  congr 1
  rw [mul_pow]; field_simp

/-- **Sampled-trajectory stability, governed by the scaled Krylov frame bound.**
Let `w_k = (T^k/k!) L₁^k u`, `k < m`, be a frame with lower `ℓ¹` bound `s > 0` (cyclic probe,
`exists_krylov_frame_bound`). Sample both trajectories at `m + 1` times `t_j = τ_j T`,
`τ_j ∈ [0, 1]`, and let `W` be a left inverse of the Vandermonde matrix of the nodes with
row sums `∑_j |W_{kj}| ≤ Λ`. If `‖L₁‖, ‖L₂‖ ≤ R`, the samples differ by at most `ε`, and the
window is short enough that `(m/T + R) Λ · T (TR)^m/m! · e^{TR} ‖u‖ ≤ s/2`, then
`‖L₁ − L₂‖ ≤ 2 (m/T + R) Λ ε / s`. -/
theorem traj_sample_stability {L₁ L₂ : E →L[ℝ] E} {u : E} {m : ℕ} {T s R Λ ε : ℝ}
    (hT : 0 < T) (hs : 0 < s) (h₁ : ‖L₁‖ ≤ R) (h₂ : ‖L₂‖ ≤ R)
    (hframe : ∀ v : E, ∃ c : ℕ → ℝ, v = ∑ k ∈ Finset.range m, c k • kvec (fw T) L₁ u k ∧
      s * ∑ k ∈ Finset.range m, |c k| ≤ ‖v‖)
    (τ : Fin (m + 1) → ℝ) (hτ : ∀ j, τ j ∈ Icc (0 : ℝ) 1)
    (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hW : W * Matrix.vandermonde τ = 1)
    (hΛ : ∀ k, ∑ j, |W k j| ≤ Λ)
    (hε : ∀ j, ‖traj L₁ u (τ j * T) - traj L₂ u (τ j * T)‖ ≤ ε)
    (hsmall : (m / T + R) * Λ * (T * (T * R) ^ m / m ! * Real.exp (T * R) * ‖u‖) ≤ s / 2) :
    ‖L₁ - L₂‖ ≤ 2 * (m / T + R) * Λ * ε / s := by
  have hR : 0 ≤ R := (norm_nonneg _).trans h₁
  set c := T * (T * R) ^ m / m ! * Real.exp (T * R) * ‖u‖ with hc
  have hc0 : 0 ≤ c := by positivity
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε 0)
  have hΛ0 : 0 ≤ Λ := (Finset.sum_nonneg fun j _ => abs_nonneg _).trans (hΛ 0)
  -- the sampled polynomial values
  set p : Fin (m + 1) → E := fun j =>
    ∑ k ∈ Finset.range (m + 1), (term L₁ u (τ j * T) k - term L₂ u (τ j * T) k) with hp
  have hpbound : ∀ j, ‖p j‖ ≤ ε + c * ‖L₁ - L₂‖ := by
    intro j
    have hrem := norm_traj_sub_traj_sub_sum_le h₁ h₂ u (τ j * T) m
    have htj : |τ j * T| ≤ T := by
      rw [abs_of_nonneg (mul_nonneg (hτ j).1 hT.le)]
      nlinarith [(hτ j).1, (hτ j).2]
    have htail : |τ j * T| ^ (m + 1) * R ^ m / m ! * Real.exp (|τ j * T| * R) * ‖L₁ - L₂‖ * ‖u‖
        ≤ c * ‖L₁ - L₂‖ := by
      rw [hc]
      have e1 : |τ j * T| ^ (m + 1) * R ^ m ≤ T * (T * R) ^ m := by
        rw [mul_pow, ← mul_assoc, ← pow_succ']
        gcongr
      have e2 : Real.exp (|τ j * T| * R) ≤ Real.exp (T * R) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right htj hR)
      have : |τ j * T| ^ (m + 1) * R ^ m / m ! * Real.exp (|τ j * T| * R) ≤
          T * (T * R) ^ m / m ! * Real.exp (T * R) := by gcongr
      calc _ = (|τ j * T| ^ (m + 1) * R ^ m / m ! * Real.exp (|τ j * T| * R)) *
            (‖L₁ - L₂‖ * ‖u‖) := by ring
        _ ≤ (T * (T * R) ^ m / m ! * Real.exp (T * R)) * (‖L₁ - L₂‖ * ‖u‖) := by gcongr
        _ = _ := by ring
    have : p j = (traj L₁ u (τ j * T) - traj L₂ u (τ j * T)) -
        ((traj L₁ u (τ j * T) - traj L₂ u (τ j * T)) - p j) := by abel
    rw [this]
    exact (norm_sub_le _ _).trans (add_le_add (hε j) (hrem.trans htail))
  -- Vandermonde inversion: the weighted moment gaps are combinations of the samples
  have hinv : ∀ k : Fin (m + 1), kgap (fw T) L₁ L₂ u k = ∑ j, W k j • p j := by
    intro k
    have hp' : ∀ j, p j = ∑ i : Fin (m + 1), (τ j ^ (i : ℕ)) • kgap (fw T) L₁ L₂ u i := by
      intro j
      change ∑ k ∈ Finset.range (m + 1), (term L₁ u (τ j * T) k - term L₂ u (τ j * T) k) = _
      rw [Finset.sum_range (fun i => term L₁ u (τ j * T) i - term L₂ u (τ j * T) i)]
      exact Finset.sum_congr rfl fun i _ => term_sub_term_eq_kgap hT.ne' L₁ L₂ u (τ j) i
    simp_rw [hp', Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    have hWV : ∀ i : Fin (m + 1), ∑ j, W k j * τ j ^ (i : ℕ) = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) k i := by
      intro i
      rw [← hW, Matrix.mul_apply]
      rfl
    simp_rw [hWV, Matrix.one_apply, ite_smul, one_smul, zero_smul]
    simp
  have hD : ∀ k ≤ m, ‖kgap (fw T) L₁ L₂ u k‖ ≤ Λ * (ε + c * ‖L₁ - L₂‖) := by
    intro k hk
    rw [show k = ((⟨k, Nat.lt_succ_of_le hk⟩ : Fin (m + 1)) : ℕ) from rfl, hinv]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j, ‖W ⟨k, Nat.lt_succ_of_le hk⟩ j • p j‖
        ≤ ∑ j, |W ⟨k, Nat.lt_succ_of_le hk⟩ j| * (ε + c * ‖L₁ - L₂‖) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hpbound j) (abs_nonneg _)
      _ = (∑ j, |W ⟨k, Nat.lt_succ_of_le hk⟩ j|) * (ε + c * ‖L₁ - L₂‖) := by
          rw [Finset.sum_mul]
      _ ≤ Λ * (ε + c * ‖L₁ - L₂‖) := by
          gcongr
          exact hΛ _
  have hst := krylov_stability (γ := fw T) (q := m / T) (R := R) hs (by positivity)
    (fw_pos hT) (fun k hk => fw_le_succ hT hk) h₂ hframe hD
  have hq0 : 0 ≤ (m : ℝ) / T + R := by positivity
  have key : s * ‖L₁ - L₂‖ ≤ (m / T + R) * Λ * ε + (s / 2) * ‖L₁ - L₂‖ := by
    have h3 : (m / T + R) * Λ * c * ‖L₁ - L₂‖ ≤ (s / 2) * ‖L₁ - L₂‖ :=
      mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
    nlinarith
  rw [le_div_iff₀ hs]
  nlinarith

/-- Distinct nodes admit a Vandermonde left inverse. -/
theorem exists_vandermonde_left_inverse {n : ℕ} {τ : Fin n → ℝ} (hτ : Function.Injective τ) :
    ∃ W : Matrix (Fin n) (Fin n) ℝ, W * Matrix.vandermonde τ = 1 :=
  ⟨(Matrix.vandermonde τ)⁻¹, Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.2 (Matrix.det_vandermonde_ne_zero_iff.2 hτ))⟩

/-- **Trajectory instability, governed by the same scaled Krylov quantity.** If a norm-one
functional `ψ` satisfies `|ψ((T^k/k!) L₁^k u)| ≤ s'` for `k < m`, then the rank-one
perturbation `L₂ = L₁ + δ ψ(·) x` (`‖x‖ = 1`) has `‖L₂ − L₁‖ = δ` and, for `|t| ≤ T` and
`‖L₁‖ + δ ≤ R`,
`‖e^{tL₁}u − e^{tL₂}u‖ ≤ δ ((m + 1) s' T (1 + TR)^m + ‖u‖ T (TR)^m/m! · e^{TR})`. -/
theorem traj_instability {L₁ : E →L[ℝ] E} {u : E} {m : ℕ} {T s' R δ : ℝ} (hT : 0 < T)
    (hδ : 0 ≤ δ) (hs'0 : 0 ≤ s') (hR : ‖L₁‖ + δ ≤ R) {ψ : StrongDual ℝ E} {x : E}
    (hψ : ‖ψ‖ = 1) (hx : ‖x‖ = 1) (hs' : ∀ k < m, |ψ (kvec (fw T) L₁ u k)| ≤ s') :
    ‖rankOnePert L₁ δ ψ x - L₁‖ = δ ∧ ∀ t : ℝ, |t| ≤ T →
      ‖traj L₁ u t - traj (rankOnePert L₁ δ ψ x) u t‖ ≤
        δ * ((m + 1) * s' * T * (1 + T * R) ^ m +
          ‖u‖ * (T * (T * R) ^ m / m ! * Real.exp (T * R))) := by
  obtain ⟨hdiff, hnorm, hgap⟩ := krylov_instability (γ := fw T) (m := m) (u := u) (fw_pos hT)
    hT.le (fw_succ_le hT.le) hδ hs'0 hR hψ hx hs'
  refine ⟨hdiff, fun t ht => ?_⟩
  set L₂ := rankOnePert L₁ δ ψ x
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hnorm
  have h₁ : ‖L₁‖ ≤ R := by linarith
  have hmain := norm_traj_sub_traj_le h₁ hnorm u t m
  have hsum : ∑ k ∈ Finset.range (m + 1), |t| ^ k / k ! * ‖(L₁ ^ k) u - (L₂ ^ k) u‖ ≤
      (m + 1) * (δ * s' * T * (1 + T * R) ^ m) := by
    have hk : ∀ k ∈ Finset.range (m + 1),
        |t| ^ k / k ! * ‖(L₁ ^ k) u - (L₂ ^ k) u‖ ≤ δ * s' * T * (1 + T * R) ^ m := by
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have h1 := hgap k hkm
      rw [kgap, norm_smul, Real.norm_of_nonneg (fw_pos hT k).le, fw] at h1
      have h2 : |t| ^ k / k ! ≤ T ^ k / k ! := by gcongr
      have h3 : (1 + T * R) ^ k ≤ (1 + T * R) ^ m :=
        pow_le_pow_right₀ (by nlinarith) hkm
      calc |t| ^ k / k ! * ‖(L₁ ^ k) u - (L₂ ^ k) u‖
          ≤ T ^ k / k ! * ‖(L₁ ^ k) u - (L₂ ^ k) u‖ := by gcongr
        _ ≤ δ * s' * T * (1 + T * R) ^ k := h1
        _ ≤ δ * s' * T * (1 + T * R) ^ m := by gcongr
    refine (Finset.sum_le_sum hk).trans (le_of_eq ?_)
    simp
  have htail : |t| ^ (m + 1) * R ^ m / m ! * Real.exp (|t| * R) * ‖L₁ - L₂‖ * ‖u‖ ≤
      δ * (‖u‖ * (T * (T * R) ^ m / m ! * Real.exp (T * R))) := by
    rw [norm_sub_rev, hdiff]
    have e1 : |t| ^ (m + 1) * R ^ m ≤ T * (T * R) ^ m := by
      rw [mul_pow, ← mul_assoc, ← pow_succ']
      gcongr
    have e2 : Real.exp (|t| * R) ≤ Real.exp (T * R) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ht hR0)
    have : |t| ^ (m + 1) * R ^ m / m ! * Real.exp (|t| * R) ≤
        T * (T * R) ^ m / m ! * Real.exp (T * R) := by gcongr
    calc _ = (|t| ^ (m + 1) * R ^ m / m ! * Real.exp (|t| * R)) * (δ * ‖u‖) := by ring
      _ ≤ (T * (T * R) ^ m / m ! * Real.exp (T * R)) * (δ * ‖u‖) := by gcongr
      _ = _ := by ring
  calc ‖traj L₁ u t - traj L₂ u t‖ ≤ _ := hmain
    _ ≤ (m + 1) * (δ * s' * T * (1 + T * R) ^ m) +
        δ * (‖u‖ * (T * (T * R) ^ m / m ! * Real.exp (T * R))) := add_le_add hsum htail
    _ = _ := by ring

/-- **Universal instability of one-probe identification in dimension `m + 1`.** For every
`L₁`, every probe `u`, every window `T > 0` and every `δ ≥ 0` there is `L₂` with
`‖L₂ − L₁‖ = δ` and, for `|t| ≤ T`, `R ≥ ‖L₁‖ + δ`,
`‖e^{tL₁}u − e^{tL₂}u‖ ≤ δ T ‖u‖ ((m + 2) (1 + TR)^{m+1} (T‖L₁‖)^m/m! + (TR)^{m+1} e^{TR}/(m+1)!)`.
Thus the inverse modulus of continuity on `[0, T]` is at least of order `m!/(T‖L‖)^m` (up to the
factor `(1 + TR)^{m+1}`). -/
theorem exists_traj_universal_instability [FiniteDimensional ℝ E] {m : ℕ}
    (hdim : Module.finrank ℝ E = m + 1) (L₁ : E →L[ℝ] E) (u : E) {T R δ : ℝ} (hT : 0 < T)
    (hδ : 0 ≤ δ) (hR : ‖L₁‖ + δ ≤ R) :
    ∃ L₂ : E →L[ℝ] E, ‖L₂ - L₁‖ = δ ∧ ∀ t : ℝ, |t| ≤ T →
      ‖traj L₁ u t - traj L₂ u t‖ ≤
        δ * T * ‖u‖ * ((m + 2) * (1 + T * R) ^ (m + 1) * ((T * ‖L₁‖) ^ m / m !) +
          (T * R) ^ (m + 1) / (m + 1)! * Real.exp (T * R)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨ψ, hψ, hvan⟩ := exists_normOne_dual_vanishing hdim (fw T) L₁ u
  obtain ⟨x, hx⟩ := exists_norm_eq E (zero_le_one (α := ℝ))
  set s' := fw T m * ‖L₁‖ ^ m * ‖u‖
  have hs'0 : 0 ≤ s' := by have := fw_pos hT m; positivity
  have hs' : ∀ k < m + 1, |ψ (kvec (fw T) L₁ u k)| ≤ s' := by
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
    · rw [hvan k hk, abs_zero]; exact hs'0
    · subst hk
      calc |ψ (kvec (fw T) L₁ u k)| = ‖ψ (kvec (fw T) L₁ u k)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖ψ‖ * ‖kvec (fw T) L₁ u k‖ := ψ.le_opNorm _
        _ ≤ fw T k * ‖L₁‖ ^ k * ‖u‖ := by
            rw [hψ, one_mul]; exact norm_kvec_le (fw T) (fw_pos hT) L₁ u k
  obtain ⟨hdiff, hbd⟩ := traj_instability (m := m + 1) hT hδ hs'0 hR hψ hx hs'
  refine ⟨_, hdiff, fun t ht => (hbd t ht).trans (le_of_eq ?_)⟩
  simp only [s', fw]
  push_cast
  ring

end TrajectoryLevel

section Dissipative

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

lemma traj_apply_comm (L : H →L[ℝ] H) (v : H) (s : ℝ) : traj L (L v) s = L (traj L v s) := by
  have h : Commute L (exp (s • L)) := ((Commute.refl L).smul_right s).exp_right
  change exp (s • L) (L v) = L (exp (s • L) v)
  have := congrArg (fun A : H →L[ℝ] H => A v) h.eq
  simpa using this.symm

/-- **Dissipative generators give contraction semigroups.** If `⟪L v, v⟫ ≤ 0` for all `v`, then
`‖e^{sL} v‖ ≤ ‖v‖` for `s ≥ 0`. -/
theorem norm_traj_le_of_dissipative {L : H →L[ℝ] H} (hL : ∀ v, inner ℝ (L v) v ≤ 0) (v : H)
    {s : ℝ} (hs : 0 ≤ s) : ‖traj L v s‖ ≤ ‖v‖ := by
  set f : ℝ → ℝ := fun r => inner ℝ (traj L v r) (traj L v r)
  have hd : ∀ r, HasDerivAt f (2 * inner ℝ (L (traj L v r)) (traj L v r)) r := by
    intro r
    have h1 := hasDerivAt_traj L v r
    rw [traj_apply_comm] at h1
    have := h1.inner ℝ h1
    convert this using 1
    rw [real_inner_comm (traj L v r) (L (traj L v r))]; ring
  have hanti : Antitone f := by
    apply antitone_of_deriv_nonpos (fun r => (hd r).differentiableAt)
    intro r
    rw [(hd r).deriv]
    nlinarith [hL (traj L v r)]
  have h := hanti hs
  simp only [f, real_inner_self_eq_norm_sq, traj_zero] at h
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 h

end Dissipative

section TaylorContraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma term_zero' (L : E →L[ℝ] E) (v : E) (s : ℝ) : term L v s 0 = v := by simp [term]

lemma hasDerivAt_term_succ (L : E →L[ℝ] E) (v : E) (s : ℝ) (j : ℕ) :
    HasDerivAt (fun r => term L v r (j + 1)) (term L (L v) s j) s := by
  have h : HasDerivAt (fun r : ℝ => ((j + 1)! : ℝ)⁻¹ * r ^ (j + 1))
      (((j + 1)! : ℝ)⁻¹ * ((j + 1 : ℕ) * s ^ j)) s := by
    simpa using (hasDerivAt_pow (j + 1) s).const_mul (((j + 1)! : ℝ)⁻¹)
  have := h.smul_const ((L ^ (j + 1)) v)
  convert this using 1
  · rfl
  have e : (L ^ (j + 1)) v = (L ^ j) (L v) := by rw [pow_succ]; rfl
  rw [ChernoffProductNotes.InverseChernoffOneProbe.term, e]
  congr 1
  rw [Nat.factorial_succ]; push_cast
  field_simp

/-- **Taylor bound for contraction semigroups.** If `‖e^{sL} v‖ ≤ ‖v‖` for all `v` and `s ≥ 0`,
then for `t ≥ 0`: `‖e^{tL} v − ∑_{j<k} t^j/j! L^j v‖ ≤ t^k/k! ‖L^k v‖`. Only the `k`-th moment
`L^k v` enters, not `‖L‖`. -/
theorem norm_traj_sub_taylor_le_of_contraction {L : E →L[ℝ] E}
    (hc : ∀ (v : E) (s : ℝ), 0 ≤ s → ‖traj L v s‖ ≤ ‖v‖) (k : ℕ) :
    ∀ (v : E) {t : ℝ}, 0 ≤ t →
      ‖traj L v t - ∑ j ∈ Finset.range k, term L v t j‖ ≤ t ^ k / k ! * ‖(L ^ k) v‖ := by
  induction k with
  | zero => intro v t ht; simpa using hc v t ht
  | succ k ih =>
    intro v t ht
    set f : ℝ → E := fun s => traj L v s - ∑ j ∈ Finset.range (k + 1), term L v s j
    set f' : ℝ → E := fun s => traj L (L v) s - ∑ j ∈ Finset.range k, term L (L v) s j
    have hf : ∀ s, HasDerivAt f (f' s) s := by
      intro s
      have hsum : HasDerivAt (fun r => ∑ j ∈ Finset.range (k + 1), term L v r j)
          (∑ j ∈ Finset.range k, term L (L v) s j) s := by
        have e : (fun r => ∑ j ∈ Finset.range (k + 1), term L v r j) =
            fun r => (∑ j ∈ Finset.range k, term L v r (j + 1)) + v := by
          funext r; rw [Finset.sum_range_succ', term_zero']
        rw [e]
        exact (HasDerivAt.fun_sum fun j _ => hasDerivAt_term_succ L v s j).add_const v
      have h1 := hasDerivAt_traj L v s
      exact h1.sub hsum
    have hpow : (L ^ (k + 1)) v = (L ^ k) (L v) := by
      rw [pow_succ]; rfl
    have hB : ∀ s, HasDerivAt (fun r : ℝ => r ^ (k + 1) / (k + 1)! * ‖(L ^ (k + 1)) v‖)
        (s ^ k / k ! * ‖(L ^ (k + 1)) v‖) s := by
      intro s
      have := ((hasDerivAt_pow (k + 1) s).div_const ((k + 1)! : ℝ)).mul_const ‖(L ^ (k + 1)) v‖
      convert this using 1
      rw [Nat.factorial_succ]; push_cast; field_simp
    have h0 : ‖f 0‖ ≤ (0 : ℝ) ^ (k + 1) / (k + 1)! * ‖(L ^ (k + 1)) v‖ := by
      simp only [f, traj_zero, Finset.sum_range_succ', term_zero']
      simp [term]
    have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := t)
      (f := f) (f' := f') (fun s _ => (hf s).continuousAt.continuousWithinAt)
      (fun s _ => (hf s).hasDerivWithinAt) h0 hB
      (fun s hs => by
        have := ih (L v) hs.1
        rw [hpow]; exact this)
    exact key ⟨ht, le_rfl⟩

end TaylorContraction

section Minimax

/-- **Deterministic two-point (Le Cam) lower bound.** Let `D θ` be the noiseless data and `a θ`
the target. If two parameters have data within `2σ`, then every estimator `est` makes an error
of at least `‖a θ₁ − a θ₂‖/2` at one of them, for some noise `‖η‖ ≤ σ`. -/
theorem two_point_lower_bound {Θ V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (D : Θ → W) (a : Θ → V) {σ : ℝ} {θ₁ θ₂ : Θ}
    (hD : ‖D θ₁ - D θ₂‖ ≤ 2 * σ) (est : W → V) :
    ∃ θ ∈ ({θ₁, θ₂} : Set Θ), ∃ η : W, ‖η‖ ≤ σ ∧ ‖a θ₁ - a θ₂‖ / 2 ≤ ‖est (D θ + η) - a θ‖ := by
  set y : W := (2 : ℝ)⁻¹ • (D θ₁ + D θ₂)
  set η₁ : W := (2 : ℝ)⁻¹ • (D θ₂ - D θ₁)
  set η₂ : W := (2 : ℝ)⁻¹ • (D θ₁ - D θ₂)
  have hy₁ : D θ₁ + η₁ = y := by simp only [y, η₁]; module
  have hy₂ : D θ₂ + η₂ = y := by simp only [y, η₂]; module
  have hn₁ : ‖η₁‖ ≤ σ := by
    rw [norm_smul, norm_sub_rev]; norm_num; linarith
  have hn₂ : ‖η₂‖ ≤ σ := by
    rw [norm_smul]; norm_num; linarith
  have htri : ‖a θ₁ - a θ₂‖ ≤ ‖est y - a θ₁‖ + ‖est y - a θ₂‖ := by
    calc ‖a θ₁ - a θ₂‖ = ‖(est y - a θ₂) - (est y - a θ₁)‖ := by congr 1; abel
      _ ≤ ‖est y - a θ₂‖ + ‖est y - a θ₁‖ := norm_sub_le _ _
      _ = _ := add_comm _ _
  by_cases h : ‖a θ₁ - a θ₂‖ / 2 ≤ ‖est y - a θ₁‖
  · exact ⟨θ₁, Or.inl rfl, η₁, hn₁, by rw [hy₁]; exact h⟩
  · refine ⟨θ₂, Or.inr rfl, η₂, hn₂, ?_⟩
    rw [hy₂]; have h' := not_le.1 h; linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The orthogonal projection `v ↦ ⟪w, v⟫ w` onto the line of a unit vector `w`. -/
noncomputable def projLine (w : H) : H →L[ℝ] H := (innerSL ℝ w).smulRight w

lemma projLine_apply (w v : H) : projLine w v = inner ℝ w v • w := rfl

lemma projLine_self {w : H} (hw : ‖w‖ = 1) : projLine w w = w := by
  rw [projLine_apply, real_inner_self_eq_norm_sq, hw]; simp

/-- The rank-one dissipative generator `−μ P_w`. -/
noncomputable def rankOneGen (μ : ℝ) (w : H) : H →L[ℝ] H := (-μ) • projLine w

lemma rankOneGen_apply (μ : ℝ) (w v : H) : rankOneGen μ w v = (-μ * inner ℝ w v) • w := by
  simp [rankOneGen, projLine_apply, smul_smul]

lemma rankOneGen_dissipative {μ : ℝ} (hμ : 0 ≤ μ) (w v : H) :
    inner ℝ (rankOneGen μ w v) v ≤ 0 := by
  rw [rankOneGen_apply, real_inner_smul_left, real_inner_comm]
  nlinarith [mul_nonneg hμ (sq_nonneg (inner ℝ v w))]

lemma rankOneGen_pow_apply {μ : ℝ} {w : H} (hw : ‖w‖ = 1) (v : H) (k : ℕ) :
    (rankOneGen μ w ^ (k + 1)) v = ((-μ) ^ (k + 1) * inner ℝ w v) • w := by
  induction k with
  | zero => simp [rankOneGen_apply]
  | succ k ih =>
    rw [pow_succ']
    change rankOneGen μ w ((rankOneGen μ w ^ (k + 1)) v) = _
    rw [ih, map_smul, rankOneGen_apply,
      real_inner_self_eq_norm_sq, hw, smul_smul]
    congr 1; ring

lemma norm_rankOneGen_pow_apply {μ : ℝ} (hμ : 0 ≤ μ) {w : H} (hw : ‖w‖ = 1) {u : H} {ρ : ℝ}
    (hρ : inner ℝ w u = ρ) (hρ0 : 0 ≤ ρ) (k : ℕ) (hk : 1 ≤ k) :
    ‖(rankOneGen μ w ^ k) u‖ = μ ^ k * ρ := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [rankOneGen_pow_apply hw, norm_smul, hw, mul_one, hρ, Real.norm_eq_abs, abs_mul, abs_pow,
    abs_neg, abs_of_nonneg hμ, abs_of_nonneg hρ0]

lemma traj_add (L : H →L[ℝ] H) (a b : H) (t : ℝ) : traj L (a + b) t = traj L a t + traj L b t :=
  map_add _ a b

lemma traj_smul (L : H →L[ℝ] H) (c : ℝ) (a : H) (t : ℝ) : traj L (c • a) t = c • traj L a t :=
  map_smul _ c a

lemma traj_scalar (c : ℝ) (a : H) (t : ℝ) :
    traj (c • (1 : H →L[ℝ] H)) a t = Real.exp (t * c) • a := by
  have h : exp (t • c • (1 : H →L[ℝ] H)) = Real.exp (t * c) • (1 : H →L[ℝ] H) := by
    rw [smul_smul, ← Algebra.algebraMap_eq_smul_one, ← algebraMap_exp_comm,
      Algebra.algebraMap_eq_smul_one, Real.exp_eq_exp_ℝ]
  change exp (t • c • (1 : H →L[ℝ] H)) a = _
  rw [h]; rfl

/-- The semigroup of `−μ P_w` applied to `u`: `e^{−tμ P_w} u = u + (e^{−tμ} − 1) ⟪w, u⟫ w`. -/
lemma traj_rankOneGen {μ : ℝ} {w : H} (hw : ‖w‖ = 1) (u : H) (t : ℝ) :
    traj (rankOneGen μ w) u t = u + ((Real.exp (-(t * μ)) - 1) * inner ℝ w u) • w := by
  set u' := u - inner ℝ w u • w
  have hu : u = u' + inner ℝ w u • w := by simp [u']
  have hPu' : rankOneGen μ w u' = 0 := by
    rw [rankOneGen_apply]
    simp [u', inner_sub_right, real_inner_smul_right, hw]
  have h1 : traj (rankOneGen μ w) u' t = u' := by
    have : ∀ k, (rankOneGen μ w ^ k) u' = ((0 : H →L[ℝ] H) ^ k) u' := by
      intro k
      cases k with
      | zero => simp
      | succ k =>
        rw [pow_succ]
        change (rankOneGen μ w ^ k) (rankOneGen μ w u') = _
        rw [hPu', map_zero, zero_pow (Nat.succ_ne_zero _)]
        rfl
    rw [traj_eq_of_pow_apply_eq this]
    simp [traj]
  have h2 : traj (rankOneGen μ w) w t = Real.exp (-(t * μ)) • w := by
    have : ∀ k, (rankOneGen μ w ^ k) w = (((-μ) • (1 : H →L[ℝ] H)) ^ k) w := by
      intro k
      cases k with
      | zero => simp
      | succ k =>
        rw [rankOneGen_pow_apply hw, real_inner_self_eq_norm_sq, hw, smul_pow, one_pow]
        simp
    rw [traj_eq_of_pow_apply_eq this, traj_scalar]
    congr 2; ring
  conv_lhs => rw [hu, traj_add, traj_smul, h1, h2, smul_smul]
  rw [hu]
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hw]
  have : inner ℝ w u' = 0 := by
    simp [u', inner_sub_right, real_inner_smul_right, hw]
  rw [this]
  module

/-- **Minimax lower bound from any data model.** Let the data of a generator `L` be `D L`
(semigroup data `e^{tL}u`, Chernoff data `F(t/n)^n u`, ...). If the data of `0` and of the
rank-one dissipative generator `−μ P_w` (`‖w‖ = 1`, `⟪w, u⟫ = ρ ≥ 0`) are within `2σ`, then every
estimator of the generator action `L u` errs by at least `μρ/2` on one of two dissipative
generators `L` with `‖L^k u‖ ≤ μ^k ρ` for all `k ≥ 1`, for some noise `‖η‖ ≤ σ`. -/
theorem minimax_lower_of_data {u w : H} (hw : ‖w‖ = 1) {ρ μ σ : ℝ} (hρ : inner ℝ w u = ρ)
    (hρ0 : 0 ≤ ρ) (hμ : 0 ≤ μ) (D : (H →L[ℝ] H) → H)
    (hD : ‖D 0 - D (rankOneGen μ w)‖ ≤ 2 * σ) (est : H → H) :
    ∃ L : H →L[ℝ] H, (∀ v, inner ℝ (L v) v ≤ 0) ∧ (∀ k, 1 ≤ k → ‖(L ^ k) u‖ ≤ μ ^ k * ρ) ∧
      ∃ η : H, ‖η‖ ≤ σ ∧ μ * ρ / 2 ≤ ‖est (D L + η) - L u‖ := by
  obtain ⟨θ, hθ, η, hη, hb⟩ := two_point_lower_bound D (fun L : H →L[ℝ] H => L u) hD est
  have hact : ‖(0 : H →L[ℝ] H) u - rankOneGen μ w u‖ = μ * ρ := by
    rw [zero_apply, zero_sub, norm_neg]
    simpa using norm_rankOneGen_pow_apply hμ hw hρ hρ0 1 le_rfl
  rw [hact] at hb
  refine ⟨θ, ?_, ?_, η, hη, hb⟩
  · rcases hθ with rfl | rfl
    · intro v; simp
    · exact rankOneGen_dissipative hμ w
  · rcases hθ with rfl | rfl
    · intro k hk
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [zero_pow (Nat.succ_ne_zero _), zero_apply, norm_zero]; positivity
    · intro k hk; exact (norm_rankOneGen_pow_apply hμ hw hρ hρ0 k hk).le

/-- Semigroup data of `0` and `−μ P_w` differ by at most `⟪w, u⟫` for every `t ≥ 0`. -/
lemma norm_traj_zero_sub_traj_rankOneGen {u w : H} (hw : ‖w‖ = 1) {ρ μ t : ℝ}
    (hρ : inner ℝ w u = ρ) (hρ0 : 0 ≤ ρ) (hμ : 0 ≤ μ) (ht : 0 ≤ t) :
    ‖traj 0 u t - traj (rankOneGen μ w) u t‖ ≤ ρ := by
  rw [traj_rankOneGen hw, hρ]
  have h0 : traj (0 : H →L[ℝ] H) u t = u := by simp [traj]
  rw [h0, sub_add_cancel_left, norm_neg, norm_smul, hw, mul_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg hρ0]
  have e1 : Real.exp (-(t * μ)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have e2 : 0 < Real.exp (-(t * μ)) := Real.exp_pos _
  rw [abs_of_nonpos (by linarith)]
  nlinarith

/-- **Minimax lower bound for semigroup data, rate `√(σΛ)`, uniformly in the observation time.**
Let `w` be a unit vector with `⟪w, u⟫ = 2σ` (it exists when `dim H ≥ 2` and `2σ ≤ ‖u‖`). For
every time `t ≥ 0` and every estimator `est` of `L u` from `y = e^{tL}u + η`, `‖η‖ ≤ σ`, there is a
dissipative `L` with `‖L² u‖ ≤ Λ` and a noise `η` with error at least `√(2σΛ)/2`. -/
theorem minimax_lower_sqrt {u w : H} (hw : ‖w‖ = 1) {σ Λ t : ℝ} (hσ : 0 < σ) (hΛ : 0 ≤ Λ)
    (hρ : inner ℝ w u = 2 * σ) (ht : 0 ≤ t) (est : H → H) :
    ∃ L : H →L[ℝ] H, (∀ v, inner ℝ (L v) v ≤ 0) ∧ ‖(L ^ 2) u‖ ≤ Λ ∧
      ∃ η : H, ‖η‖ ≤ σ ∧ Real.sqrt (2 * σ * Λ) / 2 ≤ ‖est (traj L u t + η) - L u‖ := by
  set μ := Real.sqrt (Λ / (2 * σ))
  have hμ : 0 ≤ μ := Real.sqrt_nonneg _
  have hρ0 : (0 : ℝ) ≤ 2 * σ := by linarith
  obtain ⟨L, hdiss, hpow, η, hη, hb⟩ := minimax_lower_of_data hw hρ hρ0 hμ
    (fun L => traj L u t) (norm_traj_zero_sub_traj_rankOneGen hw hρ hρ0 hμ ht) est
  have hμ2 : μ ^ 2 * (2 * σ) = Λ := by
    rw [Real.sq_sqrt (by positivity)]; field_simp
  have hval : μ * (2 * σ) / 2 = Real.sqrt (2 * σ * Λ) / 2 := by
    congr 1
    rw [show 2 * σ * Λ = (μ * (2 * σ)) ^ 2 by rw [← hμ2]; ring]
    exact (Real.sqrt_sq (by positivity)).symm
  exact ⟨L, hdiss, (hpow 2 (by norm_num)).trans hμ2.le, η, hη, hval ▸ hb⟩

/-- **Minimax lower bound for higher smoothness classes.** Under `‖L^k u‖ ≤ Λ` (`k ≥ 1`), every
estimator from semigroup data at any time errs by at least `σ (Λ/(2σ))^{1/k}`, i.e. the rate
`σ^{1 − 1/k} Λ^{1/k}`. -/
theorem minimax_lower_pow {u w : H} (hw : ‖w‖ = 1) {σ Λ t : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hσ : 0 < σ) (hΛ : 0 ≤ Λ) (hρ : inner ℝ w u = 2 * σ) (ht : 0 ≤ t) (est : H → H) :
    ∃ L : H →L[ℝ] H, (∀ v, inner ℝ (L v) v ≤ 0) ∧ ‖(L ^ k) u‖ ≤ Λ ∧
      ∃ η : H, ‖η‖ ≤ σ ∧ σ * (Λ / (2 * σ)) ^ ((1 : ℝ) / k) ≤ ‖est (traj L u t + η) - L u‖ := by
  set μ := (Λ / (2 * σ)) ^ ((1 : ℝ) / k)
  have hμ : 0 ≤ μ := Real.rpow_nonneg (by positivity) _
  have hρ0 : (0 : ℝ) ≤ 2 * σ := by linarith
  obtain ⟨L, hdiss, hpow, η, hη, hb⟩ := minimax_lower_of_data hw hρ hρ0 hμ
    (fun L => traj L u t) (norm_traj_zero_sub_traj_rankOneGen hw hρ hρ0 hμ ht) est
  have hμk : μ ^ k * (2 * σ) = Λ := by
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hk0,
      Real.rpow_one]
    field_simp
  refine ⟨L, hdiss, (hpow k hk).trans hμk.le, η, hη, ?_⟩
  have : μ * (2 * σ) / 2 = σ * μ := by ring
  rw [this] at hb; exact hb

/-- **Two-time minimax lower bound.** The two-point construction of `minimax_lower_pow` applies
to data observed at two times `t₁, t₂ ≥ 0` with independent noise bounds `‖η₁‖, ‖η₂‖ ≤ σ`: for
every estimator `est : H × H → H` there are a dissipative `L` with `‖L^k u‖ ≤ Λ` and noises with
error at least `σ (Λ/(2σ))^{1/k}`. With `t₁ = h`, `t₂ = h/2` and `k = 3` this class contains the
Richardson quotient of `richardson_quotient_balanced` (the map
`(y₁, y₂) ↦ 2 ((h/2)⁻¹ (y₂ − u)) − h⁻¹ (y₁ − u)`), so the rate `σ^{2/3} Λ₃^{1/3}` is attained by
it up to the constant factor `(15/2) 10^{−1/3} / 2^{−1/3} ≈ 4.4`. -/
theorem minimax_lower_pow_two_time {u w : H} (hw : ‖w‖ = 1) {σ Λ t₁ t₂ : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hσ : 0 < σ) (hΛ : 0 ≤ Λ) (hρ : inner ℝ w u = 2 * σ) (ht₁ : 0 ≤ t₁)
    (ht₂ : 0 ≤ t₂) (est : H × H → H) :
    ∃ L : H →L[ℝ] H, (∀ v, inner ℝ (L v) v ≤ 0) ∧ ‖(L ^ k) u‖ ≤ Λ ∧
      ∃ η₁ η₂ : H, ‖η₁‖ ≤ σ ∧ ‖η₂‖ ≤ σ ∧
        σ * (Λ / (2 * σ)) ^ ((1 : ℝ) / k) ≤ ‖est (traj L u t₁ + η₁, traj L u t₂ + η₂) - L u‖ := by
  set μ := (Λ / (2 * σ)) ^ ((1 : ℝ) / k)
  have hμ : 0 ≤ μ := Real.rpow_nonneg (by positivity) _
  have hρ0 : (0 : ℝ) ≤ 2 * σ := by linarith
  set D : (H →L[ℝ] H) → H × H := fun L => (traj L u t₁, traj L u t₂) with hDdef
  have hD : ‖D 0 - D (rankOneGen μ w)‖ ≤ 2 * σ := by
    rw [hDdef, Prod.mk_sub_mk, Prod.norm_def]
    exact max_le (norm_traj_zero_sub_traj_rankOneGen hw hρ hρ0 hμ ht₁)
      (norm_traj_zero_sub_traj_rankOneGen hw hρ hρ0 hμ ht₂)
  obtain ⟨θ, hθ, η, hη, hb⟩ := two_point_lower_bound D (fun L : H →L[ℝ] H => L u) hD est
  have hact : ‖(0 : H →L[ℝ] H) u - rankOneGen μ w u‖ = μ * (2 * σ) := by
    rw [zero_apply, zero_sub, norm_neg]
    simpa using norm_rankOneGen_pow_apply hμ hw hρ hρ0 1 le_rfl
  have hμk : μ ^ k * (2 * σ) = Λ := by
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hk0,
      Real.rpow_one]
    field_simp
  rw [hact, show μ * (2 * σ) / 2 = σ * μ by ring] at hb
  have hη₁ : ‖η.1‖ ≤ σ := (norm_fst_le η).trans hη
  have hη₂ : ‖η.2‖ ≤ σ := (norm_snd_le η).trans hη
  refine ⟨θ, ?_, ?_, η.1, η.2, hη₁, hη₂, ?_⟩
  · rcases hθ with rfl | rfl
    · intro v; simp
    · exact rankOneGen_dissipative hμ w
  · rcases hθ with rfl | rfl
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [zero_pow (Nat.succ_ne_zero _), zero_apply, norm_zero]; exact hΛ
    · rw [norm_rankOneGen_pow_apply hμ hw hρ hρ0 k hk]; exact hμk.le
  · have e : D θ + η = (traj θ u t₁ + η.1, traj θ u t₂ + η.2) := rfl
    rw [e] at hb; exact hb

/-- **Fixed-time noise floor `σ/t`.** For a unit probe `u`, every time `t > 0` and every
estimator there is a dissipative `L` with `‖L^k u‖ ≤ (2σ/t)^k` (`k ≥ 1`) on which the error is at
least `σ/t`. In particular this generator lies in the class `‖L²u‖ ≤ Λ` once `2σ/t ≤ √Λ`. -/
theorem minimax_lower_noise_floor {u : H} (hu : ‖u‖ = 1) {σ t : ℝ} (hσ : 0 ≤ σ) (ht : 0 < t)
    (est : H → H) :
    ∃ L : H →L[ℝ] H, (∀ v, inner ℝ (L v) v ≤ 0) ∧ (∀ k, 1 ≤ k → ‖(L ^ k) u‖ ≤ (2 * σ / t) ^ k) ∧
      ∃ η : H, ‖η‖ ≤ σ ∧ σ / t ≤ ‖est (traj L u t + η) - L u‖ := by
  set μ := 2 * σ / t
  have hμ : 0 ≤ μ := by positivity
  have hρ : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hD : ‖traj 0 u t - traj (rankOneGen μ u) u t‖ ≤ 2 * σ := by
    rw [traj_rankOneGen hu, hρ]
    have h0 : traj (0 : H →L[ℝ] H) u t = u := by simp [traj]
    rw [h0, sub_add_cancel_left, norm_neg, norm_smul, hu, mul_one, mul_one, Real.norm_eq_abs]
    have e1 : Real.exp (-(t * μ)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have e2 : 1 - t * μ ≤ Real.exp (-(t * μ)) := by
      have := Real.add_one_le_exp (-(t * μ)); linarith
    have e3 : t * μ = 2 * σ := by simp only [μ]; field_simp
    rw [abs_of_nonpos (by linarith)]
    linarith
  obtain ⟨L, hdiss, hpow, η, hη, hb⟩ := minimax_lower_of_data hu hρ zero_le_one hμ
    (fun L => traj L u t) hD est
  refine ⟨L, hdiss, fun k hk => by simpa using hpow k hk, η, hη, ?_⟩
  have : μ * 1 / 2 = σ / t := by simp only [μ]; field_simp
  rw [this] at hb; exact hb

end Minimax

section MinimaxUpper

/-- Balancing `a/t + b t`: at `t = √(a/b)` the value is `2√(ab)`. -/
lemma balance_sqrt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a / Real.sqrt (a / b) + b * Real.sqrt (a / b) = 2 * Real.sqrt (a * b) := by
  have ht : 0 < Real.sqrt (a / b) := Real.sqrt_pos.2 (div_pos ha hb)
  have hsq : Real.sqrt (a / b) ^ 2 = a / b := Real.sq_sqrt (div_pos ha hb).le
  have hab : Real.sqrt (a * b) = b * Real.sqrt (a / b) := by
    rw [show a * b = (b * Real.sqrt (a / b)) ^ 2 by rw [mul_pow, hsq]; field_simp]
    exact Real.sqrt_sq (by positivity)
  rw [hab]
  have hbs : b * Real.sqrt (a / b) ^ 2 = a := by rw [hsq]; field_simp
  have : a / Real.sqrt (a / b) = b * Real.sqrt (a / b) := by
    rw [div_eq_iff ht.ne']; linear_combination -hbs
  rw [this]; ring

/-- **Upper bound from a first-order bias bound.** If the noiseless data `y₀` satisfy
`‖y₀ − u − t L u‖ ≤ B t²` and `‖η‖ ≤ σ`, the difference quotient `(y₀ + η − u)/t` estimates
`L u` with error at most `σ/t + B t`. -/
theorem difference_quotient_error {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {y₀ u Lu η : V} {t σ B : ℝ} (ht : 0 < t) (hη : ‖η‖ ≤ σ)
    (hbias : ‖y₀ - u - t • Lu‖ ≤ B * t ^ 2) :
    ‖t⁻¹ • (y₀ + η - u) - Lu‖ ≤ σ / t + B * t := by
  have e : t⁻¹ • (y₀ + η - u) - Lu = t⁻¹ • (y₀ - u - t • Lu) + t⁻¹ • η := by
    have k : t⁻¹ • (t • Lu) = Lu := by rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    simp only [smul_sub, smul_add, k]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
  have h1 : t⁻¹ * ‖y₀ - u - t • Lu‖ ≤ t⁻¹ * (B * t ^ 2) := by gcongr
  have h2 : t⁻¹ * ‖η‖ ≤ t⁻¹ * σ := by gcongr
  have e1 : t⁻¹ * (B * t ^ 2) = B * t := by field_simp
  have e2 : t⁻¹ * σ = σ / t := by field_simp
  linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Upper bound for semigroup data (dissipative class).** For dissipative `L`, `t > 0`,
`‖η‖ ≤ σ`: `‖(e^{tL}u + η − u)/t − L u‖ ≤ σ/t + (t/2) ‖L² u‖`. -/
theorem minimax_upper_difference_quotient {L : H →L[ℝ] H} (hL : ∀ v, inner ℝ (L v) v ≤ 0)
    {u η : H} {t σ Λ : ℝ} (ht : 0 < t) (hη : ‖η‖ ≤ σ) (hΛ : ‖(L ^ 2) u‖ ≤ Λ) :
    ‖t⁻¹ • (traj L u t + η - u) - L u‖ ≤ σ / t + Λ / 2 * t := by
  have hT := norm_traj_sub_taylor_le_of_contraction
    (fun v s hs => norm_traj_le_of_dissipative hL v hs) 2 u ht.le
  have hsum : ∑ j ∈ Finset.range 2, term L u t j = u + t • L u := by
    simp [Finset.sum_range_succ, ChernoffProductNotes.InverseChernoffOneProbe.term]
  rw [hsum, ← sub_sub] at hT
  refine difference_quotient_error ht hη (hT.trans ?_)
  have : t ^ 2 / (2 : ℕ)! * ‖(L ^ 2) u‖ ≤ t ^ 2 / 2 * Λ := by
    norm_num; gcongr
  linarith

/-- **Matching upper bound `√(2σΛ)`.** With the balanced time `t = √(2σ/Λ)`, the difference
quotient has error at most `√(2σΛ)` on the whole class `{L dissipative, ‖L²u‖ ≤ Λ}`; the lower
bound `minimax_lower_sqrt` is `√(2σΛ)/2`, so the minimax rate is determined up to the factor 2. -/
theorem minimax_upper_sqrt {L : H →L[ℝ] H} (hL : ∀ v, inner ℝ (L v) v ≤ 0) {u η : H}
    {σ Λ : ℝ} (hσ : 0 < σ) (hΛ0 : 0 < Λ) (hη : ‖η‖ ≤ σ) (hΛ : ‖(L ^ 2) u‖ ≤ Λ) :
    ‖(Real.sqrt (2 * σ / Λ))⁻¹ • (traj L u (Real.sqrt (2 * σ / Λ)) + η - u) - L u‖ ≤
      Real.sqrt (2 * σ * Λ) := by
  have ht : 0 < Real.sqrt (2 * σ / Λ) := Real.sqrt_pos.2 (by positivity)
  refine (minimax_upper_difference_quotient hL ht hη hΛ).trans (le_of_eq ?_)
  have h := balance_sqrt (a := σ) (b := Λ / 2) hσ (by positivity)
  rw [show σ / (Λ / 2) = 2 * σ / Λ by field_simp] at h
  rw [h, show σ * (Λ / 2) = (2 * σ * Λ) / 4 by ring, Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 4),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  ring

/-- **Richardson-extrapolated difference quotient.** With data at `h` and `h/2`,
`R = 2 (y_{h/2} − u)/(h/2) − (y_h − u)/h` satisfies, for dissipative `L` and `‖η_i‖ ≤ σ`,
`‖R − L u‖ ≤ 5σ/h + (h²/4) ‖L³ u‖`. -/
theorem richardson_quotient_error {L : H →L[ℝ] H} (hL : ∀ v, inner ℝ (L v) v ≤ 0)
    {u η₁ η₂ : H} {h σ Λ₃ : ℝ} (hh : 0 < h) (hη₁ : ‖η₁‖ ≤ σ) (hη₂ : ‖η₂‖ ≤ σ)
    (hΛ : ‖(L ^ 3) u‖ ≤ Λ₃) :
    ‖(2 : ℝ) • ((h / 2)⁻¹ • (traj L u (h / 2) + η₂ - u)) - h⁻¹ • (traj L u h + η₁ - u) - L u‖ ≤
      5 * σ / h + Λ₃ / 4 * h ^ 2 := by
  have hc := fun v s (hs : (0 : ℝ) ≤ s) => norm_traj_le_of_dissipative hL v hs
  have hsum : ∀ s : ℝ, ∑ j ∈ Finset.range 3, term L u s j =
      u + s • L u + (s ^ 2 / 2) • (L ^ 2) u := by
    intro s
    simp [Finset.sum_range_succ, ChernoffProductNotes.InverseChernoffOneProbe.term]
    norm_num; ring_nf
  have hT1 := norm_traj_sub_taylor_le_of_contraction hc 3 u hh.le
  have hT2 := norm_traj_sub_taylor_le_of_contraction hc 3 u (by linarith : (0 : ℝ) ≤ h / 2)
  rw [hsum] at hT1 hT2
  set r₁ := traj L u h - (u + h • L u + (h ^ 2 / 2) • (L ^ 2) u)
  set r₂ := traj L u (h / 2) - (u + (h / 2) • L u + ((h / 2) ^ 2 / 2) • (L ^ 2) u)
  have e : (2 : ℝ) • ((h / 2)⁻¹ • (traj L u (h / 2) + η₂ - u)) - h⁻¹ • (traj L u h + η₁ - u) -
      L u = (4 / h) • r₂ - h⁻¹ • r₁ + ((4 / h) • η₂ - h⁻¹ • η₁) := by
    simp only [r₁, r₂]
    have hh' : h ≠ 0 := hh.ne'
    have a1 : (2 : ℝ) • ((h / 2)⁻¹ • (traj L u (h / 2) + η₂ - u)) =
        (4 / h) • (traj L u (h / 2) + η₂ - u) := by
      rw [smul_smul]; congr 1; field_simp; norm_num
    rw [a1]
    have k1 : (4 / h) • ((h / 2) • L u) = (2 : ℝ) • L u := by
      rw [smul_smul]; congr 1; field_simp; norm_num
    have k2 : (4 / h) • (((h / 2) ^ 2 / 2) • (L ^ 2) u) = (h / 2) • (L ^ 2) u := by
      rw [smul_smul]; congr 1; field_simp; ring
    have k3 : h⁻¹ • (h • L u) = L u := by rw [smul_smul, inv_mul_cancel₀ hh', one_smul]
    have k4 : h⁻¹ • ((h ^ 2 / 2) • (L ^ 2) u) = (h / 2) • (L ^ 2) u := by
      rw [smul_smul]; congr 1; field_simp
    simp only [smul_sub, smul_add, k1, k2, k3, k4]
    module
  rw [e]
  have b1 : ‖(4 / h) • r₂‖ ≤ Λ₃ / 12 * h ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have : (h / 2) ^ 3 / (3 : ℕ)! * ‖(L ^ 3) u‖ ≤ (h / 2) ^ 3 / 6 * Λ₃ := by norm_num; gcongr
    calc 4 / h * ‖r₂‖ ≤ 4 / h * ((h / 2) ^ 3 / 6 * Λ₃) := by gcongr; linarith
      _ = Λ₃ / 12 * h ^ 2 := by field_simp; ring
  have b2 : ‖h⁻¹ • r₁‖ ≤ Λ₃ / 6 * h ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have : h ^ 3 / (3 : ℕ)! * ‖(L ^ 3) u‖ ≤ h ^ 3 / 6 * Λ₃ := by norm_num; gcongr
    calc h⁻¹ * ‖r₁‖ ≤ h⁻¹ * (h ^ 3 / 6 * Λ₃) := by gcongr; linarith
      _ = Λ₃ / 6 * h ^ 2 := by field_simp
  have b3 : ‖(4 / h) • η₂ - h⁻¹ • η₁‖ ≤ 5 * σ / h := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    calc 4 / h * ‖η₂‖ + h⁻¹ * ‖η₁‖ ≤ 4 / h * σ + h⁻¹ * σ := by gcongr
      _ = 5 * σ / h := by field_simp; ring
  calc ‖(4 / h) • r₂ - h⁻¹ • r₁ + ((4 / h) • η₂ - h⁻¹ • η₁)‖
      ≤ ‖(4 / h) • r₂‖ + ‖h⁻¹ • r₁‖ + ‖(4 / h) • η₂ - h⁻¹ • η₁‖ := by
        refine (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ Λ₃ / 12 * h ^ 2 + Λ₃ / 6 * h ^ 2 + 5 * σ / h := by gcongr
    _ = 5 * σ / h + Λ₃ / 4 * h ^ 2 := by ring

/-- **Richardson rate `σ^{2/3} Λ₃^{1/3}`.** At the balanced step `h` with `Λ₃ h³ = 10σ`, the
Richardson quotient has error at most `15σ/(2h) = (15/2) 10^{−1/3} σ^{2/3} Λ₃^{1/3}`; the
matching lower bound for two-time estimators, `minimax_lower_pow_two_time` with `k = 3`, is
`σ (Λ₃/(2σ))^{1/3}`. -/
theorem richardson_quotient_balanced {L : H →L[ℝ] H} (hL : ∀ v, inner ℝ (L v) v ≤ 0)
    {u η₁ η₂ : H} {h σ Λ₃ : ℝ} (hh : 0 < h) (hη₁ : ‖η₁‖ ≤ σ) (hη₂ : ‖η₂‖ ≤ σ)
    (hΛ : ‖(L ^ 3) u‖ ≤ Λ₃) (hbal : Λ₃ * h ^ 3 = 10 * σ) :
    ‖(2 : ℝ) • ((h / 2)⁻¹ • (traj L u (h / 2) + η₂ - u)) - h⁻¹ • (traj L u h + η₁ - u) - L u‖ ≤
      15 * σ / (2 * h) := by
  refine (richardson_quotient_error hL hh hη₁ hη₂ hΛ).trans (le_of_eq ?_)
  have : Λ₃ / 4 * h ^ 2 = 10 * σ / (4 * h) := by
    rw [← hbal]; field_simp
  rw [this]; field_simp; ring

/-- **Chernoff data.** If `F = F(t/n)` satisfies the hypotheses of `chernoff_power_first_order`
(`‖F^k‖ ≤ M`, `‖F − 1 − (t/n)L‖ ≤ C (t/n)²`), then the difference quotient of the noisy Chernoff
data `F^n u + η` estimates `L u` with error at most `σ/t + t Q ‖u‖`, where
`Q = M (‖L‖ + C t/n)²/2 + C/n`. Balancing (`balance_sqrt`) gives `2√(σ Q ‖u‖)`. -/
theorem chernoff_quotient_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F L : E →L[ℝ] E) {n : ℕ} (hn : 0 < n) {t C M σ : ℝ} (ht : 0 < t)
    (hM : ∀ k < n, ‖F ^ k‖ ≤ M) (hC : ‖F - 1 - (t / n) • L‖ ≤ C * (t / n) ^ 2) {u η : E}
    (hη : ‖η‖ ≤ σ) :
    ‖t⁻¹ • ((F ^ n) u + η - u) - L u‖ ≤
      σ / t + ((M * (‖L‖ + C * (t / n)) ^ 2 / 2 + C / n) * ‖u‖) * t := by
  have h := ChernoffProductNotes.InverseChernoff.chernoff_power_first_order F L hn ht.le hM hC
  refine difference_quotient_error ht hη ?_
  have e : (F ^ n) u - u - t • L u = (F ^ n - 1 - t • L) u := by simp
  rw [e]
  refine ((F ^ n - 1 - t • L).le_opNorm u).trans ?_
  calc ‖F ^ n - 1 - t • L‖ * ‖u‖ ≤ t ^ 2 * (M * (‖L‖ + C * (t / n)) ^ 2 / 2 + C / n) * ‖u‖ := by
        gcongr
    _ = _ := by ring

end MinimaxUpper

end ChernoffProductNotes.InverseChernoffConditioning
