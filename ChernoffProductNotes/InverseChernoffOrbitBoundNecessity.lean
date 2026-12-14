import Mathlib
import ChernoffProductNotes.InverseChernoffUnbounded

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.deprecated false
set_option maxHeartbeats 4000000

/-!
# The uniform stability bound is necessary in the inverse Chernoff theorem

`InverseChernoffUnbounded.tangency_without_orbit_bound_not_unique` has `F₁(0) ≠ 1` and violates
the orbit bound at `L u`. Here every hypothesis of the inverse theorem holds except the uniform
power bound `sup_{0<τ≤δ} sup_k ‖F(τ)^k‖ < ∞`, with `F_i(0) = 1`.

**Construction** on `ℓ²(ℕ)`. With `m(τ) = ⌈1/τ⌉ + 2` and coordinates `a = u₀`, `b = u₁`,
`c = u_{m(τ)}`, put
  `F₁(τ) : (a, b, c) ↦ (a, b + τa − 3c/τ², −2c + τ²b)`, all other coordinates fixed,
`F₁(0) = 1`, and `F₂ ≡ 1`. Then `F₁(τ) = 1 + τN` with `N` annihilated by
`x(τ²x² + 3τx + 3)`, so `F₁(τ)³ = 1` (`cyc_pow_three`). Since `m(τ) → ∞`, on every finitely
supported `v` one has `F₁(τ)v = v + τ L₁ v + τ² v₁ e_{m(τ)}` for small `τ`, with the bounded
rank-one generator `L₁ v = v₀ e₁ ≠ 0 = L₂ v`.

**Main results.**
* `orbit_bound_necessary_strong`: `F_i(0) = 1`; tangency to `L₁ ≠ L₂` on the dense core of
  finitely supported vectors (defect `≤ τ²‖v‖`); the orbit bound at `L_i v`; equal Chernoff data
  `F₁(t/n)^n = F₂(t/n)^n = 1` for all `t > 0`, `n ∈ 3ℕ⁺`; equal Chernoff limits at `e₀`; each
  `F₁(τ)` power bounded, but `sup_{0<τ≤δ} ‖F₁(τ)‖ = ∞` (`‖F₁(τ)‖ ≥ 3/τ²`).
* `no_uniform_power_bound_via_inverse_theorem`: the same conclusion obtained by feeding the
  example into `inverse_chernoff_vector_uniqueness_of_limits`.

**Scope.** For bounded `L` and operator-norm tangency `‖F(τ) − 1 − τL‖ ≤ Cτ²` the bound
`‖F(τ)^k‖ ≤ e^{kτ(‖L‖ + Cτ)}` is automatic for `kτ ≤ T`, so a counterexample must have
tangency only on a core; here `‖F₁(τ) − 1 − τL₁‖ ≥ 3/τ² − 1 − τ`. The equality of the limits
`lim_n F_i(t/n)^n v` holds at `v = e₀`; for core vectors with `v₁ ≠ 0` the sequence
`F₁(t/n)^n v` has three limit points (period three), so there the data agree along `n ∈ 3ℕ`.
-/

open Filter Topology Set

namespace ChernoffProductNotes.InverseChernoffOrbitBound

open ChernoffProductNotes.InverseChernoffUnbounded

/-- The Hilbert space `ℓ²(ℕ)`. -/
abbrev L2 := lp (fun _ : ℕ => ℝ) 2

/-- The standard basis vector `e_k`. -/
noncomputable def bvec (k : ℕ) : L2 := lp.single 2 k (1 : ℝ)

/-- The coordinate functional `u ↦ u_j`. -/
noncomputable def coord (j : ℕ) : L2 →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 j

lemma coord_apply (j : ℕ) (u : L2) : coord j u = u j := rfl

lemma bvec_apply (k j : ℕ) : bvec k j = if j = k then 1 else 0 := by
  simp [bvec, Pi.single_apply]

lemma norm_bvec (k : ℕ) : ‖bvec k‖ = 1 := by
  rw [bvec, lp.norm_single (by norm_num)]; simp

lemma abs_apply_le_norm (u : L2) (j : ℕ) : |u j| ≤ ‖u‖ := by
  have := lp.norm_apply_le_norm (E := fun _ : ℕ => ℝ) (p := 2) (by norm_num) u j
  rwa [Real.norm_eq_abs] at this

/-- The three-cycle operator on `ℓ²`: with `a = u₀`, `b = u₁`, `c = u_m`,
`(a, b, c) ↦ (a, b + τ a − 3c/τ², −2c + τ² b)`, all other coordinates fixed. -/
noncomputable def cyc (τ : ℝ) (m : ℕ) : L2 →L[ℝ] L2 :=
  1 + (coord 0).smulRight (τ • bvec 1) + (coord 1).smulRight (τ ^ 2 • bvec m)
    + (coord m).smulRight ((-3 / τ ^ 2) • bvec 1 + (-3 : ℝ) • bvec m)

lemma cyc_apply_apply (τ : ℝ) (m : ℕ) (u : L2) (j : ℕ) :
    cyc τ m u j = u j + (if j = 1 then τ * u 0 - 3 / τ ^ 2 * u m else 0)
      + (if j = m then τ ^ 2 * u 1 - 3 * u m else 0) := by
  simp only [cyc, ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.smulRight_apply, coord_apply, lp.coeFn_add, Pi.add_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, bvec_apply]
  split_ifs <;> ring

/-- Master formula: `cyc τ m u − u = (τ u₀ − 3 u_m/τ²) e₁ + (τ² u₁ − 3 u_m) e_m` for `m ≥ 2`. -/
lemma cyc_sub (τ : ℝ) {m : ℕ} (hm : 2 ≤ m) (u : L2) :
    cyc τ m u - u = (τ * u 0 - 3 / τ ^ 2 * u m) • bvec 1 + (τ ^ 2 * u 1 - 3 * u m) • bvec m := by
  ext j
  simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, bvec_apply, cyc_apply_apply]
  split_ifs <;> ring

/-- **The three-cycle has order three**: `cyc τ m ^ 3 = 1` for `τ ≠ 0`, `m ≥ 2`. -/
theorem cyc_pow_three {τ : ℝ} (hτ : τ ≠ 0) {m : ℕ} (hm : 2 ≤ m) : cyc τ m ^ 3 = 1 := by
  have h0m : (0 : ℕ) ≠ m := by omega
  have h1m : (1 : ℕ) ≠ m := by omega
  have hm1 : m ≠ 1 := by omega
  refine ContinuousLinearMap.ext fun u => ?_
  ext j
  simp only [pow_succ, pow_zero, one_mul, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.one_apply, cyc_apply_apply]
  simp only [if_neg h0m, if_neg h1m, if_neg hm1, if_pos rfl, if_true,
    show (0 : ℕ) ≠ 1 by decide, if_false, add_zero]
  split_ifs with h1 h2 <;> first | (exfalso; omega) | (field_simp; ring)

/-- The index `m(τ) = ⌈1/τ⌉ + 2`, which escapes to infinity as `τ → 0⁺`. -/
noncomputable def idx (τ : ℝ) : ℕ := ⌈1 / τ⌉₊ + 2

lemma two_le_idx (τ : ℝ) : 2 ≤ idx τ := by unfold idx; omega

lemma le_idx {τ : ℝ} (hτ : 0 < τ) {K : ℕ} (hK : τ * K ≤ 1) : K ≤ idx τ := by
  have h1 : (K : ℝ) ≤ 1 / τ := by rw [le_div_iff₀ hτ]; linarith
  have h2 : (K : ℝ) ≤ ⌈1 / τ⌉₊ := h1.trans (Nat.le_ceil _)
  have h3 : K ≤ ⌈1 / τ⌉₊ := by exact_mod_cast h2
  unfold idx; omega

/-- The unstable Chernoff function: `F₁(0) = 1`, `F₁(τ) = cyc τ m(τ)` for `τ ≠ 0`. -/
noncomputable def F₁ (τ : ℝ) : L2 →L[ℝ] L2 := if τ = 0 then 1 else cyc τ (idx τ)

/-- The trivial Chernoff function `F₂ ≡ 1`. -/
noncomputable def F₂ (_τ : ℝ) : L2 →L[ℝ] L2 := 1

/-- The generator of `F₁` on finitely supported vectors: `L₁ u = u₀ e₁` (bounded, rank one). -/
noncomputable def L₁ : L2 →L[ℝ] L2 := (coord 0).smulRight (bvec 1)

/-- The generator of `F₂`. -/
noncomputable def L₂ : L2 →L[ℝ] L2 := 0

lemma F₁_of_ne {τ : ℝ} (hτ : τ ≠ 0) : F₁ τ = cyc τ (idx τ) := by simp [F₁, hτ]

lemma L₁_apply (u : L2) : L₁ u = u 0 • bvec 1 := rfl

/-- The finitely supported vectors. -/
def finSupp : Submodule ℝ L2 where
  carrier := {v | ∃ K : ℕ, ∀ j, K ≤ j → v j = 0}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro u v ⟨K₁, h₁⟩ ⟨K₂, h₂⟩
    refine ⟨max K₁ K₂, fun j hj => ?_⟩
    simp [h₁ j (le_of_max_le_left hj), h₂ j (le_of_max_le_right hj)]
  smul_mem' := by
    rintro c v ⟨K, h⟩
    exact ⟨K, fun j hj => by simp [h j hj]⟩

/-- Finitely supported vectors are dense in `ℓ²`. -/
theorem finSupp_dense : Dense (finSupp : Set L2) := by
  intro f
  refine mem_closure_of_tendsto
    ((lp.hasSum_single (E := fun _ : ℕ => ℝ) (p := 2) (by norm_num) f).tendsto_sum_nat)
    (Eventually.of_forall fun N => ⟨N, fun j hj => ?_⟩)
  change coord j (∑ i ∈ Finset.range N, lp.single 2 i (f i)) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hij : j ≠ i := by
    have := Finset.mem_range.mp hi; omega
  rw [coord_apply, lp.single_apply, Pi.single_eq_of_ne hij]

/-- Exact tangency at `e₀`: `F₁(τ) e₀ = e₀ + τ e₁` for `τ > 0`. -/
lemma F₁_bvec_zero {τ : ℝ} (hτ : 0 < τ) : F₁ τ (bvec 0) - bvec 0 - τ • L₁ (bvec 0) = 0 := by
  have hm := two_le_idx τ
  rw [F₁_of_ne hτ.ne', cyc_sub τ hm, L₁_apply]
  have hm0 : bvec 0 (idx τ) = 0 := by rw [bvec_apply, if_neg (by omega)]
  have hne : idx τ ≠ 0 := by omega
  simp [bvec_apply, hm0, hne]

/-- Tangency on the dense core of finitely supported vectors, with explicit `O(τ²)` defect. -/
theorem F₁_tangent (v : L2) (hv : v ∈ finSupp) :
    ∃ ρ > 0, ∀ τ, 0 < τ → τ < ρ →
      F₁ τ v - v - τ • L₁ v = (τ ^ 2 * v 1) • bvec (idx τ) ∧
      ‖F₁ τ v - v - τ • L₁ v‖ ≤ τ ^ 2 * ‖v‖ := by
  obtain ⟨K, hK⟩ := hv
  refine ⟨1 / (K + 1), by positivity, fun τ hτ hτρ => ?_⟩
  have hτK : τ * K ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hτρ; nlinarith
  have hvm : v (idx τ) = 0 := hK _ (le_idx hτ hτK)
  have e : F₁ τ v - v - τ • L₁ v = (τ ^ 2 * v 1) • bvec (idx τ) := by
    rw [F₁_of_ne hτ.ne', cyc_sub τ (two_le_idx τ), L₁_apply, hvm]
    simp only [mul_zero, sub_zero, smul_smul]
    abel
  refine ⟨e, ?_⟩
  rw [e, norm_smul, norm_bvec, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (abs_apply_le_norm v 1) (by positivity)

/-- Tangency in the form of Chernoff's hypothesis: the relative defect tends to zero. -/
theorem F₁_tangent_tendsto (v : L2) (hv : v ∈ finSupp) :
    Tendsto (fun τ => ‖F₁ τ v - v - τ • L₁ v‖ / τ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨ρ, hρ, h⟩ := F₁_tangent v hv
  have hg : Tendsto (fun τ : ℝ => τ * ‖v‖) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using h0.mul_const ‖v‖
  refine squeeze_zero' ?_ ?_ hg
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact div_nonneg (norm_nonneg _) (le_of_lt hτ)
  · filter_upwards [Ioo_mem_nhdsGT hρ] with τ hτ
    rw [div_le_iff₀ hτ.1]
    have := (h τ hτ.1 hτ.2).2
    nlinarith

/-- Orbit bound at the generator values: `‖F₁(τ)(L₁ v) − L₁ v‖ ≤ τ ‖v‖` for `0 < τ ≤ 1`, every `v`. -/
theorem F₁_orbit_bound (v : L2) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ‖F₁ τ (L₁ v) - L₁ v‖ ≤ τ * ‖v‖ := by
  have hm := two_le_idx τ
  have e : F₁ τ (L₁ v) - L₁ v = (τ ^ 2 * v 0) • bvec (idx τ) := by
    rw [F₁_of_ne hτ.ne', cyc_sub τ hm, L₁_apply]
    have h0 : (v 0 • bvec 1) 0 = 0 := by simp [bvec_apply]
    have h1 : (v 0 • bvec 1) 1 = v 0 := by simp [bvec_apply]
    have hmm : (v 0 • bvec 1) (idx τ) = 0 := by
      simp only [lp.coeFn_smul, Pi.smul_apply, bvec_apply, if_neg (show idx τ ≠ 1 by omega),
        smul_zero]
    rw [h0, h1, hmm]
    simp
  rw [e, norm_smul, norm_bvec, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  have hv := abs_apply_le_norm v 0
  have : τ ^ 2 ≤ τ := by nlinarith
  calc τ ^ 2 * |v 0| ≤ τ * ‖v‖ :=
        mul_le_mul this hv (abs_nonneg _) hτ.le

/-- The Chernoff data coincide exactly: `F₁(t/n)^n = F₂(t/n)^n = 1` whenever `3 ∣ n`. -/
theorem F₁_chernoff_power_eq {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 0 < n) (h3 : 3 ∣ n) :
    F₁ (t / n) ^ n = F₂ (t / n) ^ n := by
  have hτ : t / n ≠ 0 := by positivity
  obtain ⟨k, rfl⟩ := h3
  rw [F₁_of_ne hτ, F₂, one_pow, pow_mul, cyc_pow_three hτ (two_le_idx _), one_pow]

/-- For each fixed `τ`, the powers of `F₁(τ)` are bounded (they are periodic of period three). -/
theorem F₁_pow_bounded_each (τ : ℝ) : ∃ C, ∀ k : ℕ, ‖F₁ τ ^ k‖ ≤ C := by
  by_cases hτ : τ = 0
  · refine ⟨1, fun k => ?_⟩
    rw [F₁, if_pos hτ, one_pow]; exact ContinuousLinearMap.norm_id_le
  · refine ⟨‖(1 : L2 →L[ℝ] L2)‖ + ‖F₁ τ‖ + ‖F₁ τ ^ 2‖, fun k => ?_⟩
    have h3 : F₁ τ ^ 3 = 1 := by rw [F₁_of_ne hτ]; exact cyc_pow_three hτ (two_le_idx τ)
    have hk : F₁ τ ^ k = F₁ τ ^ (k % 3) := by
      conv_lhs => rw [← Nat.div_add_mod k 3, pow_add, pow_mul, h3, one_pow, one_mul]
    rw [hk]
    have : k % 3 < 3 := Nat.mod_lt _ (by norm_num)
    interval_cases (k % 3)
    · rw [pow_zero]; linarith [norm_nonneg (F₁ τ), norm_nonneg (F₁ τ ^ 2)]
    · rw [pow_one]; linarith [norm_nonneg (1 : L2 →L[ℝ] L2), norm_nonneg (F₁ τ ^ 2)]
    · linarith [norm_nonneg (1 : L2 →L[ℝ] L2), norm_nonneg (F₁ τ)]

/-- `‖F₁(τ)‖ ≥ 3/τ²`. -/
lemma norm_F₁_ge {τ : ℝ} (hτ : 0 < τ) : 3 / τ ^ 2 ≤ ‖F₁ τ‖ := by
  have hm := two_le_idx τ
  have h1 : (F₁ τ (bvec (idx τ))) 1 = -(3 / τ ^ 2) := by
    rw [F₁_of_ne hτ.ne', cyc_apply_apply]
    simp only [bvec_apply, if_neg (show (1 : ℕ) ≠ idx τ by omega),
      if_neg (show (0 : ℕ) ≠ idx τ by omega), if_pos rfl, if_true]
    ring
  have h2 := abs_apply_le_norm (F₁ τ (bvec (idx τ))) 1
  rw [h1, abs_neg, abs_of_pos (by positivity)] at h2
  have h3 := (F₁ τ).le_opNorm (bvec (idx τ))
  rw [norm_bvec, mul_one] at h3
  linarith

/-- **No uniform power bound**: `sup_{0<τ≤δ} sup_k ‖F₁(τ)^k‖ = ∞` for every `δ > 0`. -/
theorem F₁_not_uniformly_stable {δ : ℝ} (hδ : 0 < δ) (M : ℝ) :
    ∃ τ, 0 < τ ∧ τ ≤ δ ∧ ∃ k : ℕ, M < ‖F₁ τ ^ k‖ := by
  set τ := min (min δ 1) (1 / (|M| + 1))
  have hτ : 0 < τ := by positivity
  have hτδ : τ ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hτ1 : τ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hτM : τ ≤ 1 / (|M| + 1) := min_le_right _ _
  refine ⟨τ, hτ, hτδ, 1, ?_⟩
  rw [pow_one]
  have h := norm_F₁_ge hτ
  have hsq : τ ^ 2 ≤ τ := by nlinarith
  have hinv : |M| + 1 ≤ 1 / τ := by
    rw [le_div_iff₀ hτ]; rw [le_div_iff₀ (by positivity)] at hτM; linarith
  have h1τ : 1 / τ ≤ 1 / τ ^ 2 := one_div_le_one_div_of_le (by positivity) hsq
  have : 3 / τ ^ 2 = 3 * (1 / τ ^ 2) := by ring
  linarith [le_abs_self M, abs_nonneg M]

/-- The Chernoff limits along all `n` exist at `e₀` and equal `e₀`, for `F₁` and `F₂`. -/
theorem F₁_chernoff_limit_bvec_zero {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => (F₁ (t / n) ^ n) (bvec 0)) atTop (𝓝 (bvec 0)) := by
  have hbound : ∀ n : ℕ, 0 < n →
      ‖(F₁ (t / n) ^ n) (bvec 0) - bvec 0‖ ≤ 2 * (t / n) + (t / n) ^ 3 := by
    intro n hn
    set τ := t / n with hτdef
    have hτ : 0 < τ := by positivity
    have hm := two_le_idx τ
    have h3 : F₁ τ ^ 3 = 1 := by rw [F₁_of_ne hτ.ne']; exact cyc_pow_three hτ.ne' hm
    have hk : F₁ τ ^ n = F₁ τ ^ (n % 3) := by
      conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, h3, one_pow, one_mul]
    have e1 : F₁ τ (bvec 0) = bvec 0 + τ • bvec 1 := by
      have := F₁_bvec_zero hτ
      rw [L₁_apply] at this
      have h00 : (bvec 0) 0 = 1 := by simp [bvec_apply]
      rw [h00, one_smul] at this
      rw [← sub_eq_zero, ← this]; abel
    have e2 : F₁ τ (F₁ τ (bvec 0)) = bvec 0 + (2 * τ) • bvec 1 + τ ^ 3 • bvec (idx τ) := by
      rw [e1]
      have hs := cyc_sub τ hm (bvec 0 + τ • bvec 1)
      rw [← F₁_of_ne hτ.ne'] at hs
      have c0 : (bvec 0 + τ • bvec 1) 0 = 1 := by
        simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, bvec_apply]; norm_num
      have c1 : (bvec 0 + τ • bvec 1) 1 = τ := by
        simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, bvec_apply]; norm_num
      have cm : (bvec 0 + τ • bvec 1) (idx τ) = 0 := by
        simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, bvec_apply,
          if_neg (show idx τ ≠ 0 by omega), if_neg (show idx τ ≠ 1 by omega), smul_zero, add_zero]
      rw [c0, c1, cm] at hs
      rw [← sub_eq_zero, show F₁ τ (bvec 0 + τ • bvec 1) - (bvec 0 + (2 * τ) • bvec 1 +
        τ ^ 3 • bvec (idx τ)) = (F₁ τ (bvec 0 + τ • bvec 1) - (bvec 0 + τ • bvec 1)) -
        (τ • bvec 1 + τ ^ 3 • bvec (idx τ)) by module, hs]
      module
    rw [hk]
    have hmod : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
    interval_cases (n % 3)
    · rw [pow_zero, ContinuousLinearMap.one_apply, sub_self, norm_zero]; positivity
    · rw [pow_one, e1, add_sub_cancel_left, norm_smul, norm_bvec, mul_one, Real.norm_of_nonneg hτ.le]
      nlinarith [pow_pos hτ 3]
    · rw [pow_two, ContinuousLinearMap.mul_apply, e2,
        show bvec 0 + (2 * τ) • bvec 1 + τ ^ 3 • bvec (idx τ) - bvec 0 =
          (2 * τ) • bvec 1 + τ ^ 3 • bvec (idx τ) by abel]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_bvec, norm_bvec, mul_one, mul_one,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ => 2 * (t / n) + (t / n) ^ 3) atTop (𝓝 0) := by
    have h := tendsto_const_div_atTop_nhds_zero_nat t
    have := (h.const_mul 2).add (h.pow 3)
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact hbound n hn

/-- **The orbit/stability bound is necessary in the inverse Chernoff theorem (strong form).**
On `ℓ²(ℕ)` there are two Chernoff functions `F₁, F₂` with
* `F₁(0) = F₂(0) = 1`;
* first-order consistency with bounded generators `L₁ ≠ L₂` on the dense core `D` of finitely
  supported vectors, with defect `O(τ²)` (and in Chernoff's `o(τ)` form);
* the orbit bound `‖F_i(τ)(L_i v) − L_i v‖ ≤ τ ‖v‖` (`0 < τ ≤ 1`) for every `v`;
* identical Chernoff data `F₁(t/n)^n = F₂(t/n)^n` for every `t > 0` and every `n ∈ 3ℕ⁺`
  (so equal data at arbitrarily small `t`, as an operator identity);
* identical Chernoff limits `F_i(t/n)^n e₀ → e₀` at the core vector `e₀`, along all `n`;
* each `F₁(τ)` is power bounded, but not uniformly: `sup_{0<τ≤δ} ‖F₁(τ)‖ = ∞`.
Hence every hypothesis of `inverse_chernoff_core_uniqueness` except the uniform stability of
`F₁` holds, and its conclusion fails. -/
theorem orbit_bound_necessary_strong :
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
      (∀ δ > 0, ∀ M : ℝ, ∃ τ, 0 < τ ∧ τ ≤ δ ∧ ∃ k : ℕ, M < ‖F₁ τ ^ k‖) := by
  refine ⟨by simp [F₁], rfl, finSupp_dense, ?_, F₁_tangent_tendsto, ?_, ?_, ?_, ?_,
    fun t ht n hn h3 => F₁_chernoff_power_eq ht hn h3, fun t ht => F₁_chernoff_limit_bvec_zero ht,
    ?_, F₁_pow_bounded_each, fun δ hδ M => F₁_not_uniformly_stable hδ M⟩
  · intro h
    have := congrArg (fun T : L2 →L[ℝ] L2 => T (bvec 0) 1) h
    simp [L₁, L₂, coord_apply, bvec_apply] at this
  · intro v _ τ; simp [F₂, L₂]
  · intro v hv
    obtain ⟨ρ, hρ, h⟩ := F₁_tangent v hv
    exact ⟨ρ, hρ, fun τ h1 h2 => (h τ h1 h2).2⟩
  · intro v τ h1 h2; exact F₁_orbit_bound v h1 h2
  · intro v τ; simp [F₂, L₂]
  · intro t; simp [F₂]

/-- **Necessity, derived from the inverse theorem itself.** All hypotheses of
`inverse_chernoff_vector_uniqueness_of_limits` other than the stability of `F₁` hold at
`u = e₀` with `w₁ = e₁ ≠ 0 = w₂` (exact tangency, `ε = 0`, orbit constant `K = 1`, equal
Chernoff limits); therefore no uniform bound `‖F₁(τ)^k‖ ≤ M` on `0 < τ ≤ 1` can exist. -/
theorem no_uniform_power_bound_via_inverse_theorem :
    ¬ ∃ M : ℝ, ∀ τ, 0 < τ → τ ≤ 1 → ∀ k : ℕ, ‖F₁ τ ^ k‖ ≤ M := by
  rintro ⟨M, hM⟩
  have hM' : ∀ τ, 0 < τ → τ ≤ 1 → ∀ k : ℕ, ‖F₁ τ ^ k‖ ≤ max M 1 :=
    fun τ h1 h2 k => (hM τ h1 h2 k).trans (le_max_left _ _)
  have hM₂ : ∀ τ, 0 < τ → τ ≤ 1 → ∀ k : ℕ, ‖F₂ τ ^ k‖ ≤ max M 1 := by
    intro τ _ _ k
    rw [F₂, one_pow]; exact ContinuousLinearMap.norm_id_le.trans (le_max_right _ _)
  have key := inverse_chernoff_vector_uniqueness_of_limits F₁ F₂ (fun _ => bvec 0)
    (fun _ => bvec 0) (bvec 0) (bvec 1) 0 (fun _ => 0) (K := 1) one_pos tendsto_const_nhds hM' hM₂
    (fun τ hτ _ => by
      have := F₁_bvec_zero hτ
      rw [L₁_apply] at this
      have h00 : (bvec 0) 0 = 1 := by simp [bvec_apply]
      rw [h00, one_smul] at this
      rw [this, norm_zero, mul_zero])
    (fun τ hτ _ => by simp [F₂, hτ.le])
    (fun τ hτ hτ1 => by
      have := F₁_orbit_bound (bvec 0) hτ hτ1
      have h00 : (bvec 0) 0 = 1 := by simp [bvec_apply]
      rw [L₁_apply, h00, one_smul, norm_bvec] at this
      exact this)
    (fun τ hτ _ => by simp [F₂, hτ.le])
    (fun t ht _ => F₁_chernoff_limit_bvec_zero ht)
    (fun t _ _ => by simp [F₂])
    (fun η hη => ⟨η / 2, by positivity, by linarith, rfl⟩)
  have := congrArg (fun v : L2 => v 1) key
  simp [bvec_apply] at this

end ChernoffProductNotes.InverseChernoffOrbitBound
