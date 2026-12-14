import Mathlib

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

/-!
# One-probe trajectory data: exact identifiability and conditioning

For a bounded generator `L` on a Banach space `E` and a single probe `u`, the observed
trajectory is `t ↦ e^{tL} u`. This module answers two questions.

**Part A. What one trajectory identifies (exact).**
* `traj_eqOn_Ico_iff_pow_apply_eq`: for `δ > 0`, `e^{tL₁}u = e^{tL₂}u` on `[0, δ)` if and only if
  `L₁^k u = L₂^k u` for all `k`. The forward direction uses iterated derivatives on `(0, δ)` and
  a one-sided limit at `0`; the backward direction uses the exponential series. Equality then
  holds for all real `t`.
* `eqOn_krylov_of_pow_apply_eq`: equal Krylov moments force `L₁ v = L₂ v` on the Krylov space
  `span {L₁^k u}` (algebraic span; no closure is taken).
* `eq_of_traj_eqOn_of_krylov_eq_top`: if `u` is cyclic for `L₁`, equal trajectories on `[0, δ)`
  force `L₁ = L₂`.
* `exists_ne_traj_eq_of_krylov_ne_top` (finite dimension): if `u` is not cyclic for `L₁`, there is
  `L₂ ≠ L₁` with `e^{tL₂}u = e^{tL₁}u` for all `t`.
* `traj_identifies_iff_krylov_eq_top` (finite dimension): one-probe trajectory data on `[0, δ)`
  identify `L₁` among all bounded operators if and only if `u` is cyclic for `L₁`.

**Part B. Conditioning on short windows (rigorous upper bounds).**
* `norm_traj_sub_taylor_le`: `‖e^{tL}u − ∑_{k<m} t^k/k! L^k u‖ ≤ (|t|‖L‖)^m/m! · e^{|t|‖L‖} ‖u‖`.
* `norm_traj_sub_traj_le`: for every `m ∈ ℕ` and `‖L₁‖, ‖L₂‖ ≤ R`,
  `‖e^{tL₁}u − e^{tL₂}u‖ ≤ ∑_{k≤m} |t|^k/k! ‖(L₁^k − L₂^k)u‖ + |t|^{m+1} R^m/m! · e^{|t|R} ‖L₁ − L₂‖ ‖u‖`.
  In particular, if the `m + 1` Krylov moments `L₁^k u = L₂^k u`, `k ≤ m`, agree, the trajectories
  differ by `O(δ^{m+1}/m!)` relative to `‖L₁ − L₂‖` on the window `[0, δ]`
  (`norm_traj_sub_traj_le_of_pow_apply_eq`).
* `krylovDeriv`: the first variation `c_k(G) = ∑_{i<k} L^i G L^{k−1−i} u` of the moment `L^k u`
  in the direction `G`, defined by the recursion `c_0 = 0`, `c_{k+1} = L c_k + G L^k u`;
  `norm_pow_add_smul_apply_sub_le`: `‖(L + εG)^k u − L^k u − ε c_k(G)‖ ≤ C ε²` for `|ε| ≤ 1`.
* `norm_deriv_traj_le_of_krylovDeriv_eq_zero` (Jacobian column bound): if `c_k(G) = 0` for the
  `m + 1` indices `k ≤ m` and `d` is the derivative of `ε ↦ e^{t(L+εG)}u` at `ε = 0`, then
  `‖d‖ ≤ |t|^{m+1} R^m/m! · e^{|t|R} ‖G‖ ‖u‖` with `R = ‖L‖ + ‖G‖`.
* `exists_param_krylovDeriv_eq_zero`: for a linear parameterisation `Γ : P → End(E)` with
  `m · dim E < dim P` there is a nonzero parameter direction `v` with `c_k(Γ v) = 0` for all
  `k ≤ m` (the condition for `k = 0` is automatic, so only the `m` vector equations
  `c_1 = … = c_m = 0` are imposed). Combined with the previous item, the smallest singular value of
  the trajectory Jacobian on `[0, δ]` (sup norm in time) is at most
  `δ^{m+1} R^m/m! · e^{δR} ‖Γ v‖ ‖u‖ / ‖v‖`.

These are upper bounds on the smallest singular value (instability). No lower bound is proved
here. The numerical companion measures the actual exponents for the coefficient problem on `𝕋¹`.
-/

open Filter Topology Set NormedSpace
open scoped Nat

namespace ChernoffProductNotes.InverseChernoffOneProbe

section Trajectory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The trajectory `t ↦ e^{tL} u` of the probe `u`. -/
noncomputable def traj (L : E →L[ℝ] E) (u : E) (t : ℝ) : E := exp (t • L) u

lemma traj_zero (L : E →L[ℝ] E) (u : E) : traj L u 0 = u := by
  simp [traj, exp_zero]

lemma pow_succ_apply' (L : E →L[ℝ] E) (u : E) (k : ℕ) : (L ^ (k + 1)) u = L ((L ^ k) u) := by
  rw [pow_succ']; rfl

lemma hasDerivAt_traj (L : E →L[ℝ] E) (u : E) (t : ℝ) :
    HasDerivAt (traj L u) (traj L (L u) t) t := by
  have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) L t).clm_apply (hasDerivAt_const t u)
  change HasDerivAt (fun y : ℝ => exp (y • L) u) (exp (t • L) (L u)) t
  simpa using h

lemma continuous_traj (L : E →L[ℝ] E) (u : E) : Continuous (traj L u) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_traj L u t).continuousAt

/-- Equal trajectories on `(0, δ)` force equal Krylov moments `L₁^k u = L₂^k u`. -/
theorem pow_apply_eq_of_traj_eqOn {L₁ L₂ : E →L[ℝ] E} {u : E} {δ : ℝ} (hδ : 0 < δ)
    (h : EqOn (traj L₁ u) (traj L₂ u) (Ioo 0 δ)) (k : ℕ) : (L₁ ^ k) u = (L₂ ^ k) u := by
  have key : ∀ k : ℕ, EqOn (traj L₁ ((L₁ ^ k) u)) (traj L₂ ((L₂ ^ k) u)) (Ioo 0 δ) := by
    intro k
    induction k with
    | zero => simpa using h
    | succ k ih =>
      intro t ht
      have hev : traj L₁ ((L₁ ^ k) u) =ᶠ[𝓝 t] traj L₂ ((L₂ ^ k) u) :=
        Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) ih
      have d1 := hasDerivAt_traj L₁ ((L₁ ^ k) u) t
      have d2 := (hasDerivAt_traj L₂ ((L₂ ^ k) u) t).congr_of_eventuallyEq hev
      have := d1.unique d2
      rw [pow_succ_apply', pow_succ_apply']
      exact this
  have hl1 : Tendsto (traj L₁ ((L₁ ^ k) u)) (𝓝[>] 0) (𝓝 ((L₁ ^ k) u)) := by
    have := ((continuous_traj L₁ ((L₁ ^ k) u)).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [traj_zero] at this
  have hl2 : Tendsto (traj L₁ ((L₁ ^ k) u)) (𝓝[>] 0) (𝓝 ((L₂ ^ k) u)) := by
    have := ((continuous_traj L₂ ((L₂ ^ k) u)).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [traj_zero] at this
    refine this.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht using (key k ht).symm
  exact tendsto_nhds_unique hl1 hl2

lemma norm_pow_apply_le (L : E →L[ℝ] E) (u : E) (k : ℕ) : ‖(L ^ k) u‖ ≤ ‖L‖ ^ k * ‖u‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ_apply', pow_succ]
    calc ‖L ((L ^ k) u)‖ ≤ ‖L‖ * ‖(L ^ k) u‖ := L.le_opNorm _
      _ ≤ ‖L‖ * (‖L‖ ^ k * ‖u‖) := by gcongr
      _ = ‖L‖ ^ k * ‖L‖ * ‖u‖ := by ring

/-- The `k`-th term of the exponential series applied to `u`. -/
noncomputable def term (L : E →L[ℝ] E) (u : E) (t : ℝ) (k : ℕ) : E :=
  ((k ! : ℝ)⁻¹ * t ^ k) • (L ^ k) u

lemma norm_term_le (L : E →L[ℝ] E) (u : E) (t : ℝ) (k : ℕ) :
    ‖term L u t k‖ ≤ (|t| * ‖L‖) ^ k / k ! * ‖u‖ := by
  rw [term, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_pow, Nat.abs_cast]
  calc (k ! : ℝ)⁻¹ * |t| ^ k * ‖(L ^ k) u‖ ≤ (k ! : ℝ)⁻¹ * |t| ^ k * (‖L‖ ^ k * ‖u‖) := by
        gcongr; exact norm_pow_apply_le L u k
    _ = (|t| * ‖L‖) ^ k / k ! * ‖u‖ := by rw [mul_pow]; field_simp

lemma summable_term (L : E →L[ℝ] E) (u : E) (t : ℝ) : Summable (term L u t) :=
  Summable.of_norm_bounded ((Real.summable_pow_div_factorial (|t| * ‖L‖)).mul_right ‖u‖)
    (norm_term_le L u t)

/-- The exponential series of the trajectory. -/
theorem traj_eq_tsum (L : E →L[ℝ] E) (u : E) (t : ℝ) : traj L u t = ∑' k, term L u t k := by
  have hs := expSeries_summable' (𝕂 := ℝ) (t • L)
  rw [traj, congrFun (exp_eq_tsum ℝ) (t • L)]
  rw [← ContinuousLinearMap.apply_apply (𝕜 := ℝ) u, ContinuousLinearMap.map_tsum _ hs]
  congr 1
  ext k
  simp only [ContinuousLinearMap.apply_apply, term, smul_pow, smul_apply,
    smul_smul]

/-- Equal Krylov moments give equal trajectories for every real time. -/
theorem traj_eq_of_pow_apply_eq {L₁ L₂ : E →L[ℝ] E} {u : E} (h : ∀ k, (L₁ ^ k) u = (L₂ ^ k) u)
    (t : ℝ) : traj L₁ u t = traj L₂ u t := by
  simp only [traj_eq_tsum, term, h]

/-- **One-probe trajectory identity.** For `δ > 0`, `e^{tL₁}u = e^{tL₂}u` on `[0, δ)` if and
only if `L₁^k u = L₂^k u` for every `k`. -/
theorem traj_eqOn_Ico_iff_pow_apply_eq {L₁ L₂ : E →L[ℝ] E} {u : E} {δ : ℝ} (hδ : 0 < δ) :
    EqOn (traj L₁ u) (traj L₂ u) (Ico 0 δ) ↔ ∀ k, (L₁ ^ k) u = (L₂ ^ k) u :=
  ⟨fun h => pow_apply_eq_of_traj_eqOn hδ (h.mono Ioo_subset_Ico_self),
    fun h t _ => traj_eq_of_pow_apply_eq h t⟩

/-- The Krylov space `span {L^k u : k ∈ ℕ}` (algebraic span). -/
def krylov (L : E →L[ℝ] E) (u : E) : Submodule ℝ E :=
  Submodule.span ℝ (range fun k : ℕ => (L ^ k) u)

lemma pow_apply_mem_krylov (L : E →L[ℝ] E) (u : E) (k : ℕ) : (L ^ k) u ∈ krylov L u :=
  Submodule.subset_span ⟨k, rfl⟩

/-- Equal Krylov moments force `L₁ = L₂` on the Krylov space of `u`. -/
theorem eqOn_krylov_of_pow_apply_eq {L₁ L₂ : E →L[ℝ] E} {u : E}
    (h : ∀ k, (L₁ ^ k) u = (L₂ ^ k) u) {v : E} (hv : v ∈ krylov L₁ u) : L₁ v = L₂ v := by
  have hgen : EqOn (L₁ : E →ₗ[ℝ] E) (L₂ : E →ₗ[ℝ] E) (range fun k : ℕ => (L₁ ^ k) u) := by
    rintro _ ⟨k, rfl⟩
    change L₁ ((L₁ ^ k) u) = L₂ ((L₁ ^ k) u)
    rw [← pow_succ_apply', h (k + 1), pow_succ_apply', ← h k]
  exact LinearMap.eqOn_span' hgen hv

/-- **Cyclic probe.** If `u` is cyclic for `L₁`, equal trajectories on `[0, δ)` force
`L₁ = L₂`. -/
theorem eq_of_traj_eqOn_of_krylov_eq_top {L₁ L₂ : E →L[ℝ] E} {u : E} {δ : ℝ} (hδ : 0 < δ)
    (hcyc : krylov L₁ u = ⊤) (h : EqOn (traj L₁ u) (traj L₂ u) (Ico 0 δ)) : L₁ = L₂ := by
  have hk := (traj_eqOn_Ico_iff_pow_apply_eq hδ).1 h
  ext v
  exact eqOn_krylov_of_pow_apply_eq hk (hcyc ▸ Submodule.mem_top)

/-- **Necessity of cyclicity** (finite dimension). If `u` is not cyclic for `L₁`, there is a
bounded `L₂ ≠ L₁` (a rank-one perturbation vanishing on the Krylov space) with the same
trajectory for all real times. -/
theorem exists_ne_traj_eq_of_krylov_ne_top [FiniteDimensional ℝ E] {L₁ : E →L[ℝ] E} {u : E}
    (hcyc : krylov L₁ u ≠ ⊤) : ∃ L₂ : E →L[ℝ] E, L₂ ≠ L₁ ∧ ∀ t, traj L₂ u t = traj L₁ u t := by
  obtain ⟨ψ, hψ, hle⟩ := (krylov L₁ u).exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hcyc)
  obtain ⟨x, hx⟩ : ∃ x, ψ x ≠ 0 := by
    rw [← not_forall]
    exact fun hcon => hψ (LinearMap.ext hcon)
  let P : E →L[ℝ] E := LinearMap.toContinuousLinearMap (ψ.smulRight x)
  have hP : ∀ v, P v = ψ v • x := fun v => rfl
  refine ⟨L₁ + P, ?_, fun t => traj_eq_of_pow_apply_eq (fun k => ?_) t⟩
  · intro hEq
    have h1 : (L₁ + P) x = L₁ x := by rw [hEq]
    rw [add_apply, hP, add_eq_left] at h1
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    exact hx0 ((smul_eq_zero.1 h1).resolve_left hx)
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ_apply', pow_succ_apply', ih, add_apply, hP]
      have : ψ ((L₁ ^ k) u) = 0 := hle (pow_apply_mem_krylov L₁ u k)
      rw [this, zero_smul, add_zero]

/-- **One-probe identifiability** (finite dimension). Trajectory data `e^{tL}u`, `t ∈ [0, δ)`,
of a single probe identify `L₁` among all bounded operators if and only if `u` is cyclic for
`L₁`. -/
theorem traj_identifies_iff_krylov_eq_top [FiniteDimensional ℝ E] (L₁ : E →L[ℝ] E) (u : E)
    {δ : ℝ} (hδ : 0 < δ) :
    (∀ L₂ : E →L[ℝ] E, EqOn (traj L₁ u) (traj L₂ u) (Ico 0 δ) → L₂ = L₁) ↔
      krylov L₁ u = ⊤ := by
  constructor
  · intro H
    by_contra hcyc
    obtain ⟨L₂, hne, hL₂⟩ := exists_ne_traj_eq_of_krylov_ne_top hcyc
    exact hne (H L₂ fun t _ => (hL₂ t).symm)
  · intro hcyc L₂ h
    exact (eq_of_traj_eqOn_of_krylov_eq_top hδ hcyc h).symm


/-! ## Part B. Conditioning on short windows -/

lemma pow_div_factorial_add_le {x : ℝ} (hx : 0 ≤ x) (i m : ℕ) :
    x ^ (i + m) / (i + m)! ≤ x ^ m / m ! * (x ^ i / i !) := by
  have h : ((i ! * m ! : ℕ) : ℝ) ≤ ((i + m)! : ℕ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add i m)
  push_cast at h
  calc x ^ (i + m) / (i + m)! = x ^ i * x ^ m / (i + m)! := by rw [pow_add]
    _ ≤ x ^ i * x ^ m / (i ! * m !) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h
    _ = x ^ m / m ! * (x ^ i / i !) := by ring

lemma hasSum_pow_div_factorial (x : ℝ) : HasSum (fun n => x ^ n / n !) (Real.exp x) := by
  rw [congrFun Real.exp_eq_exp_ℝ x]
  exact expSeries_div_hasSum_exp x

lemma traj_sub_sum_eq_tsum (L : E →L[ℝ] E) (u : E) (t : ℝ) (m : ℕ) :
    traj L u t - ∑ k ∈ Finset.range m, term L u t k = ∑' k, term L u t (k + m) := by
  rw [traj_eq_tsum, ← (summable_term L u t).sum_add_tsum_nat_add m]
  abel

/-- **Taylor remainder of a trajectory.**
`‖e^{tL}u − ∑_{k<m} t^k/k! L^k u‖ ≤ (|t|‖L‖)^m/m! · e^{|t|‖L‖} ‖u‖`. -/
theorem norm_traj_sub_taylor_le (L : E →L[ℝ] E) (u : E) (t : ℝ) (m : ℕ) :
    ‖traj L u t - ∑ k ∈ Finset.range m, term L u t k‖ ≤
      (|t| * ‖L‖) ^ m / m ! * Real.exp (|t| * ‖L‖) * ‖u‖ := by
  rw [traj_sub_sum_eq_tsum]
  have hx : 0 ≤ |t| * ‖L‖ := by positivity
  refine tsum_of_norm_bounded
    (((hasSum_pow_div_factorial (|t| * ‖L‖)).mul_left ((|t| * ‖L‖) ^ m / m !)).mul_right ‖u‖)
    fun k => ?_
  refine (norm_term_le L u t (k + m)).trans ?_
  gcongr
  exact pow_div_factorial_add_le hx k m

lemma term_sub_term (L₁ L₂ : E →L[ℝ] E) (u : E) (t : ℝ) (k : ℕ) :
    term L₁ u t k - term L₂ u t k = ((k ! : ℝ)⁻¹ * t ^ k) • ((L₁ ^ k) u - (L₂ ^ k) u) := by
  rw [term, term, smul_sub]

/-- `‖L₁^{n+1}u − L₂^{n+1}u‖ ≤ (n+1) R^n ‖L₁ − L₂‖ ‖u‖` when `‖L₁‖, ‖L₂‖ ≤ R`. -/
lemma norm_pow_succ_apply_sub_le {L₁ L₂ : E →L[ℝ] E} {R : ℝ} (h₁ : ‖L₁‖ ≤ R) (h₂ : ‖L₂‖ ≤ R)
    (u : E) (n : ℕ) :
    ‖(L₁ ^ (n + 1)) u - (L₂ ^ (n + 1)) u‖ ≤ (n + 1) * R ^ n * ‖L₁ - L₂‖ * ‖u‖ := by
  have hR : 0 ≤ R := (norm_nonneg _).trans h₁
  induction n with
  | zero =>
    simp only [zero_add, pow_one, Nat.cast_zero, pow_zero, mul_one, one_mul]
    rw [← sub_apply]
    exact (L₁ - L₂).le_opNorm u
  | succ n ih =>
    rw [pow_succ_apply' L₁ u (n + 1), pow_succ_apply' L₂ u (n + 1)]
    have e : L₁ ((L₁ ^ (n + 1)) u) - L₂ ((L₂ ^ (n + 1)) u) =
        L₁ ((L₁ ^ (n + 1)) u - (L₂ ^ (n + 1)) u) + (L₁ - L₂) ((L₂ ^ (n + 1)) u) := by
      rw [map_sub, sub_apply]; abel
    rw [e]
    have h3 : ‖(L₂ ^ (n + 1)) u‖ ≤ R ^ (n + 1) * ‖u‖ :=
      (norm_pow_apply_le L₂ u _).trans (by gcongr)
    calc ‖L₁ ((L₁ ^ (n + 1)) u - (L₂ ^ (n + 1)) u) + (L₁ - L₂) ((L₂ ^ (n + 1)) u)‖
        ≤ ‖L₁‖ * ‖(L₁ ^ (n + 1)) u - (L₂ ^ (n + 1)) u‖ + ‖L₁ - L₂‖ * ‖(L₂ ^ (n + 1)) u‖ :=
          (norm_add_le _ _).trans (add_le_add (L₁.le_opNorm _) ((L₁ - L₂).le_opNorm _))
      _ ≤ R * ((n + 1) * R ^ n * ‖L₁ - L₂‖ * ‖u‖) + ‖L₁ - L₂‖ * (R ^ (n + 1) * ‖u‖) := by
          gcongr
      _ = ((n + 1 : ℕ) + 1 : ℝ) * R ^ (n + 1) * ‖L₁ - L₂‖ * ‖u‖ := by push_cast; ring

/-- **Two-trajectory estimate.** For `‖L₁‖, ‖L₂‖ ≤ R`:
`‖e^{tL₁}u − e^{tL₂}u‖ ≤ ∑_{k ≤ m} |t|^k/k! ‖L₁^k u − L₂^k u‖ + |t|^{m+1} R^m/m! · e^{|t|R} ‖L₁ − L₂‖ ‖u‖`. -/
theorem norm_traj_sub_traj_le {L₁ L₂ : E →L[ℝ] E} {R : ℝ} (h₁ : ‖L₁‖ ≤ R) (h₂ : ‖L₂‖ ≤ R)
    (u : E) (t : ℝ) (m : ℕ) :
    ‖traj L₁ u t - traj L₂ u t‖ ≤
      ∑ k ∈ Finset.range (m + 1), |t| ^ k / k ! * ‖(L₁ ^ k) u - (L₂ ^ k) u‖ +
        |t| ^ (m + 1) * R ^ m / m ! * Real.exp (|t| * R) * ‖L₁ - L₂‖ * ‖u‖ := by
  have hR : 0 ≤ R := (norm_nonneg _).trans h₁
  have hs := ((summable_term L₁ u t).sub (summable_term L₂ u t))
  have hsplit : traj L₁ u t - traj L₂ u t =
      ∑ k ∈ Finset.range (m + 1), (term L₁ u t k - term L₂ u t k) +
        ∑' k, (term L₁ u t (k + (m + 1)) - term L₂ u t (k + (m + 1))) := by
    rw [traj_eq_tsum, traj_eq_tsum, ← (summable_term L₁ u t).tsum_sub (summable_term L₂ u t),
      ← hs.sum_add_tsum_nat_add (m + 1)]
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [term_sub_term, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_pow, Nat.abs_cast]
    exact le_of_eq (by ring)
  · have hx : 0 ≤ |t| * R := by positivity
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

/-- If the Krylov moments agree for `k ≤ m`, the trajectories differ by
`|t|^{m+1} R^m/m! · e^{|t|R} ‖L₁ − L₂‖ ‖u‖`. -/
theorem norm_traj_sub_traj_le_of_pow_apply_eq {L₁ L₂ : E →L[ℝ] E} {R : ℝ} (h₁ : ‖L₁‖ ≤ R)
    (h₂ : ‖L₂‖ ≤ R) (u : E) (m : ℕ) (h : ∀ k < m + 1, (L₁ ^ k) u = (L₂ ^ k) u) (t : ℝ) :
    ‖traj L₁ u t - traj L₂ u t‖ ≤
      |t| ^ (m + 1) * R ^ m / m ! * Real.exp (|t| * R) * ‖L₁ - L₂‖ * ‖u‖ := by
  refine (norm_traj_sub_traj_le h₁ h₂ u t m).trans (le_of_eq ?_)
  rw [Finset.sum_eq_zero fun k hk => by rw [h k (Finset.mem_range.1 hk), sub_self, norm_zero,
    mul_zero], zero_add]

/-- First variation of the Krylov moment `L^k u` in the direction `G`:
`c_0 = 0`, `c_{k+1}(G) = L c_k(G) + G (L^k u)`, so `c_k(G) = ∑_{i<k} L^i G L^{k-1-i} u`. -/
noncomputable def krylovDeriv (L : E →L[ℝ] E) (u : E) : ℕ → (E →L[ℝ] E) →ₗ[ℝ] E
  | 0 => 0
  | k + 1 => (L : E →ₗ[ℝ] E).comp (krylovDeriv L u k) +
      ((ContinuousLinearMap.apply ℝ E ((L ^ k) u) : (E →L[ℝ] E) →L[ℝ] E) : (E →L[ℝ] E) →ₗ[ℝ] E)

@[simp] lemma krylovDeriv_zero (L : E →L[ℝ] E) (u : E) (G : E →L[ℝ] E) :
    krylovDeriv L u 0 G = 0 := rfl

lemma krylovDeriv_succ (L : E →L[ℝ] E) (u : E) (k : ℕ) (G : E →L[ℝ] E) :
    krylovDeriv L u (k + 1) G = L (krylovDeriv L u k G) + G ((L ^ k) u) := rfl

/-- The moment `(L + εG)^k u` is `L^k u + ε c_k(G) + O(ε²)`, uniformly for `|ε| ≤ 1`. -/
theorem norm_pow_add_smul_apply_sub_le (L G : E →L[ℝ] E) (u : E) (k : ℕ) :
    ∃ C : ℝ, ∀ ε : ℝ, |ε| ≤ 1 →
      ‖((L + ε • G) ^ k) u - (L ^ k) u - ε • krylovDeriv L u k G‖ ≤ C * ε ^ 2 := by
  induction k with
  | zero => exact ⟨0, fun ε _ => by simp⟩
  | succ k ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨‖L‖ * C + ‖G‖ * C + ‖G‖ * ‖krylovDeriv L u k G‖, fun ε hε => ?_⟩
    set P := ((L + ε • G) ^ k) u
    set Q := (L ^ k) u
    set c := krylovDeriv L u k G
    set r := P - Q - ε • c with hr
    have hP : P = r + Q + ε • c := by rw [hr]; abel
    have e : ((L + ε • G) ^ (k + 1)) u - (L ^ (k + 1)) u - ε • krylovDeriv L u (k + 1) G =
        L r + ε • G r + (ε ^ 2) • G c := by
      rw [pow_succ_apply', pow_succ_apply', krylovDeriv_succ, add_apply, smul_apply]
      change L P + ε • G P - L Q - ε • (L c + G Q) = _
      rw [hP]
      simp only [map_add, map_smul]
      module
    rw [e]
    have hCr := hC ε hε
    have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
    have hC0 : 0 ≤ C := by
      have := (norm_nonneg _).trans (hC 1 (by simp))
      simpa using this
    calc ‖L r + ε • G r + (ε ^ 2) • G c‖ ≤ ‖L r‖ + ‖ε • G r‖ + ‖(ε ^ 2) • G c‖ :=
          norm_add₃_le
      _ ≤ ‖L‖ * ‖r‖ + |ε| * (‖G‖ * ‖r‖) + ε ^ 2 * (‖G‖ * ‖c‖) := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hε2]
          gcongr
          · exact L.le_opNorm r
          · exact G.le_opNorm r
          · exact G.le_opNorm c
      _ ≤ ‖L‖ * (C * ε ^ 2) + 1 * (‖G‖ * (C * ε ^ 2)) + ε ^ 2 * (‖G‖ * ‖c‖) := by gcongr
      _ = (‖L‖ * C + ‖G‖ * C + ‖G‖ * ‖c‖) * ε ^ 2 := by ring

/-- A derivative at `0` is bounded by `B` if `‖f ε − f 0‖ ≤ A ε² + B |ε|` for `|ε| ≤ 1`. -/
lemma norm_deriv_le_of_bound {f : ℝ → E} {d : E} (hd : HasDerivAt f d 0) {A B : ℝ}
    (h : ∀ ε, |ε| ≤ 1 → ‖f ε - f 0‖ ≤ A * ε ^ 2 + B * |ε|) : ‖d‖ ≤ B := by
  have hs := (hasDerivAt_iff_tendsto_slope.1 hd).norm
  have hg : Tendsto (fun ε : ℝ => A * |ε| + B) (𝓝[≠] 0) (𝓝 B) := by
    have : Tendsto (fun ε : ℝ => A * |ε| + B) (𝓝 0) (𝓝 (A * |0| + B)) :=
      ((continuous_const.mul continuous_abs).add continuous_const).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hs hg ?_
  have hball : Ioo (-1 : ℝ) 1 ∈ 𝓝[≠] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
  filter_upwards [hball, self_mem_nhdsWithin] with ε hε hne
  have hne' : ε ≠ 0 := hne
  have hpos : 0 < |ε| := abs_pos.2 hne'
  rw [slope_def_module, sub_zero, norm_smul, Real.norm_eq_abs, abs_inv]
  have hb := h ε (abs_le.2 ⟨hε.1.le, hε.2.le⟩)
  calc |ε|⁻¹ * ‖f ε - f 0‖ ≤ |ε|⁻¹ * (A * ε ^ 2 + B * |ε|) := by gcongr
    _ = A * |ε| + B := by
        rw [← sq_abs ε]; field_simp

/-- **Jacobian column bound.** If the first variations of the Krylov moments vanish,
`c_k(G) = 0` for `k ≤ m`, the derivative `d` of `ε ↦ e^{t(L+εG)}u` at `ε = 0` satisfies
`‖d‖ ≤ |t|^{m+1} R^m/m! · e^{|t|R} ‖G‖ ‖u‖` with `R = ‖L‖ + ‖G‖`. -/
theorem norm_deriv_traj_le_of_krylovDeriv_eq_zero (L G : E →L[ℝ] E) (u : E) (m : ℕ)
    (hc : ∀ k < m + 1, krylovDeriv L u k G = 0) (t : ℝ) {d : E}
    (hd : HasDerivAt (fun ε : ℝ => traj (L + ε • G) u t) d 0) :
    ‖d‖ ≤ |t| ^ (m + 1) * (‖L‖ + ‖G‖) ^ m / m ! * Real.exp (|t| * (‖L‖ + ‖G‖)) * ‖G‖ * ‖u‖ := by
  choose C hC using fun k => norm_pow_add_smul_apply_sub_le L G u k
  set R := ‖L‖ + ‖G‖
  set B := |t| ^ (m + 1) * R ^ m / m ! * Real.exp (|t| * R) * ‖G‖ * ‖u‖
  refine norm_deriv_le_of_bound hd (A := ∑ k ∈ Finset.range (m + 1), |t| ^ k / k ! * C k)
    (fun ε hε => ?_)
  simp only [zero_smul, add_zero]
  have h₁ : ‖L + ε • G‖ ≤ R := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have := mul_le_mul_of_nonneg_right hε (norm_nonneg G)
    linarith
  have h₂ : ‖L‖ ≤ R := by simp only [R]; linarith [norm_nonneg G]
  refine (norm_traj_sub_traj_le h₁ h₂ u t m).trans ?_
  have hsub : L + ε • G - L = ε • G := by abel
  rw [hsub, norm_smul, Real.norm_eq_abs, Finset.sum_mul]
  have hmom : ∀ k ∈ Finset.range (m + 1),
      |t| ^ k / k ! * ‖((L + ε • G) ^ k) u - (L ^ k) u‖ ≤ |t| ^ k / k ! * C k * ε ^ 2 := by
    intro k hk
    have := hC k ε hε
    rw [hc k (Finset.mem_range.1 hk), smul_zero, sub_zero] at this
    rw [mul_assoc]; gcongr
  have := Finset.sum_le_sum hmom
  have hB : |t| ^ (m + 1) * R ^ m / m ! * Real.exp (|t| * R) * (|ε| * ‖G‖) * ‖u‖ = B * |ε| := by
    simp only [B]; ring
  linarith

/-- **Dimension count.** For a linear parameterisation `Γ : P → End(E)` with
`m · dim E < dim P` there is a nonzero direction `v` with `c_k(Γ v) = 0` for all `k ≤ m`. -/
theorem exists_param_krylovDeriv_eq_zero [FiniteDimensional ℝ E] {P : Type*} [AddCommGroup P]
    [Module ℝ P] [FiniteDimensional ℝ P] (L : E →L[ℝ] E) (u : E)
    (Γ : P →ₗ[ℝ] (E →L[ℝ] E)) (m : ℕ) (hdim : m * Module.finrank ℝ E < Module.finrank ℝ P) :
    ∃ v : P, v ≠ 0 ∧ ∀ k < m + 1, krylovDeriv L u k (Γ v) = 0 := by
  let Φ : P →ₗ[ℝ] (Fin m → E) := LinearMap.pi fun i => (krylovDeriv L u (i.1 + 1)).comp Γ
  have hrank : Module.finrank ℝ (Fin m → E) < Module.finrank ℝ P := by
    rwa [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt hrank)
  refine ⟨v, hv0, fun k hk => ?_⟩
  cases k with
  | zero => rfl
  | succ j =>
    have : Φ v ⟨j, by omega⟩ = 0 := by rw [LinearMap.mem_ker.1 hv]; rfl
    simpa [Φ] using this

/-- **Smallest singular value of the one-probe trajectory Jacobian.** Under the dimension count
`m · dim E < dim P`, some nonzero parameter direction `v` has trajectory sensitivity at most
`|t|^{m+1} R^m/m! · e^{|t|R} ‖Γ v‖ ‖u‖` for every time `t`, `R = ‖L‖ + ‖Γ v‖`. -/
theorem exists_param_norm_deriv_traj_le [FiniteDimensional ℝ E] {P : Type*} [AddCommGroup P]
    [Module ℝ P] [FiniteDimensional ℝ P] (L : E →L[ℝ] E) (u : E)
    (Γ : P →ₗ[ℝ] (E →L[ℝ] E)) (m : ℕ) (hdim : m * Module.finrank ℝ E < Module.finrank ℝ P) :
    ∃ v : P, v ≠ 0 ∧ ∀ (t : ℝ) (d : E),
      HasDerivAt (fun ε : ℝ => traj (L + ε • Γ v) u t) d 0 →
        ‖d‖ ≤ |t| ^ (m + 1) * (‖L‖ + ‖Γ v‖) ^ m / m ! *
          Real.exp (|t| * (‖L‖ + ‖Γ v‖)) * ‖Γ v‖ * ‖u‖ := by
  obtain ⟨v, hv0, hv⟩ := exists_param_krylovDeriv_eq_zero L u Γ m hdim
  exact ⟨v, hv0, fun t d hd => norm_deriv_traj_le_of_krylovDeriv_eq_zero L (Γ v) u m hv t hd⟩

end Trajectory

end ChernoffProductNotes.InverseChernoffOneProbe
