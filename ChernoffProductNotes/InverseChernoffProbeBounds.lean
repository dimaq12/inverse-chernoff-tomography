import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

/-!
# First-order probe numbers: radial projection and explicit torus families

For probes `f_1, …, f_K` on a `d`-dimensional manifold put `F = (f_1, …, f_K)`. A first-order
operator `L u = c u + ∑ b_i ∂_i u` is determined at `x` by the values `L f_m (x)` exactly when
the `1`-jets of the probes span the `(d+1)`-dimensional jet space, i.e. when the vectors
`F(x), ∂_1 F(x), …, ∂_d F(x)` of `ℝ^K` are linearly independent.

**1. Radial projection.** `linearIndependent_cons_iff_proj`: for `F ≠ 0`,
`F, D_1, …, D_n` are independent iff the projections `D_i − (⟪D_i, F⟫/⟪F, F⟫) F` onto `F^⊥`
are independent. `hasDerivAt_normalize`: the derivative of `γ/‖γ‖` is
`‖γ‖⁻¹ (γ' − (⟪γ', γ⟫/⟪γ, γ⟫) γ)`. `jet_frame_iff_normalized_partials`: hence the `1`-jets of
the probes span at `x` iff the partial derivatives at `x` of the radial projection `F/‖F‖`
(a map into the unit sphere of `ℝ^K`) are linearly independent. For `K = d + 1` this says that
`F/‖F‖` is a local diffeomorphism into `S^d`; the topological consequences (a closed manifold
with `K = d + 1` probes is a sphere; `P₁(𝕋²) = 4`) use covering space theory and are not
formalised here.
`linearIndependent_cons_of_orthogonal`: if `F ≠ 0` is orthogonal to independent `D_i`, then
`F, D_1, …, D_n` are independent (the coordinate functions on the round sphere).

**2. Explicit tori.** `torus_two_first_order_unique`: the four probes `1`,
`(2 + cos b) cos a`, `(2 + cos b) sin a`, `sin b` (constant and the standard embedding of `𝕋²`
in `ℝ³`) determine a first-order operator on `𝕋²` at every point.
`torus_three_first_order_unique`: the five probes `1`, `(4 + (2 + cos z) cos y) cos x`,
`(4 + (2 + cos z) cos y) sin x`, `(2 + cos z) sin y`, `sin z` do the same on `𝕋³`.
-/

open Function Real

namespace ChernoffProductNotes.InverseChernoffProbeBounds

/-! ## 1. Radial projection and independence of first-order jets -/

section Projection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- The component of `D` orthogonal to `F`: `D − (⟪D, F⟫/⟪F, F⟫) F`. -/
noncomputable def proj (F D : E) : E := D - (⟪D, F⟫ / ⟪F, F⟫) • F

lemma inner_self_ne_zero' {F : E} (hF : F ≠ 0) : ⟪F, F⟫ ≠ 0 := by
  rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hF)

theorem inner_proj_left (F D : E) (hF : F ≠ 0) : ⟪proj F D, F⟫ = 0 := by
  have h := inner_self_ne_zero' hF
  simp only [proj, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
  field_simp
  ring

lemma sum_smul_eq_proj {n : ℕ} (F : E) (D : Fin n → E) (g : Fin n → ℝ) :
    ∑ j, g j • D j = ∑ j, g j • proj F (D j) + (∑ j, g j * (⟪D j, F⟫ / ⟪F, F⟫)) • F := by
  rw [Finset.sum_smul, ← sub_eq_iff_eq_add, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [proj, smul_sub, smul_smul]

/-- **Independence of first-order jets via the radial projection.** For `F ≠ 0`, the family
`F, D_1, …, D_n` is linearly independent iff the projections of the `D_i` onto `F^⊥` are. -/
theorem linearIndependent_cons_iff_proj {n : ℕ} (F : E) (hF : F ≠ 0) (D : Fin n → E) :
    LinearIndependent ℝ (Fin.cons F D : Fin (n + 1) → E) ↔
      LinearIndependent ℝ fun i => proj F (D i) := by
  have hFF := inner_self_ne_zero' hF
  set lam : Fin n → ℝ := fun i => ⟪D i, F⟫ / ⟪F, F⟫
  rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
  constructor
  · intro H g hg i
    -- use the coefficient `-(∑ g_j λ_j)` on `F`
    have := H (Fin.cons (-(∑ j, g j * lam j)) g) ?_ i.succ
    · simpa using this
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have e : ∑ j, g j • D j = ∑ j, g j • proj F (D j) + (∑ j, g j * lam j) • F :=
      sum_smul_eq_proj F D g
    rw [e, hg, zero_add, neg_smul, neg_add_cancel]
  · intro H g hg
    -- split the relation into its `F`-component and its `F^⊥`-component
    have e : ∑ j, g j.succ • D j =
        ∑ j, g j.succ • proj F (D j) + (∑ j, g j.succ * lam j) • F :=
      sum_smul_eq_proj F D fun j => g j.succ
    rw [Fin.sum_univ_succ] at hg
    simp only [Fin.cons_zero, Fin.cons_succ] at hg
    rw [e] at hg
    have horth : ⟪∑ j, g j.succ • proj F (D j), F⟫ = 0 := by
      rw [sum_inner]
      exact Finset.sum_eq_zero fun j _ => by rw [inner_smul_left, inner_proj_left F _ hF]; simp
    have hc : g 0 + ∑ j, g j.succ * lam j = 0 := by
      have := congrArg (fun v => ⟪v, F⟫) hg
      simp only [inner_add_left, inner_smul_left, horth, inner_zero_left,
        RCLike.conj_to_real] at this
      have h2 : (g 0 + ∑ j, g j.succ * lam j) * ⟪F, F⟫ = 0 := by linarith
      exact (mul_eq_zero.1 h2).resolve_right hFF
    have hP : ∑ j, g j.succ • proj F (D j) = 0 := by
      have : g 0 • F + ((∑ j, g j.succ * lam j) • F + ∑ j, g j.succ • proj F (D j)) = 0 := by
        rw [← hg]; abel
      rwa [← add_assoc, ← add_smul, hc, zero_smul, zero_add] at this
    have hs := H (fun j => g j.succ) hP
    intro i
    refine Fin.cases ?_ (fun j => hs j) i
    have : ∑ j, g j.succ * lam j = 0 := Finset.sum_eq_zero fun j _ => by rw [hs j, zero_mul]
    linarith

/-- If `F ≠ 0` is orthogonal to the independent vectors `D_i`, then `F, D_1, …, D_n` are
independent. Applied to the coordinate functions restricted to the unit sphere `S^d ⊂ ℝ^{d+1}`
(where `F(x) = x` and the partial derivatives are tangent), this gives `d + 1` probes whose
`1`-jets span at every point. -/
theorem linearIndependent_cons_of_orthogonal {n : ℕ} (F : E) (hF : F ≠ 0) (D : Fin n → E)
    (horth : ∀ i, ⟪D i, F⟫ = 0) (hD : LinearIndependent ℝ D) :
    LinearIndependent ℝ (Fin.cons F D : Fin (n + 1) → E) := by
  rw [linearIndependent_cons_iff_proj F hF]
  have : (fun i => proj F (D i)) = D := funext fun i => by simp [proj, horth i]
  rwa [this]

/-- Derivative of the radial projection of a curve: `(γ/‖γ‖)' = ‖γ‖⁻¹ (γ' − (⟪γ', γ⟫/⟪γ, γ⟫) γ)`. -/
theorem hasDerivAt_normalize {γ : ℝ → E} {γ' : E} {t : ℝ} (hγ : HasDerivAt γ γ' t)
    (h0 : γ t ≠ 0) :
    HasDerivAt (fun s => ‖γ s‖⁻¹ • γ s) (‖γ t‖⁻¹ • proj (γ t) γ') t := by
  have hn : 0 < ‖γ t‖ := norm_pos_iff.2 h0
  have hsq : HasDerivAt (fun s => ‖γ s‖ ^ 2) (2 * ⟪γ t, γ'⟫) t := hγ.norm_sq
  have hsqrt : HasDerivAt (fun s => Real.sqrt (‖γ s‖ ^ 2))
      (2 * ⟪γ t, γ'⟫ / (2 * Real.sqrt (‖γ t‖ ^ 2))) t :=
    hsq.sqrt (by positivity)
  have hnorm : HasDerivAt (fun s => ‖γ s‖) (⟪γ t, γ'⟫ / ‖γ t‖) t := by
    have e : (fun s => Real.sqrt (‖γ s‖ ^ 2)) = fun s => ‖γ s‖ :=
      funext fun s => Real.sqrt_sq (norm_nonneg _)
    rw [e, Real.sqrt_sq (norm_nonneg _)] at hsqrt
    convert hsqrt using 1
    field_simp
  have hinv := hnorm.inv hn.ne'
  have hprod := hinv.smul hγ
  convert hprod using 1
  have hFF : ⟪γ t, γ t⟫ = ‖γ t‖ ^ 2 := real_inner_self_eq_norm_sq _
  simp only [Pi.inv_apply, proj, smul_sub, smul_smul, hFF, real_inner_comm γ' (γ t)]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  field_simp

/-- **First-order jet frames versus the radial projection.** Let `F : ℝ^d → E` have partial
derivatives `D i` at `x` (as derivatives along coordinate lines) and `F x ≠ 0`. Then the radial
projection `G = F/‖F‖` has partial derivatives `‖F x‖⁻¹ • proj (F x) (D i)` at `x`, and the
family `F x, D 1, …, D d` is linearly independent iff these partial derivatives of `G` are.
For `E = ℝ^{d+1}` the latter says that `G : ℝ^d → S^d` has invertible differential at `x`. -/
theorem jet_frame_iff_normalized_partials {d : ℕ} (F : (Fin d → ℝ) → E) (x : Fin d → ℝ)
    (D : Fin d → E) (hD : ∀ i, HasDerivAt (fun s => F (update x i s)) (D i) (x i))
    (h0 : F x ≠ 0) :
    (∀ i, HasDerivAt (fun s => ‖F (update x i s)‖⁻¹ • F (update x i s))
        (‖F x‖⁻¹ • proj (F x) (D i)) (x i)) ∧
      (LinearIndependent ℝ (Fin.cons (F x) D : Fin (d + 1) → E) ↔
        LinearIndependent ℝ fun i => ‖F x‖⁻¹ • proj (F x) (D i)) := by
  refine ⟨fun i => ?_, ?_⟩
  · have h0' : F (update x i (x i)) ≠ 0 := by rwa [update_eq_self]
    have := hasDerivAt_normalize (hD i) h0'
    rwa [update_eq_self] at this
  · rw [linearIndependent_cons_iff_proj _ h0]
    have hc : ‖F x‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 h0)
    exact (LinearIndependent.units_smul_iff (fun i => proj (F x) (D i))
      (fun _ => Units.mk0 _ hc)).symm
end Projection

/-! ## 2. Explicit first-order frames on `𝕋²` and `𝕋³` -/

section TorusTwo

/-- `∂_a u`. -/
noncomputable def pa (u : ℝ → ℝ → ℝ) (a b : ℝ) : ℝ := deriv (fun t => u t b) a

/-- `∂_b u`. -/
noncomputable def pb (u : ℝ → ℝ → ℝ) (a b : ℝ) : ℝ := deriv (fun t => u a t) b

/-- The first-order operator `c u + b₁ ∂_a u + b₂ ∂_b u` with coefficients `θ = (c, b₁, b₂)`. -/
noncomputable def op1 (θ : Fin 3 → ℝ) (u : ℝ → ℝ → ℝ) (a b : ℝ) : ℝ :=
  θ 0 * u a b + θ 1 * pa u a b + θ 2 * pb u a b

/-- Four probes on `𝕋²`: the constant and the standard embedding of the torus in `ℝ³`. -/
noncomputable def torus2Probe : Fin 4 → ℝ → ℝ → ℝ :=
  ![fun _ _ => 1, fun a b => (2 + cos b) * cos a, fun a b => (2 + cos b) * sin a,
    fun _ b => sin b]

theorem torus2Probe_periodic (m : Fin 4) (a b : ℝ) :
    torus2Probe m (a + 2 * π) b = torus2Probe m a b ∧
      torus2Probe m a (b + 2 * π) = torus2Probe m a b := by
  fin_cases m <;> simp [torus2Probe]

lemma pa_torus2 (a b : ℝ) :
    pa (torus2Probe 0) a b = 0 ∧ pa (torus2Probe 1) a b = -((2 + cos b) * sin a) ∧
      pa (torus2Probe 2) a b = (2 + cos b) * cos a ∧ pa (torus2Probe 3) a b = 0 := by
  refine ⟨by simp [pa, torus2Probe], ?_, ?_, by simp [pa, torus2Probe]⟩
  · show deriv (fun t => (2 + cos b) * cos t) a = _
    rw [((hasDerivAt_cos a).const_mul (2 + cos b)).deriv]; ring
  · show deriv (fun t => (2 + cos b) * sin t) a = _
    rw [((hasDerivAt_sin a).const_mul (2 + cos b)).deriv]

lemma pb_torus2 (a b : ℝ) :
    pb (torus2Probe 0) a b = 0 ∧ pb (torus2Probe 1) a b = -(sin b * cos a) ∧
      pb (torus2Probe 2) a b = -(sin b * sin a) ∧ pb (torus2Probe 3) a b = cos b := by
  refine ⟨by simp [pb, torus2Probe], ?_, ?_, ?_⟩
  · show deriv (fun t => (2 + cos t) * cos a) b = _
    rw [(((hasDerivAt_cos b).const_add 2).mul_const (cos a)).deriv]; ring
  · show deriv (fun t => (2 + cos t) * sin a) b = _
    rw [(((hasDerivAt_cos b).const_add 2).mul_const (sin a)).deriv]; ring
  · show deriv (fun t => sin t) b = _
    exact (hasDerivAt_sin b).deriv

/-- **Four probes determine a first-order operator on `𝕋²` pointwise.** If
`c f + b₁ ∂_a f + b₂ ∂_b f = 0` at `(a, b)` for the four torus probes, then `c = b₁ = b₂ = 0`. -/
theorem torus2_jets_independent (a b : ℝ) (θ : Fin 3 → ℝ)
    (h : ∀ m, op1 θ (torus2Probe m) a b = 0) : θ = 0 := by
  obtain ⟨a0, a1, a2, a3⟩ := pa_torus2 a b
  obtain ⟨b0, b1, b2, b3⟩ := pb_torus2 a b
  have e0 := h 0; have e1 := h 1; have e2 := h 2; have e3 := h 3
  simp only [op1, a0, a1, a2, a3, b0, b1, b2, b3] at e0 e1 e2 e3
  simp only [torus2Probe, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three] at e0 e1 e2 e3
  have hc : θ 0 = 0 := by linarith
  rw [hc] at e1 e2 e3
  have hr : 0 < 2 + cos b := by linarith [neg_one_le_cos b]
  have hpa := sin_sq_add_cos_sq a
  have hpb := sin_sq_add_cos_sq b
  have h1 : θ 1 * (2 + cos b) = 0 := by
    linear_combination (-sin a) * e1 + cos a * e2 - (θ 1 * (2 + cos b)) * hpa
  have hθ1 : θ 1 = 0 := (mul_eq_zero.1 h1).resolve_right hr.ne'
  have h2 : θ 2 * sin b = 0 := by
    rw [hθ1] at e1 e2
    linear_combination (-cos a) * e1 - sin a * e2 - (θ 2 * sin b) * hpa
  have hθ2 : θ 2 = 0 := by
    have : θ 2 * θ 2 = 0 := by
      linear_combination θ 2 * sin b * h2 + θ 2 * cos b * e3 - θ 2 * θ 2 * hpb
    exact mul_self_eq_zero.1 this
  funext i; fin_cases i <;> simp [hc, hθ1, hθ2]

/-- **Global identification on `𝕋²` with four first-order probes.** -/
theorem torus_two_first_order_unique (θ₁ θ₂ : ℝ → ℝ → Fin 3 → ℝ)
    (h : ∀ m a b, op1 (θ₁ a b) (torus2Probe m) a b = op1 (θ₂ a b) (torus2Probe m) a b) :
    θ₁ = θ₂ := by
  funext a b
  have := torus2_jets_independent a b (θ₁ a b - θ₂ a b) fun m => by
    have hm := h m a b
    simp only [op1, Pi.sub_apply] at hm ⊢
    linarith
  exact sub_eq_zero.1 this

end TorusTwo

section TorusThree

/-- `∂_x u` for `u : ℝ → ℝ → ℝ → ℝ`. -/
noncomputable def px (u : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ := deriv (fun t => u t y z) x

/-- `∂_y u`. -/
noncomputable def py (u : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ := deriv (fun t => u x t z) y

/-- `∂_z u`. -/
noncomputable def pz (u : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ := deriv (fun t => u x y t) z

/-- `c u + b₁ ∂_x u + b₂ ∂_y u + b₃ ∂_z u` with `θ = (c, b₁, b₂, b₃)`. -/
noncomputable def op1' (θ : Fin 4 → ℝ) (u : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ :=
  θ 0 * u x y z + θ 1 * px u x y z + θ 2 * py u x y z + θ 3 * pz u x y z

/-- Five probes on `𝕋³`: the constant and an iterated-torus embedding of `𝕋³` in `ℝ⁴`. -/
noncomputable def torus3Probe : Fin 5 → ℝ → ℝ → ℝ → ℝ :=
  ![fun _ _ _ => 1, fun x y z => (4 + (2 + cos z) * cos y) * cos x,
    fun x y z => (4 + (2 + cos z) * cos y) * sin x, fun _ y z => (2 + cos z) * sin y,
    fun _ _ z => sin z]

theorem torus3Probe_periodic (m : Fin 5) (x y z : ℝ) :
    torus3Probe m (x + 2 * π) y z = torus3Probe m x y z ∧
      torus3Probe m x (y + 2 * π) z = torus3Probe m x y z ∧
      torus3Probe m x y (z + 2 * π) = torus3Probe m x y z := by
  fin_cases m <;> simp [torus3Probe]

/-- The first-order jets `(u, ∂_x u, ∂_y u, ∂_z u)` of the five probes. -/
lemma jets_torus3 (x y z : ℝ) :
    (px (torus3Probe 0) x y z = 0 ∧ py (torus3Probe 0) x y z = 0 ∧ pz (torus3Probe 0) x y z = 0) ∧
    (px (torus3Probe 1) x y z = -((4 + (2 + cos z) * cos y) * sin x) ∧
      py (torus3Probe 1) x y z = -((2 + cos z) * sin y * cos x) ∧
      pz (torus3Probe 1) x y z = -(sin z * cos y * cos x)) ∧
    (px (torus3Probe 2) x y z = (4 + (2 + cos z) * cos y) * cos x ∧
      py (torus3Probe 2) x y z = -((2 + cos z) * sin y * sin x) ∧
      pz (torus3Probe 2) x y z = -(sin z * cos y * sin x)) ∧
    (px (torus3Probe 3) x y z = 0 ∧ py (torus3Probe 3) x y z = (2 + cos z) * cos y ∧
      pz (torus3Probe 3) x y z = -(sin z * sin y)) ∧
    (px (torus3Probe 4) x y z = 0 ∧ py (torus3Probe 4) x y z = 0 ∧
      pz (torus3Probe 4) x y z = cos z) := by
  refine ⟨⟨by simp [px, torus3Probe], by simp [py, torus3Probe], by simp [pz, torus3Probe]⟩,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨by simp [px, torus3Probe], ?_, ?_⟩,
    ⟨by simp [px, torus3Probe], by simp [py, torus3Probe], ?_⟩⟩
  · show deriv (fun t => (4 + (2 + cos z) * cos y) * cos t) x = _
    rw [((hasDerivAt_cos x).const_mul _).deriv]; ring
  · show deriv (fun t => (4 + (2 + cos z) * cos t) * cos x) y = _
    rw [((((hasDerivAt_cos y).const_mul (2 + cos z)).const_add 4).mul_const (cos x)).deriv]; ring
  · show deriv (fun t => (4 + (2 + cos t) * cos y) * cos x) z = _
    rw [(((((hasDerivAt_cos z).const_add 2).mul_const (cos y)).const_add 4).mul_const
      (cos x)).deriv]; ring
  · show deriv (fun t => (4 + (2 + cos z) * cos y) * sin t) x = _
    rw [((hasDerivAt_sin x).const_mul _).deriv]
  · show deriv (fun t => (4 + (2 + cos z) * cos t) * sin x) y = _
    rw [((((hasDerivAt_cos y).const_mul (2 + cos z)).const_add 4).mul_const (sin x)).deriv]; ring
  · show deriv (fun t => (4 + (2 + cos t) * cos y) * sin x) z = _
    rw [(((((hasDerivAt_cos z).const_add 2).mul_const (cos y)).const_add 4).mul_const
      (sin x)).deriv]; ring
  · show deriv (fun t => (2 + cos z) * sin t) y = _
    rw [((hasDerivAt_sin y).const_mul (2 + cos z)).deriv]
  · show deriv (fun t => (2 + cos t) * sin y) z = _
    rw [(((hasDerivAt_cos z).const_add 2).mul_const (sin y)).deriv]; ring
  · show deriv (fun t => sin t) z = _
    exact (hasDerivAt_sin z).deriv

/-- **Five probes determine a first-order operator on `𝕋³` pointwise.** -/
theorem torus3_jets_independent (x y z : ℝ) (θ : Fin 4 → ℝ)
    (h : ∀ m, op1' θ (torus3Probe m) x y z = 0) : θ = 0 := by
  obtain ⟨⟨a0, b0, c0⟩, ⟨a1, b1, c1⟩, ⟨a2, b2, c2⟩, ⟨a3, b3, c3⟩, ⟨a4, b4, c4⟩⟩ :=
    jets_torus3 x y z
  have e0 := h 0; have e1 := h 1; have e2 := h 2; have e3 := h 3; have e4 := h 4
  simp only [op1', a0, b0, c0, a1, b1, c1, a2, b2, c2, a3, b3, c3, a4, b4, c4] at e0 e1 e2 e3 e4
  simp only [torus3Probe, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, Matrix.cons_val_four]
    at e0 e1 e2 e3 e4
  have hc : θ 0 = 0 := by linarith
  rw [hc] at e1 e2 e3 e4
  have hρ : 1 ≤ 2 + cos z := by linarith [neg_one_le_cos z]
  have hρ3 : 2 + cos z ≤ 3 := by linarith [cos_le_one z]
  have hR : 0 < 4 + (2 + cos z) * cos y := by
    nlinarith [neg_one_le_cos y, cos_le_one y]
  have hx := sin_sq_add_cos_sq x
  have hy := sin_sq_add_cos_sq y
  have hz := sin_sq_add_cos_sq z
  have h1 : θ 1 * (4 + (2 + cos z) * cos y) = 0 := by
    linear_combination (-sin x) * e1 + cos x * e2 - (θ 1 * (4 + (2 + cos z) * cos y)) * hx
  have hθ1 : θ 1 = 0 := (mul_eq_zero.1 h1).resolve_right hR.ne'
  rw [hθ1] at e1 e2
  have hS : θ 2 * (2 + cos z) * sin y + θ 3 * sin z * cos y = 0 := by
    linear_combination (-cos x) * e1 - sin x * e2 -
      (θ 2 * (2 + cos z) * sin y + θ 3 * sin z * cos y) * hx
  have h2 : θ 2 * (2 + cos z) = 0 := by
    linear_combination sin y * hS + cos y * e3 - θ 2 * (2 + cos z) * hy
  have hθ2 : θ 2 = 0 := (mul_eq_zero.1 h2).resolve_right (by linarith)
  rw [hθ2] at hS e3
  have h3 : θ 3 * sin z = 0 := by
    linear_combination cos y * hS - sin y * e3 - θ 3 * sin z * hy
  have hθ3 : θ 3 = 0 := by
    have : θ 3 * θ 3 = 0 := by
      linear_combination θ 3 * sin z * h3 + θ 3 * cos z * e4 - θ 3 * θ 3 * hz
    exact mul_self_eq_zero.1 this
  funext i; fin_cases i <;> simp [hc, hθ1, hθ2, hθ3]

/-- **Global identification on `𝕋³` with five first-order probes.** -/
theorem torus_three_first_order_unique (θ₁ θ₂ : ℝ → ℝ → ℝ → Fin 4 → ℝ)
    (h : ∀ m x y z, op1' (θ₁ x y z) (torus3Probe m) x y z = op1' (θ₂ x y z) (torus3Probe m) x y z) :
    θ₁ = θ₂ := by
  funext x y z
  have := torus3_jets_independent x y z (θ₁ x y z - θ₂ x y z) fun m => by
    have hm := h m x y z
    simp only [op1', Pi.sub_apply] at hm ⊢
    linarith
  exact sub_eq_zero.1 this

end TorusThree

end ChernoffProductNotes.InverseChernoffProbeBounds
