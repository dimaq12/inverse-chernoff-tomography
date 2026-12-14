import Mathlib
import ChernoffProductNotes.InverseChernoffMultiDim

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option maxHeartbeats 4000000

/-!
# Six periodic probes on the two-torus

On `𝕋² = (ℝ / 2πℤ)²` a second-order operator
`L u = a₁₁ ∂₁²u + a₁₂ ∂₁∂₂u + a₂₂ ∂₂²u + b₁ ∂₁u + b₂ ∂₂u + c u` has six coefficients, so at least
six probes are needed (`probe_count_sharp` in `ChernoffProductNotes.InverseChernoffMultiDim`).
That module shows that seven trigonometric probes suffice and that the five probes
`1, cos x₁, sin x₁, cos x₂, sin x₂` together with any sixth periodic probe fail somewhere.

This module shows that six periodic probes suffice. With `x = x₁`, `y = x₂` the probes are
* `u₀ = 1`,
* `u₁ = cos x (1 + sin y) − sin x`, `u₂ = sin x (1 + sin y) + cos x`,
* `u₃ = −cos 2x (2 + sin y) − sin 2x (1 + cos y + sin y)`,
* `u₄ = −sin 2x (2 + sin y) + cos 2x (1 + cos y + sin y)`,
* `u₅ = cos y − 3 sin y`.

Up to the constant probe, `(u₁, …, u₅) = R(x) v(y)` with `R(x) = diag(rot x, rot 2x, 1)`; this is the
free map `𝕋² → ℝ⁵` of R. De Leo (arXiv:2605.24610, Sec. 2.1). The `6 × 6` jet matrix of
`u₀, …, u₅` has determinant `6 + 2 cos 2y + sin 2y = 4 + 4 cos² y + 2 sin y cos y ≥ 3` at every
point. The Lean proof does not expand the determinant: `frame_alg` multiplies each unknown by this
quantity and writes the product as an explicit combination of the six jet equations
(adjugate certificate computed offline, checked here by `linear_combination`).

Main results.
* `probe_periodic`: each probe is `2π`-periodic in each variable.
* `jet_probe_injective`: at every `x ∈ ℝ²`, a coefficient vector orthogonal to the six jets
  vanishes (the jet matrix is invertible everywhere).
* `coeff_eq_of_six_probes`, `coeff_unique_of_six_probes`: the action of `L` on the six probes
  determines all coefficients, pointwise and globally.
* `torus_two_probe_number`: six periodic probes suffice and fewer than six never do, so the
  minimal number of probes on `𝕋²` is `6`.
-/

open Function Matrix

namespace ChernoffProductNotes.InverseChernoffTorusProbes

open ChernoffProductNotes.InverseChernoff ChernoffProductNotes.InverseChernoffMultiDim

/-! ## Separable functions and their jets -/

/-- `(g₁ ⊗ h₁ + g₂ ⊗ h₂)(y) = g₁(y₁) h₁(y₂) + g₂(y₁) h₂(y₂)`. -/
def sep (g₁ h₁ g₂ h₂ : ℝ → ℝ) : (Fin 2 → ℝ) → ℝ :=
  fun y => g₁ (y 0) * h₁ (y 1) + g₂ (y 0) * h₂ (y 1)

lemma update_zero_one (x : Fin 2 → ℝ) (t : ℝ) : update x 0 t 1 = x 1 :=
  update_of_ne (by decide) _ _

lemma update_one_zero (x : Fin 2 → ℝ) (t : ℝ) : update x 1 t 0 = x 0 :=
  update_of_ne (by decide) _ _

lemma pd_zero_sep {g₁ h₁ g₂ h₂ g₁' g₂' : ℝ → ℝ} (hg₁ : ∀ t, HasDerivAt g₁ (g₁' t) t)
    (hg₂ : ∀ t, HasDerivAt g₂ (g₂' t) t) :
    pd 0 (sep g₁ h₁ g₂ h₂) = sep g₁' h₁ g₂' h₂ := by
  funext x
  unfold pd sep
  simp only [update_self, update_zero_one]
  exact (((hg₁ (x 0)).mul_const (h₁ (x 1))).add ((hg₂ (x 0)).mul_const (h₂ (x 1)))).deriv

lemma pd_one_sep {g₁ h₁ g₂ h₂ h₁' h₂' : ℝ → ℝ} (hh₁ : ∀ t, HasDerivAt h₁ (h₁' t) t)
    (hh₂ : ∀ t, HasDerivAt h₂ (h₂' t) t) :
    pd 1 (sep g₁ h₁ g₂ h₂) = sep g₁ h₁' g₂ h₂' := by
  funext x
  unfold pd sep
  simp only [update_self, update_one_zero]
  exact (((hh₁ (x 1)).const_mul (g₁ (x 0))).add ((hh₂ (x 1)).const_mul (g₂ (x 0)))).deriv

lemma sum_sym2_fin_two (f : Sym2 (Fin 2) → ℝ) :
    ∑ s, f s = f s(0, 0) + f s(0, 1) + f s(1, 1) := by
  have h : (Finset.univ : Finset (Sym2 (Fin 2))) = {s(0, 0), s(0, 1), s(1, 1)} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- The jet pairing of a separable function, with explicit first and second derivatives. -/
lemma dot_jet_sep (w : CoeffIdx 2 → ℝ) (x : Fin 2 → ℝ)
    {g₁ h₁ g₂ h₂ g₁' h₁' g₂' h₂' g₁'' h₁'' g₂'' h₂'' : ℝ → ℝ}
    (a₁ : ∀ t, HasDerivAt g₁ (g₁' t) t) (a₂ : ∀ t, HasDerivAt g₁' (g₁'' t) t)
    (b₁ : ∀ t, HasDerivAt h₁ (h₁' t) t) (b₂ : ∀ t, HasDerivAt h₁' (h₁'' t) t)
    (c₁ : ∀ t, HasDerivAt g₂ (g₂' t) t) (c₂ : ∀ t, HasDerivAt g₂' (g₂'' t) t)
    (d₁ : ∀ t, HasDerivAt h₂ (h₂' t) t) (d₂ : ∀ t, HasDerivAt h₂' (h₂'' t) t) :
    w ⬝ᵥ jet (sep g₁ h₁ g₂ h₂) x =
      w (Sum.inl s(0, 0)) * (g₁'' (x 0) * h₁ (x 1) + g₂'' (x 0) * h₂ (x 1))
      + w (Sum.inl s(0, 1)) * (g₁' (x 0) * h₁' (x 1) + g₂' (x 0) * h₂' (x 1))
      + w (Sum.inl s(1, 1)) * (g₁ (x 0) * h₁'' (x 1) + g₂ (x 0) * h₂'' (x 1))
      + w (Sum.inr (Sum.inl 0)) * (g₁' (x 0) * h₁ (x 1) + g₂' (x 0) * h₂ (x 1))
      + w (Sum.inr (Sum.inl 1)) * (g₁ (x 0) * h₁' (x 1) + g₂ (x 0) * h₂' (x 1))
      + w (Sum.inr (Sum.inr ())) * (g₁ (x 0) * h₁ (x 1) + g₂ (x 0) * h₂ (x 1)) := by
  have p0 := pd_zero_sep (h₁ := h₁) (h₂ := h₂) a₁ c₁
  have p1 := pd_one_sep (g₁ := g₁) (g₂ := g₂) b₁ d₁
  have p00 := pd_zero_sep (h₁ := h₁) (h₂ := h₂) a₂ c₂
  have p10 := pd_one_sep (g₁ := g₁') (g₂ := g₂') b₁ d₁
  have p01 := pd_zero_sep (h₁ := h₁') (h₂ := h₂') a₁ c₁
  have p11 := pd_one_sep (g₁ := g₁) (g₂ := g₂) b₂ d₂
  simp only [dotProduct, Fintype.sum_sum_type, sum_sym2_fin_two, Fin.sum_univ_two, jet,
    Sum.elim_inl, Sum.elim_inr, pd2_mk, Finset.univ_unique, Finset.sum_singleton]
  rw [p0, p1, p00, p10, p01, p11]
  simp only [sep, PUnit.default_eq_unit]
  ring

/-! ## The six probes -/

/-- The six periodic probes on `𝕋²` (see the module docstring). -/
noncomputable def probe : Fin 6 → (Fin 2 → ℝ) → ℝ
  | 0 => fun _ => 1
  | 1 => fun y => Real.cos (y 0) * (1 + Real.sin (y 1)) - Real.sin (y 0)
  | 2 => fun y => Real.sin (y 0) * (1 + Real.sin (y 1)) + Real.cos (y 0)
  | 3 => fun y => -Real.cos (2 * y 0) * (2 + Real.sin (y 1))
      - Real.sin (2 * y 0) * (1 + Real.cos (y 1) + Real.sin (y 1))
  | 4 => fun y => -Real.sin (2 * y 0) * (2 + Real.sin (y 1))
      + Real.cos (2 * y 0) * (1 + Real.cos (y 1) + Real.sin (y 1))
  | 5 => fun y => Real.cos (y 1) - 3 * Real.sin (y 1)

lemma cos_two_mul_add_two_pi (t : ℝ) : Real.cos (2 * (t + 2 * Real.pi)) = Real.cos (2 * t) := by
  rw [show 2 * (t + 2 * Real.pi) = 2 * t + 2 * Real.pi + 2 * Real.pi by ring,
    Real.cos_add_two_pi, Real.cos_add_two_pi]

lemma sin_two_mul_add_two_pi (t : ℝ) : Real.sin (2 * (t + 2 * Real.pi)) = Real.sin (2 * t) := by
  rw [show 2 * (t + 2 * Real.pi) = 2 * t + 2 * Real.pi + 2 * Real.pi by ring,
    Real.sin_add_two_pi, Real.sin_add_two_pi]

/-- Each probe is `2π`-periodic in each variable, hence a smooth function on `𝕋²`. -/
theorem probe_periodic (k : Fin 6) (i : Fin 2) (y : Fin 2 → ℝ) :
    probe k (update y i (y i + 2 * Real.pi)) = probe k y := by
  fin_cases i <;> fin_cases k <;>
    simp [probe, Real.cos_add_two_pi, Real.sin_add_two_pi,
      cos_two_mul_add_two_pi, sin_two_mul_add_two_pi]

/-! ### One-variable derivative facts -/

lemma hd_const (c : ℝ) (t : ℝ) : HasDerivAt (fun _ : ℝ => c) ((fun _ : ℝ => (0 : ℝ)) t) t :=
  hasDerivAt_const t c

lemma hd_cos (t : ℝ) : HasDerivAt Real.cos ((fun t => -Real.sin t) t) t := Real.hasDerivAt_cos t
lemma hd_sin (t : ℝ) : HasDerivAt Real.sin (Real.cos t) t := Real.hasDerivAt_sin t
lemma hd_neg_sin (t : ℝ) : HasDerivAt (fun t => -Real.sin t) ((fun t => -Real.cos t) t) t :=
  (Real.hasDerivAt_sin t).neg
lemma hd_neg_cos (t : ℝ) : HasDerivAt (fun t => -Real.cos t) (Real.sin t) t :=
  (Real.hasDerivAt_cos t).neg.congr_deriv (by ring)

lemma hd_two_mul (t : ℝ) : HasDerivAt (fun t : ℝ => 2 * t) 2 t :=
  (hasDerivAt_id' t).const_mul 2 |>.congr_deriv (by ring)

lemma hd_cos2 (t : ℝ) :
    HasDerivAt (fun t => Real.cos (2 * t)) ((fun t => -2 * Real.sin (2 * t)) t) t :=
  (hd_two_mul t).cos.congr_deriv (by ring)
lemma hd_sin2 (t : ℝ) :
    HasDerivAt (fun t => Real.sin (2 * t)) ((fun t => 2 * Real.cos (2 * t)) t) t :=
  (hd_two_mul t).sin.congr_deriv (by ring)
lemma hd_cos2' (t : ℝ) :
    HasDerivAt (fun t => -2 * Real.sin (2 * t)) ((fun t => -4 * Real.cos (2 * t)) t) t :=
  ((hd_two_mul t).sin.const_mul (-2)).congr_deriv (by ring)
lemma hd_sin2' (t : ℝ) :
    HasDerivAt (fun t => 2 * Real.cos (2 * t)) ((fun t => -4 * Real.sin (2 * t)) t) t :=
  ((hd_two_mul t).cos.const_mul 2).congr_deriv (by ring)

lemma hd_p (t : ℝ) : HasDerivAt (fun t => 1 + Real.sin t) (Real.cos t) t :=
  (Real.hasDerivAt_sin t).const_add 1
lemma hd_q (t : ℝ) : HasDerivAt (fun t => -2 - Real.sin t) ((fun t => -Real.cos t) t) t :=
  ((Real.hasDerivAt_sin t).const_sub (-2)).congr_deriv rfl
lemma hd_r (t : ℝ) : HasDerivAt (fun t => -(1 + Real.cos t + Real.sin t))
    ((fun t => Real.sin t - Real.cos t) t) t :=
  (((Real.hasDerivAt_cos t).const_add 1).add (Real.hasDerivAt_sin t)).neg.congr_deriv (by ring)
lemma hd_r' (t : ℝ) : HasDerivAt (fun t => Real.sin t - Real.cos t)
    ((fun t => Real.cos t + Real.sin t) t) t :=
  ((Real.hasDerivAt_sin t).sub (Real.hasDerivAt_cos t)).congr_deriv (by ring)
lemma hd_s (t : ℝ) : HasDerivAt (fun t => 1 + Real.cos t + Real.sin t)
    ((fun t => Real.cos t - Real.sin t) t) t :=
  (((Real.hasDerivAt_cos t).const_add 1).add (Real.hasDerivAt_sin t)).congr_deriv (by ring)
lemma hd_s' (t : ℝ) : HasDerivAt (fun t => Real.cos t - Real.sin t)
    ((fun t => -Real.sin t - Real.cos t) t) t :=
  ((Real.hasDerivAt_cos t).sub (Real.hasDerivAt_sin t)).congr_deriv (by ring)
lemma hd_v (t : ℝ) : HasDerivAt (fun t => Real.cos t - 3 * Real.sin t)
    ((fun t => -Real.sin t - 3 * Real.cos t) t) t :=
  ((Real.hasDerivAt_cos t).sub ((Real.hasDerivAt_sin t).const_mul 3)).congr_deriv (by ring)
lemma hd_v' (t : ℝ) : HasDerivAt (fun t => -Real.sin t - 3 * Real.cos t)
    ((fun t => -Real.cos t + 3 * Real.sin t) t) t :=
  ((Real.hasDerivAt_sin t).neg.sub ((Real.hasDerivAt_cos t).const_mul 3)).congr_deriv (by ring)

/-! ### Separable form of the probes -/

lemma probe_zero_sep : probe 0 = sep (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 0) := by
  funext y; simp [probe, sep]
lemma probe_one_sep :
    probe 1 = sep Real.cos (fun t => 1 + Real.sin t) Real.sin (fun _ => -1) := by
  funext y; simp only [probe, sep]; ring
lemma probe_two_sep :
    probe 2 = sep Real.sin (fun t => 1 + Real.sin t) Real.cos (fun _ => 1) := by
  funext y; simp only [probe, sep]; ring
lemma probe_three_sep :
    probe 3 = sep (fun t => Real.cos (2 * t)) (fun t => -2 - Real.sin t)
      (fun t => Real.sin (2 * t)) (fun t => -(1 + Real.cos t + Real.sin t)) := by
  funext y; simp only [probe, sep]; ring
lemma probe_four_sep :
    probe 4 = sep (fun t => Real.sin (2 * t)) (fun t => -2 - Real.sin t)
      (fun t => Real.cos (2 * t)) (fun t => 1 + Real.cos t + Real.sin t) := by
  funext y; simp only [probe, sep]; ring
lemma probe_five_sep :
    probe 5 = sep (fun _ => 1) (fun t => Real.cos t - 3 * Real.sin t) (fun _ => 0) (fun _ => 0) := by
  funext y; simp only [probe, sep]; ring

/-! ## The algebraic core -/

/-- **Adjugate certificate.** The five non-constant jet equations, written in `cos x, sin x,
cos y, sin y`, force the five coefficients `b₁, b₂, a₁₁, a₁₂, a₂₂` to vanish: each of them times
`4 + 4 cos² y + 2 sin y cos y > 0` is an explicit combination of the equations and of
`sin² + cos² = 1`. -/
theorem frame_alg (cx sx cy sy b0 b1 a00 a01 a11 : ℝ) (hx : sx ^ 2 + cx ^ 2 = 1)
    (hy : sy ^ 2 + cy ^ 2 = 1)
    (e1 : -a00*cx*sy - a00*cx + a00*sx - a01*cy*sx - a11*cx*sy - b0*cx - b0*sx*sy - b0*sx + b1*cx*cy = 0)
    (e2 : -a00*cx - a00*sx*sy - a00*sx + a01*cx*cy - a11*sx*sy + b0*cx*sy + b0*cx - b0*sx + b1*cy*sx = 0)
    (e3 : 8*a00*cx^2*sy + 16*a00*cx^2 + 8*a00*cx*cy*sx + 8*a00*cx*sx*sy + 8*a00*cx*sx - 4*a00*sy - 8*a00 - 4*a01*cx^2*cy + 4*a01*cx^2*sy + 4*a01*cx*cy*sx + 2*a01*cy - 2*a01*sy + 2*a11*cx^2*sy + 2*a11*cx*cy*sx + 2*a11*cx*sx*sy - a11*sy - 4*b0*cx^2*cy - 4*b0*cx^2*sy - 4*b0*cx^2 + 4*b0*cx*sx*sy + 8*b0*cx*sx + 2*b0*cy + 2*b0*sy + 2*b0 - 2*b1*cx^2*cy - 2*b1*cx*cy*sx + 2*b1*cx*sx*sy + b1*cy = 0)
    (e4 : -8*a00*cx^2*cy - 8*a00*cx^2*sy - 8*a00*cx^2 + 8*a00*cx*sx*sy + 16*a00*cx*sx + 4*a00*cy + 4*a00*sy + 4*a00 - 4*a01*cx^2*cy - 4*a01*cx*cy*sx + 4*a01*cx*sx*sy + 2*a01*cy - 2*a11*cx^2*cy - 2*a11*cx^2*sy + 2*a11*cx*sx*sy + a11*cy + a11*sy - 4*b0*cx^2*sy - 8*b0*cx^2 - 4*b0*cx*cy*sx - 4*b0*cx*sx*sy - 4*b0*cx*sx + 2*b0*sy + 4*b0 + 2*b1*cx^2*cy - 2*b1*cx^2*sy - 2*b1*cx*cy*sx - b1*cy + b1*sy = 0)
    (e5 : -a11*cy + 3*a11*sy - 3*b1*cy - b1*sy = 0)
    : b0 = 0 ∧ b1 = 0 ∧ a00 = 0 ∧ a01 = 0 ∧ a11 = 0 := by
  have hD : 0 < 4 + 4 * cy ^ 2 + 2 * cy * sy := by nlinarith [sq_nonneg (cy + sy), sq_nonneg cy]
  have h0 : (4 + 4 * cy ^ 2 + 2 * cy * sy) * b0 = 0 := by
    linear_combination (-4*cx*cy^2 + 12*cx*cy*sy + 18*cx*cy + 8*cx*sy + 8*cy^2*sx - 2*cy*sx*sy + 14*cy*sx) * e1 + (-8*cx*cy^2 + 2*cx*cy*sy - 14*cx*cy - 4*cy^2*sx + 12*cy*sx*sy + 18*cy*sx + 8*sx*sy) * e2 + (-8*cx^2*cy^2 - 4*cx^2*cy + 6*cx*cy*sx*sy + 10*cx*cy*sx + 4*cx*sx*sy + 4*cy^2 + 2*cy) * e3 + (-6*cx^2*cy*sy - 10*cx^2*cy - 4*cx^2*sy - 8*cx*cy^2*sx - 4*cx*cy*sx + 3*cy*sy + 5*cy + 2*sy) * e4 + (3*cy*sy + 5*cy + 2*sy) * e5 + (16*a00*cx^2*cy^2*sy + 48*a00*cx^2*cy^2 - 48*a00*cx^2*cy*sy^2 - 128*a00*cx^2*cy*sy - 16*a00*cx^2*cy - 32*a00*cx^2*sy^2 - 32*a00*cx^2*sy - 4*a00*cy^2*sy - 12*a00*cy^2 + 12*a00*cy*sy^2 + 32*a00*cy*sy + 4*a00*cy + 8*a00*sy^2 + 8*a00*sy - 32*a01*cx^2*cy^3 + 8*a01*cx^2*cy^2*sy - 56*a01*cx^2*cy^2 + 8*a01*cy^3 - 2*a01*cy^2*sy + 14*a01*cy^2 + 4*a11*cx^2*cy^2*sy - 20*a11*cx^2*cy^2 - 12*a11*cx^2*cy*sy^2 - 20*a11*cx^2*cy*sy - 8*a11*cx^2*sy^2 - 4*a11*cy^2*sy + 12*a11*cy*sy^2 + 18*a11*cy*sy + 8*a11*sy^2 - 32*b0*cx^2*cy^3 - 32*b0*cx^2*cy^2*sy - 48*b0*cx^2*cy^2 - 24*b0*cx^2*cy*sy^2 - 104*b0*cx^2*cy*sy - 96*b0*cx^2*cy - 16*b0*cx^2*sy^2 - 32*b0*cx^2*sy + 8*b0*cy^2*sy + 4*b0*cy^2 - 2*b0*cy*sy^2 + 24*b0*cy*sy + 32*b0*cy + 8*b0*sy - 16*b1*cx^2*cy^3 + 12*b1*cx^2*cy^2*sy + 12*b1*cx^2*cy^2 - 12*b1*cx^2*cy*sy^2 - 12*b1*cx^2*cy*sy - 8*b1*cx^2*sy^2 + 4*b1*cy^3 - 12*b1*cy^2*sy - 18*b1*cy^2 - 8*b1*cy*sy) * hx + (-8*b0*cy - 4*b0) * hy
  have h1 : (4 + 4 * cy ^ 2 + 2 * cy * sy) * b1 = 0 := by
    linear_combination (40*cx*cy^3 + 40*cx*cy^2*sy + 92*cx*cy^2 - 36*cx*cy*sy - 28*cx*cy - 60*cx*sy - 72*cx + 20*cy^3*sx - 20*cy^2*sx*sy + 32*cy^2*sx - 56*cy*sx*sy - 8*cy*sx - 12*sx*sy - 12*sx) * e1 + (-20*cx*cy^3 + 20*cx*cy^2*sy - 32*cx*cy^2 + 56*cx*cy*sy + 8*cx*cy + 12*cx*sy + 12*cx + 40*cy^3*sx + 40*cy^2*sx*sy + 92*cy^2*sx - 36*cy*sx*sy - 28*cy*sx - 60*sx*sy - 72*sx) * e2 + (-20*cx^2*cy^3 + 20*cx^2*cy^2*sy - 8*cx^2*cy^2 + 24*cx^2*cy*sy + 12*cx^2*cy + 20*cx*cy^3*sx + 20*cx*cy^2*sx*sy + 48*cx*cy^2*sx - 24*cx*cy*sx*sy - 16*cx*cy*sx - 24*cx*sx*sy - 36*cx*sx + 10*cy^3 - 10*cy^2*sy + 4*cy^2 - 12*cy*sy - 6*cy) * e3 + (-20*cx^2*cy^3 - 20*cx^2*cy^2*sy - 48*cx^2*cy^2 + 24*cx^2*cy*sy + 16*cx^2*cy + 24*cx^2*sy + 36*cx^2 - 20*cx*cy^3*sx + 20*cx*cy^2*sx*sy - 8*cx*cy^2*sx + 24*cx*cy*sx*sy + 12*cx*cy*sx + 10*cy^3 + 10*cy^2*sy + 24*cy^2 - 12*cy*sy - 8*cy - 12*sy - 18) * e4 + (12*cy^3 + 6*cy^2*sy + 24*cy^2 - 12*cy*sy - 10*cy - 16*sy - 18) * e5 + (-160*a00*cx^2*cy^4 - 160*a00*cx^2*cy^3*sy - 224*a00*cx^2*cy^3 - 320*a00*cx^2*cy^2*sy^2 - 608*a00*cx^2*cy^2*sy - 128*a00*cx^2*cy^2 + 32*a00*cx^2*cy*sy + 224*a00*cx^2*cy + 192*a00*cx^2*sy^2 + 480*a00*cx^2*sy + 288*a00*cx^2 + 40*a00*cy^3*sy + 20*a00*cy^3 + 40*a00*cy^2*sy^2 + 152*a00*cy^2*sy + 60*a00*cy^2 - 36*a00*cy*sy^2 - 8*a00*cy*sy - 20*a00*cy - 60*a00*sy^2 - 120*a00*sy - 60*a00 - 160*a01*cx^2*cy^4 + 80*a01*cx^2*cy^3*sy - 224*a01*cx^2*cy^3 - 80*a01*cx^2*cy^2*sy^2 + 224*a01*cx^2*cy^2*sy + 112*a01*cx^2*cy^2 - 96*a01*cx^2*cy*sy^2 + 48*a01*cx^2*cy*sy + 144*a01*cx^2*cy + 20*a01*cy^4 - 20*a01*cy^3*sy + 32*a01*cy^3 - 56*a01*cy^2*sy - 8*a01*cy^2 - 12*a01*cy*sy - 12*a01*cy - 40*a11*cx^2*cy^4 - 40*a11*cx^2*cy^3*sy - 96*a11*cx^2*cy^3 - 80*a11*cx^2*cy^2*sy^2 - 32*a11*cx^2*cy^2*sy + 32*a11*cx^2*cy^2 + 56*a11*cx^2*cy*sy + 72*a11*cx^2*cy + 48*a11*cx^2*sy^2 + 72*a11*cx^2*sy + 40*a11*cy^3*sy + 40*a11*cy^2*sy^2 + 92*a11*cy^2*sy - 36*a11*cy*sy^2 - 28*a11*cy*sy - 60*a11*sy^2 - 72*a11*sy - 80*b0*cx^2*cy^4 - 80*b0*cx^2*cy^3*sy - 272*b0*cx^2*cy^3 - 208*b0*cx^2*cy^2*sy - 368*b0*cx^2*cy^2 + 192*b0*cx^2*cy*sy^2 + 400*b0*cx^2*cy*sy + 176*b0*cx^2*cy + 96*b0*cx^2*sy^2 + 336*b0*cx^2*sy + 288*b0*cx^2 + 20*b0*cy^3*sy + 60*b0*cy^3 - 20*b0*cy^2*sy^2 + 52*b0*cy^2*sy + 124*b0*cy^2 - 56*b0*cy*sy^2 - 100*b0*cy*sy - 36*b0*cy - 12*b0*sy^2 - 84*b0*sy - 84*b0 + 40*b1*cx^2*cy^3*sy + 80*b1*cx^2*cy^3 - 40*b1*cx^2*cy^2*sy^2 - 96*b1*cx^2*cy^2*sy - 8*b1*cx^2*cy^2 + 48*b1*cx^2*cy*sy^2 - 16*b1*cx^2*cy*sy - 72*b1*cx^2*cy + 48*b1*cx^2*sy^2 + 72*b1*cx^2*sy - 40*b1*cy^4 - 40*b1*cy^3*sy - 92*b1*cy^3 + 36*b1*cy^2*sy + 28*b1*cy^2 + 60*b1*cy*sy + 72*b1*cy) * hx + (-40*a00*cy^2 - 36*a00*cy - 12*a00 - 20*a01*cy^2 - 24*a01*cy + 2*a11*cy^2 - 20*b0*cy^2 - 8*b0*cy + 12*b0 - 4*b1*cy^2 - 4*b1) * hy
  have h2 : (4 + 4 * cy ^ 2 + 2 * cy * sy) * a00 = 0 := by
    linear_combination (2*cx*cy + 8*cx*sy + 8*cx + 6*cy*sx + 4*sx) * e1 + (-6*cx*cy - 4*cx + 2*cy*sx + 8*sx*sy + 8*sx) * e2 + (-4*cx^2*cy + 2*cx*cy*sx + 4*cx*sx*sy + 4*cx*sx + 2*cy) * e3 + (-2*cx^2*cy - 4*cx^2*sy - 4*cx^2 - 4*cx*cy*sx + cy + 2*sy + 2) * e4 + (cy + 2*sy + 2) * e5 + (-16*a00*cx^2*cy^2 - 16*a00*cx^2*cy*sy + 16*a00*cx^2*cy - 32*a00*cx^2*sy^2 - 64*a00*cx^2*sy - 32*a00*cx^2 + 2*a00*cy*sy - 4*a00*cy + 8*a00*sy^2 + 16*a00*sy + 4*a00 - 24*a01*cx^2*cy^2 - 16*a01*cx^2*cy + 6*a01*cy^2 + 4*a01*cy - 4*a11*cx^2*cy^2 - 4*a11*cx^2*cy*sy - 8*a11*cx^2*cy - 8*a11*cx^2*sy^2 - 8*a11*cx^2*sy + 2*a11*cy*sy + 8*a11*sy^2 + 8*a11*sy - 16*b0*cx^2*cy^2 - 24*b0*cx^2*cy*sy - 32*b0*cx^2*cy - 16*b0*cx^2*sy^2 - 48*b0*cx^2*sy - 32*b0*cx^2 + 6*b0*cy*sy + 8*b0*cy + 12*b0*sy + 12*b0 - 4*b1*cx^2*cy^2 + 4*b1*cx^2*cy*sy + 8*b1*cx^2*cy - 8*b1*cx^2*sy^2 - 8*b1*cx^2*sy - 2*b1*cy^2 - 8*b1*cy*sy - 8*b1*cy) * hx + (-4*b0) * hy
  have h3 : (4 + 4 * cy ^ 2 + 2 * cy * sy) * a01 = 0 := by
    linear_combination (12*cx*cy^2 + 4*cx*cy*sy + 12*cx*cy - 30*cx*sy - 28*cx - 2*cy^2*sx - 8*cy*sx*sy - 12*cy*sx - 14*sx*sy - 6*sx) * e1 + (2*cx*cy^2 + 8*cx*cy*sy + 12*cx*cy + 14*cx*sy + 6*cx + 12*cy^2*sx + 4*cy*sx*sy + 12*cy*sx - 30*sx*sy - 28*sx) * e2 + (8*cx^2*cy*sy + 8*cx^2*cy + 4*cx^2*sy + 6*cx*cy^2*sx + 4*cx*cy*sx - 16*cx*sx*sy - 14*cx*sx - 4*cy*sy - 4*cy - 2*sy) * e3 + (-6*cx^2*cy^2 - 4*cx^2*cy + 16*cx^2*sy + 14*cx^2 + 8*cx*cy*sx*sy + 8*cx*cy*sx + 4*cx*sx*sy + 3*cy^2 + 2*cy - 8*sy - 7) * e4 + (3*cy^2 + 2*cy - 8*sy - 7) * e5 + (-48*a00*cx^2*cy^3 - 48*a00*cx^2*cy^2*sy - 80*a00*cx^2*cy^2 - 64*a00*cx^2*cy*sy^2 - 96*a00*cx^2*cy*sy - 48*a00*cx^2*cy + 96*a00*cx^2*sy^2 + 176*a00*cx^2*sy + 112*a00*cx^2 + 12*a00*cy^2*sy + 14*a00*cy^2 + 4*a00*cy*sy^2 + 24*a00*cy*sy + 24*a00*cy - 30*a00*sy^2 - 44*a00*sy - 22*a00 - 24*a01*cx^2*cy^3 + 32*a01*cx^2*cy^2*sy + 16*a01*cx^2*cy^2 - 32*a01*cx^2*cy*sy^2 + 48*a01*cx^2*cy*sy + 56*a01*cx^2*cy - 16*a01*cx^2*sy^2 - 2*a01*cy^3 - 8*a01*cy^2*sy - 12*a01*cy^2 - 14*a01*cy*sy - 6*a01*cy - 12*a11*cx^2*cy^3 - 12*a11*cx^2*cy^2*sy - 8*a11*cx^2*cy^2 - 16*a11*cx^2*cy*sy^2 + 8*a11*cx^2*cy*sy + 28*a11*cx^2*cy + 24*a11*cx^2*sy^2 + 28*a11*cx^2*sy + 12*a11*cy^2*sy + 4*a11*cy*sy^2 + 12*a11*cy*sy - 30*a11*sy^2 - 28*a11*sy + 8*b0*cx^2*cy^2*sy - 16*b0*cx^2*cy^2 + 32*b0*cx^2*cy*sy^2 + 64*b0*cx^2*cy*sy + 80*b0*cx^2*sy^2 + 200*b0*cx^2*sy + 112*b0*cx^2 - 2*b0*cy^2*sy + 10*b0*cy^2 - 8*b0*cy*sy^2 - 16*b0*cy*sy - 14*b0*sy^2 - 50*b0*sy - 34*b0 + 12*b1*cx^2*cy^3 + 4*b1*cx^2*cy^2*sy + 24*b1*cx^2*cy^2 - 32*b1*cx^2*cy*sy - 28*b1*cx^2*cy + 32*b1*cx^2*sy^2 + 28*b1*cx^2*sy - 12*b1*cy^3 - 4*b1*cy^2*sy - 12*b1*cy^2 + 30*b1*cy*sy + 28*b1*cy) * hx + (-12*a00*cy - 6*a00 - 8*a01*cy - 4*a01 + 6*b0) * hy
  have h4 : (4 + 4 * cy ^ 2 + 2 * cy * sy) * a11 = 0 := by
    linear_combination (40*cx*cy^3 - 40*cx*cy^2*sy - 36*cx*cy^2 - 92*cx*cy*sy - 76*cx*cy - 20*cx*sy - 24*cx - 20*cy^3*sx - 20*cy^2*sx*sy - 56*cy^2*sx - 32*cy*sx*sy - 16*cy*sx - 4*sx*sy - 4*sx) * e1 + (20*cx*cy^3 + 20*cx*cy^2*sy + 56*cx*cy^2 + 32*cx*cy*sy + 16*cx*cy + 4*cx*sy + 4*cx + 40*cy^3*sx - 40*cy^2*sx*sy - 36*cy^2*sx - 92*cy*sx*sy - 76*cy*sx - 20*sx*sy - 24*sx) * e2 + (20*cx^2*cy^3 + 20*cx^2*cy^2*sy + 24*cx^2*cy^2 + 8*cx^2*cy*sy + 4*cx^2*cy + 20*cx*cy^3*sx - 20*cx*cy^2*sx*sy - 24*cx*cy^2*sx - 48*cx*cy*sx*sy - 32*cx*cy*sx - 8*cx*sx*sy - 12*cx*sx - 10*cy^3 - 10*cy^2*sy - 12*cy^2 - 4*cy*sy - 2*cy) * e3 + (-20*cx^2*cy^3 + 20*cx^2*cy^2*sy + 24*cx^2*cy^2 + 48*cx^2*cy*sy + 32*cx^2*cy + 8*cx^2*sy + 12*cx^2 + 20*cx*cy^3*sx + 20*cx*cy^2*sx*sy + 24*cx*cy^2*sx + 8*cx*cy*sx*sy + 4*cx*cy*sx + 10*cy^3 - 10*cy^2*sy - 12*cy^2 - 24*cy*sy - 16*cy - 4*sy - 6) * e4 + (6*cy^3 - 12*cy^2*sy - 12*cy^2 - 24*cy*sy - 20*cy - 4*sy - 6) * e5 + (-160*a00*cx^2*cy^4 - 160*a00*cx^2*cy^3*sy - 288*a00*cx^2*cy^3 + 224*a00*cx^2*cy^2*sy + 64*a00*cx^2*cy^2 + 320*a00*cx^2*cy*sy^2 + 544*a00*cx^2*cy*sy + 288*a00*cx^2*cy + 64*a00*cx^2*sy^2 + 160*a00*cx^2*sy + 96*a00*cx^2 + 40*a00*cy^3*sy + 60*a00*cy^3 - 40*a00*cy^2*sy^2 - 56*a00*cy^2*sy + 20*a00*cy^2 - 92*a00*cy*sy^2 - 136*a00*cy*sy - 60*a00*cy - 20*a00*sy^2 - 40*a00*sy - 20*a00 + 80*a01*cx^2*cy^3*sy + 192*a01*cx^2*cy^3 - 80*a01*cx^2*cy^2*sy^2 + 128*a01*cx^2*cy^2*sy + 144*a01*cx^2*cy^2 - 32*a01*cx^2*cy*sy^2 + 16*a01*cx^2*cy*sy + 48*a01*cx^2*cy - 20*a01*cy^4 - 20*a01*cy^3*sy - 56*a01*cy^3 - 32*a01*cy^2*sy - 16*a01*cy^2 - 4*a01*cy*sy - 4*a01*cy - 40*a11*cx^2*cy^4 - 40*a11*cx^2*cy^3*sy + 48*a11*cx^2*cy^3 + 96*a11*cx^2*cy^2*sy + 64*a11*cx^2*cy^2 + 80*a11*cx^2*cy*sy^2 + 72*a11*cx^2*cy*sy + 24*a11*cx^2*cy + 16*a11*cx^2*sy^2 + 24*a11*cx^2*sy + 40*a11*cy^3*sy - 40*a11*cy^2*sy^2 - 36*a11*cy^2*sy - 92*a11*cy*sy^2 - 76*a11*cy*sy - 20*a11*sy^2 - 24*a11*sy + 80*b0*cx^2*cy^4 + 80*b0*cx^2*cy^3*sy + 16*b0*cx^2*cy^3 + 160*b0*cx^2*cy^2*sy^2 + 464*b0*cx^2*cy^2*sy + 304*b0*cx^2*cy^2 + 224*b0*cx^2*cy*sy^2 + 560*b0*cx^2*cy*sy + 272*b0*cx^2*cy + 32*b0*cx^2*sy^2 + 112*b0*cx^2*sy + 96*b0*cx^2 - 20*b0*cy^3*sy + 20*b0*cy^3 - 20*b0*cy^2*sy^2 - 116*b0*cy^2*sy - 92*b0*cy^2 - 32*b0*cy*sy^2 - 140*b0*cy*sy - 92*b0*cy - 4*b0*sy^2 - 28*b0*sy - 28*b0 + 80*b1*cx^2*cy^4 - 40*b1*cx^2*cy^3*sy + 40*b1*cx^2*cy^2*sy^2 - 32*b1*cx^2*cy^2*sy - 56*b1*cx^2*cy^2 + 96*b1*cx^2*cy*sy^2 + 48*b1*cx^2*cy*sy - 24*b1*cx^2*cy + 16*b1*cx^2*sy^2 + 24*b1*cx^2*sy - 40*b1*cy^4 + 40*b1*cy^3*sy + 36*b1*cy^3 + 92*b1*cy^2*sy + 76*b1*cy^2 + 20*b1*cy*sy + 24*b1*cy) * hx + (-40*a00*cy^2 - 12*a00*cy - 4*a00 - 20*a01*cy^2 - 8*a01*cy - 4*a11*cy^2 - 4*a11 + 20*b0*cy^2 + 24*b0*cy + 4*b0 - 2*b1*cy^2) * hy
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | exact (mul_eq_zero.mp h0).resolve_left hD.ne'
  | exact (mul_eq_zero.mp h1).resolve_left hD.ne'
  | exact (mul_eq_zero.mp h2).resolve_left hD.ne'
  | exact (mul_eq_zero.mp h3).resolve_left hD.ne'
  | exact (mul_eq_zero.mp h4).resolve_left hD.ne'

/-! ## Invertibility of the jet matrix and coefficient reconstruction -/

/-- The quantity `4 + 4 cos² y + 2 sin y cos y = 6 + 2 cos 2y + sin 2y`, the determinant of the
jet matrix of the six probes at `(x, y)`, is at least `3`. -/
theorem frame_det_ge (y : ℝ) : 3 ≤ 4 + 4 * Real.cos y ^ 2 + 2 * Real.cos y * Real.sin y := by
  nlinarith [sq_nonneg (Real.cos y + Real.sin y), sq_nonneg (Real.cos y), Real.sin_sq_add_cos_sq y]

theorem frame_det_eq (y : ℝ) :
    4 + 4 * Real.cos y ^ 2 + 2 * Real.cos y * Real.sin y = 6 + 2 * Real.cos (2 * y) + Real.sin (2 * y) := by
  rw [Real.cos_two_mul, Real.sin_two_mul]; ring

/-- **The six jets are a frame at every point.** If a coefficient vector `w` is orthogonal to the
`2`-jets of all six probes at `x`, then `w = 0`. Equivalently, the `6 × 6` jet matrix of the probes
is invertible at every point of `ℝ²` (hence of `𝕋²`). -/
theorem jet_probe_injective (x : Fin 2 → ℝ) (w : CoeffIdx 2 → ℝ)
    (h : ∀ k, w ⬝ᵥ jet (probe k) x = 0) : w = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  rw [probe_zero_sep, dot_jet_sep w x (hd_const 1) (hd_const 0) (hd_const 1) (hd_const 0)
    (hd_const 0) (hd_const 0) (hd_const 0) (hd_const 0)] at h0
  rw [probe_one_sep, dot_jet_sep w x hd_cos hd_neg_sin hd_p hd_cos hd_sin hd_cos
    (hd_const (-1)) (hd_const 0)] at h1
  rw [probe_two_sep, dot_jet_sep w x hd_sin hd_cos hd_p hd_cos hd_cos hd_neg_sin
    (hd_const 1) (hd_const 0)] at h2
  rw [probe_three_sep, dot_jet_sep w x hd_cos2 hd_cos2' hd_q hd_neg_cos hd_sin2 hd_sin2'
    hd_r hd_r'] at h3
  rw [probe_four_sep, dot_jet_sep w x hd_sin2 hd_sin2' hd_q hd_neg_cos hd_cos2 hd_cos2'
    hd_s hd_s'] at h4
  rw [probe_five_sep, dot_jet_sep w x (hd_const 1) (hd_const 0) hd_v hd_v'
    (hd_const 0) (hd_const 0) (hd_const 0) (hd_const 0)] at h5
  have hc : w (Sum.inr (Sum.inr ())) = 0 := by linear_combination h0
  rw [hc] at h1 h2 h3 h4 h5
  simp only [Real.cos_two_mul, Real.sin_two_mul] at h3 h4
  obtain ⟨hb0, hb1, ha00, ha01, ha11⟩ := frame_alg (Real.cos (x 0)) (Real.sin (x 0))
    (Real.cos (x 1)) (Real.sin (x 1)) (w (Sum.inr (Sum.inl 0))) (w (Sum.inr (Sum.inl 1)))
    (w (Sum.inl s(0, 0))) (w (Sum.inl s(0, 1))) (w (Sum.inl s(1, 1)))
    (Real.sin_sq_add_cos_sq _) (Real.sin_sq_add_cos_sq _)
    (by linear_combination h1) (by linear_combination h2) (by linear_combination h3)
    (by linear_combination h4) (by linear_combination h5)
  funext idx
  rcases idx with s | i | ⟨⟩
  · induction s using Sym2.ind with
    | _ i j =>
      fin_cases i <;> fin_cases j
      · exact ha00
      · exact ha01
      · show w (Sum.inl s(1, 0)) = 0
        rw [Sym2.eq_swap]; exact ha01
      · exact ha11
  · fin_cases i
    · exact hb0
    · exact hb1
  · exact hc

variable (θ₁ θ₂ : (Fin 2 → ℝ) → CoeffIdx 2 → ℝ)

/-- **Pointwise reconstruction from six periodic probes.** Two second-order operators on `𝕋²`
that agree on the six probes at `x` have the same coefficients at `x`. -/
theorem coeff_eq_of_six_probes (x : Fin 2 → ℝ)
    (h : ∀ k, diffOp θ₁ (probe k) x = diffOp θ₂ (probe k) x) : θ₁ x = θ₂ x := by
  have := jet_probe_injective x (θ₁ x - θ₂ x) fun k => by
    rw [sub_dotProduct]
    exact sub_eq_zero.mpr (h k)
  exact sub_eq_zero.mp this

/-- **Global reconstruction from six periodic probes.** -/
theorem coeff_unique_of_six_probes
    (h : ∀ k x, diffOp θ₁ (probe k) x = diffOp θ₂ (probe k) x) : θ₁ = θ₂ :=
  funext fun x => coeff_eq_of_six_probes θ₁ θ₂ x fun k => h k x

/-- **The probe number of `𝕋²` is six.** The six `2π`-periodic probes `probe` determine every
coefficient field of a second-order operator, while for any `K < 6` probes and any point there are
two coefficient fields differing at that point with identical action on all probes everywhere. -/
theorem torus_two_probe_number :
    (∀ k i (y : Fin 2 → ℝ), probe k (update y i (y i + 2 * Real.pi)) = probe k y) ∧
    (∀ θ₁ θ₂ : (Fin 2 → ℝ) → CoeffIdx 2 → ℝ,
      (∀ k x, diffOp θ₁ (probe k) x = diffOp θ₂ (probe k) x) → θ₁ = θ₂) ∧
    ∀ K < 6, ∀ (u : Fin K → (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ),
      ∃ θ₁ θ₂ : (Fin 2 → ℝ) → CoeffIdx 2 → ℝ, θ₁ x ≠ θ₂ x ∧
        ∀ m y, diffOp θ₁ (u m) y = diffOp θ₂ (u m) y := by
  refine ⟨probe_periodic, coeff_unique_of_six_probes, fun K hK u x => ?_⟩
  have h6 : secondOrderCoeffCount 2 = 6 := by decide
  exact (probe_count_sharp 2).2.2 K (h6 ▸ hK) u x

end ChernoffProductNotes.InverseChernoffTorusProbes
