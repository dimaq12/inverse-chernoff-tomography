import Mathlib
import ChernoffProductNotes.InverseChernoffFullTheorem

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.deprecated false
set_option maxHeartbeats 4000000

/-!
# Inverse theory for nonlinear Chernoff schemes: Cole–Hopf transfer and porous-medium exponents

The forward theory of the Cole–Hopf semigroup `CH_P u = −ν log P(e^{−u/ν})` and of the
porous-medium nonlinearity is not needed here and is not imported (in the full
`ChernoffProductNotes` library it lives in the modules `FrechetChernoffAdjointAndColeHopf` and
`PorousMediumGaussianHermiteAndSectorialStahl`). This module treats the inverse direction:
which parameters of a nonlinear Chernoff scheme are determined by its data, with explicit
reconstruction formulas, stability constants and gauge (non-identifiability) examples.

Throughout, operators act on all functions `X → ℝ` and are only assumed linear; the Cole–Hopf
operator is well defined as soon as `P` maps positive functions to positive functions
(`StrictlyPositive`). No Markov property is needed, so potentials `c ≠ 0` are allowed.

**Part A. Exact Cole–Hopf transfer.**
* `expTransform_coleHopf`, `coleHopf_iterate`: `e^{−CH_P^n u/ν} = P^n e^{−u/ν}`, so the data of
  the nonlinear Chernoff scheme `CH_{F(t/n)}^n u` determine the linear data `F(t/n)^n w` exactly.
* `linearMap_eq_of_eq_on_pos`: linear maps that agree on positive functions agree;
  `coleHopf_operator_unique`: the Cole–Hopf map determines `P`.
* `coleHopf_generator_unique`: equal nonlinear Chernoff data at arbitrarily small times force equal
  linear generators (probe-wise first-order hypothesis).
* `coleHopf_inverse_stability`: the explicit estimate
  `|(L₁w − L₂w)(x)| ≤ e^{R/ν} ε / (ν t) + t (Q₁ + Q₂)` when the nonlinear data differ by `ε` and
  are bounded below by `−R`.
* `hasDerivWithinAt_coleHopf`: the nonlinear generator is `N(u) = −ν L(e^{−u/ν}) / e^{−u/ν}`;
  `coleHopfGen_unique`: `N` determines `L`.

**Part B. Identification of the viscosity on the circle.**
* `chOp_eq`: for `L = a∂² + b∂ + c`, `N(u) = a u'' + b u' − (a/ν) u'² − ν c`.
* `torus_viscosity_reconstruction`: explicit formulas for `a, b, a/ν, νc` from the five probes
  `0, ±s cos, ±s sin`; `torus_viscosity_unique` and `inverse_coleHopf_torus_full`: these data
  determine `(ν, a, b, c)` whenever `a` does not vanish identically.
* `viscosity_estimate_stability`: an `ε`-perturbation of the data moves the estimate of `a/ν`
  by at most `4ε/s²` (the viscosity is visible only at second order in the amplitude).
* Gauges: `chOp_first_order_gauge` (if `a ≡ 0` only `νc` is identifiable),
  `coleHopf_funLeft` (deterministic transport is blind to `ν`), and the scaling covariance
  `coleHopf_scaling`.

**Part C. Porous-medium exponent.** For `N_m(u) = D(u^m)` with `D` linear:
* `porousOp_homogeneous`: `N_m(κu) = κ^m N_m(u)`; `porous_exponent_reconstruction`:
  `m = log(N(κu)(x)/N(u)(x)) / log κ`; `porous_exponent_stability`: explicit noise bound.
* `porous_joint_unique`: `N_{m₁}^{D₁} = N_{m₂}^{D₂}` on positive functions with `D₁ ≠ 0`,
  `m₁ ≠ 0` force `m₁ = m₂` and `D₁ = D₂`; `porousOp_const_gauge`: constant probes are blind.

References: E. Hopf, Comm. Pure Appl. Math. 3 (1950); J. D. Cole, Quart. Appl. Math. 9 (1951);
P. R. Chernoff, J. Funct. Anal. 2 (1968); J. L. Vázquez, *The Porous Medium Equation* (2007).
-/

open Filter Topology Set

namespace ChernoffProductNotes.InverseChernoffNonlinear

/-! ## Elementary Lipschitz bounds for `exp` and `log` -/

/-- `|e^a − e^b| ≤ e^M |a − b|` for `a, b ≤ M`. -/
theorem abs_exp_sub_exp_le {a b M : ℝ} (ha : a ≤ M) (hb : b ≤ M) :
    |Real.exp a - Real.exp b| ≤ Real.exp M * |a - b| := by
  have key : ∀ p q : ℝ, p ≤ q → Real.exp q - Real.exp p ≤ Real.exp q * (q - p) := by
    intro p q _
    have h1 := Real.add_one_le_exp (p - q)
    have e : Real.exp p = Real.exp q * Real.exp (p - q) := by rw [← Real.exp_add]; ring_nf
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos q).le
    nlinarith
  rcases le_total a b with hab | hab
  · have hk := key a b hab
    have hmono : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
    rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (by linarith)]
    calc Real.exp b - Real.exp a ≤ Real.exp b * (b - a) := hk
      _ ≤ Real.exp M * (b - a) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb) (by linarith)
  · have hk := key b a hab
    have hmono : Real.exp b ≤ Real.exp a := Real.exp_le_exp.mpr hab
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    calc Real.exp a - Real.exp b ≤ Real.exp a * (a - b) := hk
      _ ≤ Real.exp M * (a - b) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha) (by linarith)

/-- `|log a − log b| ≤ |a − b| / m` for `a, b ≥ m > 0`. -/
theorem abs_log_sub_log_le_div {a b m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / m := by
  have ha0 : 0 < a := hm.trans_le ha
  have hb0 : 0 < b := hm.trans_le hb
  have key : ∀ p q : ℝ, 0 < p → m ≤ q → Real.log p - Real.log q ≤ |p - q| / m := by
    intro p q hp hq
    have hq0 : 0 < q := hm.trans_le hq
    have h1 := Real.log_le_sub_one_of_pos (div_pos hp hq0)
    rw [Real.log_div hp.ne' hq0.ne'] at h1
    have h2 : p / q - 1 = (p - q) / q := by field_simp
    have h3 : (p - q) / q ≤ |p - q| / q := div_le_div_of_nonneg_right (le_abs_self _) hq0.le
    have h4 : |p - q| / q ≤ |p - q| / m := div_le_div_of_nonneg_left (abs_nonneg _) hm hq
    linarith
  rw [abs_le]
  constructor
  · have := key b a hb0 ha
    rw [abs_sub_comm] at this
    linarith
  · exact key a b ha0 hb

/-! ## A. The Cole–Hopf transform of a linear Chernoff scheme -/

section ColeHopf

variable {X : Type*}

/-- Linear maps on `X → ℝ` that agree on strictly positive functions are equal. -/
theorem linearMap_eq_of_eq_on_pos {M : Type*} [AddCommGroup M] [Module ℝ M]
    (D₁ D₂ : (X → ℝ) →ₗ[ℝ] M) (h : ∀ w : X → ℝ, (∀ x, 0 < w x) → D₁ w = D₂ w) : D₁ = D₂ := by
  ext f
  set p : X → ℝ := fun x => max (f x) 0 + 1
  set q : X → ℝ := fun x => max (-f x) 0 + 1
  have hp : ∀ x, 0 < p x := fun x => by simp only [p]; positivity
  have hq : ∀ x, 0 < q x := fun x => by simp only [q]; positivity
  have hf : f = p - q := by
    funext x
    simp only [p, q, Pi.sub_apply]
    rcases le_total (f x) 0 with h0 | h0
    · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
  rw [hf, map_sub, map_sub, h p hp, h q hq]

/-- The exponential transform `w = e^{−u/ν}`. -/
noncomputable def expTransform (ν : ℝ) (u : X → ℝ) : X → ℝ := fun x => Real.exp (-u x / ν)

/-- The logarithmic transform `u = −ν log w`. -/
noncomputable def logTransform (ν : ℝ) (w : X → ℝ) : X → ℝ := fun x => -ν * Real.log (w x)

/-- The Cole–Hopf conjugate `CH_P u = −ν log P(e^{−u/ν})` of a linear operator `P`. -/
noncomputable def coleHopf (ν : ℝ) (P : (X → ℝ) →ₗ[ℝ] (X → ℝ)) (u : X → ℝ) : X → ℝ :=
  logTransform ν (P (expTransform ν u))

/-- `P` maps strictly positive functions to strictly positive functions. -/
def StrictlyPositive (P : (X → ℝ) →ₗ[ℝ] (X → ℝ)) : Prop :=
  ∀ w : X → ℝ, (∀ x, 0 < w x) → ∀ x, 0 < P w x

theorem expTransform_pos (ν : ℝ) (u : X → ℝ) (x : X) : 0 < expTransform ν u x :=
  Real.exp_pos _

theorem logTransform_expTransform {ν : ℝ} (hν : ν ≠ 0) (u : X → ℝ) :
    logTransform ν (expTransform ν u) = u := by
  funext x
  simp only [logTransform, expTransform, Real.log_exp]
  field_simp

theorem expTransform_logTransform {ν : ℝ} (hν : ν ≠ 0) {w : X → ℝ} (hw : ∀ x, 0 < w x) :
    expTransform ν (logTransform ν w) = w := by
  funext x
  have : -(-ν * Real.log (w x)) / ν = Real.log (w x) := by field_simp
  simp only [expTransform, logTransform, this, Real.exp_log (hw x)]

/-- **Exact linearisation**: `e^{−CH_P u/ν} = P(e^{−u/ν})`. -/
theorem expTransform_coleHopf {ν : ℝ} (hν : ν ≠ 0) {P : (X → ℝ) →ₗ[ℝ] (X → ℝ)}
    (hP : StrictlyPositive P) (u : X → ℝ) :
    expTransform ν (coleHopf ν P u) = P (expTransform ν u) :=
  expTransform_logTransform hν (hP _ (expTransform_pos ν u))

theorem coleHopf_comp {ν : ℝ} (hν : ν ≠ 0) (P : (X → ℝ) →ₗ[ℝ] (X → ℝ))
    {Q : (X → ℝ) →ₗ[ℝ] (X → ℝ)} (hQ : StrictlyPositive Q) (u : X → ℝ) :
    coleHopf ν P (coleHopf ν Q u) = coleHopf ν (P * Q) u := by
  simp only [coleHopf]
  rw [expTransform_logTransform hν (hQ _ (expTransform_pos ν u))]
  rfl

theorem strictlyPositive_pow {P : (X → ℝ) →ₗ[ℝ] (X → ℝ)} (hP : StrictlyPositive P) :
    ∀ n : ℕ, StrictlyPositive (P ^ n)
  | 0 => fun w hw x => by simpa using hw x
  | n + 1 => fun w hw x => by
      rw [pow_succ', Module.End.mul_apply]
      exact hP _ (strictlyPositive_pow hP n w hw) x

/-- **Iterates of the nonlinear scheme**: `CH_P^n = CH_{P^n}`. -/
theorem coleHopf_iterate {ν : ℝ} (hν : ν ≠ 0) {P : (X → ℝ) →ₗ[ℝ] (X → ℝ)}
    (hP : StrictlyPositive P) : ∀ (n : ℕ) (u : X → ℝ),
    (coleHopf ν P)^[n] u = coleHopf ν (P ^ n) u
  | 0, u => by
      simp only [Function.iterate_zero, id_eq, pow_zero]
      exact (logTransform_expTransform hν u).symm
  | n + 1, u => by
      rw [Function.iterate_succ_apply', coleHopf_iterate hν hP n u,
        coleHopf_comp hν P (strictlyPositive_pow hP n), pow_succ']

/-- **Cole–Hopf data transfer**: the nonlinear Chernoff data determine the linear data,
`e^{−CH_{F}^n u/ν} = F^n e^{−u/ν}`. -/
theorem coleHopf_data_transfer {ν : ℝ} (hν : ν ≠ 0) {P : (X → ℝ) →ₗ[ℝ] (X → ℝ)}
    (hP : StrictlyPositive P) (n : ℕ) (u : X → ℝ) :
    expTransform ν ((coleHopf ν P)^[n] u) = (P ^ n) (expTransform ν u) := by
  rw [coleHopf_iterate hν hP, expTransform_coleHopf hν (strictlyPositive_pow hP n)]

/-- The Cole–Hopf map determines the linear operator. -/
theorem coleHopf_operator_unique {ν : ℝ} (hν : ν ≠ 0) {P₁ P₂ : (X → ℝ) →ₗ[ℝ] (X → ℝ)}
    (hP₁ : StrictlyPositive P₁) (hP₂ : StrictlyPositive P₂)
    (h : ∀ u, coleHopf ν P₁ u = coleHopf ν P₂ u) : P₁ = P₂ := by
  refine linearMap_eq_of_eq_on_pos P₁ P₂ fun w hw => ?_
  have e₁ := expTransform_coleHopf hν hP₁ (logTransform ν w)
  have e₂ := expTransform_coleHopf hν hP₂ (logTransform ν w)
  rw [expTransform_logTransform hν hw] at e₁ e₂
  rw [← e₁, ← e₂, h]

/-- **Uniqueness of the linear generator from nonlinear Chernoff data.** The hypotheses `hfirst`
are the probe-wise form of the first-order Chernoff estimate (`chernoff_power_first_order`). -/
theorem coleHopf_generator_unique {ν : ℝ} (hν : ν ≠ 0)
    (F₁ F₂ : ℝ → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (L₁ L₂ : (X → ℝ) →ₗ[ℝ] (X → ℝ)) {δ : ℝ} (hδ : 0 < δ)
    (hpos₁ : ∀ τ, 0 < τ → StrictlyPositive (F₁ τ)) (hpos₂ : ∀ τ, 0 < τ → StrictlyPositive (F₂ τ))
    (hfirst₁ : ∀ w : X → ℝ, (∀ x, 0 < w x) → ∃ C, ∀ t, 0 < t → t ≤ δ → ∀ n : ℕ, 0 < n →
      ∀ x, |(F₁ (t / n) ^ n) w x - w x - t * L₁ w x| ≤ C * t ^ 2)
    (hfirst₂ : ∀ w : X → ℝ, (∀ x, 0 < w x) → ∃ C, ∀ t, 0 < t → t ≤ δ → ∀ n : ℕ, 0 < n →
      ∀ x, |(F₂ (t / n) ^ n) w x - w x - t * L₂ w x| ≤ C * t ^ 2)
    (hdata : ∀ u : X → ℝ, ∀ ε > 0, ∃ t, 0 < t ∧ t < ε ∧ ∃ n : ℕ, 0 < n ∧
      (coleHopf ν (F₁ (t / n)))^[n] u = (coleHopf ν (F₂ (t / n)))^[n] u) :
    L₁ = L₂ := by
  refine linearMap_eq_of_eq_on_pos L₁ L₂ fun w hw => ?_
  obtain ⟨C₁, hC₁⟩ := hfirst₁ w hw
  obtain ⟨C₂, hC₂⟩ := hfirst₂ w hw
  funext x
  rw [← sub_eq_zero, ← abs_eq_zero]
  set B := |C₁| + |C₂|
  refine ChernoffProductNotes.InverseChernoff.eq_zero_of_le_small (δ := δ) (B := B)
    (by positivity) (fun ε hε => ?_) (abs_nonneg _)
  obtain ⟨t, ht0, htε, n, hn, heq⟩ := hdata (logTransform ν w) (min ε δ) (lt_min hε hδ)
  have htδ : t ≤ δ := (lt_of_lt_of_le htε (min_le_right _ _)).le
  refine ⟨t, ht0, lt_of_lt_of_le htε (min_le_left _ _), htδ, ?_⟩
  have hτ : 0 < t / n := div_pos ht0 (by exact_mod_cast hn)
  have d₁ := coleHopf_data_transfer hν (hpos₁ _ hτ) n (logTransform ν w)
  have d₂ := coleHopf_data_transfer hν (hpos₂ _ hτ) n (logTransform ν w)
  rw [expTransform_logTransform hν hw] at d₁ d₂
  have hlin : (F₁ (t / n) ^ n) w x = (F₂ (t / n) ^ n) w x := by rw [← d₁, ← d₂, heq]
  have e₁ := hC₁ t ht0 htδ n hn x
  have e₂ := hC₂ t ht0 htδ n hn x
  have hdec : t * (L₁ w x - L₂ w x) =
      -((F₁ (t / n) ^ n) w x - w x - t * L₁ w x) + ((F₂ (t / n) ^ n) w x - w x - t * L₂ w x) := by
    rw [hlin]; ring
  have key : t * |L₁ w x - L₂ w x| ≤ t * (t * B) := by
    rw [← abs_of_pos ht0, ← abs_mul, abs_of_pos ht0, hdec]
    calc _ ≤ |-((F₁ (t / n) ^ n) w x - w x - t * L₁ w x)| +
          |(F₂ (t / n) ^ n) w x - w x - t * L₂ w x| := abs_add_le _ _
      _ ≤ C₁ * t ^ 2 + C₂ * t ^ 2 := by rw [abs_neg]; exact add_le_add e₁ e₂
      _ ≤ |C₁| * t ^ 2 + |C₂| * t ^ 2 := by
          gcongr <;> exact le_abs_self _
      _ = t * (t * B) := by ring
  exact le_of_mul_le_mul_left key ht0

/-- **Quantitative inverse stability through the Cole–Hopf transform.** If the nonlinear data of
two schemes at the probe `u = −ν log w` differ by at most `ε` and are bounded below by `−R`, and
the linear schemes satisfy probe-wise first-order bounds with constants `Q₁, Q₂`, then the linear
generators differ at `w` by at most `e^{R/ν} ε / (ν t) + t (Q₁ + Q₂)`. -/
theorem coleHopf_inverse_stability {ν : ℝ} (hν : 0 < ν) {G₁ G₂ L₁ L₂ : (X → ℝ) →ₗ[ℝ] (X → ℝ)}
    (hG₁ : StrictlyPositive G₁) (hG₂ : StrictlyPositive G₂) {w : X → ℝ} (hw : ∀ x, 0 < w x)
    {t R ε Q₁ Q₂ : ℝ} (ht : 0 < t)
    (hR₁ : ∀ x, -R ≤ coleHopf ν G₁ (logTransform ν w) x)
    (hR₂ : ∀ x, -R ≤ coleHopf ν G₂ (logTransform ν w) x)
    (hε : ∀ x, |coleHopf ν G₁ (logTransform ν w) x - coleHopf ν G₂ (logTransform ν w) x| ≤ ε)
    (hQ₁ : ∀ x, |G₁ w x - w x - t * L₁ w x| ≤ Q₁ * t ^ 2)
    (hQ₂ : ∀ x, |G₂ w x - w x - t * L₂ w x| ≤ Q₂ * t ^ 2) (x : X) :
    |L₁ w x - L₂ w x| ≤ Real.exp (R / ν) * ε / (ν * t) + t * (Q₁ + Q₂) := by
  set V₁ := coleHopf ν G₁ (logTransform ν w)
  set V₂ := coleHopf ν G₂ (logTransform ν w)
  have e₁ := congrFun (expTransform_coleHopf hν.ne' hG₁ (logTransform ν w)) x
  have e₂ := congrFun (expTransform_coleHopf hν.ne' hG₂ (logTransform ν w)) x
  rw [expTransform_logTransform hν.ne' hw] at e₁ e₂
  simp only [expTransform] at e₁ e₂
  -- the linear data differ by at most `e^{R/ν} ε / ν`
  have hb₁ : -V₁ x / ν ≤ R / ν := div_le_div_of_nonneg_right (by linarith [hR₁ x]) hν.le
  have hb₂ : -V₂ x / ν ≤ R / ν := div_le_div_of_nonneg_right (by linarith [hR₂ x]) hν.le
  have hlin : |G₁ w x - G₂ w x| ≤ Real.exp (R / ν) * ε / ν := by
    rw [← e₁, ← e₂]
    refine (abs_exp_sub_exp_le hb₁ hb₂).trans ?_
    have : |-V₁ x / ν - -V₂ x / ν| = |V₁ x - V₂ x| / ν := by
      rw [show -V₁ x / ν - -V₂ x / ν = -(V₁ x - V₂ x) / ν by ring, abs_div, abs_neg,
        abs_of_pos hν]
    rw [this, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hε x) hν.le)
      (Real.exp_pos _).le
  have hdec : t * (L₁ w x - L₂ w x) = (G₁ w x - G₂ w x)
      - (G₁ w x - w x - t * L₁ w x) + (G₂ w x - w x - t * L₂ w x) := by ring
  have key : t * |L₁ w x - L₂ w x| ≤ Real.exp (R / ν) * ε / ν + Q₁ * t ^ 2 + Q₂ * t ^ 2 := by
    rw [← abs_of_pos ht, ← abs_mul, abs_of_pos ht, hdec]
    have h3 := abs_add_le ((G₁ w x - G₂ w x) - (G₁ w x - w x - t * L₁ w x))
      (G₂ w x - w x - t * L₂ w x)
    have h4 := abs_sub (G₁ w x - G₂ w x) (G₁ w x - w x - t * L₁ w x)
    linarith [hQ₁ x, hQ₂ x]
  rw [show Real.exp (R / ν) * ε / (ν * t) + t * (Q₁ + Q₂) =
      (Real.exp (R / ν) * ε / ν + Q₁ * t ^ 2 + Q₂ * t ^ 2) / t by field_simp; ring]
  rw [le_div_iff₀ ht]
  linarith

/-- The nonlinear (Cole–Hopf) generator `N(u) = −ν L(e^{−u/ν}) / e^{−u/ν}`. -/
noncomputable def coleHopfGen (ν : ℝ) (L : (X → ℝ) →ₗ[ℝ] (X → ℝ)) (u : X → ℝ) : X → ℝ :=
  fun x => -ν * (L (expTransform ν u) x / expTransform ν u x)

/-- The nonlinear Chernoff trajectory `t ↦ CH_{G_t} u` has right derivative `N(u)` at `0`
whenever the linear trajectory `t ↦ G_t w` (with `G_0 w = w`) has right derivative `L w`. -/
theorem hasDerivWithinAt_coleHopf {ν : ℝ} (G : ℝ → (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (L : (X → ℝ) →ₗ[ℝ] (X → ℝ)) (u : X → ℝ) (x : X)
    (h0 : G 0 (expTransform ν u) = expTransform ν u)
    (hd : HasDerivWithinAt (fun t => G t (expTransform ν u) x) (L (expTransform ν u) x) (Ici 0) 0) :
    HasDerivWithinAt (fun t => coleHopf ν (G t) u x) (coleHopfGen ν L u x) (Ici 0) 0 := by
  have hne : G 0 (expTransform ν u) x ≠ 0 := by rw [h0]; exact (expTransform_pos ν u x).ne'
  have := (hd.log hne).const_mul (-ν)
  rw [h0] at this
  exact this

/-- The nonlinear generator determines the linear one. -/
theorem coleHopfGen_unique {ν : ℝ} (hν : ν ≠ 0) {L₁ L₂ : (X → ℝ) →ₗ[ℝ] (X → ℝ)}
    (h : ∀ u, coleHopfGen ν L₁ u = coleHopfGen ν L₂ u) : L₁ = L₂ := by
  refine linearMap_eq_of_eq_on_pos L₁ L₂ fun w hw => ?_
  funext x
  have h1 := congrFun (h (logTransform ν w)) x
  simp only [coleHopfGen, expTransform_logTransform hν hw] at h1
  have hw0 := (hw x).ne'
  have := mul_left_cancel₀ (neg_ne_zero.mpr hν) h1
  field_simp at this
  exact this

/-- **Gauge: deterministic transport is blind to the viscosity.** For a composition operator
`P w = w ∘ φ`, `CH_P u = u ∘ φ` for every `ν ≠ 0`. -/
theorem coleHopf_funLeft {ν : ℝ} (hν : ν ≠ 0) (φ : X → X) (u : X → ℝ) :
    coleHopf ν (LinearMap.funLeft ℝ ℝ φ) u = u ∘ φ := by
  funext x
  simp only [coleHopf, logTransform, LinearMap.funLeft_apply, Function.comp_apply, expTransform,
    Real.log_exp]
  field_simp

/-- **Scaling covariance**: `CH^{ν}_P u = ν · CH^{1}_P (u/ν)`. Viscosity and probe amplitude
enter only through `u/ν`. -/
theorem coleHopf_scaling (ν : ℝ) (P : (X → ℝ) →ₗ[ℝ] (X → ℝ)) (u : X → ℝ) :
    coleHopf ν P u = fun x => ν * coleHopf 1 P (fun y => u y / ν) x := by
  have e : expTransform 1 (fun y => u y / ν) = expTransform ν u := by
    funext y; simp only [expTransform, div_one]; ring_nf
  funext x
  simp only [coleHopf, logTransform, e]
  ring

end ColeHopf

/-! ## B. The viscosity on the circle -/

section Viscosity

open ChernoffProductNotes.InverseChernoff

/-- The Cole–Hopf generator of `L = a∂² + b∂ + c` acting on `u : ℝ → ℝ`. -/
noncomputable def chOp (ν : ℝ) (a b c : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -ν * (secondOrderOp a b c (fun y => Real.exp (-u y / ν)) x / Real.exp (-u x / ν))

/-- **Viscous Hamilton–Jacobi generator**: `N(u) = a u'' + b u' − (a/ν) u'² − ν c`. -/
theorem chOp_eq {ν : ℝ} (hν : ν ≠ 0) (a b c : ℝ → ℝ) {u u₁ u₂ : ℝ → ℝ}
    (hu : ∀ y, HasDerivAt u (u₁ y) y) (hu₁ : ∀ y, HasDerivAt u₁ (u₂ y) y) (x : ℝ) :
    chOp ν a b c u x = a x * u₂ x + b x * u₁ x - a x / ν * u₁ x ^ 2 - ν * c x := by
  have hg : ∀ y, HasDerivAt (fun y => Real.exp (-u y / ν))
      (Real.exp (-u y / ν) * (-u₁ y / ν)) y := fun y => ((hu y).neg.div_const ν).exp
  have hd1 : deriv (fun y => Real.exp (-u y / ν)) = fun y => Real.exp (-u y / ν) * (-u₁ y / ν) :=
    funext fun y => (hg y).deriv
  have hg2 : HasDerivAt (fun y => Real.exp (-u y / ν) * (-u₁ y / ν))
      (Real.exp (-u x / ν) * (-u₁ x / ν) * (-u₁ x / ν) + Real.exp (-u x / ν) * (-u₂ x / ν)) x :=
    (hg x).mul ((hu₁ x).neg.div_const ν)
  have hE := (Real.exp_pos (-u x / ν)).ne'
  simp only [chOp, secondOrderOp, hd1, hg2.deriv]
  field_simp
  ring

lemma hasDerivAt_scos (s y : ℝ) : HasDerivAt (fun y => s * Real.cos y) (s * -Real.sin y) y :=
  (Real.hasDerivAt_cos y).const_mul s

lemma hasDerivAt_scos' (s y : ℝ) :
    HasDerivAt (fun y => s * -Real.sin y) (s * -Real.cos y) y :=
  (Real.hasDerivAt_sin y).neg.const_mul s

lemma hasDerivAt_ssin (s y : ℝ) : HasDerivAt (fun y => s * Real.sin y) (s * Real.cos y) y :=
  (Real.hasDerivAt_sin y).const_mul s

lemma hasDerivAt_ssin' (s y : ℝ) :
    HasDerivAt (fun y => s * Real.cos y) (s * -Real.sin y) y :=
  (Real.hasDerivAt_cos y).const_mul s

theorem chOp_cos {ν : ℝ} (hν : ν ≠ 0) (a b c : ℝ → ℝ) (s x : ℝ) :
    chOp ν a b c (fun y => s * Real.cos y) x =
      -s * a x * Real.cos x - s * b x * Real.sin x - a x / ν * s ^ 2 * Real.sin x ^ 2
        - ν * c x := by
  rw [chOp_eq hν a b c (hasDerivAt_scos s) (hasDerivAt_scos' s)]
  ring

theorem chOp_sin {ν : ℝ} (hν : ν ≠ 0) (a b c : ℝ → ℝ) (s x : ℝ) :
    chOp ν a b c (fun y => s * Real.sin y) x =
      -s * a x * Real.sin x + s * b x * Real.cos x - a x / ν * s ^ 2 * Real.cos x ^ 2
        - ν * c x := by
  rw [chOp_eq hν a b c (hasDerivAt_ssin s) (hasDerivAt_ssin' s)]
  ring

theorem chOp_zero {ν : ℝ} (hν : ν ≠ 0) (a b c : ℝ → ℝ) (x : ℝ) :
    chOp ν a b c (fun _ => 0) x = -ν * c x := by
  rw [chOp_eq hν a b c (u₁ := fun _ => 0) (u₂ := fun _ => 0) (fun y => hasDerivAt_const y 0)
    (fun y => hasDerivAt_const y 0)]
  ring

/-- **Explicit reconstruction of `(a, b, a/ν, νc)` from the five probes `0, ±s cos, ±s sin`.** -/
theorem torus_viscosity_reconstruction {ν : ℝ} (hν : ν ≠ 0) (a b c : ℝ → ℝ) {s : ℝ} (hs : s ≠ 0)
    (x : ℝ) :
    let N := fun u : ℝ → ℝ => chOp ν a b c u x
    let Dc := (N (fun y => s * Real.cos y) - N (fun y => -s * Real.cos y)) / (2 * s)
    let Ds := (N (fun y => s * Real.sin y) - N (fun y => -s * Real.sin y)) / (2 * s)
    a x = -(Dc * Real.cos x + Ds * Real.sin x) ∧
    b x = Ds * Real.cos x - Dc * Real.sin x ∧
    a x / ν = (2 * N (fun _ => 0) - (N (fun y => s * Real.cos y) + N (fun y => -s * Real.cos y)
        + N (fun y => s * Real.sin y) + N (fun y => -s * Real.sin y)) / 2) / s ^ 2 ∧
    ν * c x = -N (fun _ => 0) := by
  intro N Dc Ds
  have hc1 := chOp_cos hν a b c s x
  have hc2 := chOp_cos hν a b c (-s) x
  have hs1 := chOp_sin hν a b c s x
  have hs2 := chOp_sin hν a b c (-s) x
  have h0 := chOp_zero hν a b c x
  have hDc : Dc = -a x * Real.cos x - b x * Real.sin x := by
    simp only [Dc, N, hc1, hc2]; field_simp; ring
  have hDs : Ds = -a x * Real.sin x + b x * Real.cos x := by
    simp only [Ds, N, hs1, hs2]; field_simp; ring
  have pyth := Real.sin_sq_add_cos_sq x
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hDc, hDs]; linear_combination (-a x) * pyth
  · rw [hDc, hDs]; linear_combination (-b x) * pyth
  · simp only [N, hc1, hc2, hs1, hs2, h0]
    field_simp
    linear_combination (-(a x * s ^ 2 * 2)) * pyth
  · simp only [N, h0]; ring

/-- The five probes `0, ±cos, ±sin`. -/
noncomputable def viscosityProbe : Fin 5 → ℝ → ℝ :=
  ![fun _ => 0, fun y => 1 * Real.cos y, fun y => -1 * Real.cos y, fun y => 1 * Real.sin y,
    fun y => -1 * Real.sin y]

/-- **Identifiability of the viscosity**: the Cole–Hopf generator on the five probes determines
`(ν, a, b, c)` as soon as `a` does not vanish identically. -/
theorem torus_viscosity_unique {ν₁ ν₂ : ℝ} (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0)
    (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ → ℝ) (ha : ∃ x₀, a₁ x₀ ≠ 0)
    (h : ∀ m x, chOp ν₁ a₁ b₁ c₁ (viscosityProbe m) x = chOp ν₂ a₂ b₂ c₂ (viscosityProbe m) x) :
    ν₁ = ν₂ ∧ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have h0 : ∀ x, chOp ν₁ a₁ b₁ c₁ (fun _ => 0) x = chOp ν₂ a₂ b₂ c₂ (fun _ => 0) x := h 0
  have h1 : ∀ x, chOp ν₁ a₁ b₁ c₁ (fun y => 1 * Real.cos y) x =
      chOp ν₂ a₂ b₂ c₂ (fun y => 1 * Real.cos y) x := h 1
  have h2 : ∀ x, chOp ν₁ a₁ b₁ c₁ (fun y => -1 * Real.cos y) x =
      chOp ν₂ a₂ b₂ c₂ (fun y => -1 * Real.cos y) x := h 2
  have h3 : ∀ x, chOp ν₁ a₁ b₁ c₁ (fun y => 1 * Real.sin y) x =
      chOp ν₂ a₂ b₂ c₂ (fun y => 1 * Real.sin y) x := h 3
  have h4 : ∀ x, chOp ν₁ a₁ b₁ c₁ (fun y => -1 * Real.sin y) x =
      chOp ν₂ a₂ b₂ c₂ (fun y => -1 * Real.sin y) x := h 4
  have R₁ := fun x => torus_viscosity_reconstruction hν₁ a₁ b₁ c₁ one_ne_zero x
  have R₂ := fun x => torus_viscosity_reconstruction hν₂ a₂ b₂ c₂ one_ne_zero x
  simp only at R₁ R₂
  have ha' : a₁ = a₂ := funext fun x => by
    rw [(R₁ x).1, (R₂ x).1, h1, h2, h3, h4]
  have hb' : b₁ = b₂ := funext fun x => by
    rw [(R₁ x).2.1, (R₂ x).2.1, h1, h2, h3, h4]
  obtain ⟨x₀, hx₀⟩ := ha
  have hq : a₁ x₀ / ν₁ = a₂ x₀ / ν₂ := by
    rw [(R₁ x₀).2.2.1, (R₂ x₀).2.2.1, h0, h1, h2, h3, h4]
  have hνeq : ν₁ = ν₂ := by
    rw [← ha', div_eq_div_iff hν₁ hν₂] at hq
    exact (mul_left_cancel₀ hx₀ hq).symm
  refine ⟨hνeq, ha', hb', funext fun x => ?_⟩
  have e := (R₁ x).2.2.2
  have e' := (R₂ x).2.2.2
  rw [h0 x, ← e', hνeq] at e
  exact mul_left_cancel₀ hν₂ e

/-- **Nonlinear inverse theorem for the viscous Hamilton–Jacobi scheme on the circle.** If the
observed nonlinear trajectories `V_i m t x` have the Cole–Hopf generators as right derivatives at
`t = 0` and coincide on `[0, δ)` for the five probes, then `(ν, a, b, c)` coincide. -/
theorem inverse_coleHopf_torus_full {ν₁ ν₂ : ℝ} (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0)
    (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ → ℝ) (ha : ∃ x₀, a₁ x₀ ≠ 0) (V₁ V₂ : Fin 5 → ℝ → ℝ → ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (hder₁ : ∀ m x, HasDerivWithinAt (fun t => V₁ m t x)
      (chOp ν₁ a₁ b₁ c₁ (viscosityProbe m) x) (Ici 0) 0)
    (hder₂ : ∀ m x, HasDerivWithinAt (fun t => V₂ m t x)
      (chOp ν₂ a₂ b₂ c₂ (viscosityProbe m) x) (Ici 0) 0)
    (hdata : ∀ m x t, 0 ≤ t → t < δ → V₁ m t x = V₂ m t x) :
    ν₁ = ν₂ ∧ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ :=
  torus_viscosity_unique hν₁ hν₂ a₁ b₁ c₁ a₂ b₂ c₂ ha fun m x =>
    generator_value_of_trajectory hδ (hder₁ m x) (hder₂ m x) (fun t ht htδ => hdata m x t ht htδ)

/-- **Amplitude–stability trade-off**: an `ε`-perturbation of the five generator values moves the
estimate `(2N₀ − (N₁+N₂+N₃+N₄)/2)/s²` of `a/ν` by at most `4ε/s²`. -/
theorem viscosity_estimate_stability {N Ñ : Fin 5 → ℝ} {ε s : ℝ} (hs : s ≠ 0)
    (hε : ∀ i, |Ñ i - N i| ≤ ε) :
    |(2 * Ñ 0 - (Ñ 1 + Ñ 2 + Ñ 3 + Ñ 4) / 2) / s ^ 2 -
      (2 * N 0 - (N 1 + N 2 + N 3 + N 4) / 2) / s ^ 2| ≤ 4 * ε / s ^ 2 := by
  have hs2 : 0 < s ^ 2 := by positivity
  rw [← sub_div, abs_div, abs_of_pos hs2]
  refine div_le_div_of_nonneg_right ?_ hs2.le
  have e : 2 * Ñ 0 - (Ñ 1 + Ñ 2 + Ñ 3 + Ñ 4) / 2 - (2 * N 0 - (N 1 + N 2 + N 3 + N 4) / 2) =
      2 * (Ñ 0 - N 0) - ((Ñ 1 - N 1) + (Ñ 2 - N 2) + (Ñ 3 - N 3) + (Ñ 4 - N 4)) / 2 := by ring
  rw [e]
  have := hε 0; have := hε 1; have := hε 2; have := hε 3; have := hε 4
  rw [abs_le] at *
  constructor <;> linarith

/-- **Gauge for first-order operators**: if `a ≡ 0`, only `νc` is identifiable; `ν` is not. -/
theorem chOp_first_order_gauge {ν ν' : ℝ} (hν : ν ≠ 0) (hν' : ν' ≠ 0) (b c : ℝ → ℝ)
    {u u₁ u₂ : ℝ → ℝ} (hu : ∀ y, HasDerivAt u (u₁ y) y) (hu₁ : ∀ y, HasDerivAt u₁ (u₂ y) y)
    (x : ℝ) :
    chOp ν (fun _ => 0) b c u x = chOp ν' (fun _ => 0) b (fun y => ν * c y / ν') u x := by
  rw [chOp_eq hν _ b c hu hu₁, chOp_eq hν' _ b _ hu hu₁]
  field_simp
  ring

end Viscosity

/-! ## C. The porous-medium exponent -/

section Porous

variable {X : Type*}

/-- The porous-medium generator `N_m(u) = D(u^m)` for a linear operator `D`. -/
noncomputable def porousOp (D : (X → ℝ) →ₗ[ℝ] (X → ℝ)) (m : ℝ) (u : X → ℝ) : X → ℝ :=
  D (fun x => u x ^ m)

/-- **Homogeneity**: `N_m(κu) = κ^m N_m(u)` for `κ ≥ 0`, `u ≥ 0`. -/
theorem porousOp_homogeneous (D : (X → ℝ) →ₗ[ℝ] (X → ℝ)) (m : ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    {u : X → ℝ} (hu : ∀ x, 0 ≤ u x) :
    porousOp D m (fun x => κ * u x) = κ ^ m • porousOp D m u := by
  have : (fun x => (κ * u x) ^ m) = κ ^ m • fun x => u x ^ m := by
    funext x; simp [Real.mul_rpow hκ (hu x)]
  simp only [porousOp, this, map_smul]

/-- **Explicit exponent reconstruction**: `m = log(N(κu)(x) / N(u)(x)) / log κ`. -/
theorem porous_exponent_reconstruction (D : (X → ℝ) →ₗ[ℝ] (X → ℝ)) (m : ℝ) {κ : ℝ}
    (hκ : 0 < κ) (hκ1 : κ ≠ 1) {u : X → ℝ} (hu : ∀ x, 0 ≤ u x) {x : X}
    (hN : porousOp D m u x ≠ 0) :
    m = Real.log (porousOp D m (fun y => κ * u y) x / porousOp D m u x) / Real.log κ := by
  rw [porousOp_homogeneous D m hκ.le hu, Pi.smul_apply, smul_eq_mul, mul_div_assoc,
    div_self hN, mul_one, Real.log_rpow hκ]
  field_simp [Real.log_ne_zero_of_pos_of_ne_one hκ hκ1]

/-- **Stability of the exponent estimate.** If the two generator values `A = N(u)(x) > 0` and
`B = N(κu)(x)` are observed with errors at most `ε < μ ≤ min(A, B)`, the estimate
`log(Bo/Ao)/log κ` differs from `m` by at most `2ε / ((μ − ε)|log κ|)`. -/
theorem porous_exponent_stability (D : (X → ℝ) →ₗ[ℝ] (X → ℝ)) (m : ℝ) {κ : ℝ}
    (hκ : 0 < κ) (hκ1 : κ ≠ 1) {u : X → ℝ} (hu : ∀ x, 0 ≤ u x) {x : X} {Ao Bo ε μ : ℝ}
    (hεμ : ε < μ) (hA : μ ≤ porousOp D m u x) (hB : μ ≤ porousOp D m (fun y => κ * u y) x)
    (hAo : |Ao - porousOp D m u x| ≤ ε) (hBo : |Bo - porousOp D m (fun y => κ * u y) x| ≤ ε) :
    |Real.log (Bo / Ao) / Real.log κ - m| ≤ 2 * ε / ((μ - ε) * |Real.log κ|) := by
  set A := porousOp D m u x
  set B := porousOp D m (fun y => κ * u y) x
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans hAo
  have hμε : 0 < μ - ε := by linarith
  have hA0 : 0 < A := by linarith
  have hlk : Real.log κ ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hκ hκ1
  have hm := porous_exponent_reconstruction D m hκ hκ1 hu hA0.ne'
  have hAol : μ - ε ≤ Ao := by rw [abs_le] at hAo; linarith
  have hBol : μ - ε ≤ Bo := by rw [abs_le] at hBo; linarith
  have hAl : μ - ε ≤ A := by linarith
  have hBl : μ - ε ≤ B := by linarith
  have hAo0 : 0 < Ao := by linarith
  have hBo0 : 0 < Bo := by linarith
  have hB0 : 0 < B := by linarith
  have l1 := abs_log_sub_log_le_div hμε hBol hBl
  have l2 := abs_log_sub_log_le_div hμε hAol hAl
  rw [hm, ← sub_div, Real.log_div hBo0.ne' hAo0.ne', Real.log_div hB0.ne' hA0.ne', abs_div]
  have hlk0 : 0 < |Real.log κ| := abs_pos.mpr hlk
  rw [div_le_div_iff₀ hlk0 (by positivity)]
  have hsum : |Real.log Bo - Real.log Ao - (Real.log B - Real.log A)| ≤ 2 * ε / (μ - ε) := by
    have e : Real.log Bo - Real.log Ao - (Real.log B - Real.log A) =
        (Real.log Bo - Real.log B) - (Real.log Ao - Real.log A) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have := div_le_div_of_nonneg_right hBo hμε.le
    have := div_le_div_of_nonneg_right hAo hμε.le
    rw [show 2 * ε / (μ - ε) = ε / (μ - ε) + ε / (μ - ε) by ring]
    linarith
  calc |Real.log Bo - Real.log Ao - (Real.log B - Real.log A)| * ((μ - ε) * |Real.log κ|)
      ≤ 2 * ε / (μ - ε) * ((μ - ε) * |Real.log κ|) :=
        mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = 2 * ε * |Real.log κ| := by field_simp

/-- **Joint identifiability of the exponent and the linear part.** If `D₁(u^{m₁}) = D₂(u^{m₂})`
for every strictly positive `u`, with `D₁ ≠ 0` and `m₁ ≠ 0`, then `m₁ = m₂` and `D₁ = D₂`. -/
theorem porous_joint_unique (D₁ D₂ : (X → ℝ) →ₗ[ℝ] (X → ℝ)) {m₁ m₂ : ℝ} (hm₁ : m₁ ≠ 0)
    (hD : D₁ ≠ 0)
    (h : ∀ u : X → ℝ, (∀ x, 0 < u x) → porousOp D₁ m₁ u = porousOp D₂ m₂ u) :
    m₁ = m₂ ∧ D₁ = D₂ := by
  -- a positive function `v` with `D₁ v ≠ 0`
  have root : ∀ (m : ℝ), m ≠ 0 → ∀ v : X → ℝ, (∀ x, 0 < v x) →
      (fun x => (v x ^ (1 / m)) ^ m) = v := fun m hm v hv => funext fun x => by
    rw [← Real.rpow_mul (hv x).le, one_div_mul_cancel hm, Real.rpow_one]
  obtain ⟨v, hv, hDv⟩ : ∃ v : X → ℝ, (∀ x, 0 < v x) ∧ D₁ v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hD (linearMap_eq_of_eq_on_pos D₁ 0 fun w hw => by simpa using hcon w hw)
  obtain ⟨x, hx⟩ : ∃ x, D₁ v x ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hDv (funext hcon)
  set u : X → ℝ := fun x => v x ^ (1 / m₁)
  have hu : ∀ x, 0 < u x := fun x => Real.rpow_pos_of_pos (hv x) _
  have hNu : porousOp D₁ m₁ u x ≠ 0 := by
    simp only [porousOp, u]; rw [root m₁ hm₁ v hv]; exact hx
  have hu2 : ∀ x, 0 < 2 * u x := fun x => by have := hu x; positivity
  have e1 := congrFun (h u hu) x
  have e2 := congrFun (h (fun y => 2 * u y) hu2) x
  rw [porousOp_homogeneous D₁ m₁ (by norm_num) (fun y => (hu y).le),
    porousOp_homogeneous D₂ m₂ (by norm_num) (fun y => (hu y).le)] at e2
  simp only [Pi.smul_apply, smul_eq_mul] at e2
  rw [← e1] at e2
  have hpow : (2 : ℝ) ^ m₁ = 2 ^ m₂ := mul_right_cancel₀ hNu e2
  have hmeq : m₁ = m₂ := by
    have := congrArg Real.log hpow
    rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at this
    exact mul_right_cancel₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne' this
  refine ⟨hmeq, linearMap_eq_of_eq_on_pos D₁ D₂ fun w hw => ?_⟩
  have := h (fun x => w x ^ (1 / m₁)) (fun x => Real.rpow_pos_of_pos (hw x) _)
  simp only [porousOp] at this
  rw [← hmeq, root m₁ hm₁ w hw] at this
  exact this

/-- **Gauge**: if `D` annihilates constants, constant probes carry no information on `m`. -/
theorem porousOp_const_gauge (D : (X → ℝ) →ₗ[ℝ] (X → ℝ)) (hD : D (fun _ => 1) = 0) (m κ : ℝ) :
    porousOp D m (fun _ => κ) = 0 := by
  have : (fun _ : X => κ ^ m) = κ ^ m • (fun _ : X => (1 : ℝ)) := by
    funext x; simp
  simp only [porousOp, this, map_smul, hD, smul_zero]

/-- Equal porous-medium trajectories with generators `N_{m_i}^{D_i}` on `[0, δ)` for every
strictly positive probe force `m₁ = m₂` and `D₁ = D₂`. -/
theorem inverse_porous_full (D₁ D₂ : (X → ℝ) →ₗ[ℝ] (X → ℝ)) {m₁ m₂ : ℝ} (hm₁ : m₁ ≠ 0)
    (hD : D₁ ≠ 0) (V₁ V₂ : (X → ℝ) → ℝ → X → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hder₁ : ∀ u, (∀ x, 0 < u x) → ∀ x,
      HasDerivWithinAt (fun t => V₁ u t x) (porousOp D₁ m₁ u x) (Ici 0) 0)
    (hder₂ : ∀ u, (∀ x, 0 < u x) → ∀ x,
      HasDerivWithinAt (fun t => V₂ u t x) (porousOp D₂ m₂ u x) (Ici 0) 0)
    (hdata : ∀ u, (∀ x, 0 < u x) → ∀ x t, 0 ≤ t → t < δ → V₁ u t x = V₂ u t x) :
    m₁ = m₂ ∧ D₁ = D₂ :=
  porous_joint_unique D₁ D₂ hm₁ hD fun u hu => funext fun x =>
    ChernoffProductNotes.InverseChernoff.generator_value_of_trajectory hδ (hder₁ u hu x)
      (hder₂ u hu x) (fun t ht htδ => hdata u hu x t ht htδ)

end Porous

end ChernoffProductNotes.InverseChernoffNonlinear
