import Mathlib
import ChernoffProductNotes.InverseChernoffFullTheorem

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option maxHeartbeats 1000000

/-!
# Inverse Chernoff theorem, Part B in several dimensions

This module extends Part B of `ChernoffProductNotes.InverseChernoffFullTheorem` (coefficients from
the generator action) to second-order operators on `ℝ^d` and `𝕋^d`, and makes precise what
trajectory data add to generator data.

**Formulation.** Coefficients are indexed by `CoeffIdx d = Sym2 (Fin d) ⊕ Fin d ⊕ Unit`
(`card = (d+1)(d+2)/2`, `card_coeffIdx`), and
`L_θ u (x) = ∑_{i ≤ j} a_{ij}(x) ∂_i∂_j u(x) + ∑ b_i(x) ∂_i u(x) + c(x) u(x) = θ x ⬝ᵥ jet u x`
(`diffOp`, `diffOp_eq`), with classical partial derivatives `pd` and the symmetrised second
derivative `pd2` (equal to `∂_i∂_j u` for `C²` functions).

**1. `ℝ^d`.** `coeff_reconstruction`: with the polynomial probes `1, y_k, y_k y_l` one has
`c = L1`, `b_k = L y_k − x_k L1`,
`a_{kl} = (L(y_k y_l) − x_l L y_k − x_k L y_l + x_k x_l L1)/m_{kl}` (`m_{kk} = 2`, else `1`);
`coeff_eq_of_polyProbe`, `coeff_unique_of_polyProbe`: pointwise and global uniqueness.
`exists_kernel_of_lt` (from `observation_not_injective_of_lt`) and `probe_count_sharp`: fewer than
`(d+1)(d+2)/2` probes never determine the coefficients, so `K_min = (d+1)(d+2)/2`.

**2. `𝕋^d`.** `mode_symbol_reconstruction`: for any frequency vector `k` the pair
`cos⟨k,x⟩, sin⟨k,x⟩` together with `1` recovers `Q_k = ∑ a_{ij} k_i k_j` and `B_k = ∑ b_i k_i`
by the one-dimensional formulas. `coeff_eq_of_torus_probes`: the `d² + d + 1` probes
`1, cos x_i, sin x_i, cos(x_i + x_j), sin(x_i + x_j)` determine all coefficients at every point
(`7` probes for `d = 2`). `torus_two_six_standard_probes_degenerate`: on `𝕋²`, the five probes
`1, cos x₁, sin x₁, cos x₂, sin x₂` plus any sixth periodic probe have a singular jet matrix at
some point (Rolle). Whether some other family of `6` periodic probes has an everywhere
invertible jet matrix on `𝕋²` is not decided here.

**3. Gauge fields.** `exists_continuous_orthogonal_field`: for `K < N` continuous jet fields
`X → ℝ^N` on any topological space there is a continuous field, nonzero somewhere, orthogonal to
all of them at every point. The construction is a generalised cross product (a determinant with
`r` jets at a point of maximal rank `r`, completed by a fixed basis); no compactness is needed.
`exists_gauge_in_open`: on a compact space the perturbed coefficients can be kept inside any open
set (e.g. an ellipticity cone) containing the original ones. `exists_continuous_coeff_gauge`: the
version for second-order operators on `ℝ^d`. `exists_bounded_elliptic_coeff_gauge`: on the
non-compact `ℝ^d` the normalised field `ε w/(1 + |w|²)` is bounded by `ε` everywhere and keeps a
uniformly elliptic principal symbol (`∑_{i ≤ j} a_{ij} k_i k_j ≥ c₀|k|²`) uniformly elliptic with
constant `c₀/2` as soon as `ε d(d+1) ≤ c₀`.

**4. Trajectory versus generator data (bounded generators).** `traj_eq_iff_pow_apply_eq`:
`e^{tL₁}u = e^{tL₂}u` on some `(0, δ)` iff `L₁^k u = L₂^k u` for all `k`.
`gauge_second_order`, `gauge_separated_by_trajectory`: a gauge `L − εP` with `P u = 0` has the
same generator datum on `u` but `(L − εP)² u = L² u − ε P(L u)`, so it is separated by the
trajectory as soon as `P(L u) ≠ 0`. `circle_gauge_pair_second_order`: for the two-probe gauge of
the circle (`P = ∂² + 1`, direction `(−1, 0, −1)`) and `L = ∂² + cos x`, the data on `cos` and
`sin` coincide while `(L'² cos)(0) − (L² cos)(0) = ε`.
-/

open Function Set Matrix Module Filter Topology

namespace ChernoffProductNotes.InverseChernoffMultiDim

open ChernoffProductNotes.InverseChernoff

/-! ## 1. Second-order operators on `ℝ^d`: jets, polynomial probes, reconstruction -/

section Jets

variable {d : ℕ}

/-- Index set of the coefficients of `L u = ∑_{i ≤ j} a_{ij} ∂_i∂_j u + ∑ b_i ∂_i u + c u`:
unordered pairs `{i, j}` (second order), `Fin d` (first order) and `Unit` (zeroth order). -/
abbrev CoeffIdx (d : ℕ) := Sym2 (Fin d) ⊕ Fin d ⊕ Unit

theorem card_coeffIdx (d : ℕ) : Fintype.card (CoeffIdx d) = secondOrderCoeffCount d := by
  rw [Fintype.card_sum, Fintype.card_sum, Sym2.card, Fintype.card_fin, Fintype.card_unit,
    Nat.choose_two_right, secondOrderCoeffCount, Nat.add_sub_cancel, mul_comm]
  exact (Nat.add_assoc _ _ _).symm

/-- Kronecker delta with real values. -/
def kd (i j : Fin d) : ℝ := if i = j then 1 else 0

/-- Classical partial derivative `∂_i u (x)`: derivative of `t ↦ u(x₁, …, t, …, x_d)` at `t = x_i`. -/
noncomputable def pd (i : Fin d) (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  deriv (fun t : ℝ => u (Function.update x i t)) (x i)

/-- Symmetrised second partial derivative `(∂_i∂_j u + ∂_j∂_i u)/2` indexed by the pair `{i, j}`.
For `C²` functions it equals `∂_i∂_j u`. -/
noncomputable def pd2 (s : Sym2 (Fin d)) (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  Sym2.lift ⟨fun i j => (pd i (pd j u) x + pd j (pd i u) x) / 2, fun i j => by ring⟩ s

/-- The `2`-jet `(∂_s u (x))_{s}, (∂_i u (x))_i, u(x)` of `u` at `x`, indexed by `CoeffIdx d`. -/
noncomputable def jet (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : CoeffIdx d → ℝ :=
  Sum.elim (fun s => pd2 s u x) (Sum.elim (fun i => pd i u x) (fun _ => u x))

/-- The second-order operator with coefficient field `θ x : CoeffIdx d → ℝ`:
`L_θ u (x) = θ x ⬝ᵥ jet u x`. -/
noncomputable def diffOp (θ : (Fin d → ℝ) → CoeffIdx d → ℝ) (u : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  θ x ⬝ᵥ jet u x

theorem diffOp_eq (θ : (Fin d → ℝ) → CoeffIdx d → ℝ) (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    diffOp θ u x = ∑ s, θ x (Sum.inl s) * pd2 s u x + ∑ i, θ x (Sum.inr (Sum.inl i)) * pd i u x
      + θ x (Sum.inr (Sum.inr ())) * u x := by
  simp [diffOp, jet, dotProduct, Fintype.sum_sum_type, add_assoc]

/-- On the pair `{i, j}` the coefficient multiplies `∂_i∂_j u`. -/
theorem pd2_mk (i j : Fin d) (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    pd2 s(i, j) u x = (pd i (pd j u) x + pd j (pd i u) x) / 2 := by
  simp [pd2]

lemma pd_affine (i k l : Fin d) (α β γ : ℝ) (x : Fin d → ℝ) :
    pd i (fun y => α * y k + β * y l + γ) x = α * kd k i + β * kd l i := by
  unfold pd kd
  by_cases hk : k = i <;> by_cases hl : l = i <;> simp [hk, hl]
  rw [show (fun y : ℝ => α * y + β * y) = fun y => (α + β) * y from funext fun y => by ring]
  simp

lemma pd_const (i : Fin d) (γ : ℝ) (x : Fin d → ℝ) : pd i (fun _ => γ) x = 0 := by
  simp [pd]

lemma pd_coord (i k : Fin d) (x : Fin d → ℝ) : pd i (fun y => y k) x = kd k i := by
  have := pd_affine i k k 1 0 0 x
  simp only [one_mul, zero_mul, add_zero] at this
  exact this

lemma pd_coord_mul (i k l : Fin d) (x : Fin d → ℝ) :
    pd i (fun y => y k * y l) x = kd k i * x l + kd l i * x k := by
  unfold pd kd
  by_cases hk : k = i <;> by_cases hl : l = i <;> simp [hk, hl]

lemma pd_pd_coord_mul (i j k l : Fin d) (x : Fin d → ℝ) :
    pd i (pd j (fun y => y k * y l)) x = kd k j * kd l i + kd l j * kd k i := by
  have h : pd j (fun y => y k * y l) = fun y => kd k j * y l + kd l j * y k + 0 := by
    funext y; rw [pd_coord_mul]; ring
  rw [h, pd_affine]

lemma pd_pd_coord (i j k : Fin d) (x : Fin d → ℝ) : pd i (pd j (fun y => y k)) x = 0 := by
  have h : pd j (fun y => y k) = fun _ => kd k j := by funext y; rw [pd_coord]
  rw [h, pd_const]

lemma pd_pd_const (i j : Fin d) (γ : ℝ) (x : Fin d → ℝ) : pd i (pd j (fun _ => γ)) x = 0 := by
  have h : pd j (fun _ : Fin d → ℝ => γ) = fun _ => 0 := by funext y; rw [pd_const]
  rw [h, pd_const]

/-- The symmetric polynomial probe `y ↦ y_k y_l` indexed by the pair `{k, l}`. -/
def quadProbe (s : Sym2 (Fin d)) : (Fin d → ℝ) → ℝ :=
  Sym2.lift ⟨fun k l => fun y => y k * y l, fun k l => by funext y; ring⟩ s

/-- Multiplicity `2` on the diagonal pair `{k, k}` and `1` off the diagonal. -/
def pairMult (s : Sym2 (Fin d)) : ℝ := if s.IsDiag then 2 else 1

/-- The `(d+1)(d+2)/2` polynomial probes `y_k y_l (k ≤ l)`, `y_k`, `1`, indexed by `CoeffIdx d`. -/
def polyProbe : CoeffIdx d → (Fin d → ℝ) → ℝ :=
  Sum.elim quadProbe (Sum.elim (fun k y => y k) (fun _ _ => 1))

lemma pd2_quadProbe (s t : Sym2 (Fin d)) (x : Fin d → ℝ) :
    pd2 t (quadProbe s) x = if t = s then pairMult s else 0 := by
  induction s using Sym2.ind with
  | _ k l =>
  induction t using Sym2.ind with
  | _ i j =>
  simp only [quadProbe, Sym2.lift_mk, pd2_mk, pd_pd_coord_mul, pairMult, Sym2.mk_isDiag_iff,
    Sym2.eq_iff, kd]
  by_cases h1 : k = i <;> by_cases h2 : l = j <;> by_cases h3 : k = j <;> by_cases h4 : l = i <;>
    by_cases h5 : k = l <;> simp_all <;> grind

lemma pd2_coord (t : Sym2 (Fin d)) (k : Fin d) (x : Fin d → ℝ) : pd2 t (fun y => y k) x = 0 := by
  induction t using Sym2.ind with
  | _ i j => simp [pd2_mk, pd_pd_coord]

lemma pd2_const (t : Sym2 (Fin d)) (γ : ℝ) (x : Fin d → ℝ) : pd2 t (fun _ => γ) x = 0 := by
  induction t using Sym2.ind with
  | _ i j => simp [pd2_mk, pd_pd_const]

variable (θ : (Fin d → ℝ) → CoeffIdx d → ℝ)

/-- `c(x)`, the zeroth-order coefficient. -/
abbrev cC (x : Fin d → ℝ) : ℝ := θ x (Sum.inr (Sum.inr ()))
/-- `b_k(x)`, the first-order coefficients. -/
abbrev bC (x : Fin d → ℝ) (k : Fin d) : ℝ := θ x (Sum.inr (Sum.inl k))
/-- `a_{kl}(x)`, the second-order coefficients indexed by unordered pairs. -/
abbrev aC (x : Fin d → ℝ) (s : Sym2 (Fin d)) : ℝ := θ x (Sum.inl s)

theorem diffOp_one (x : Fin d → ℝ) : diffOp θ (fun _ => 1) x = cC θ x := by
  simp [diffOp_eq, pd2_const, pd_const]

theorem diffOp_coord (k : Fin d) (x : Fin d → ℝ) :
    diffOp θ (fun y => y k) x = bC θ x k + cC θ x * x k := by
  simp [diffOp_eq, pd2_coord, pd_coord, kd]

theorem diffOp_quad (k l : Fin d) (x : Fin d → ℝ) :
    diffOp θ (quadProbe s(k, l)) x = pairMult s(k, l) * aC θ x s(k, l) + bC θ x k * x l
      + bC θ x l * x k + cC θ x * (x k * x l) := by
  rw [diffOp_eq]
  simp_rw [pd2_quadProbe, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [quadProbe, Sym2.lift_mk, pd_coord_mul, kd, mul_add, Finset.sum_add_distrib,
    ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

lemma pairMult_ne_zero (s : Sym2 (Fin d)) : pairMult s ≠ 0 := by
  unfold pairMult; split_ifs <;> norm_num

/-- **Explicit pointwise reconstruction on `ℝ^d`** from the `(d+1)(d+2)/2` probes
`1, y_k, y_k y_l`: `c = L1`, `b_k = L y_k − x_k L1`, and
`a_{kl} = (L(y_k y_l) − x_l L y_k − x_k L y_l + x_k x_l L1) / m_{kl}` with `m_{kk} = 2`,
`m_{kl} = 1` for `k ≠ l`. -/
theorem coeff_reconstruction (x : Fin d → ℝ) (k l : Fin d) :
    cC θ x = diffOp θ (fun _ => 1) x ∧
    bC θ x k = diffOp θ (fun y => y k) x - x k * diffOp θ (fun _ => 1) x ∧
    aC θ x s(k, l) = (diffOp θ (quadProbe s(k, l)) x - x l * diffOp θ (fun y => y k) x
        - x k * diffOp θ (fun y => y l) x + x k * x l * diffOp θ (fun _ => 1) x)
        / pairMult s(k, l) := by
  rw [diffOp_one, diffOp_coord, diffOp_coord, diffOp_quad]
  refine ⟨rfl, by ring, ?_⟩
  rw [eq_div_iff (pairMult_ne_zero _)]
  ring

/-- **Pointwise uniqueness**: the action on the polynomial probes at a point `x` determines all
coefficients at `x`. -/
theorem coeff_eq_of_polyProbe (θ₁ θ₂ : (Fin d → ℝ) → CoeffIdx d → ℝ) (x : Fin d → ℝ)
    (h : ∀ m, diffOp θ₁ (polyProbe m) x = diffOp θ₂ (polyProbe m) x) : θ₁ x = θ₂ x := by
  have h1 : diffOp θ₁ (fun _ => 1) x = diffOp θ₂ (fun _ => 1) x := h (Sum.inr (Sum.inr ()))
  have hc : ∀ k, diffOp θ₁ (fun y => y k) x = diffOp θ₂ (fun y => y k) x :=
    fun k => h (Sum.inr (Sum.inl k))
  have hq : ∀ s, diffOp θ₁ (quadProbe s) x = diffOp θ₂ (quadProbe s) x := fun s => h (Sum.inl s)
  funext idx
  rcases idx with s | k | ⟨⟩
  · induction s using Sym2.ind with
    | _ k l =>
      have e₁ := (coeff_reconstruction θ₁ x k l).2.2
      have e₂ := (coeff_reconstruction θ₂ x k l).2.2
      simp only [aC] at e₁ e₂
      rw [e₁, e₂, h1, hc, hc, hq]
  · have e₁ := (coeff_reconstruction θ₁ x k k).2.1
    have e₂ := (coeff_reconstruction θ₂ x k k).2.1
    simp only [bC] at e₁ e₂
    rw [e₁, e₂, h1, hc]
  · rw [diffOp_one, diffOp_one] at h1
    exact h1

/-- **Global uniqueness**: equal action on the polynomial probes forces equal coefficients. -/
theorem coeff_unique_of_polyProbe (θ₁ θ₂ : (Fin d → ℝ) → CoeffIdx d → ℝ)
    (h : ∀ m x, diffOp θ₁ (polyProbe m) x = diffOp θ₂ (polyProbe m) x) : θ₁ = θ₂ :=
  funext fun x => coeff_eq_of_polyProbe θ₁ θ₂ x fun m => h m x

/-- Jet-level counting: fewer than `card ι` linear observations `θ ↦ θ ⬝ᵥ J m` have a common
nonzero kernel vector (via `observation_not_injective_of_lt`). -/
theorem exists_kernel_of_lt {ι : Type*} [Fintype ι] {K : ℕ} (J : Fin K → ι → ℝ)
    (hK : K < Fintype.card ι) : ∃ θ : ι → ℝ, θ ≠ 0 ∧ ∀ m, θ ⬝ᵥ J m = 0 := by
  classical
  set e := Fintype.equivFin ι
  let Obs : (Fin (Fintype.card ι) → ℝ) →ₗ[ℝ] (Fin K → ℝ) :=
    { toFun := fun φ m => (φ ∘ e) ⬝ᵥ J m
      map_add' := fun φ ψ => by
        funext m; simp only [dotProduct, Pi.add_apply, Function.comp_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r φ => by
        funext m
        simp only [dotProduct, Pi.smul_apply, Function.comp_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  obtain ⟨φ, hφ, hker⟩ := observation_not_injective_of_lt Obs hK
  refine ⟨φ ∘ e, fun h0 => hφ ?_, fun m => congrFun hker m⟩
  funext n
  simpa using congrFun h0 (e.symm n)

/-- **Sharp probe count on `ℝ^d`.** The `(d+1)(d+2)/2` polynomial probes determine every
coefficient field, while for any `K < (d+1)(d+2)/2` probes `u_m` and any point `x` there are two
coefficient fields differing at `x` with identical action on all probes at all points. -/
theorem probe_count_sharp (d : ℕ) :
    Fintype.card (CoeffIdx d) = secondOrderCoeffCount d ∧
    (∀ θ₁ θ₂ : (Fin d → ℝ) → CoeffIdx d → ℝ,
      (∀ m x, diffOp θ₁ (polyProbe m) x = diffOp θ₂ (polyProbe m) x) → θ₁ = θ₂) ∧
    ∀ K < secondOrderCoeffCount d, ∀ (u : Fin K → (Fin d → ℝ) → ℝ) (x : Fin d → ℝ),
      ∃ θ₁ θ₂ : (Fin d → ℝ) → CoeffIdx d → ℝ, θ₁ x ≠ θ₂ x ∧
        ∀ m y, diffOp θ₁ (u m) y = diffOp θ₂ (u m) y := by
  classical
  refine ⟨card_coeffIdx d, coeff_unique_of_polyProbe, fun K hK u x => ?_⟩
  obtain ⟨θ, hθ, hker⟩ := exists_kernel_of_lt (fun m => jet (u m) x)
    (by rw [card_coeffIdx]; exact hK)
  refine ⟨fun _ => 0, fun y => if y = x then θ else 0, by simpa using hθ.symm, fun m y => ?_⟩
  by_cases hy : y = x
  · subst hy; simp [diffOp, hker m]
  · simp [diffOp, hy]

end Jets


/-! ## 2. Trigonometric probes on the torus `𝕋^d` -/

section Torus

variable {d : ℕ}

/-- `⟨k, y⟩ = ∑ k_j y_j`. -/
def lin (k y : Fin d → ℝ) : ℝ := ∑ j, k j * y j

lemma lin_update (k x : Fin d → ℝ) (i : Fin d) (t : ℝ) :
    lin k (update x i t) = k i * t + ∑ j ∈ Finset.univ.erase i, k j * x j := by
  unfold lin
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), update_self]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Partial derivative of a Fourier mode `y ↦ α g(⟨k, y⟩)`. -/
lemma pd_mode (g : ℝ → ℝ) (hg : Differentiable ℝ g) (α : ℝ) (k : Fin d → ℝ) (i : Fin d)
    (x : Fin d → ℝ) :
    pd i (fun y => α * g (lin k y)) x = α * (k i * deriv g (lin k x)) := by
  unfold pd
  have hφ : HasDerivAt (fun t => lin k (update x i t)) (k i) (x i) := by
    simp_rw [lin_update]
    simpa using ((hasDerivAt_id (x i)).const_mul (k i)).add_const
      (∑ j ∈ Finset.univ.erase i, k j * x j)
  have hx : lin k (update x i (x i)) = lin k x := by rw [update_eq_self]
  have := ((hg (lin k (update x i (x i)))).hasDerivAt.comp (x i) hφ).const_mul α
  rw [hx] at this
  have h2 : deriv (fun t => α * g (lin k (update x i t))) (x i) = α * (deriv g (lin k x) * k i) :=
    this.deriv
  exact h2.trans (by ring)

lemma pd_cos_mode (α : ℝ) (k : Fin d → ℝ) (i : Fin d) (x : Fin d → ℝ) :
    pd i (fun y => α * Real.cos (lin k y)) x = (-α * k i) * Real.sin (lin k x) := by
  rw [pd_mode _ Real.differentiable_cos, Real.deriv_cos]; ring

lemma pd_sin_mode (α : ℝ) (k : Fin d → ℝ) (i : Fin d) (x : Fin d → ℝ) :
    pd i (fun y => α * Real.sin (lin k y)) x = (α * k i) * Real.cos (lin k x) := by
  rw [pd_mode _ Real.differentiable_sin, Real.deriv_sin]; ring

/-- `k_i k_j` on the pair `{i, j}`. -/
def kk (k : Fin d → ℝ) (s : Sym2 (Fin d)) : ℝ :=
  Sym2.lift ⟨fun i j => k i * k j, fun _ _ => mul_comm _ _⟩ s

lemma pd2_cos_mode (k : Fin d → ℝ) (s : Sym2 (Fin d)) (x : Fin d → ℝ) :
    pd2 s (fun y => Real.cos (lin k y)) x = -kk k s * Real.cos (lin k x) := by
  induction s using Sym2.ind with
  | _ i j =>
  have h : ∀ i, pd i (fun y => Real.cos (lin k y)) = fun y => (-1 * k i) * Real.sin (lin k y) := by
    intro i; funext y
    have := pd_cos_mode 1 k i y
    simp only [one_mul] at this
    rw [this]
  rw [pd2_mk, h, h, pd_sin_mode, pd_sin_mode, kk, Sym2.lift_mk]
  ring

lemma pd2_sin_mode (k : Fin d → ℝ) (s : Sym2 (Fin d)) (x : Fin d → ℝ) :
    pd2 s (fun y => Real.sin (lin k y)) x = -kk k s * Real.sin (lin k x) := by
  induction s using Sym2.ind with
  | _ i j =>
  have h : ∀ i, pd i (fun y => Real.sin (lin k y)) = fun y => (1 * k i) * Real.cos (lin k y) := by
    intro i; funext y
    have := pd_sin_mode 1 k i y
    simp only [one_mul] at this
    rw [this]; ring
  rw [pd2_mk, h, h, pd_cos_mode, pd_cos_mode, kk, Sym2.lift_mk]
  ring

variable (θ : (Fin d → ℝ) → CoeffIdx d → ℝ)

/-- The symbol pieces `Q_k = ∑_{i ≤ j} a_{ij} k_i k_j` and `B_k = ∑ b_i k_i`. -/
def symQ (x : Fin d → ℝ) (k : Fin d → ℝ) : ℝ := ∑ s, aC θ x s * kk k s
/-- See `symQ`. -/
def symB (x : Fin d → ℝ) (k : Fin d → ℝ) : ℝ := ∑ i, bC θ x i * k i

theorem diffOp_cos_mode (k x : Fin d → ℝ) :
    diffOp θ (fun y => Real.cos (lin k y)) x =
      (cC θ x - symQ θ x k) * Real.cos (lin k x) - symB θ x k * Real.sin (lin k x) := by
  have h : ∀ i, pd i (fun y => Real.cos (lin k y)) x = (-1 * k i) * Real.sin (lin k x) := by
    intro i
    have := pd_cos_mode 1 k i x
    simp only [one_mul] at this
    rw [this]
  rw [diffOp_eq]
  simp only [pd2_cos_mode, h, symQ, symB]
  have e1 : ∑ s, θ x (Sum.inl s) * (-kk k s * Real.cos (lin k x)) =
      -((∑ s, aC θ x s * kk k s) * Real.cos (lin k x)) := by
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have e2 : ∑ i, θ x (Sum.inr (Sum.inl i)) * (-1 * k i * Real.sin (lin k x)) =
      -((∑ i, bC θ x i * k i) * Real.sin (lin k x)) := by
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [e1, e2]
  ring

theorem diffOp_sin_mode (k x : Fin d → ℝ) :
    diffOp θ (fun y => Real.sin (lin k y)) x =
      (cC θ x - symQ θ x k) * Real.sin (lin k x) + symB θ x k * Real.cos (lin k x) := by
  have h : ∀ i, pd i (fun y => Real.sin (lin k y)) x = (1 * k i) * Real.cos (lin k x) := by
    intro i
    have := pd_sin_mode 1 k i x
    simp only [one_mul] at this
    rw [this]; ring
  rw [diffOp_eq]
  simp only [pd2_sin_mode, h, symQ, symB]
  have e1 : ∑ s, θ x (Sum.inl s) * (-kk k s * Real.sin (lin k x)) =
      -((∑ s, aC θ x s * kk k s) * Real.sin (lin k x)) := by
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have e2 : ∑ i, θ x (Sum.inr (Sum.inl i)) * (1 * k i * Real.cos (lin k x)) =
      (∑ i, bC θ x i * k i) * Real.cos (lin k x) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [e1, e2]
  ring

/-- **Symbol of `L` from one Fourier-mode pair**, for any frequency vector `k` and any `d`:
`c − Q_k = L(cos⟨k,·⟩) cos⟨k,x⟩ + L(sin⟨k,·⟩) sin⟨k,x⟩` and
`B_k = L(sin⟨k,·⟩) cos⟨k,x⟩ − L(cos⟨k,·⟩) sin⟨k,x⟩`. -/
theorem mode_symbol_reconstruction (k x : Fin d → ℝ) :
    cC θ x - symQ θ x k = diffOp θ (fun y => Real.cos (lin k y)) x * Real.cos (lin k x)
        + diffOp θ (fun y => Real.sin (lin k y)) x * Real.sin (lin k x) ∧
    symB θ x k = diffOp θ (fun y => Real.sin (lin k y)) x * Real.cos (lin k x)
        - diffOp θ (fun y => Real.cos (lin k y)) x * Real.sin (lin k x) := by
  rw [diffOp_cos_mode, diffOp_sin_mode]
  constructor
  · linear_combination (-(cC θ x - symQ θ x k)) * Real.sin_sq_add_cos_sq (lin k x)
  · linear_combination (-(symB θ x k)) * Real.sin_sq_add_cos_sq (lin k x)


/-- The unit frequency vector `e_i`. -/
def ev (i : Fin d) : Fin d → ℝ := Pi.single i 1

lemma kk_ev (i : Fin d) (s : Sym2 (Fin d)) : kk (ev i) s = if s = s(i, i) then 1 else 0 := by
  induction s using Sym2.ind with
  | _ p q =>
  simp only [kk, ev, Sym2.lift_mk, Pi.single_apply, Sym2.eq_iff]
  by_cases hp : p = i <;> by_cases hq : q = i <;> simp [hp, hq]

lemma kk_ev_add (i j : Fin d) (hij : i ≠ j) (s : Sym2 (Fin d)) :
    kk (ev i + ev j) s = (if s = s(i, i) then 1 else 0) + (if s = s(j, j) then 1 else 0)
      + (if s = s(i, j) then 1 else 0) := by
  induction s using Sym2.ind with
  | _ p q =>
  simp only [kk, ev, Sym2.lift_mk, Pi.add_apply, Pi.single_apply, Sym2.eq_iff]
  by_cases hp : p = i <;> by_cases hq : q = i <;> by_cases hp' : p = j <;> by_cases hq' : q = j <;>
    simp_all

lemma symQ_ev (x : Fin d → ℝ) (i : Fin d) : symQ θ x (ev i) = aC θ x s(i, i) := by
  simp [symQ, kk_ev]

lemma symQ_ev_add (x : Fin d → ℝ) (i j : Fin d) (hij : i ≠ j) :
    symQ θ x (ev i + ev j) = aC θ x s(i, i) + aC θ x s(j, j) + aC θ x s(i, j) := by
  simp [symQ, kk_ev_add i j hij, mul_add, Finset.sum_add_distrib]

lemma symB_ev (x : Fin d → ℝ) (i : Fin d) : symB θ x (ev i) = bC θ x i := by
  simp [symB, ev, Pi.single_apply]

/-- Equal action on a Fourier-mode pair and on `1` gives equal symbol pieces `Q_k`, `B_k`. -/
lemma sym_eq_of_mode (θ₁ θ₂ : (Fin d → ℝ) → CoeffIdx d → ℝ) (x k : Fin d → ℝ)
    (hc : cC θ₁ x = cC θ₂ x)
    (hcos : diffOp θ₁ (fun y => Real.cos (lin k y)) x = diffOp θ₂ (fun y => Real.cos (lin k y)) x)
    (hsin : diffOp θ₁ (fun y => Real.sin (lin k y)) x = diffOp θ₂ (fun y => Real.sin (lin k y)) x) :
    symQ θ₁ x k = symQ θ₂ x k ∧ symB θ₁ x k = symB θ₂ x k := by
  obtain ⟨q₁, b₁⟩ := mode_symbol_reconstruction θ₁ k x
  obtain ⟨q₂, b₂⟩ := mode_symbol_reconstruction θ₂ k x
  rw [hcos, hsin, ← q₂] at q₁
  rw [hcos, hsin, ← b₂] at b₁
  exact ⟨by linarith, b₁⟩

/-- **Uniqueness on `𝕋^d` from `d² + d + 1` trigonometric probes**: `1`, `cos x_i`, `sin x_i`
(`i < d`) and `cos(x_i + x_j)`, `sin(x_i + x_j)` (`i ≠ j`; the pairs `(i,j)` and `(j,i)` give the
same probe). Equal action at a point `x` forces equal coefficients at `x`; the coefficients are
given by the explicit formulas of `mode_symbol_reconstruction`. For `d = 2` this is `7` probes. -/
theorem coeff_eq_of_torus_probes (θ₁ θ₂ : (Fin d → ℝ) → CoeffIdx d → ℝ) (x : Fin d → ℝ)
    (h1 : diffOp θ₁ (fun _ => 1) x = diffOp θ₂ (fun _ => 1) x)
    (hs : ∀ i, (diffOp θ₁ (fun y => Real.cos (lin (ev i) y)) x =
        diffOp θ₂ (fun y => Real.cos (lin (ev i) y)) x) ∧
      diffOp θ₁ (fun y => Real.sin (lin (ev i) y)) x =
        diffOp θ₂ (fun y => Real.sin (lin (ev i) y)) x)
    (hp : ∀ i j, i ≠ j → (diffOp θ₁ (fun y => Real.cos (lin (ev i + ev j) y)) x =
        diffOp θ₂ (fun y => Real.cos (lin (ev i + ev j) y)) x) ∧
      diffOp θ₁ (fun y => Real.sin (lin (ev i + ev j) y)) x =
        diffOp θ₂ (fun y => Real.sin (lin (ev i + ev j) y)) x) :
    θ₁ x = θ₂ x := by
  rw [diffOp_one, diffOp_one] at h1
  have hS : ∀ i, symQ θ₁ x (ev i) = symQ θ₂ x (ev i) ∧ symB θ₁ x (ev i) = symB θ₂ x (ev i) :=
    fun i => sym_eq_of_mode θ₁ θ₂ x _ h1 (hs i).1 (hs i).2
  have hP : ∀ i j, i ≠ j → symQ θ₁ x (ev i + ev j) = symQ θ₂ x (ev i + ev j) :=
    fun i j hij => (sym_eq_of_mode θ₁ θ₂ x _ h1 (hp i j hij).1 (hp i j hij).2).1
  have ha : ∀ i, aC θ₁ x s(i, i) = aC θ₂ x s(i, i) := fun i => by
    rw [← symQ_ev, ← symQ_ev, (hS i).1]
  funext idx
  rcases idx with s | k | ⟨⟩
  · induction s using Sym2.ind with
    | _ i j =>
      by_cases hij : i = j
      · subst hij; exact ha i
      · have := hP i j hij
        rw [symQ_ev_add _ _ _ _ hij, symQ_ev_add _ _ _ _ hij, ha i, ha j] at this
        simpa using this
  · have := (hS k).2
    rwa [symB_ev, symB_ev] at this
  · exact h1

/-- **Global uniqueness on `𝕋^d`** (periodic coefficient fields are a special case). -/
theorem coeff_unique_of_torus_probes (θ₁ θ₂ : (Fin d → ℝ) → CoeffIdx d → ℝ)
    (h1 : ∀ x, diffOp θ₁ (fun _ => 1) x = diffOp θ₂ (fun _ => 1) x)
    (hs : ∀ i x, (diffOp θ₁ (fun y => Real.cos (lin (ev i) y)) x =
        diffOp θ₂ (fun y => Real.cos (lin (ev i) y)) x) ∧
      diffOp θ₁ (fun y => Real.sin (lin (ev i) y)) x =
        diffOp θ₂ (fun y => Real.sin (lin (ev i) y)) x)
    (hp : ∀ i j, i ≠ j → ∀ x, (diffOp θ₁ (fun y => Real.cos (lin (ev i + ev j) y)) x =
        diffOp θ₂ (fun y => Real.cos (lin (ev i + ev j) y)) x) ∧
      diffOp θ₁ (fun y => Real.sin (lin (ev i + ev j) y)) x =
        diffOp θ₂ (fun y => Real.sin (lin (ev i + ev j) y)) x) :
    θ₁ = θ₂ :=
  funext fun x => coeff_eq_of_torus_probes θ₁ θ₂ x (h1 x) (fun i => hs i x)
    (fun i j hij => hp i j hij x)

end Torus

/-! ### The five standard probes on `𝕋²` plus one more probe never suffice -/

section TorusTwo

lemma kk_ev_mixed (i : Fin 2) : kk (ev i) s((0 : Fin 2), 1) = 0 := by
  rw [kk_ev]; simp; fin_cases i <;> simp

/-- A periodic probe on `𝕋²` with commuting mixed partials has a point where its mixed second
derivative vanishes (Rolle along the first coordinate). -/
theorem exists_pd2_mixed_eq_zero (u : (Fin 2 → ℝ) → ℝ)
    (hper : ∀ w t, u (update w 0 (t + 2 * Real.pi)) = u (update w 0 t))
    (hcont : ∀ x, Continuous fun t => pd 1 u (update x 0 t))
    (hsym : ∀ x, pd 0 (pd 1 u) x = pd 1 (pd 0 u) x) :
    ∃ x, pd2 s((0 : Fin 2), 1) u x = 0 := by
  set x : Fin 2 → ℝ := 0
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hg : pd 1 u (update x 0 0) = pd 1 u (update x 0 (2 * Real.pi)) := by
    unfold pd
    have e1 : ∀ a : ℝ, (update x 0 a) 1 = x 1 := fun a => update_of_ne h01.symm _ _
    rw [e1, e1]
    congr 1
    funext s
    rw [update_comm h01, update_comm h01, ← hper (update x 1 s) 0, zero_add]
  obtain ⟨c, -, hc⟩ := exists_deriv_eq_zero Real.two_pi_pos (hcont x).continuousOn hg
  refine ⟨update x 0 c, ?_⟩
  have h0 : pd 0 (pd 1 u) (update x 0 c) = 0 := by
    unfold pd
    simp only [update_idem, update_self]
    exact hc
  rw [pd2_mk, ← hsym, h0]
  norm_num

/-- **Six probes of the standard form are never enough on `𝕋²`.** For the five probes `1`,
`cos x₁`, `sin x₁`, `cos x₂`, `sin x₂` and any sixth periodic probe `u` (with commuting mixed
partials), there is a point `x` where the jet matrix of the six probes is singular: the
coefficient direction of `∂₁∂₂` is orthogonal to all six jets at `x`. In particular this applies
to `u = cos(x₁ + x₂)` and `u = sin(x₁ + x₂)`; a seventh probe is needed in this family. -/
theorem torus_two_six_standard_probes_degenerate (u : (Fin 2 → ℝ) → ℝ)
    (hper : ∀ w t, u (update w 0 (t + 2 * Real.pi)) = u (update w 0 t))
    (hcont : ∀ x, Continuous fun t => pd 1 u (update x 0 t))
    (hsym : ∀ x, pd 0 (pd 1 u) x = pd 1 (pd 0 u) x) :
    ∃ x : Fin 2 → ℝ, ∃ w : CoeffIdx 2 → ℝ, w ≠ 0 ∧ w ⬝ᵥ jet (fun _ => 1) x = 0 ∧
      (∀ i : Fin 2, w ⬝ᵥ jet (fun y => Real.cos (lin (ev i) y)) x = 0 ∧
        w ⬝ᵥ jet (fun y => Real.sin (lin (ev i) y)) x = 0) ∧ w ⬝ᵥ jet u x = 0 := by
  obtain ⟨x, hx⟩ := exists_pd2_mixed_eq_zero u hper hcont hsym
  refine ⟨x, Pi.single (Sum.inl s(0, 1)) 1, ?_, ?_, fun i => ⟨?_, ?_⟩, ?_⟩
  · intro h; simpa using congrFun h (Sum.inl s(0, 1))
  · simp [single_dotProduct, jet, pd2_const]
  · simp [single_dotProduct, jet, pd2_cos_mode, kk_ev_mixed]
  · simp [single_dotProduct, jet, pd2_sin_mode, kk_ev_mixed]
  · simp [single_dotProduct, jet, hx]

end TorusTwo

/-! ## 3. Continuous gauge fields for too few probes -/

section Gauge

/-- The first block of `Basis.sumExtend` is the given family. -/
lemma sumExtend_inl {V κ : Type*} [AddCommGroup V] [Module ℝ V] {v : κ → V}
    (hs : LinearIndependent ℝ v) (k : κ) : Basis.sumExtend hs (Sum.inl k) = v k := by
  simp [Basis.sumExtend]
  rfl

/-- **Continuous gauge field.** For fewer continuous jet fields than unknowns there is a continuous
field, nonzero somewhere, orthogonal to every jet at every point. -/
theorem exists_continuous_orthogonal_field {X : Type*} [TopologicalSpace X] [Nonempty X]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (J : κ → X → ι → ℝ) (hJ : ∀ m, Continuous (J m)) (hK : Fintype.card κ < Fintype.card ι) :
    ∃ w : X → ι → ℝ, Continuous w ∧ (∃ x, w x ≠ 0) ∧ ∀ m x, w x ⬝ᵥ J m x = 0 := by
  classical
  set rk : X → ℕ := fun x => finrank ℝ (Submodule.span ℝ (range fun m => J m x)) with hrk
  have hrkle : ∀ x, rk x ≤ Fintype.card κ := fun x => finrank_range_le_card (R := ℝ) _
  have hne : (range rk).Nonempty := range_nonempty rk
  have hbdd : BddAbove (range rk) := ⟨Fintype.card κ, by rintro _ ⟨x, rfl⟩; exact hrkle x⟩
  obtain ⟨x₀, hx₀⟩ := Nat.sSup_mem hne hbdd
  have hmax : ∀ x, rk x ≤ rk x₀ := fun x => hx₀ ▸ le_csSup hbdd ⟨x, rfl⟩
  obtain ⟨κ', a, -, hspan, hli⟩ := exists_linearIndependent' ℝ (fun m => J m x₀)
  have : Finite κ' := hli.finite
  have : Fintype κ' := Fintype.ofFinite κ'
  have hcard : Fintype.card κ' = rk x₀ := by
    rw [← finrank_span_eq_card hli]; simp only [hrk]; rw [hspan]
  set bE := Basis.sumExtend hli
  set e : ι ≃ κ' ⊕ Basis.sumExtendIndex hli := (Pi.basisFun ℝ ι).indexEquiv bE
  have : Finite (Basis.sumExtendIndex hli) := Finite.of_injective (fun t => e.symm (Sum.inr t))
    (fun t t' h => by simpa using h)
  have : Fintype (Basis.sumExtendIndex hli) := Fintype.ofFinite _
  have hT : Nonempty (Basis.sumExtendIndex hli) := by
    by_contra hT
    rw [not_nonempty_iff] at hT
    have h1 := Fintype.card_congr e
    rw [Fintype.card_sum, Fintype.card_eq_zero_iff.mpr hT, add_zero, hcard] at h1
    have := hrkle x₀
    omega
  obtain ⟨t₀⟩ := hT
  set G : X → ι → ι → ℝ := fun x i => Sum.elim (fun k => J (a k) x) (fun t => bE (Sum.inr t)) (e i)
  set i₀ := e.symm (Sum.inr t₀)
  set Δ := (Pi.basisFun ℝ ι).det
  set ℓ : X → (ι → ℝ) →ₗ[ℝ] ℝ := fun x => Δ.toMultilinearMap.toLinearMap (G x) i₀
  have hℓ : ∀ x y, ℓ x y = Δ (update (G x) i₀ y) := fun x y => rfl
  set w : X → ι → ℝ := fun x j => ℓ x (fun k => if j = k then 1 else 0)
  have hw : ∀ x y, w x ⬝ᵥ y = ℓ x y := by
    intro x y
    rw [LinearMap.pi_apply_eq_sum_univ (ℓ x) y, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_eq_mul, mul_comm]
  refine ⟨w, ?_, ⟨x₀, ?_⟩, fun m x => ?_⟩
  · -- continuity
    refine continuous_pi fun j => ?_
    have : (fun x => w x j) = fun x => Matrix.det ((Pi.basisFun ℝ ι).toMatrix
        (update (G x) i₀ (fun k => if j = k then 1 else 0))) := by
      funext x; exact Basis.det_apply _ _
    rw [this]
    refine Continuous.matrix_det ?_
    refine continuous_pi fun p => continuous_pi fun q => ?_
    simp only [Basis.toMatrix_apply, Pi.basisFun_repr]
    by_cases hq : q = i₀
    · subst hq; simp only [update_self]; exact continuous_const
    · simp only [update_of_ne hq, G]
      rcases e q with k | t
      · exact (continuous_apply p).comp (hJ (a k))
      · exact continuous_const
  · -- nonvanishing at x₀
    intro h0
    have h1 : ℓ x₀ (bE (Sum.inr t₀)) = 0 := by rw [← hw, h0, zero_dotProduct]
    rw [hℓ] at h1
    have h2 : update (G x₀) i₀ (bE (Sum.inr t₀)) = bE.reindex e.symm := by
      funext i
      rw [Basis.reindex_apply, Equiv.symm_symm]
      by_cases hi : i = i₀
      · subst hi; simp [i₀]
      · rw [update_of_ne hi]
        simp only [G]
        rcases hei : e i with k | t
        · simp [sumExtend_inl, bE]
        · rfl
    rw [h2] at h1
    exact (Basis.isUnit_det _ _).ne_zero h1
  · -- orthogonality
    rw [hw, hℓ]
    refine AlternatingMap.map_linearDependent _ _ fun hF => ?_
    set pos : Option κ' → ι := fun o => Option.elim o i₀ (fun k => e.symm (Sum.inl k))
    have hpos : Injective pos := by
      rintro (_ | k) (_ | k') h
      all_goals simp [pos, i₀] at h ⊢
      exact h
    have hF' := hF.comp pos hpos
    have hsub : Submodule.span ℝ (range (update (G x) i₀ (J m x) ∘ pos)) ≤
        Submodule.span ℝ (range fun m => J m x) := by
      refine Submodule.span_mono ?_
      rintro _ ⟨o, rfl⟩
      rcases o with _ | k
      · exact ⟨m, by simp [pos]⟩
      · refine ⟨a k, ?_⟩
        have hne : e.symm (Sum.inl k) ≠ i₀ := by simp [i₀]
        simp [pos, update_of_ne hne, G]
    have h1 := Submodule.finrank_mono hsub
    rw [finrank_span_eq_card hF', Fintype.card_option, hcard] at h1
    have := hmax x
    simp only [hrk] at this h1
    omega

/-- **The gauge can be kept inside any open set of coefficients** (for instance an ellipticity
cone): on a compact space, for continuous coefficients `θ` with values in an open set `Ω` there are
different continuous coefficients with values in `Ω` and identical action on all jets. -/
theorem exists_gauge_in_open {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (J : κ → X → ι → ℝ) (hJ : ∀ m, Continuous (J m)) (hK : Fintype.card κ < Fintype.card ι)
    (θ : X → ι → ℝ) (hθ : Continuous θ) {Ω : Set (ι → ℝ)} (hΩ : IsOpen Ω) (hθΩ : ∀ x, θ x ∈ Ω) :
    ∃ θ' : X → ι → ℝ, Continuous θ' ∧ θ' ≠ θ ∧ (∀ x, θ' x ∈ Ω) ∧
      ∀ m x, θ' x ⬝ᵥ J m x = θ x ⬝ᵥ J m x := by
  obtain ⟨w, hw, ⟨x₀, hx₀⟩, horth⟩ := exists_continuous_orthogonal_field J hJ hK
  obtain ⟨δ, hδ, hsub⟩ :=
    (isCompact_range hθ).exists_thickening_subset_open hΩ (range_subset_iff.2 hθΩ)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x₀ (mem_univ _))
  set ε := δ / (2 * (B + 1))
  have hε : 0 < ε := by positivity
  refine ⟨fun x => θ x + ε • w x, hθ.add (hw.const_smul ε), ?_, fun x => ?_, fun m x => ?_⟩
  · intro heq
    have := congrFun heq x₀
    simp only [add_eq_left] at this
    exact hx₀ ((smul_eq_zero.mp this).resolve_left hε.ne')
  · apply hsub
    rw [Metric.mem_thickening_iff]
    refine ⟨θ x, mem_range_self x, ?_⟩
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
    calc ε * ‖w x‖ ≤ ε * B := mul_le_mul_of_nonneg_left (hB x (mem_univ _)) hε.le
      _ < δ := by
        have e : ε * B = δ * (B / (2 * (B + 1))) := by ring
        rw [e]
        have : B / (2 * (B + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith
        nlinarith
  · rw [add_dotProduct, smul_dotProduct, horth m x, smul_zero, add_zero]

/-- **Gauge necessity on `ℝ^d`.** For fewer than `(d+1)(d+2)/2` probes with continuous jets there
is a continuous coefficient perturbation `w`, nonzero somewhere, which does not change the action
of `L_θ` on any probe at any point. -/
theorem exists_continuous_coeff_gauge {d K : ℕ} (u : Fin K → (Fin d → ℝ) → ℝ)
    (hK : K < secondOrderCoeffCount d) (hJ : ∀ m, Continuous (jet (u m)))
    (θ : (Fin d → ℝ) → CoeffIdx d → ℝ) :
    ∃ w : (Fin d → ℝ) → CoeffIdx d → ℝ, Continuous w ∧ (∃ x, w x ≠ 0) ∧
      ∀ m x, diffOp (fun y => θ y + w y) (u m) x = diffOp θ (u m) x := by
  obtain ⟨w, hw, hne, horth⟩ := exists_continuous_orthogonal_field (fun m => jet (u m)) hJ
    (by rw [Fintype.card_fin, card_coeffIdx]; exact hK)
  exact ⟨w, hw, hne, fun m x => by simp [diffOp, add_dotProduct, horth m x]⟩

/-- Each symbol monomial is dominated by the Euclidean square: `|k_i k_j| ≤ ∑_l k_l²`. -/
lemma abs_kk_le_sum_sq {d : ℕ} (k : Fin d → ℝ) (s : Sym2 (Fin d)) :
    |kk k s| ≤ ∑ l, k l ^ 2 := by
  induction s using Sym2.ind with
  | _ i j =>
  rw [kk, Sym2.lift_mk, abs_mul]
  have hi : k i ^ 2 ≤ ∑ l, k l ^ 2 :=
    Finset.single_le_sum (f := fun l => k l ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ i)
  have hj : k j ^ 2 ≤ ∑ l, k l ^ 2 :=
    Finset.single_le_sum (f := fun l => k l ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ j)
  rcases le_total |k i| |k j| with h | h
  · have : |k i| * |k j| ≤ |k j| * |k j| := mul_le_mul_of_nonneg_right h (abs_nonneg _)
    rw [← sq, sq_abs] at this; linarith
  · have : |k i| * |k j| ≤ |k i| * |k i| := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    rw [← sq, sq_abs] at this; linarith

/-- `#{unordered pairs in Fin d} ≤ d(d+1)/2` as a real number. -/
lemma card_sym2_fin_le (d : ℕ) : (Fintype.card (Sym2 (Fin d)) : ℝ) ≤ d * (d + 1) / 2 := by
  rw [Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel]
  calc (((d + 1) * d / 2 : ℕ) : ℝ) ≤ ((d + 1) * d : ℕ) / 2 := Nat.cast_div_le
    _ = d * (d + 1) / 2 := by push_cast; ring

/-- **Globally bounded, ellipticity-preserving gauge on `ℝ^d`.** For fewer than
`(d+1)(d+2)/2` probes with continuous `2`-jets and any `ε > 0`, the normalised field
`w_ε(x) = ε/(1 + ∑_j w(x)_j²) · w(x)` built from a continuous jet-orthogonal field `w` is
continuous, nonzero somewhere, bounded by `ε` in every component on all of `ℝ^d`, invisible to
every probe, and, if the principal symbol `Q_x(k) = ∑_{i ≤ j} a_{ij}(x) k_i k_j` (the convention
of `symQ`) is uniformly elliptic, `Q_x(k) ≥ c₀ ∑ k_i²`, and `ε d(d+1) ≤ c₀`, then the gauged
coefficients are uniformly elliptic on `ℝ^d` with constant `c₀/2`. -/
theorem exists_bounded_elliptic_coeff_gauge {d K : ℕ} (u : Fin K → (Fin d → ℝ) → ℝ)
    (hK : K < secondOrderCoeffCount d) (hJ : ∀ m, Continuous (jet (u m)))
    (θ : (Fin d → ℝ) → CoeffIdx d → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : (Fin d → ℝ) → CoeffIdx d → ℝ,
      (∃ w₀ : (Fin d → ℝ) → CoeffIdx d → ℝ, Continuous w₀ ∧
        ∀ x, w x = (ε / (1 + ∑ j, w₀ x j ^ 2)) • w₀ x) ∧
      Continuous w ∧ (∃ x, w x ≠ 0) ∧ (∀ x idx, |w x idx| ≤ ε) ∧
      (∀ m x, diffOp (fun y => θ y + w y) (u m) x = diffOp θ (u m) x) ∧
      ∀ c₀ : ℝ, 0 < c₀ → ε * (d * (d + 1)) ≤ c₀ →
        (∀ x k, c₀ * ∑ i, k i ^ 2 ≤ symQ θ x k) →
        ∀ x k, c₀ / 2 * ∑ i, k i ^ 2 ≤ symQ (fun y => θ y + w y) x k := by
  obtain ⟨w₀, hw₀, ⟨x₀, hx₀⟩, horth⟩ := exists_continuous_orthogonal_field (fun m => jet (u m)) hJ
    (by rw [Fintype.card_fin, card_coeffIdx]; exact hK)
  have hsq : ∀ j, Continuous fun x => w₀ x j ^ 2 := fun j =>
    ((continuous_apply j).comp hw₀).pow 2
  have hsum : Continuous fun x => 1 + ∑ j, w₀ x j ^ 2 :=
    continuous_const.add (continuous_finsetSum Finset.univ fun j _ => hsq j)
  set g : (Fin d → ℝ) → ℝ := fun x => ε / (1 + ∑ j, w₀ x j ^ 2) with hg
  have hden : ∀ x, 0 < 1 + ∑ j, w₀ x j ^ 2 := fun x => by positivity
  have hgpos : ∀ x, 0 < g x := fun x => div_pos hε (hden x)
  have hgc : Continuous g := continuous_const.div hsum (fun x => (hden x).ne')
  set w : (Fin d → ℝ) → CoeffIdx d → ℝ := fun x => g x • w₀ x with hw
  have hbound : ∀ x idx, |w x idx| ≤ ε := by
    intro x idx
    simp only [hw, Pi.smul_apply, smul_eq_mul, abs_mul, hg]
    rw [abs_of_pos (div_pos hε (hden x))]
    have ha : |w₀ x idx| ≤ 1 + ∑ j, w₀ x j ^ 2 := by
      have h1 : w₀ x idx ^ 2 ≤ ∑ j, w₀ x j ^ 2 :=
        Finset.single_le_sum (f := fun j => w₀ x j ^ 2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ idx)
      have h2 : |w₀ x idx| ≤ 1 + w₀ x idx ^ 2 := by
        nlinarith [sq_abs (w₀ x idx), sq_nonneg (|w₀ x idx| - 1)]
      linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (hden x)]
    exact mul_le_mul_of_nonneg_left ha hε.le
  refine ⟨w, ⟨w₀, hw₀, fun x => rfl⟩, hgc.smul hw₀, ⟨x₀, ?_⟩, hbound, fun m x => ?_, ?_⟩
  · exact smul_ne_zero (hgpos x₀).ne' hx₀
  · simp [diffOp, w, add_dotProduct, smul_dotProduct, horth m x]
  · intro c₀ hc₀ hεc hell x k
    have hsplit : symQ (fun y => θ y + w y) x k = symQ θ x k + ∑ s, w x (Sum.inl s) * kk k s := by
      simp only [symQ, aC, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    have hpert : |∑ s, w x (Sum.inl s) * kk k s| ≤ c₀ / 2 * ∑ i, k i ^ 2 := by
      have hS0 : 0 ≤ ∑ i, k i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      calc |∑ s, w x (Sum.inl s) * kk k s| ≤ ∑ s, |w x (Sum.inl s) * kk k s| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _s : Sym2 (Fin d), ε * ∑ i, k i ^ 2 := by
            refine Finset.sum_le_sum fun s _ => ?_
            rw [abs_mul]
            exact mul_le_mul (hbound x _) (abs_kk_le_sum_sq k s) (abs_nonneg _) hε.le
        _ = (Fintype.card (Sym2 (Fin d)) : ℝ) * (ε * ∑ i, k i ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (d * (d + 1) / 2) * (ε * ∑ i, k i ^ 2) := by
            gcongr; exact card_sym2_fin_le d
        _ = (ε * (d * (d + 1))) / 2 * ∑ i, k i ^ 2 := by ring
        _ ≤ c₀ / 2 * ∑ i, k i ^ 2 := by gcongr
    rw [hsplit]
    have := hell x k
    have := neg_abs_le (∑ s, w x (Sum.inl s) * kk k s)
    linarith

end Gauge

/-! ## 4. Trajectory data versus generator data -/

section Trajectory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The trajectory `t ↦ e^{tL} u` of a bounded generator. -/
noncomputable def traj (L : E →L[ℝ] E) (u : E) (t : ℝ) : E := NormedSpace.exp (t • L) u

lemma traj_zero (L : E →L[ℝ] E) (u : E) : traj L u 0 = u := by
  simp [traj, NormedSpace.exp_zero]

lemma hasDerivAt_traj (L : E →L[ℝ] E) (u : E) (t : ℝ) :
    HasDerivAt (traj L u) (traj L (L u) t) t := by
  have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) L t).clm_apply (hasDerivAt_const t u)
  show HasDerivAt (fun y => NormedSpace.exp (y • L) u) (NormedSpace.exp (t • L) (L u)) t
  simpa using h

lemma continuous_traj (L : E →L[ℝ] E) (u : E) : Continuous (traj L u) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_traj L u t).continuousAt

/-- **Equal trajectories determine all iterates.** If `e^{tL₁}u = e^{tL₂}u` for `t ∈ (0, δ)`, then
`L₁^k u = L₂^k u` for every `k`. -/
theorem pow_apply_eq_of_traj_eq {L₁ L₂ : E →L[ℝ] E} {u : E} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ t ∈ Ioo 0 δ, traj L₁ u t = traj L₂ u t) (k : ℕ) : (L₁ ^ k) u = (L₂ ^ k) u := by
  have hall : ∀ k : ℕ, ∀ t ∈ Ioo 0 δ, traj L₁ ((L₁ ^ k) u) t = traj L₂ ((L₂ ^ k) u) t := by
    intro k
    induction k with
    | zero => simpa using h
    | succ k ih =>
      intro t ht
      have hev : traj L₁ ((L₁ ^ k) u) =ᶠ[𝓝 t] traj L₂ ((L₂ ^ k) u) :=
        eventually_of_mem (isOpen_Ioo.mem_nhds ht) ih
      have := hev.deriv_eq
      rw [(hasDerivAt_traj _ _ t).deriv, (hasDerivAt_traj _ _ t).deriv] at this
      simpa [pow_succ', mul_apply_eq_comp] using this
  have hev : traj L₁ ((L₁ ^ k) u) =ᶠ[𝓝[>] 0] traj L₂ ((L₂ ^ k) u) :=
    eventually_of_mem (Ioo_mem_nhdsGT hδ) (hall k)
  have h1 := ((continuous_traj L₁ ((L₁ ^ k) u)).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))
  have h2 := ((continuous_traj L₂ ((L₂ ^ k) u)).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))
  have := tendsto_nhds_unique (h1.congr' hev) h2
  simpa [traj_zero] using this

/-- Conversely, equal iterates give equal trajectories for all times. -/
theorem traj_eq_of_pow_apply_eq {L₁ L₂ : E →L[ℝ] E} {u : E}
    (h : ∀ k : ℕ, (L₁ ^ k) u = (L₂ ^ k) u) (t : ℝ) : traj L₁ u t = traj L₂ u t := by
  unfold traj
  have h₁ := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • L₁)).mapL
    (ContinuousLinearMap.apply ℝ E u)
  have h₂ := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • L₂)).mapL
    (ContinuousLinearMap.apply ℝ E u)
  simp only [ContinuousLinearMap.apply_apply] at h₁ h₂
  refine h₁.unique ?_
  convert h₂ using 1
  funext n
  simp only [smul_pow, _root_.smul_apply, h n]

/-- **Trajectory data versus generator data.** For bounded generators, equality of the observed
trajectory of one vector `u` on some interval `(0, δ)` is equivalent to `L₁^k u = L₂^k u` for all
`k`, and then the trajectories coincide for all `t`. -/
theorem traj_eq_iff_pow_apply_eq {L₁ L₂ : E →L[ℝ] E} {u : E} {δ : ℝ} (hδ : 0 < δ) :
    (∀ t ∈ Ioo 0 δ, traj L₁ u t = traj L₂ u t) ↔ ∀ k : ℕ, (L₁ ^ k) u = (L₂ ^ k) u :=
  ⟨pow_apply_eq_of_traj_eq hδ, fun h t _ => traj_eq_of_pow_apply_eq h t⟩

/-- **A first-order gauge is visible at second order.** If `P u = 0`, then `L − εP` and `L` have
the same action on `u`, while `(L − εP)² u = L² u − ε P(L u)`. -/
theorem gauge_second_order (L P : E →L[ℝ] E) (u : E) (ε : ℝ) (hPu : P u = 0) :
    (L - ε • P) u = L u ∧ ((L - ε • P) ^ 2) u = (L ^ 2) u - ε • P (L u) := by
  refine ⟨by simp [hPu], ?_⟩
  simp [pow_two, mul_apply_eq_comp, hPu]

/-- If moreover `ε ≠ 0` and `P(L u) ≠ 0`, the trajectories of `u` under `L − εP` and under `L`
differ at arbitrarily small positive times, although the generator data `(L − εP)u = Lu` agree. -/
theorem gauge_separated_by_trajectory (L P : E →L[ℝ] E) (u : E) {ε : ℝ} (hε : ε ≠ 0)
    (hPu : P u = 0) (hPLu : P (L u) ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    (L - ε • P) u = L u ∧ ∃ t ∈ Ioo 0 δ, traj (L - ε • P) u t ≠ traj L u t := by
  obtain ⟨h1, h2⟩ := gauge_second_order L P u ε hPu
  refine ⟨h1, ?_⟩
  by_contra hcon
  push Not at hcon
  have := pow_apply_eq_of_traj_eq hδ hcon 2
  rw [h2, sub_eq_self, smul_eq_zero] at this
  exact this.elim hε hPLu

end Trajectory

section CircleGauge

lemma secondOrderOp_gauge (a b c v : ℝ → ℝ) (ε x : ℝ) :
    secondOrderOp (fun y => a y - ε) b (fun y => c y - ε) v x =
      secondOrderOp a b c v x - ε * (deriv (deriv v) x + v x) := by
  simp only [secondOrderOp]; ring

lemma deriv_deriv_cos_add (x : ℝ) : deriv (deriv Real.cos) x + Real.cos x = 0 := by
  rw [Real.deriv_cos']; simp

lemma deriv_deriv_sin_add (x : ℝ) : deriv (deriv Real.sin) x + Real.sin x = 0 := by
  rw [Real.deriv_sin]; simp

/-- **The two-probe gauge on the circle is separated by second-order data.** For
`L = ∂² + cos x` (`a = 1, b = 0, c = cos`) and `L' = L − ε(∂² + 1)` (gauge direction
`(−1, 0, −1)`), the generator data on `cos` and `sin` coincide, while
`(L'² cos)(0) − (L² cos)(0) = ε`. -/
theorem circle_gauge_pair_second_order (ε : ℝ) :
    (∀ x, secondOrderOp (fun _ => 1 - ε) (fun _ => 0) (fun y => Real.cos y - ε) Real.cos x =
      secondOrderOp (fun _ => 1) (fun _ => 0) Real.cos Real.cos x) ∧
    (∀ x, secondOrderOp (fun _ => 1 - ε) (fun _ => 0) (fun y => Real.cos y - ε) Real.sin x =
      secondOrderOp (fun _ => 1) (fun _ => 0) Real.cos Real.sin x) ∧
    secondOrderOp (fun _ => 1 - ε) (fun _ => 0) (fun y => Real.cos y - ε)
        (secondOrderOp (fun _ => 1) (fun _ => 0) Real.cos Real.cos) 0 -
      secondOrderOp (fun _ => 1) (fun _ => 0) Real.cos
        (secondOrderOp (fun _ => 1) (fun _ => 0) Real.cos Real.cos) 0 = ε := by
  have hL : ∀ v x, secondOrderOp (fun _ => 1 - ε) (fun _ => 0) (fun y => Real.cos y - ε) v x =
      secondOrderOp (fun _ => 1) (fun _ => 0) Real.cos v x - ε * (deriv (deriv v) x + v x) :=
    fun v x => secondOrderOp_gauge (fun _ => 1) (fun _ => 0) Real.cos v ε x
  refine ⟨fun x => by rw [hL, deriv_deriv_cos_add, mul_zero, sub_zero],
    fun x => by rw [hL, deriv_deriv_sin_add, mul_zero, sub_zero], ?_⟩
  rw [hL]
  have hv : secondOrderOp (fun _ => 1) (fun _ => 0) Real.cos Real.cos =
      fun x => -Real.cos x + Real.cos x * Real.cos x := by
    funext x; rw [secondOrderOp_cos]; ring
  have hd1 : deriv (fun x => -Real.cos x + Real.cos x * Real.cos x) =
      fun x => Real.sin x - 2 * Real.sin x * Real.cos x := by
    funext x
    have : HasDerivAt (fun x => -Real.cos x + Real.cos x * Real.cos x)
        (- -Real.sin x + (-Real.sin x * Real.cos x + Real.cos x * -Real.sin x)) x :=
      ((Real.hasDerivAt_cos x).neg).add ((Real.hasDerivAt_cos x).mul (Real.hasDerivAt_cos x))
    rw [this.deriv]; ring
  have hd2 : deriv (fun x => Real.sin x - 2 * Real.sin x * Real.cos x) 0 = -1 := by
    have : HasDerivAt (fun x => Real.sin x - 2 * Real.sin x * Real.cos x)
        (Real.cos 0 - (2 * Real.cos 0 * Real.cos 0 + 2 * Real.sin 0 * -Real.sin 0)) 0 :=
      (Real.hasDerivAt_sin 0).sub
        (((Real.hasDerivAt_sin 0).const_mul 2).mul (Real.hasDerivAt_cos 0))
    rw [this.deriv]; simp; norm_num
  rw [hv, hd1, hd2]
  simp

end CircleGauge

end ChernoffProductNotes.InverseChernoffMultiDim
