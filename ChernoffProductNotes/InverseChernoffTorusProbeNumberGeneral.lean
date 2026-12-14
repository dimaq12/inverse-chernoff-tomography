import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

/-!
# First-order probe number of the `d`-torus: `P₁(𝕋^d) ≤ d + 2` for every `d`

A first-order operator `L u = c u + ∑ᵢ bᵢ ∂ᵢ u` on a `d`-manifold is determined at `x` by the
values `L f_m (x)` of probes `f_1, …, f_K` exactly when the `1`-jets of the probes span the
`(d+1)`-dimensional jet space at `x`. `P₁(X)` is the least such `K` admitting probes that work at
every point.

**The family.** `iterTorus n : ℝⁿ → ℝⁿ⁺¹` is the iterated torus of revolution
`ι₀ = 0`, and
`ι_{n+1}(x₀, y) = ((2ⁿ + ι_n(y)₀) cos x₀, (2ⁿ + ι_n(y)₀) sin x₀, ι_n(y)₁, …, ι_n(y)_n)`,
i.e. the meridian `ι_n` is shifted by `2ⁿ` along its first axis and revolved around the
remaining axes. For `n = 2, 3` this is exactly the family `(2 + cos b) cos a, …` and
`(4 + (2 + cos z) cos y) cos x, …` of `InverseChernoffProbeBounds` (the explicit tori of the
section "Coefficient identification and test-function numbers" of the accompanying paper). All coordinates satisfy
`|ι_n| ≤ 2ⁿ − 1` (`abs_iterTorus_le`), so the revolution radius `2ⁿ + ι_n(y)₀ ≥ 1` never vanishes.

**Key fact** (`iterTorus_frame`): at every point the `n` partial derivatives of `ι_n` are
nonzero and pairwise orthogonal (the coordinate frame of a torus of revolution is orthogonal:
the Gram matrix of `ι_{n+1}` is `diag((2ⁿ + ι_n(y)₀)², Gram(ι_n))`). Hence `ι_n` is an
immersion `𝕋ⁿ → ℝⁿ⁺¹`.

**Probes** (`torusProbe d`): the constant `1` and the `d + 1` coordinates of `ι_d`; these
`d + 2` functions are `2π`-periodic in every variable (`torusProbe_periodic`) and of class
`ContDiff ℝ ⊤` (`contDiff_torusProbe`).

**Main results.**
* `torus_jets_independent`: if `c f + ∑ bᵢ ∂ᵢ f = 0` at `x` for all `d + 2` probes, then
  `c = b = 0`;
* `torus_jet_frame_linearIndependent`: the value column and the `d` derivative columns of the
  probes are linearly independent in `ℝ^{d+2}` at every point;
* `torus_first_order_unique`: global identification of a first-order operator with
  pointwise coefficients on `𝕋^d` from the `d + 2` probe responses.

Together with the lower bound `P₁(𝕋^d) ≥ d + 2` for `d ≥ 2` (a closed manifold with `d + 1`
probes covers `S^d`; covering-space argument, not formalised here) this gives `P₁(𝕋^d) = d + 2`.
-/

open Function Real Matrix

namespace ChernoffProductNotes.InverseChernoffTorusProbeNumberGeneral

/-! ## Auxiliary facts on `vecCons` -/

lemma dotProduct_eq_head_add_tail {n : ℕ} (v w : Fin (n + 1) → ℝ) :
    v ⬝ᵥ w = v 0 * w 0 + Fin.tail v ⬝ᵥ Fin.tail w := by
  simp [dotProduct, Fin.sum_univ_succ, Fin.tail]

lemma hasDerivAt_vecCons {n : ℕ} {f : ℝ → ℝ} {g : ℝ → Fin n → ℝ} {f' : ℝ} {g' : Fin n → ℝ}
    {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => vecCons (f s) (g s)) (vecCons f' g') t := by
  refine hasDerivAt_pi.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hf
  · simpa using hasDerivAt_pi.1 hg j

lemma hasDerivAt_tail {n : ℕ} {g : ℝ → Fin (n + 1) → ℝ} {g' : Fin (n + 1) → ℝ} {t : ℝ}
    (hg : HasDerivAt g g' t) : HasDerivAt (fun s => Fin.tail (g s)) (Fin.tail g') t :=
  hasDerivAt_pi.2 fun k => hasDerivAt_pi.1 hg k.succ

/-! ## The iterated torus -/

/-- The iterated torus of revolution `ℝⁿ → ℝⁿ⁺¹`: `ι₀ = 0` and
`ι_{n+1}(x) = ((2ⁿ + ι_n(y)₀) cos x₀, (2ⁿ + ι_n(y)₀) sin x₀, ι_n(y)₁, …)` with `y = tail x`. -/
noncomputable def iterTorus : (n : ℕ) → (Fin n → ℝ) → (Fin (n + 1) → ℝ)
  | 0 => fun _ => 0
  | n + 1 => fun x =>
      vecCons ((2 ^ n + iterTorus n (Fin.tail x) 0) * cos (x 0))
        (vecCons ((2 ^ n + iterTorus n (Fin.tail x) 0) * sin (x 0))
          (Fin.tail (iterTorus n (Fin.tail x))))

lemma iterTorus_succ (n : ℕ) (x : Fin (n + 1) → ℝ) :
    iterTorus (n + 1) x =
      vecCons ((2 ^ n + iterTorus n (Fin.tail x) 0) * cos (x 0))
        (vecCons ((2 ^ n + iterTorus n (Fin.tail x) 0) * sin (x 0))
          (Fin.tail (iterTorus n (Fin.tail x)))) := rfl

/-- All coordinates of the iterated torus are bounded by `2ⁿ − 1`. -/
theorem abs_iterTorus_le (n : ℕ) (x : Fin n → ℝ) (j : Fin (n + 1)) :
    |iterTorus n x j| ≤ 2 ^ n - 1 := by
  induction n with
  | zero => simp [iterTorus]
  | succ n ih =>
    have hb := ih (Fin.tail x) 0
    have hR : |2 ^ n + iterTorus n (Fin.tail x) 0| ≤ 2 ^ (n + 1) - 1 := by
      rw [abs_le] at hb ⊢; constructor <;> [skip; skip] <;> rw [pow_succ] <;>
        nlinarith [pow_pos (two_pos (α := ℝ)) n]
    have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    rw [iterTorus_succ]
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [cons_val_zero, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans hR
    · refine Fin.cases ?_ (fun l => ?_) k
      · simp only [cons_val_succ, cons_val_zero, abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans hR
      · simp only [cons_val_succ, Fin.tail]
        have := ih (Fin.tail x) l.succ
        rw [pow_succ]; linarith

/-- The revolution radius `2ⁿ + ι_n(y)₀` is at least `1`. -/
theorem one_le_radius (n : ℕ) (y : Fin n → ℝ) : 1 ≤ 2 ^ n + iterTorus n y 0 := by
  have := abs_iterTorus_le n y 0
  rw [abs_le] at this; linarith

/-- `2π`-periodicity of the iterated torus in each variable. -/
theorem iterTorus_periodic (n : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    iterTorus n (update x i (x i + 2 * π)) = iterTorus n x := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [iterTorus_succ, iterTorus_succ]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Fin.tail_update_zero, cos_add_two_pi, sin_add_two_pi]
    · have hne : (j.succ : Fin (n + 1)) ≠ 0 := Fin.succ_ne_zero j
      rw [Fin.tail_update_succ, update_of_ne hne.symm]
      have := ih (Fin.tail x) j
      simp only [Fin.tail] at this ⊢
      rw [this]

/-- **Orthogonal coordinate frame.** At every point the partial derivatives of the iterated
torus exist, are nonzero, and are pairwise orthogonal. -/
theorem iterTorus_frame (n : ℕ) (x : Fin n → ℝ) :
    ∃ D : Fin n → Fin (n + 1) → ℝ,
      (∀ i, HasDerivAt (fun s => iterTorus n (update x i s)) (D i) (x i)) ∧
      (∀ i, 0 < D i ⬝ᵥ D i) ∧ (∀ i j, i ≠ j → D i ⬝ᵥ D j = 0) := by
  induction n with
  | zero => exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨D', hD', hpos, horth⟩ := ih (Fin.tail x)
    set y := Fin.tail x with hy
    set R := 2 ^ n + iterTorus n y 0 with hR
    have hR1 : 1 ≤ R := one_le_radius n y
    set c := cos (x 0)
    set s := sin (x 0)
    have hcs : s ^ 2 + c ^ 2 = 1 := sin_sq_add_cos_sq _
    let D0 : Fin (n + 2) → ℝ := vecCons (-(R * s)) (vecCons (R * c) 0)
    let DS : Fin n → Fin (n + 2) → ℝ := fun j =>
      vecCons (D' j 0 * c) (vecCons (D' j 0 * s) (Fin.tail (D' j)))
    refine ⟨vecCons D0 DS, fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · simp only [cons_val_zero]
        have e : (fun t => iterTorus (n + 1) (update x 0 t)) = fun t =>
            vecCons (R * cos t) (vecCons (R * sin t) (Fin.tail (iterTorus n y))) := by
          funext t; rw [iterTorus_succ, Fin.tail_update_zero]; simp [hR, hy]
        rw [e]
        refine hasDerivAt_vecCons ?_ (hasDerivAt_vecCons ?_ (hasDerivAt_const _ _))
        · simpa [mul_comm] using (hasDerivAt_cos (x 0)).const_mul R
        · simpa using (hasDerivAt_sin (x 0)).const_mul R
      · simp only [cons_val_succ]
        have hne : (j.succ : Fin (n + 1)) ≠ 0 := Fin.succ_ne_zero j
        have e : (fun t => iterTorus (n + 1) (update x j.succ t)) = fun t =>
            vecCons ((2 ^ n + iterTorus n (update y j t) 0) * c)
              (vecCons ((2 ^ n + iterTorus n (update y j t) 0) * s)
                (Fin.tail (iterTorus n (update y j t)))) := by
          funext t; rw [iterTorus_succ, Fin.tail_update_succ, update_of_ne hne.symm]
        rw [e]
        have h := hD' j
        have h0 := (hasDerivAt_pi.1 h 0).const_add (2 ^ n)
        refine hasDerivAt_vecCons (h0.mul_const c) (hasDerivAt_vecCons (h0.mul_const s)
          (hasDerivAt_tail h))
    · refine Fin.cases ?_ (fun j => ?_) i
      · have e : D0 ⬝ᵥ D0 = R ^ 2 := by
          simp only [D0, cons_dotProduct_cons, dotProduct_zero]
          linear_combination R ^ 2 * hcs
        simp only [cons_val_zero]; rw [e]; positivity
      · simp only [cons_val_succ, DS, cons_dotProduct_cons]
        have := hpos j
        rw [dotProduct_eq_head_add_tail] at this
        nlinarith
    · have key0 : ∀ j, D0 ⬝ᵥ DS j = 0 := fun j => by
        simp only [D0, DS, cons_dotProduct_cons, zero_dotProduct]; ring
      revert hij
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> intro hij
      · exact absurd rfl hij
      · simpa using key0 j'
      · simpa [dotProduct_comm] using key0 i'
      · have hij' : i' ≠ j' := fun h => hij (by rw [h])
        have := horth i' j' hij'
        rw [dotProduct_eq_head_add_tail] at this
        simp only [cons_val_succ, DS, cons_dotProduct_cons]
        linear_combination this + D' i' 0 * D' j' 0 * hcs

lemma contDiff_coord {m : ℕ} (k : Fin m) : ContDiff ℝ ⊤ (fun x : Fin m → ℝ => x k) :=
  contDiff_apply ℝ (fun _ => ℝ) k

/-- Smoothness of the iterated torus. -/
theorem contDiff_iterTorus (n : ℕ) : ContDiff ℝ ⊤ (iterTorus n) := by
  induction n with
  | zero => exact contDiff_const
  | succ n ih =>
    have htail : ContDiff ℝ ⊤ (fun x : Fin (n + 1) → ℝ => Fin.tail x) :=
      contDiff_pi.2 fun k => contDiff_coord k.succ
    have hφ : ContDiff ℝ ⊤ (fun x : Fin (n + 1) → ℝ => iterTorus n (Fin.tail x)) := ih.comp htail
    have hφ0 : ContDiff ℝ ⊤ (fun x : Fin (n + 1) → ℝ => iterTorus n (Fin.tail x) 0) :=
      (contDiff_coord 0).comp hφ
    have hx0 : ContDiff ℝ ⊤ (fun x : Fin (n + 1) → ℝ => x 0) := contDiff_coord 0
    have hR : ContDiff ℝ ⊤ (fun x : Fin (n + 1) → ℝ => 2 ^ n + iterTorus n (Fin.tail x) 0) :=
      contDiff_const.add hφ0
    refine contDiff_pi.2 fun j => ?_
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [iterTorus_succ, cons_val_zero]
      exact hR.mul (contDiff_cos.comp hx0)
    · refine Fin.cases ?_ (fun l => ?_) k
      · simp only [iterTorus_succ, cons_val_succ, cons_val_zero]
        exact hR.mul (contDiff_sin.comp hx0)
      · simp only [iterTorus_succ, cons_val_succ, Fin.tail]
        exact (contDiff_coord l.succ).comp hφ

/-- Sanity check: for `n = 2` the iterated torus is the standard torus of revolution. -/
theorem iterTorus_two (a b : ℝ) :
    iterTorus 2 ![a, b] = ![(2 + cos b) * cos a, (2 + cos b) * sin a, sin b] := by
  ext j; fin_cases j <;> simp [iterTorus, Fin.tail]

/-! ## The `d + 2` probes on `𝕋^d` -/

/-- The partial derivative `∂ᵢ u (x)` along the `i`-th coordinate line. -/
noncomputable def pd {d : ℕ} (i : Fin d) (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  deriv (fun s => u (update x i s)) (x i)

/-- The first-order operator `c u + ∑ᵢ bᵢ ∂ᵢ u` with coefficients `θ = (c, b₀, …, b_{d-1})`. -/
noncomputable def op1 {d : ℕ} (θ : Fin (d + 1) → ℝ) (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  θ 0 * u x + ∑ i : Fin d, θ i.succ * pd i u x

/-- The `d + 2` probes on `𝕋^d`: the constant `1` and the coordinates of the iterated torus. -/
noncomputable def torusProbe (d : ℕ) : Fin (d + 2) → (Fin d → ℝ) → ℝ :=
  vecCons (fun _ => 1) (fun m x => iterTorus d x m)

theorem torusProbe_periodic (d : ℕ) (m : Fin (d + 2)) (x : Fin d → ℝ) (i : Fin d) :
    torusProbe d m (update x i (x i + 2 * π)) = torusProbe d m x := by
  refine Fin.cases ?_ (fun k => ?_) m
  · simp [torusProbe]
  · simp [torusProbe, iterTorus_periodic]

theorem contDiff_torusProbe (d : ℕ) (m : Fin (d + 2)) : ContDiff ℝ ⊤ (torusProbe d m) := by
  refine Fin.cases ?_ (fun k => ?_) m
  · simpa [torusProbe] using contDiff_const
  · simp only [torusProbe, cons_val_succ]
    exact (contDiff_coord k).comp (contDiff_iterTorus d)

/-- Partial derivatives of the probes: `∂ᵢ 1 = 0`, `∂ᵢ ι_m = (D i)_m`. -/
lemma pd_torusProbe {d : ℕ} (x : Fin d → ℝ) (D : Fin d → Fin (d + 1) → ℝ)
    (hD : ∀ i, HasDerivAt (fun s => iterTorus d (update x i s)) (D i) (x i)) (i : Fin d) :
    pd i (torusProbe d 0) x = 0 ∧ ∀ k : Fin (d + 1), pd i (torusProbe d k.succ) x = D i k := by
  refine ⟨by simp [pd, torusProbe], fun k => ?_⟩
  simp only [pd, torusProbe, cons_val_succ]
  exact (hasDerivAt_pi.1 (hD i) k).deriv

/-- **`d + 2` probes determine a first-order operator on `𝕋^d` pointwise.** If
`c f + ∑ᵢ bᵢ ∂ᵢ f = 0` at `x` for all `d + 2` probes `f`, then `c = b = 0`. -/
theorem torus_jets_independent (d : ℕ) (x : Fin d → ℝ) (θ : Fin (d + 1) → ℝ)
    (h : ∀ m, op1 θ (torusProbe d m) x = 0) : θ = 0 := by
  obtain ⟨D, hD, hpos, horth⟩ := iterTorus_frame d x
  have hpd := pd_torusProbe x D hD
  have h0 := h 0
  simp only [op1, (fun i => (hpd i).1), mul_zero, Finset.sum_const_zero, add_zero] at h0
  have hc : θ 0 = 0 := by simpa [torusProbe] using h0
  -- the derivative relation `∑ᵢ bᵢ D i = 0`
  have hrel : ∀ k : Fin (d + 1), ∑ i, θ i.succ * D i k = 0 := fun k => by
    have := h k.succ
    simp only [op1, hc, zero_mul, zero_add, (fun i => (hpd i).2 k)] at this
    exact this
  have hb : ∀ j : Fin d, θ j.succ = 0 := fun j => by
    have e : ∑ k, (∑ i, θ i.succ * D i k) * D j k = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hrel k, zero_mul]
    simp only [Finset.sum_mul] at e
    rw [Finset.sum_comm] at e
    have e2 : ∑ i, θ i.succ * (D i ⬝ᵥ D j) = 0 := by
      rw [← e]; refine Finset.sum_congr rfl fun i _ => ?_
      simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; ring
    rw [Finset.sum_eq_single j (fun i _ hij => by rw [horth i j hij, mul_zero])
      (fun hj => absurd (Finset.mem_univ j) hj)] at e2
    exact (mul_eq_zero.1 e2).resolve_right (hpos j).ne'
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hc
  · simpa using hb j

/-- **Jet frame.** At every point of `𝕋^d` the value column `(f_m(x))_m` and the derivative
columns `(∂ᵢ f_m(x))_m` of the `d + 2` probes are linearly independent in `ℝ^{d+2}`; i.e.
the `1`-jets of the probes span the `(d+1)`-dimensional jet space. -/
theorem torus_jet_frame_linearIndependent (d : ℕ) (x : Fin d → ℝ) :
    LinearIndependent ℝ (vecCons (fun m => torusProbe d m x)
      (fun i m => pd i (torusProbe d m) x) : Fin (d + 1) → Fin (d + 2) → ℝ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have := torus_jets_independent d x g fun m => by
    have hm := congrFun hg m
    simp only [Finset.sum_apply, Fin.sum_univ_succ, Pi.smul_apply, smul_eq_mul, cons_val_zero,
      cons_val_succ, Pi.zero_apply] at hm
    simp only [op1]
    linarith
  exact fun i => congrFun this i

/-- **Global identification of a first-order operator on `𝕋^d` from `d + 2` probes.** Two
coefficient fields producing the same responses on all probes coincide. Hence
`P₁(𝕋^d) ≤ d + 2` for every `d`. -/
theorem torus_first_order_unique (d : ℕ) (θ₁ θ₂ : (Fin d → ℝ) → Fin (d + 1) → ℝ)
    (h : ∀ m x, op1 (θ₁ x) (torusProbe d m) x = op1 (θ₂ x) (torusProbe d m) x) : θ₁ = θ₂ := by
  funext x
  have := torus_jets_independent d x (θ₁ x - θ₂ x) fun m => by
    have hm := h m x
    simp only [op1, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] at hm ⊢
    linarith
  exact sub_eq_zero.1 this

/-- **Probe-number statement.** For every `d` there are `d + 2` smooth, `2π`-periodic probes on
`ℝ^d` (i.e. functions on `𝕋^d`) whose first-order jets span the jet space at every point. -/
theorem probeNumber_torus_le (d : ℕ) :
    ∃ f : Fin (d + 2) → (Fin d → ℝ) → ℝ,
      (∀ m, ContDiff ℝ ⊤ (f m)) ∧
      (∀ m x i, f m (update x i (x i + 2 * π)) = f m x) ∧
      (∀ x, LinearIndependent ℝ (vecCons (fun m => f m x)
        (fun i m => pd i (f m) x) : Fin (d + 1) → Fin (d + 2) → ℝ)) :=
  ⟨torusProbe d, contDiff_torusProbe d, torusProbe_periodic d,
    torus_jet_frame_linearIndependent d⟩

end ChernoffProductNotes.InverseChernoffTorusProbeNumberGeneral
