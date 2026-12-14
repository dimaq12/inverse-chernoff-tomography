import Mathlib

/-!
# Holonomic frames of the second-order jet bundle on `𝕋²` and `S²`

A second-order operator `L = ∑ a_{ij} ∂_i∂_j + ∑ b_i ∂_i + c` on a surface is determined
pointwise by its action on probes `u_1, …, u_K` exactly at the points where the `2`-jets
`j²u_m(x)` span the `6`-dimensional space of `2`-jets.  We record explicit families of `K = 6`
probes (the minimum possible) whose `2`-jets span at every point.

* On the torus we use the map of R. De Leo (arXiv:2605.24610, free maps of `𝕋²` into `ℝ⁵` in
  the critical dimension), completed by the constant probe.  The jet determinant equals
  `6 + 2 cos 2b + sin 2b`, which is at least `3`.
* On the sphere we use the six quadratic monomials `x², y², z², xy, xz, yz` (the Veronese map).
  In the parametrisation `(sin a, cos a sin b, cos a cos b)` the jet determinant is
  `-4 cos⁴ a`; together with a permuted parametrisation this covers every point of `S²`.
* A family of `3` torus characters `cos θ_k, sin θ_k`, `θ_k = m_k a + n_k b`, never works:
  its jet determinant vanishes identically.

Partial derivatives are taken in the coordinates `(a, b)`: `∂_a u (a, b)` is the derivative of
`t ↦ u t b` at `a`, and the mixed derivative is `∂_a (∂_b u)`.
-/

open Matrix Real

namespace ChernoffProductNotes.InverseChernoffJetFrames

/-! ## 1. One-variable functions with explicit first and second derivatives -/

/-- A real function together with explicit first and second derivatives. -/
structure C2Fun where
  /-- The function. -/
  f : ℝ → ℝ
  /-- Its derivative. -/
  f1 : ℝ → ℝ
  /-- Its second derivative. -/
  f2 : ℝ → ℝ
  hf : ∀ t, HasDerivAt f (f1 t) t
  hf1 : ∀ t, HasDerivAt f1 (f2 t) t

namespace C2Fun

/-- A constant function. -/
def const (c : ℝ) : C2Fun where
  f := fun _ => c
  f1 := fun _ => 0
  f2 := fun _ => 0
  hf := fun t => hasDerivAt_const t c
  hf1 := fun t => hasDerivAt_const t 0

/-- `t ↦ cos (n t)`. -/
noncomputable def cosMul (n : ℝ) : C2Fun where
  f := fun t => Real.cos (n * t)
  f1 := fun t => -n * Real.sin (n * t)
  f2 := fun t => -n * (n * Real.cos (n * t))
  hf := fun t => by
    have h := ((hasDerivAt_id' t).const_mul n).cos
    convert h using 1; ring
  hf1 := fun t => by
    have h := (((hasDerivAt_id' t).const_mul n).sin).const_mul (-n)
    convert h using 1; ring

/-- `t ↦ sin (n t)`. -/
noncomputable def sinMul (n : ℝ) : C2Fun where
  f := fun t => Real.sin (n * t)
  f1 := fun t => n * Real.cos (n * t)
  f2 := fun t => -n * (n * Real.sin (n * t))
  hf := fun t => by
    have h := ((hasDerivAt_id' t).const_mul n).sin
    convert h using 1; ring
  hf1 := fun t => by
    have h := (((hasDerivAt_id' t).const_mul n).cos).const_mul n
    convert h using 1; ring

/-- `t ↦ α + β cos t + γ sin t`. -/
noncomputable def aff (α β γ : ℝ) : C2Fun where
  f := fun t => α + β * Real.cos t + γ * Real.sin t
  f1 := fun t => -(β * Real.sin t) + γ * Real.cos t
  f2 := fun t => -(β * Real.cos t) - γ * Real.sin t
  hf := fun t => by
    have h := ((hasDerivAt_const t α).add ((hasDerivAt_cos t).const_mul β)).add
      ((hasDerivAt_sin t).const_mul γ)
    convert h using 1; ring
  hf1 := fun t => by
    have h := ((hasDerivAt_sin t).const_mul β).neg.add ((hasDerivAt_cos t).const_mul γ)
    convert h using 1; ring

/-- Product of two such functions (Leibniz rule). -/
def mul (p q : C2Fun) : C2Fun where
  f := fun t => p.f t * q.f t
  f1 := fun t => p.f1 t * q.f t + p.f t * q.f1 t
  f2 := fun t => p.f2 t * q.f t + 2 * (p.f1 t * q.f1 t) + p.f t * q.f2 t
  hf := fun t => (p.hf t).mul (q.hf t)
  hf1 := fun t => by
    have h := ((p.hf1 t).mul (q.hf t)).add ((p.hf t).mul (q.hf1 t))
    convert h using 1; ring

end C2Fun

/-! ## 2. Two-variable jets and the operator -/

/-- `∂_a u`. -/
noncomputable def pa (u : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ := fun a b => deriv (fun t => u t b) a

/-- `∂_b u`. -/
noncomputable def pb (u : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ := fun a b => deriv (fun t => u a t) b

/-- The `2`-jet `(u, ∂_a u, ∂_b u, ∂_a²u, ∂_a∂_b u, ∂_b²u)` at `(a, b)`. -/
noncomputable def jet2 (u : ℝ → ℝ → ℝ) (a b : ℝ) : Fin 6 → ℝ :=
  ![u a b, pa u a b, pb u a b, pa (pa u) a b, pa (pb u) a b, pb (pb u) a b]

/-- `L_θ u = θ₀ u + θ₁ ∂_a u + θ₂ ∂_b u + θ₃ ∂_a²u + θ₄ ∂_a∂_b u + θ₅ ∂_b²u` at `(a, b)`. -/
noncomputable def op (θ : Fin 6 → ℝ) (u : ℝ → ℝ → ℝ) (a b : ℝ) : ℝ := θ ⬝ᵥ jet2 u a b

/-- A sum of two separated products `p(a) q(b) + r(a) s(b)`. -/
def sep (p q r s : C2Fun) : ℝ → ℝ → ℝ := fun a b => p.f a * q.f b + r.f a * s.f b

lemma pa_sep_gen {f f' g h h' k : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hh : ∀ t, HasDerivAt h (h' t) t) :
    pa (fun a b => f a * g b + h a * k b) = fun a b => f' a * g b + h' a * k b := by
  funext a b
  exact (((hf a).mul_const (g b)).add ((hh a).mul_const (k b))).deriv

lemma pb_sep_gen {f g g' h k k' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t)
    (hk : ∀ t, HasDerivAt k (k' t) t) :
    pb (fun a b => f a * g b + h a * k b) = fun a b => f a * g' b + h a * k' b := by
  funext a b
  exact (((hg b).const_mul (f a)).add ((hk b).const_mul (h a))).deriv

/-- Explicit `2`-jet of a sum of two separated products. -/
theorem jet2_sep (p q r s : C2Fun) (a b : ℝ) :
    jet2 (sep p q r s) a b =
      ![p.f a * q.f b + r.f a * s.f b, p.f1 a * q.f b + r.f1 a * s.f b,
        p.f a * q.f1 b + r.f a * s.f1 b, p.f2 a * q.f b + r.f2 a * s.f b,
        p.f1 a * q.f1 b + r.f1 a * s.f1 b, p.f a * q.f2 b + r.f a * s.f2 b] := by
  have h1 : pa (sep p q r s) = fun a b => p.f1 a * q.f b + r.f1 a * s.f b :=
    pa_sep_gen p.hf r.hf
  have h2 : pb (sep p q r s) = fun a b => p.f a * q.f1 b + r.f a * s.f1 b :=
    pb_sep_gen q.hf s.hf
  have h11 : pa (pa (sep p q r s)) = fun a b => p.f2 a * q.f b + r.f2 a * s.f b := by
    rw [h1]; exact pa_sep_gen p.hf1 r.hf1
  have h12 : pa (pb (sep p q r s)) = fun a b => p.f1 a * q.f1 b + r.f1 a * s.f1 b := by
    rw [h2]; exact pa_sep_gen p.hf r.hf
  have h22 : pb (pb (sep p q r s)) = fun a b => p.f a * q.f2 b + r.f a * s.f2 b := by
    rw [h2]; exact pb_sep_gen q.hf1 s.hf1
  simp only [jet2]
  rw [h11, h12, h22, h1, h2]
  rfl

/-- If the jet matrix of six probes is invertible at `(a, b)`, the six coefficients at `(a, b)`
are determined by the values `L u_m (a, b)`. -/
theorem coeff_eq_of_det_ne_zero (u : Fin 6 → ℝ → ℝ → ℝ) (a b : ℝ)
    (hdet : (Matrix.of fun m => jet2 (u m) a b).det ≠ 0) (θ₁ θ₂ : Fin 6 → ℝ)
    (h : ∀ m, op θ₁ (u m) a b = op θ₂ (u m) a b) : θ₁ = θ₂ := by
  have hv : (Matrix.of fun m => jet2 (u m) a b) *ᵥ (θ₁ - θ₂) = 0 := by
    funext m
    have hm := h m
    simp only [op] at hm
    simp only [mulVec, Matrix.of_apply, Pi.zero_apply, dotProduct_sub]
    rw [dotProduct_comm, dotProduct_comm (jet2 (u m) a b), hm, sub_self]
  exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hdet hv)

/-! ## 3. Six probes on the torus -/

open C2Fun in
/-- Six `2π`-periodic probes on `𝕋²`: the constant and the five components of De Leo's free map
`R(a) v(b)`, `R(a) = diag(rot a, rot 2a, 1)`. -/
noncomputable def torusProbe : Fin 6 → ℝ → ℝ → ℝ :=
  ![sep (const 1) (const 1) (const 0) (const 0),
    sep (cosMul 1) (aff 1 0 1) (sinMul 1) (const (-1)),
    sep (sinMul 1) (aff 1 0 1) (cosMul 1) (const 1),
    sep (cosMul 2) (aff (-2) 0 (-1)) (sinMul 2) (aff (-1) (-1) (-1)),
    sep (sinMul 2) (aff (-2) 0 (-1)) (cosMul 2) (aff 1 1 1),
    sep (const 1) (aff 0 1 (-3)) (const 0) (const 0)]

/-- The probes in closed form. -/
theorem torusProbe_eq (a b : ℝ) :
    torusProbe 0 a b = 1 ∧
    torusProbe 1 a b = (1 + Real.sin b) * Real.cos a - Real.sin a ∧
    torusProbe 2 a b = (1 + Real.sin b) * Real.sin a + Real.cos a ∧
    torusProbe 3 a b = -(2 + Real.sin b) * Real.cos (2 * a)
      - (1 + Real.cos b + Real.sin b) * Real.sin (2 * a) ∧
    torusProbe 4 a b = -(2 + Real.sin b) * Real.sin (2 * a)
      + (1 + Real.cos b + Real.sin b) * Real.cos (2 * a) ∧
    torusProbe 5 a b = Real.cos b - 3 * Real.sin b := by
  simp only [torusProbe, sep, C2Fun.const, C2Fun.cosMul, C2Fun.sinMul, C2Fun.aff,
    Matrix.cons_val, one_mul]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

lemma cos_two_mul_add_two_pi (a : ℝ) : Real.cos (2 * (a + 2 * π)) = Real.cos (2 * a) := by
  rw [show 2 * (a + 2 * π) = 2 * a + 2 * π + 2 * π by ring, cos_add_two_pi, cos_add_two_pi]

lemma sin_two_mul_add_two_pi (a : ℝ) : Real.sin (2 * (a + 2 * π)) = Real.sin (2 * a) := by
  rw [show 2 * (a + 2 * π) = 2 * a + 2 * π + 2 * π by ring, sin_add_two_pi, sin_add_two_pi]

/-- The probes are `2π`-periodic in both variables, i.e. functions on `𝕋²`. -/
theorem torusProbe_periodic (m : Fin 6) (a b : ℝ) :
    torusProbe m (a + 2 * π) b = torusProbe m a b ∧
    torusProbe m a (b + 2 * π) = torusProbe m a b := by
  fin_cases m <;>
  simp [torusProbe, sep, C2Fun.const, C2Fun.cosMul, C2Fun.sinMul, C2Fun.aff,
    cos_two_mul_add_two_pi, sin_two_mul_add_two_pi]

/-- The `6 × 6` jet matrix of the torus probes at `(a, b)`. -/
noncomputable def torusJet (a b : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun m => jet2 (torusProbe m) a b

/-- The torus jet matrix as a polynomial matrix in `cos a, sin a, cos 2a, sin 2a, cos b, sin b`. -/
def torusJetPoly (c1 s1 c2 s2 C S : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1, 0, 0, 0, 0, 0;
    S * c1 + c1 - s1, -S * s1 - c1 - s1, C * c1, -S * c1 - c1 + s1, -C * s1, -S * c1;
    S * s1 + c1 + s1, S * c1 + c1 - s1, C * s1, -S * s1 - c1 - s1, C * c1, -S * s1;
    -C * s2 - S * c2 - S * s2 - 2 * c2 - s2, -2 * C * c2 - 2 * S * c2 + 2 * S * s2 - 2 * c2 + 4 * s2, -C * c2 - C * s2 + S * s2, 4 * C * s2 + 4 * S * c2 + 4 * S * s2 + 8 * c2 + 4 * s2, -2 * C * c2 + 2 * C * s2 + 2 * S * c2, C * s2 + S * c2 + S * s2;
    C * c2 + S * c2 - S * s2 + c2 - 2 * s2, -2 * C * s2 - 2 * S * c2 - 2 * S * s2 - 4 * c2 - 2 * s2, C * c2 - C * s2 - S * c2, -4 * C * c2 - 4 * S * c2 + 4 * S * s2 - 4 * c2 + 8 * s2, -2 * C * c2 - 2 * C * s2 + 2 * S * s2, -C * c2 - S * c2 + S * s2;
    C - 3 * S, 0, -3 * C - S, 0, 0, -C + 3 * S]

theorem torusJet_eq (a b : ℝ) :
    torusJet a b = torusJetPoly (Real.cos a) (Real.sin a) (Real.cos (2 * a)) (Real.sin (2 * a))
      (Real.cos b) (Real.sin b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  simp [torusJet, torusJetPoly, torusProbe, jet2_sep, C2Fun.const, C2Fun.cosMul, C2Fun.sinMul,
    C2Fun.aff] <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem torusJetPoly_det (c1 s1 c2 s2 C S : ℝ) :
    (torusJetPoly c1 s1 c2 s2 C S).det =
      2 * (S ^ 2 + C ^ 2) * (s1 ^ 2 + c1 ^ 2) * (s2 ^ 2 + c2 ^ 2)
        * (4 * C ^ 3 + 4 * C ^ 2 + 4 * C * S ^ 2 + C * S - 4 * C + 2 * S ^ 2) := by
  unfold torusJetPoly
  simp (config := { maxSteps := 5000000 }) only [Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    Matrix.submatrix_apply, Fin.zero_succAbove, Fin.succ_succAbove_zero, Fin.succ_succAbove_succ,
    Matrix.det_unique, Fin.default_eq_zero, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.val_succ, Fin.val_zero]
  ring

set_option maxRecDepth 10000 in
/-- **Jet determinant on the torus:** `det = 6 + 2 cos 2b + sin 2b`, independent of `a`. -/
theorem torusJet_det (a b : ℝ) :
    (torusJet a b).det = 6 + 2 * Real.cos (2 * b) + Real.sin (2 * b) := by
  rw [torusJet_eq, torusJetPoly_det, sin_sq_add_cos_sq, sin_sq_add_cos_sq, sin_sq_add_cos_sq,
    cos_two_mul, sin_two_mul]
  linear_combination (8 * Real.cos b + 4) * sin_sq_add_cos_sq b

theorem torusJet_det_ge (a b : ℝ) : 3 ≤ (torusJet a b).det := by
  rw [torusJet_det]
  linarith [neg_one_le_cos (2 * b), neg_one_le_sin (2 * b)]

/-- **Six probes suffice on `𝕋²`:** the jet matrix is invertible at every point. -/
theorem torusJet_det_ne_zero (a b : ℝ) : (torusJet a b).det ≠ 0 := by
  intro h
  have h3 := torusJet_det_ge a b
  rw [h] at h3
  norm_num at h3

/-- **Global identification on `𝕋²` with six probes.** Two coefficient fields that agree on the
six torus probes at every point coincide. -/
theorem torus_two_coefficients_unique (θ₁ θ₂ : ℝ → ℝ → Fin 6 → ℝ)
    (h : ∀ m a b, op (θ₁ a b) (torusProbe m) a b = op (θ₂ a b) (torusProbe m) a b) :
    θ₁ = θ₂ := by
  funext a b
  exact coeff_eq_of_det_ne_zero torusProbe a b (torusJet_det_ne_zero a b) _ _ (h · a b)

/-! ## 4. Torus characters never give a frame -/

/-- The jet matrix of `cos θ_k, sin θ_k` (`k = 0, 1, 2`) for characters `θ_k = m_k a + n_k b`,
written with `c_k = cos θ_k`, `s_k = sin θ_k`: the row of `cos θ` is
`(c, -m s, -n s, -m² c, -mn c, -n² c)` and the row of `sin θ` is
`(s, m c, n c, -m² s, -mn s, -n² s)`. -/
def charJet (m0 n0 c0 s0 m1 n1 c1 s1 m2 n2 c2 s2 : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![c0, -(m0 * s0), -(n0 * s0), -(m0 * m0 * c0), -(m0 * n0 * c0), -(n0 * n0 * c0);
    s0, m0 * c0, n0 * c0, -(m0 * m0 * s0), -(m0 * n0 * s0), -(n0 * n0 * s0);
    c1, -(m1 * s1), -(n1 * s1), -(m1 * m1 * c1), -(m1 * n1 * c1), -(n1 * n1 * c1);
    s1, m1 * c1, n1 * c1, -(m1 * m1 * s1), -(m1 * n1 * s1), -(n1 * n1 * s1);
    c2, -(m2 * s2), -(n2 * s2), -(m2 * m2 * c2), -(m2 * n2 * c2), -(n2 * n2 * c2);
    s2, m2 * c2, n2 * c2, -(m2 * m2 * s2), -(m2 * n2 * s2), -(n2 * n2 * s2)]

/-- Even/odd parts `E_k = (1, 0, 0, -m², -mn, -n²)`, `O_k = (0, m, n, 0, 0, 0)`. -/
def charParts (m0 n0 m1 n1 m2 n2 : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1, 0, 0, -(m0 * m0), -(m0 * n0), -(n0 * n0);
    0, m0, n0, 0, 0, 0;
    1, 0, 0, -(m1 * m1), -(m1 * n1), -(n1 * n1);
    0, m1, n1, 0, 0, 0;
    1, 0, 0, -(m2 * m2), -(m2 * n2), -(n2 * n2);
    0, m2, n2, 0, 0, 0]

/-- Block-diagonal rotation taking `(E_k, O_k)` to the rows of `cos θ_k, sin θ_k`. -/
def charRot (c0 s0 c1 s1 c2 s2 : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![c0, -s0, 0, 0, 0, 0;
    s0, c0, 0, 0, 0, 0;
    0, 0, c1, -s1, 0, 0;
    0, 0, s1, c1, 0, 0;
    0, 0, 0, 0, c2, -s2;
    0, 0, 0, 0, s2, c2]

theorem charJet_eq_mul (m0 n0 c0 s0 m1 n1 c1 s1 m2 n2 c2 s2 : ℝ) :
    charJet m0 n0 c0 s0 m1 n1 c1 s1 m2 n2 c2 s2 =
      charRot c0 s0 c1 s1 c2 s2 * charParts m0 n0 m1 n1 m2 n2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  simp [charJet, charRot, charParts, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem charParts_det (m0 n0 m1 n1 m2 n2 : ℝ) : (charParts m0 n0 m1 n1 m2 n2).det = 0 := by
  unfold charParts
  simp (config := { maxSteps := 5000000 }) only [Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    Matrix.submatrix_apply, Fin.zero_succAbove, Fin.succ_succAbove_zero, Fin.succ_succAbove_succ,
    Matrix.det_unique, Fin.default_eq_zero, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.val_succ, Fin.val_zero]
  ring

/-- **Three characters never suffice.** For any frequencies and phases the jet matrix of
`cos θ_k, sin θ_k` (`k = 0, 1, 2`) is singular, since the three first-order parts `(m_k, n_k)`
are linearly dependent in `ℝ²`.  Consequently no orbit `exp(aA + bB) v` of a linear torus
action on `ℝ⁶` gives a jet frame on `𝕋²`. -/
theorem charJet_det_eq_zero (m0 n0 c0 s0 m1 n1 c1 s1 m2 n2 c2 s2 : ℝ) :
    (charJet m0 n0 c0 s0 m1 n1 c1 s1 m2 n2 c2 s2).det = 0 := by
  rw [charJet_eq_mul, Matrix.det_mul, charParts_det, mul_zero]

/-! ## 5. Six quadratic probes on the sphere -/

open C2Fun in
/-- `1, X², Y², XY, XZ, YZ` along `(X, Y, Z) = (sin a, cos a sin b, cos a cos b)`. -/
noncomputable def sphereProbe : Fin 6 → ℝ → ℝ → ℝ :=
  ![sep (const 1) (const 1) (const 0) (const 0),
    sep (mul (sinMul 1) (sinMul 1)) (const 1) (const 0) (const 0),
    sep (mul (cosMul 1) (cosMul 1)) (mul (sinMul 1) (sinMul 1)) (const 0) (const 0),
    sep (mul (sinMul 1) (cosMul 1)) (sinMul 1) (const 0) (const 0),
    sep (mul (sinMul 1) (cosMul 1)) (cosMul 1) (const 0) (const 0),
    sep (mul (cosMul 1) (cosMul 1)) (mul (sinMul 1) (cosMul 1)) (const 0) (const 0)]

/-- The parametrisation `Ψ(a, b) = (sin a, cos a sin b, cos a cos b)` of `S²`. -/
noncomputable def sphParam (a b : ℝ) : ℝ × ℝ × ℝ :=
  (Real.sin a, Real.cos a * Real.sin b, Real.cos a * Real.cos b)

/-- The permuted parametrisation `Ψ'(a, b) = (cos a cos b, sin a, cos a sin b)`. -/
noncomputable def sphParam' (a b : ℝ) : ℝ × ℝ × ℝ :=
  (Real.cos a * Real.cos b, Real.sin a, Real.cos a * Real.sin b)

/-- The probes `1, x², y², xy, xz, yz` on `ℝ³`. -/
def quadMono : Fin 6 → ℝ × ℝ × ℝ → ℝ :=
  ![fun _ => 1, fun p => p.1 ^ 2, fun p => p.2.1 ^ 2, fun p => p.1 * p.2.1,
    fun p => p.1 * p.2.2, fun p => p.2.1 * p.2.2]

/-- The cyclically permuted probes `1, y², z², yz, yx, zx` on `ℝ³`. -/
def quadMono' : Fin 6 → ℝ × ℝ × ℝ → ℝ :=
  ![fun _ => 1, fun p => p.2.1 ^ 2, fun p => p.2.2 ^ 2, fun p => p.2.1 * p.2.2,
    fun p => p.2.1 * p.1, fun p => p.2.2 * p.1]

theorem sphereProbe_eq (m : Fin 6) (a b : ℝ) :
    sphereProbe m a b = quadMono m (sphParam a b) ∧
    sphereProbe m a b = quadMono' m (sphParam' a b) := by
  fin_cases m <;>
  simp [sphereProbe, quadMono, quadMono', sphParam, sphParam', sep, C2Fun.mul, C2Fun.const,
    C2Fun.cosMul, C2Fun.sinMul] <;> ring

/-- On `S²` both probe families span the same space: the restrictions of the quadratic forms. -/
theorem quadMono_span_on_sphere (p : ℝ × ℝ × ℝ) (hp : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1) :
    p.2.2 ^ 2 = 1 - p.1 ^ 2 - p.2.1 ^ 2 ∧ p.1 ^ 2 = 1 - p.2.1 ^ 2 - p.2.2 ^ 2 := by
  constructor <;> linarith

/-- The sphere jet matrix as a polynomial matrix in `cos a, sin a, cos b, sin b`. -/
def sphereJetPoly (c1 s1 C S : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1, 0, 0, 0, 0, 0;
    s1^2, 2 * c1 * s1, 0, 2 * c1^2 - 2 * s1^2, 0, 0;
    S^2 * c1^2, -2 * S^2 * c1 * s1, 2 * C * S * c1^2, -2 * S^2 * c1^2 + 2 * S^2 * s1^2, -4 * C * S * c1 * s1, 2 * C^2 * c1^2 - 2 * S^2 * c1^2;
    S * c1 * s1, S * c1^2 - S * s1^2, C * c1 * s1, -4 * S * c1 * s1, C * c1^2 - C * s1^2, -S * c1 * s1;
    C * c1 * s1, C * c1^2 - C * s1^2, -S * c1 * s1, -4 * C * c1 * s1, -S * c1^2 + S * s1^2, -C * c1 * s1;
    C * S * c1^2, -2 * C * S * c1 * s1, C^2 * c1^2 - S^2 * c1^2, -2 * C * S * c1^2 + 2 * C * S * s1^2, -2 * C^2 * c1 * s1 + 2 * S^2 * c1 * s1, -4 * C * S * c1^2]

theorem sphereJet_eq (a b : ℝ) :
    (Matrix.of fun m => jet2 (sphereProbe m) a b) =
      sphereJetPoly (Real.cos a) (Real.sin a) (Real.cos b) (Real.sin b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  simp [sphereJetPoly, sphereProbe, jet2_sep, C2Fun.mul, C2Fun.const, C2Fun.cosMul,
    C2Fun.sinMul] <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem sphereJetPoly_det (c1 s1 C S : ℝ) :
    (sphereJetPoly c1 s1 C S).det = -4 * c1 ^ 4 * (S ^ 2 + C ^ 2) ^ 3 * (s1 ^ 2 + c1 ^ 2) ^ 3 := by
  unfold sphereJetPoly
  simp (config := { maxSteps := 5000000 }) only [Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    Matrix.submatrix_apply, Fin.zero_succAbove, Fin.succ_succAbove_zero, Fin.succ_succAbove_succ,
    Matrix.det_unique, Fin.default_eq_zero, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.val_succ, Fin.val_zero]
  ring

set_option maxRecDepth 10000 in
/-- **Jet determinant on the sphere** in the chart `Ψ` (and, by the same computation, for the
permuted family in the chart `Ψ'`): `det = -4 cos⁴ a`. -/
theorem sphereJet_det (a b : ℝ) :
    (Matrix.of fun m => jet2 (sphereProbe m) a b).det = -4 * Real.cos a ^ 4 := by
  rw [sphereJet_eq, sphereJetPoly_det, sin_sq_add_cos_sq, sin_sq_add_cos_sq]
  ring

/-- The chart `Ψ` is an immersion where `cos a ≠ 0`: `∂_aΨ × ∂_bΨ = cos a · Ψ`. -/
theorem sphParam_cross (a b : ℝ) :
    let Pa : ℝ × ℝ × ℝ := (Real.cos a, -(Real.sin a * Real.sin b), -(Real.sin a * Real.cos b))
    let Pb : ℝ × ℝ × ℝ := (0, Real.cos a * Real.cos b, -(Real.cos a * Real.sin b))
    (Pa.2.1 * Pb.2.2 - Pa.2.2 * Pb.2.1, Pa.2.2 * Pb.1 - Pa.1 * Pb.2.2,
      Pa.1 * Pb.2.1 - Pa.2.1 * Pb.1) = Real.cos a • sphParam a b := by
  simp only [sphParam, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  refine ⟨?_, by ring, by ring⟩
  linear_combination (Real.sin a * Real.cos a) * sin_sq_add_cos_sq b

lemma exists_angle {y z r : ℝ} (hr : 0 < r) (h : y ^ 2 + z ^ 2 = r ^ 2) :
    ∃ b, r * Real.sin b = y ∧ r * Real.cos b = z := by
  have hw : (⟨z, y⟩ : ℂ) ≠ 0 := by
    intro h0
    have hz : z = 0 := congrArg Complex.re h0
    have hy : y = 0 := congrArg Complex.im h0
    subst hz hy
    nlinarith
  have hn : ‖(⟨z, y⟩ : ℂ)‖ = r := by
    rw [Complex.norm_def, Complex.normSq_mk]
    rw [show z * z + y * y = r ^ 2 by nlinarith, Real.sqrt_sq hr.le]
  refine ⟨Complex.arg ⟨z, y⟩, ?_, ?_⟩
  · rw [Complex.sin_arg, hn]; field_simp
  · rw [Complex.cos_arg hw, hn]; field_simp

/-- **Six quadratic probes span the `2`-jets at every point of `S²`.** Every unit vector `p` is
`Ψ(a, b)` (probes `1, x², y², xy, xz, yz`) or `Ψ'(a, b)` (probes `1, y², z², yz, yx, zx`) with
`cos a ≠ 0`; in both cases the pulled-back probes are `sphereProbe` and the jet determinant is
`-4 cos⁴ a ≠ 0`. -/
theorem sphere_quadratic_frame (p : ℝ × ℝ × ℝ) (hp : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1) :
    ∃ a b, Real.cos a ≠ 0 ∧ (sphParam a b = p ∨ sphParam' a b = p) ∧
      (Matrix.of fun m => jet2 (sphereProbe m) a b).det ≠ 0 := by
  obtain ⟨x, y, z⟩ := p
  simp only at hp
  have hdet : ∀ a b, Real.cos a ≠ 0 → (Matrix.of fun m => jet2 (sphereProbe m) a b).det ≠ 0 := by
    intro a b ha
    rw [sphereJet_det]
    have := pow_pos (pow_pos (abs_pos.mpr ha) 1) 4
    have h4 : Real.cos a ^ 4 = |Real.cos a| ^ 4 := by
      rw [← abs_pow, abs_of_nonneg (by positivity)]
    nlinarith [h4, this, pow_pos (abs_pos.mpr ha) 4]
  by_cases hx : x ^ 2 < 1
  · have hx1 : -1 < x ∧ x < 1 := by constructor <;> nlinarith
    set a := Real.arcsin x
    have hca : 0 < Real.cos a := by
      rw [Real.cos_arcsin]; exact Real.sqrt_pos.mpr (by nlinarith)
    have hsa : Real.sin a = x := Real.sin_arcsin hx1.1.le hx1.2.le
    have hr : y ^ 2 + z ^ 2 = Real.cos a ^ 2 := by
      have := sin_sq_add_cos_sq a; rw [hsa] at this; linarith
    obtain ⟨b, hb1, hb2⟩ := exists_angle hca hr
    refine ⟨a, b, hca.ne', Or.inl ?_, hdet a b hca.ne'⟩
    simp [sphParam, hsa, hb1, hb2]
  · have hy : y = 0 := by nlinarith [sq_nonneg y, sq_nonneg z]
    have hz : z = 0 := by nlinarith [sq_nonneg y, sq_nonneg z]
    have hx' : x = 1 ∨ x = -1 := by
      have : (x - 1) * (x + 1) = 0 := by nlinarith [sq_nonneg y, sq_nonneg z]
      rcases mul_eq_zero.mp this with h | h
      · left; linarith
      · right; linarith
    rcases hx' with h | h
    · refine ⟨0, 0, by simp, Or.inr ?_, hdet _ _ (by simp)⟩
      simp [sphParam', h, hy, hz]
    · refine ⟨0, π, by simp, Or.inr ?_, hdet _ _ (by simp)⟩
      simp [sphParam', h, hy, hz]

end ChernoffProductNotes.InverseChernoffJetFrames
