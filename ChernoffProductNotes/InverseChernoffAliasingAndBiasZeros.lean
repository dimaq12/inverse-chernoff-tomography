import Mathlib
import ChernoffProductNotes.InverseChernoffDuhamelBias

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.deprecated false
set_option maxHeartbeats 4000000

/-!
# Zeros of the Duhamel coefficient and single-time aliasing

**Zeros of `B`.** For `L = diag(d)` the Duhamel coefficient
`B = t ∫₀ᵗ e^{(t−s)L} E e^{sL} ds` (`duhamelBias` of `InverseChernoffDuhamelBias`) has entries
`B_{ij} = t E_{ij} φ_t(d_i, d_j)`, `φ_t(a, b) = ∫₀ᵗ e^{(t−s)a} e^{sb} ds`
(`duhamelBias_diagonal_apply`, `integral_eq_phiKernel`). For `t ≠ 0`:
* `phiKernel_eq_zero_iff`: `φ_t(a, b) = 0 ↔ a ≠ b ∧ e^{ta} = e^{tb}`, i.e.
  `a − b ∈ (2πi/t) ℤ \ {0}` (`phiKernel_eq_zero_iff_aliased`);
* `duhamelBias_diagonal_eq_zero_iff`: `B = 0` iff every nonzero `E_{ij}` sits on an aliased pair;
  `duhamelBias_diagonalizable_eq_zero_iff` is the same statement for `L = P diag(d) P⁻¹` with
  `E` replaced by `P⁻¹ E P`;
* `duhamelBias_diagonal_ne_zero`, `duhamelBias_diagonalizable_ne_zero`: without aliased pairs,
  `E ≠ 0 ⇒ B ≠ 0`; `duhamelBias_diagonal_ne_zero_of_strip`: this holds when the spectrum lies in
  `|Im λ| < π/t`;
* `duhamelBias_diag_I_negI_pi`: for `diag(i, −i)` and off-diagonal `E`, `B = 0` at `t = π`; this is
  the aliasing behind `quaternion_chernoff_faster_at_pi` (`i − (−i) = 2πi/π`).

**Single-time aliasing.** For `L₁ = P diag(a) P⁻¹`, `L₂ = Q diag(b) Q⁻¹`:
* `exp_conj_diagonal_eq_iff`: `e^{tL₁} = e^{tL₂}` iff `e^{t b_i} = e^{t a_j}` whenever
  `(Q⁻¹P)_{ij} ≠ 0`; `exp_smul_diagonal_eq_iff`: for diagonal pairs, iff `a_i − b_i ∈ (2πi/t) ℤ`;
* `exists_aliased_generator`: one snapshot never determines `L` among all generators
  (`L + (2πi/t)·1` has the same snapshot);
* `diagonalizable_generator_unique_of_strip`: inside the strip `|Im λ| < π/t` the snapshot
  determines a diagonalizable generator (`diagonal_generator_unique_of_strip` for diagonal pairs);
* `diagonalizable_generator_unique_two_times`: snapshots at two times with `t/t' ∉ ℚ` determine a
  diagonalizable generator, and `chernoff_two_times_determine_generator` is the Chernoff version
  (limits of `F_i(s/n)^n` at `s = t, t'`);
* `generator_unique_of_trajectory`: the trajectory `s ↦ e^{sL}` on any `(0, ε)` determines an
  arbitrary complex matrix `L`. The stable-family version from Chernoff limits at small times is
  `inverse_chernoff_uniqueness_of_limits` in `InverseChernoffFullTheorem`.
-/

open Filter Topology NormedSpace Matrix

namespace ChernoffProductNotes.InverseChernoffAliasing

/-! ## Part A. The scalar Duhamel kernel and the aliasing lattice -/

section Scalar

/-- The aliasing lattice: `e^{ta} = e^{tb}` iff `a − b ∈ (2πi/t) ℤ`. -/
theorem exp_mul_eq_exp_mul_iff {t : ℝ} (ht : t ≠ 0) (a b : ℂ) :
    Complex.exp (t * a) = Complex.exp (t * b) ↔
      ∃ k : ℤ, a - b = k * (2 * Real.pi * Complex.I / t) := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have e : a - b = (t * a - t * b) / t := by field_simp
    rw [e, hk]; field_simp; ring
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    calc (t : ℂ) * a = t * b + t * (a - b) := by ring
      _ = t * b + k * (2 * Real.pi * Complex.I) := by rw [hk]; field_simp

/-- The Duhamel kernel `φ_t(a, b) = ∫₀ᵗ e^{(t−s)a} e^{sb} ds` in closed form. -/
noncomputable def phiKernel (t : ℝ) (a b : ℂ) : ℂ :=
  if a = b then t * Complex.exp (t * a) else (Complex.exp (t * a) - Complex.exp (t * b)) / (a - b)

/-- The closed form of the Duhamel kernel. -/
theorem integral_eq_phiKernel (t : ℝ) (a b : ℂ) :
    ∫ s in (0 : ℝ)..t, Complex.exp (((t - s : ℝ) : ℂ) * a) * Complex.exp ((s : ℂ) * b) =
      phiKernel t a b := by
  have hf : ∀ s : ℝ, Complex.exp (((t - s : ℝ) : ℂ) * a) * Complex.exp ((s : ℂ) * b) =
      Complex.exp (t * a) * Complex.exp ((b - a) * s) := by
    intro s; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hf]
  rw [intervalIntegral.integral_const_mul]
  unfold phiKernel
  split_ifs with h
  · subst h
    simp only [sub_self, zero_mul, Complex.exp_zero, intervalIntegral.integral_const, sub_zero,
      Complex.real_smul, mul_one]
    ring
  · have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have hab : a - b ≠ 0 := sub_ne_zero.mpr h
    rw [integral_exp_mul_complex hba]
    push_cast
    rw [mul_zero, Complex.exp_zero]
    have e : Complex.exp ((b - a) * t) = Complex.exp (t * b) / Complex.exp (t * a) := by
      rw [eq_div_iff (Complex.exp_ne_zero _), ← Complex.exp_add]; congr 1; ring
    rw [e]
    field_simp
    ring

/-- **Zeros of the Duhamel kernel.** For `t ≠ 0`, `φ_t(a, b) = 0` iff `a ≠ b` and
`e^{ta} = e^{tb}`. -/
theorem phiKernel_eq_zero_iff {t : ℝ} (ht : t ≠ 0) (a b : ℂ) :
    phiKernel t a b = 0 ↔ a ≠ b ∧ Complex.exp (t * a) = Complex.exp (t * b) := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  unfold phiKernel
  split_ifs with h
  · simp [h, ht', Complex.exp_ne_zero]
  · rw [div_eq_zero_iff, sub_eq_zero, sub_eq_zero]
    simp [h]

/-- **Zeros of the Duhamel kernel, lattice form.** For `t ≠ 0`, `φ_t(a, b) = 0` iff
`a − b ∈ (2πi/t) ℤ \ {0}`. -/
theorem phiKernel_eq_zero_iff_aliased {t : ℝ} (ht : t ≠ 0) (a b : ℂ) :
    phiKernel t a b = 0 ↔ ∃ k : ℤ, k ≠ 0 ∧ a - b = k * (2 * Real.pi * Complex.I / t) := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have hc : (2 * Real.pi * Complex.I / t : ℂ) ≠ 0 := by
    have := Complex.two_pi_I_ne_zero
    exact div_ne_zero this ht'
  rw [phiKernel_eq_zero_iff ht, exp_mul_eq_exp_mul_iff ht]
  constructor
  · rintro ⟨hab, k, hk⟩
    refine ⟨k, ?_, hk⟩
    rintro rfl
    apply hab
    rw [← sub_eq_zero, hk]; simp
  · rintro ⟨k, hk0, hk⟩
    refine ⟨?_, k, hk⟩
    intro hab
    rw [hab, sub_self] at hk
    have := (mul_eq_zero.mp hk.symm)
    rcases this with h | h
    · exact hk0 (by exact_mod_cast h)
    · exact hc h

/-- Inside the strip `|Im| < π/t` the map `z ↦ e^{tz}` is injective. -/
theorem eq_of_exp_mul_eq_of_strip {t : ℝ} (ht : 0 < t) {a b : ℂ}
    (ha : |a.im| < Real.pi / t) (hb : |b.im| < Real.pi / t)
    (h : Complex.exp (t * a) = Complex.exp (t * b)) : a = b := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have him := congrArg Complex.im hk
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im, mul_zero,
    mul_one, Complex.re_ofNat, Complex.im_ofNat] at him
  rw [show ((2 : ℂ) * (Real.pi : ℂ)).re = 2 * Real.pi by simp] at him
  have ha' := abs_lt.mp ha
  have hb' := abs_lt.mp hb
  have e1 : t * (Real.pi / t) = Real.pi := by field_simp
  have hk1 : (k : ℝ) < 1 := by
    by_contra hc; replace hc := not_lt.mp hc
    have : t * a.im - t * b.im < 2 * Real.pi := by nlinarith
    nlinarith [Real.pi_pos]
  have hk2 : (-1 : ℝ) < k := by
    by_contra hc; replace hc := not_lt.mp hc
    have : -(2 * Real.pi) < t * a.im - t * b.im := by nlinarith
    nlinarith [Real.pi_pos]
  have hk0 : k = 0 := by
    have h1 : k < 1 := by exact_mod_cast hk1
    have h2 : -1 < k := by exact_mod_cast hk2
    omega
  subst hk0
  simp only [Int.cast_zero, zero_mul, add_zero] at hk
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  exact mul_left_cancel₀ ht' hk

/-- Two observation times with irrational ratio separate points: if `e^{ta} = e^{tb}` and
`e^{t'a} = e^{t'b}` with `t/t' ∉ ℚ`, then `a = b`. -/
theorem eq_of_exp_mul_eq_two_times {t t' : ℝ} (ht : t ≠ 0) (ht' : t' ≠ 0)
    (hirr : Irrational (t / t')) {a b : ℂ}
    (h : Complex.exp (t * a) = Complex.exp (t * b))
    (h' : Complex.exp (t' * a) = Complex.exp (t' * b)) : a = b := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  obtain ⟨k', hk'⟩ := Complex.exp_eq_exp_iff_exists_int.mp h'
  by_contra hab
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hk'0 : k' ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, zero_mul, add_zero] at hk'
    have : (t' : ℂ) ≠ 0 := by exact_mod_cast ht'
    exact hab (mul_left_cancel₀ this hk')
  have hcross : ((t * k' : ℝ) : ℂ) = ((t' * k : ℝ) : ℂ) := by
    have e1 : (t : ℂ) * (a - b) = k * (2 * Real.pi * Complex.I) := by linear_combination hk
    have e2 : (t' : ℂ) * (a - b) = k' * (2 * Real.pi * Complex.I) := by linear_combination hk'
    have : ((t * k' : ℝ) : ℂ) * (a - b) = ((t' * k : ℝ) : ℂ) * (a - b) := by
      push_cast
      linear_combination (k' : ℂ) * e1 - (k : ℂ) * e2
    exact mul_right_cancel₀ hab' this
  have hreal : t * k' = t' * k := by exact_mod_cast hcross
  apply hirr
  refine ⟨(k : ℚ) / k', ?_⟩
  have hk'r : (k' : ℝ) ≠ 0 := by exact_mod_cast hk'0
  push_cast
  field_simp
  linarith

end Scalar

/-! ## Part B. Matrix exponentials of diagonal and diagonalizable matrices -/

section MatrixExp

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `e^{s D} = diag(e^{s d_i})` for a diagonal matrix `D = diag(d)`. -/
theorem exp_smul_diagonal (d : n → ℂ) (s : ℝ) :
    exp (s • diagonal d) = diagonal fun i => Complex.exp (s * d i) := by
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp, Pi.smul_apply, Complex.real_smul, Complex.exp_eq_exp_ℂ]

/-- `e^{s P D P⁻¹} = P e^{s D} P⁻¹`. -/
theorem exp_smul_conj_diagonal (P : Matrix n n ℂ) (hP : IsUnit P) (d : n → ℂ) (s : ℝ) :
    exp (s • (P * diagonal d * P⁻¹)) = P * diagonal (fun i => Complex.exp (s * d i)) * P⁻¹ := by
  rw [show s • (P * diagonal d * P⁻¹) = P * (s • diagonal d) * P⁻¹ by
    rw [mul_smul_comm, smul_mul_assoc], Matrix.exp_conj _ _ hP, exp_smul_diagonal]

end MatrixExp

/-! ## Part C. Zeros of the Duhamel coefficient `B` -/

section BiasZeros

variable {n : Type*} [Fintype n] [DecidableEq n]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

open ChernoffProductNotes.InverseChernoffDuhamel

/-- `exp_smul_diagonal` restated for the normed structure on matrices. -/
lemma exp_smul_diagonal' (d : n → ℂ) (s : ℝ) :
    exp (s • diagonal d) = diagonal fun i => Complex.exp (s * d i) :=
  exp_smul_diagonal d s

/-- `Matrix.exp_conj` restated for the normed structure on matrices. -/
lemma exp_smul_conj' (U A : Matrix n n ℂ) (hU : IsUnit U) (s : ℝ) :
    exp (s • (U * A * U⁻¹)) = U * exp (s • A) * U⁻¹ := by
  rw [show s • (U * A * U⁻¹) = U * (s • A) * U⁻¹ by rw [mul_smul_comm, smul_mul_assoc]]
  exact Matrix.exp_conj U (s • A) hU

/-- The `(i, j)` entry as a continuous `ℝ`-linear functional on `n × n` complex matrices. -/
noncomputable def entryCLM (i j : n) : Matrix n n ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)

lemma entry_intervalIntegral (i j : n) {f : ℝ → Matrix n n ℂ} (hf : Continuous f) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, f s) i j = ∫ s in (0 : ℝ)..t, f s i j :=
  ((entryCLM i j).intervalIntegral_comp_comm (hf.intervalIntegrable (μ := MeasureTheory.volume) 0 t)).symm

/-- **Entries of `B` in an eigenbasis.** For `L = diag(d)`,
`B_{ij} = t E_{ij} φ_t(d_i, d_j)`. -/
theorem duhamelBias_diagonal_apply (d : n → ℂ) (E : Matrix n n ℂ) (t : ℝ) (i j : n) :
    duhamelBias (diagonal d) E t i j = t * E i j * phiKernel t (d i) (d j) := by
  unfold duhamelBias
  rw [Matrix.smul_apply, entry_intervalIntegral i j (continuous_duhamelIntegrand _ _ t),
    Complex.real_smul]
  have hg : ∀ s : ℝ, duhamelIntegrand (diagonal d) E t s i j =
      E i j * (Complex.exp (((t - s : ℝ) : ℂ) * d i) * Complex.exp ((s : ℂ) * d j)) := by
    intro s
    rw [duhamelIntegrand]; erw [exp_smul_diagonal', exp_smul_diagonal']; rw [mul_diagonal, diagonal_mul]
    ring
  simp_rw [hg]
  rw [intervalIntegral.integral_const_mul, integral_eq_phiKernel]
  ring

/-- **Exact zero set of `B` for diagonal `L`.** For `t ≠ 0`, `B = 0` iff every nonzero entry
`E_{ij}` sits on an aliased pair: `d_i ≠ d_j` and `e^{t d_i} = e^{t d_j}`. -/
theorem duhamelBias_diagonal_eq_zero_iff {t : ℝ} (ht : t ≠ 0) (d : n → ℂ) (E : Matrix n n ℂ) :
    duhamelBias (diagonal d) E t = 0 ↔
      ∀ i j, E i j ≠ 0 → d i ≠ d j ∧ Complex.exp (t * d i) = Complex.exp (t * d j) := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  constructor
  · intro h i j hE
    have hij := congrFun (congrFun h i) j
    rw [duhamelBias_diagonal_apply, Matrix.zero_apply] at hij
    rcases mul_eq_zero.mp hij with h1 | h1
    · exact absurd h1 (mul_ne_zero ht' hE)
    · exact (phiKernel_eq_zero_iff ht _ _).mp h1
  · intro h
    ext i j
    rw [duhamelBias_diagonal_apply, Matrix.zero_apply]
    by_cases hE : E i j = 0
    · rw [hE]; ring
    · rw [(phiKernel_eq_zero_iff ht _ _).mpr (h i j hE), mul_zero]

/-- Lattice form: `B = 0` iff `E_{ij} ≠ 0 ⇒ d_i − d_j ∈ (2πi/t) ℤ \ {0}`. -/
theorem duhamelBias_diagonal_eq_zero_iff_aliased {t : ℝ} (ht : t ≠ 0) (d : n → ℂ)
    (E : Matrix n n ℂ) :
    duhamelBias (diagonal d) E t = 0 ↔
      ∀ i j, E i j ≠ 0 → ∃ k : ℤ, k ≠ 0 ∧ d i - d j = k * (2 * Real.pi * Complex.I / t) := by
  rw [duhamelBias_diagonal_eq_zero_iff ht]
  refine forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ => ?_
  rw [← phiKernel_eq_zero_iff ht, phiKernel_eq_zero_iff_aliased ht]

/-- **No aliasing ⇒ `B ≠ 0`.** If no two distinct eigenvalues of `diag(d)` have the same
exponential at time `t ≠ 0`, then `E ≠ 0` forces `B ≠ 0`. -/
theorem duhamelBias_diagonal_ne_zero {t : ℝ} (ht : t ≠ 0) (d : n → ℂ) (E : Matrix n n ℂ)
    (hna : ∀ i j, d i ≠ d j → Complex.exp (t * d i) ≠ Complex.exp (t * d j)) (hE : E ≠ 0) :
    duhamelBias (diagonal d) E t ≠ 0 := by
  intro h
  apply hE
  ext i j
  by_contra hij
  obtain ⟨h1, h2⟩ := (duhamelBias_diagonal_eq_zero_iff ht d E).mp h i j hij
  exact hna i j h1 h2

/-- **Strip ⇒ `B ≠ 0`.** If the spectrum lies in `|Im λ| < π/t`, then `E ≠ 0 ⇒ B ≠ 0`. -/
theorem duhamelBias_diagonal_ne_zero_of_strip {t : ℝ} (ht : 0 < t) (d : n → ℂ) (E : Matrix n n ℂ)
    (hd : ∀ i, |(d i).im| < Real.pi / t) (hE : E ≠ 0) :
    duhamelBias (diagonal d) E t ≠ 0 :=
  duhamelBias_diagonal_ne_zero ht.ne' d E
    (fun i j hij hexp => hij (eq_of_exp_mul_eq_of_strip ht (hd i) (hd j) hexp)) hE

/-- Change of basis: `B(P D P⁻¹, E) = P B(D, P⁻¹ E P) P⁻¹`. -/
theorem duhamelBias_conj (P : Matrix n n ℂ) (hP : IsUnit P) (D E : Matrix n n ℂ) (t : ℝ) :
    duhamelBias (P * D * P⁻¹) E t = P * duhamelBias D (P⁻¹ * E * P) t * P⁻¹ := by
  have hg : ∀ s, duhamelIntegrand (P * D * P⁻¹) E t s =
      ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℂ) P P⁻¹
        (duhamelIntegrand D (P⁻¹ * E * P) t s) := by
    intro s
    rw [ContinuousLinearMap.mulLeftRight_apply, duhamelIntegrand, duhamelIntegrand]
    erw [
      exp_smul_conj' P D hP (t - s), exp_smul_conj' P D hP s]
    simp only [Matrix.mul_assoc]
    rfl
  unfold duhamelBias
  simp_rw [hg]
  rw [(ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℂ) P P⁻¹).intervalIntegral_comp_comm
    ((continuous_duhamelIntegrand _ _ t).intervalIntegrable 0 t),
    ContinuousLinearMap.mulLeftRight_apply, mul_smul_comm, smul_mul_assoc]

/-- **Exact zero set of `B` for diagonalizable `L = P diag(d) P⁻¹`.** For `t ≠ 0`, `B = 0` iff
every nonzero entry of `E` in the eigenbasis, `(P⁻¹ E P)_{ij} ≠ 0`, sits on an aliased pair. -/
theorem duhamelBias_diagonalizable_eq_zero_iff {t : ℝ} (ht : t ≠ 0) (P : Matrix n n ℂ)
    (hP : IsUnit P) (d : n → ℂ) (E : Matrix n n ℂ) :
    duhamelBias (P * diagonal d * P⁻¹) E t = 0 ↔
      ∀ i j, (P⁻¹ * E * P) i j ≠ 0 → d i ≠ d j ∧ Complex.exp (t * d i) = Complex.exp (t * d j) := by
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  rw [duhamelBias_conj P hP, ← duhamelBias_diagonal_eq_zero_iff ht]
  constructor
  · intro h
    have : P⁻¹ * (P * duhamelBias (diagonal d) (P⁻¹ * E * P) t * P⁻¹) * P =
        duhamelBias (diagonal d) (P⁻¹ * E * P) t := by
      simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
    rw [← this, h, Matrix.mul_zero, Matrix.zero_mul]
  · intro h
    rw [h, Matrix.mul_zero, Matrix.zero_mul]

/-- **No aliasing ⇒ `B ≠ 0`, diagonalizable case.** -/
theorem duhamelBias_diagonalizable_ne_zero {t : ℝ} (ht : t ≠ 0) (P : Matrix n n ℂ)
    (hP : IsUnit P) (d : n → ℂ) (E : Matrix n n ℂ)
    (hna : ∀ i j, d i ≠ d j → Complex.exp (t * d i) ≠ Complex.exp (t * d j)) (hE : E ≠ 0) :
    duhamelBias (P * diagonal d * P⁻¹) E t ≠ 0 := by
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  intro h
  rw [duhamelBias_conj P hP] at h
  have hE' : P⁻¹ * E * P ≠ 0 := by
    intro h0
    apply hE
    have : P * (P⁻¹ * E * P) * P⁻¹ = E := by
      simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    rw [← this, h0, Matrix.mul_zero, Matrix.zero_mul]
  apply duhamelBias_diagonal_ne_zero ht d _ hna hE'
  have : P⁻¹ * (P * duhamelBias (diagonal d) (P⁻¹ * E * P) t * P⁻¹) * P =
      duhamelBias (diagonal d) (P⁻¹ * E * P) t := by
    simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
  rw [← this, h, Matrix.mul_zero, Matrix.zero_mul]

/-- **The `t = π` vanishing is aliasing.** For `L = diag(i, −i)` (the complex form of the
quaternion unit) and any purely off-diagonal `E`, `B = 0` at `t = π`, because
`i − (−i) = 2i = 1 · (2πi/π)`. -/
theorem duhamelBias_diag_I_negI_pi (E : Matrix (Fin 2) (Fin 2) ℂ) (h00 : E 0 0 = 0)
    (h11 : E 1 1 = 0) :
    duhamelBias (diagonal ![Complex.I, -Complex.I]) E Real.pi = 0 := by
  have hne : Complex.I ≠ -Complex.I := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  have hexp : Complex.exp (Real.pi * Complex.I) = Complex.exp (Real.pi * -Complex.I) := by
    rw [mul_neg, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  rw [duhamelBias_diagonal_eq_zero_iff Real.pi_ne_zero]
  intro i j hE
  fin_cases i <;> fin_cases j
  · exact absurd h00 hE
  · exact ⟨hne, hexp⟩
  · exact ⟨hne.symm, hexp.symm⟩
  · exact absurd h11 hE

end BiasZeros

/-! ## Part D. Single-time aliasing for diagonalizable generators -/

section Aliasing

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Intertwining: `P diag(α) P⁻¹ = Q diag(β) Q⁻¹` forces `β_i = α_j` whenever
`(Q⁻¹ P)_{ij} ≠ 0`. -/
theorem entries_of_conj_diagonal_eq (P Q : Matrix n n ℂ) (hP : IsUnit P) (hQ : IsUnit Q)
    (α β : n → ℂ) (h : P * diagonal α * P⁻¹ = Q * diagonal β * Q⁻¹) :
    ∀ i j, (Q⁻¹ * P) i j ≠ 0 → β i = α j := by
  have hPd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hQd : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  have key : Q⁻¹ * P * diagonal α = diagonal β * (Q⁻¹ * P) := by
    have h1 : Q⁻¹ * (P * diagonal α * P⁻¹) * P = Q⁻¹ * P * diagonal α := by
      simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hPd, Matrix.mul_one]
    have h2 : Q⁻¹ * (Q * diagonal β * Q⁻¹) * P = diagonal β * (Q⁻¹ * P) := by
      simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQd, Matrix.one_mul]
    rw [← h1, ← h2, h]
  intro i j hij
  have e := congrFun (congrFun key i) j
  rw [mul_diagonal, diagonal_mul] at e
  have : (Q⁻¹ * P) i j * (α j - β i) = 0 := by linear_combination e
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 hij
  · exact (sub_eq_zero.mp h0).symm

/-- Converse of `entries_of_conj_diagonal_eq`. -/
theorem conj_diagonal_eq_of_entries (P Q : Matrix n n ℂ) (hP : IsUnit P) (hQ : IsUnit Q)
    (α β : n → ℂ) (h : ∀ i j, (Q⁻¹ * P) i j ≠ 0 → β i = α j) :
    P * diagonal α * P⁻¹ = Q * diagonal β * Q⁻¹ := by
  have hPd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hQd : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  have key : Q⁻¹ * P * diagonal α = diagonal β * (Q⁻¹ * P) := by
    ext i j
    rw [mul_diagonal, diagonal_mul]
    by_cases hij : (Q⁻¹ * P) i j = 0
    · rw [hij, zero_mul, mul_zero]
    · rw [h i j hij, mul_comm]
  have e : P * diagonal α * P⁻¹ = Q * (Q⁻¹ * P * diagonal α) * P⁻¹ := by
    simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQd, Matrix.one_mul]
  rw [e, key]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ P, Matrix.mul_nonsing_inv _ hPd, Matrix.mul_one]

/-- **Exact single-snapshot ambiguity.** For `L₁ = P diag(a) P⁻¹` and `L₂ = Q diag(b) Q⁻¹`,
`e^{tL₁} = e^{tL₂}` iff `e^{t b_i} = e^{t a_j}` whenever `(Q⁻¹ P)_{ij} ≠ 0`. In particular for
diagonal pairs (`P = Q = 1`) it says `a_i − b_i ∈ (2πi/t) ℤ` for all `i`. -/
theorem exp_conj_diagonal_eq_iff (P Q : Matrix n n ℂ) (hP : IsUnit P) (hQ : IsUnit Q)
    (a b : n → ℂ) (t : ℝ) :
    exp (t • (P * diagonal a * P⁻¹)) = exp (t • (Q * diagonal b * Q⁻¹)) ↔
      ∀ i j, (Q⁻¹ * P) i j ≠ 0 → Complex.exp (t * b i) = Complex.exp (t * a j) := by
  rw [exp_smul_conj_diagonal P hP, exp_smul_conj_diagonal Q hQ]
  exact ⟨entries_of_conj_diagonal_eq P Q hP hQ _ _, conj_diagonal_eq_of_entries P Q hP hQ _ _⟩

/-- Diagonal pairs: `e^{t diag(a)} = e^{t diag(b)}` iff `a_i − b_i ∈ (2πi/t) ℤ` for every `i`. -/
theorem exp_smul_diagonal_eq_iff {t : ℝ} (ht : t ≠ 0) (a b : n → ℂ) :
    exp (t • diagonal a) = exp (t • diagonal b) ↔
      ∀ i, ∃ k : ℤ, a i - b i = k * (2 * Real.pi * Complex.I / t) := by
  rw [exp_smul_diagonal, exp_smul_diagonal, (diagonal_injective).eq_iff, funext_iff]
  exact forall_congr' fun i => exp_mul_eq_exp_mul_iff ht _ _

/-- **One snapshot never determines a generator in general.** For every `L` and `t ≠ 0`, the
generator `L + (2πi/t) · 1 ≠ L` has the same `e^{tL}`. -/
theorem exists_aliased_generator [Nonempty n] {t : ℝ} (ht : t ≠ 0) (L : Matrix n n ℂ) :
    ∃ L' : Matrix n n ℂ, L' ≠ L ∧ exp (t • L') = exp (t • L) := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  set c : ℂ := 2 * Real.pi * Complex.I / t
  have hc : c ≠ 0 := div_ne_zero Complex.two_pi_I_ne_zero ht'
  refine ⟨L + c • (1 : Matrix n n ℂ), ?_, ?_⟩
  · intro h
    have h1 : c • (1 : Matrix n n ℂ) = 0 := by
      have := congrArg (fun M => M - L) h
      simpa using this
    obtain ⟨i⟩ := ‹Nonempty n›
    have := congrFun (congrFun h1 i) i
    simp [Matrix.one_apply_eq] at this
    exact hc this
  · have hcomm : Commute (t • L) (t • (c • (1 : Matrix n n ℂ))) :=
      ((Commute.one_right L).smul_right c).smul_left t |>.smul_right t
    rw [smul_add, Matrix.exp_add_of_commute _ _ hcomm]
    have h2 : t • (c • (1 : Matrix n n ℂ)) = diagonal fun _ => (t : ℂ) * c := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Complex.real_smul]
      · simp [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
    have h3 : exp (diagonal fun _ : n => (t : ℂ) * c) = 1 := by
      rw [Matrix.exp_diagonal, ← Matrix.diagonal_one]
      congr 1; funext i
      rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ,
        show (t : ℂ) * c = 2 * Real.pi * Complex.I by simp only [c]; field_simp,
        Complex.exp_two_pi_mul_I]
    rw [h2, h3, Matrix.mul_one]

/-- **Uniqueness in the principal strip.** Two diagonalizable generators whose spectra lie in
`|Im λ| < π/t` and which have the same snapshot `e^{tL}` coincide. -/
theorem diagonalizable_generator_unique_of_strip {t : ℝ} (ht : 0 < t) (P Q : Matrix n n ℂ)
    (hP : IsUnit P) (hQ : IsUnit Q) (a b : n → ℂ)
    (ha : ∀ i, |(a i).im| < Real.pi / t) (hb : ∀ i, |(b i).im| < Real.pi / t)
    (h : exp (t • (P * diagonal a * P⁻¹)) = exp (t • (Q * diagonal b * Q⁻¹))) :
    P * diagonal a * P⁻¹ = Q * diagonal b * Q⁻¹ := by
  have he := (exp_conj_diagonal_eq_iff P Q hP hQ a b t).mp h
  exact conj_diagonal_eq_of_entries P Q hP hQ a b fun i j hij =>
    eq_of_exp_mul_eq_of_strip ht (hb i) (ha j) (he i j hij)

/-- Diagonal (commuting) pairs in the strip. -/
theorem diagonal_generator_unique_of_strip {t : ℝ} (ht : 0 < t) (a b : n → ℂ)
    (ha : ∀ i, |(a i).im| < Real.pi / t) (hb : ∀ i, |(b i).im| < Real.pi / t)
    (h : exp (t • diagonal a) = exp (t • diagonal b)) : a = b := by
  rw [exp_smul_diagonal, exp_smul_diagonal, (diagonal_injective).eq_iff] at h
  funext i
  exact eq_of_exp_mul_eq_of_strip ht (ha i) (hb i) (congrFun h i)

/-- **Two snapshots with irrational time ratio determine a diagonalizable generator.** -/
theorem diagonalizable_generator_unique_two_times {t t' : ℝ} (ht : t ≠ 0) (ht' : t' ≠ 0)
    (hirr : Irrational (t / t')) (P Q : Matrix n n ℂ) (hP : IsUnit P) (hQ : IsUnit Q)
    (a b : n → ℂ)
    (h : exp (t • (P * diagonal a * P⁻¹)) = exp (t • (Q * diagonal b * Q⁻¹)))
    (h' : exp (t' • (P * diagonal a * P⁻¹)) = exp (t' • (Q * diagonal b * Q⁻¹))) :
    P * diagonal a * P⁻¹ = Q * diagonal b * Q⁻¹ := by
  have he := (exp_conj_diagonal_eq_iff P Q hP hQ a b t).mp h
  have he' := (exp_conj_diagonal_eq_iff P Q hP hQ a b t').mp h'
  exact conj_diagonal_eq_of_entries P Q hP hQ a b fun i j hij =>
    eq_of_exp_mul_eq_two_times ht ht' hirr (he i j hij) (he' i j hij)

/-- **Chernoff version, two times.** If `F_i(s/n)^n → e^{sL_i}` (Chernoff's theorem) for
diagonalizable `L₁, L₂` and the Chernoff limits agree at two times `t, t'` with `t/t' ∉ ℚ`, then
`L₁ = L₂`. -/
theorem chernoff_two_times_determine_generator {t t' : ℝ} (ht : t ≠ 0) (ht' : t' ≠ 0)
    (hirr : Irrational (t / t')) (P Q : Matrix n n ℂ) (hP : IsUnit P) (hQ : IsUnit Q)
    (a b : n → ℂ) (F₁ F₂ : ℝ → Matrix n n ℂ) (S₁ S₂ : ℝ → Matrix n n ℂ)
    (hch₁ : ∀ s ∈ ({t, t'} : Set ℝ),
      Tendsto (fun m : ℕ => F₁ (s / m) ^ m) atTop (𝓝 (exp (s • (P * diagonal a * P⁻¹)))))
    (hch₂ : ∀ s ∈ ({t, t'} : Set ℝ),
      Tendsto (fun m : ℕ => F₂ (s / m) ^ m) atTop (𝓝 (exp (s • (Q * diagonal b * Q⁻¹)))))
    (hS₁ : ∀ s ∈ ({t, t'} : Set ℝ), Tendsto (fun m : ℕ => F₁ (s / m) ^ m) atTop (𝓝 (S₁ s)))
    (hS₂ : ∀ s ∈ ({t, t'} : Set ℝ), Tendsto (fun m : ℕ => F₂ (s / m) ^ m) atTop (𝓝 (S₂ s)))
    (hdata : S₁ t = S₂ t ∧ S₁ t' = S₂ t') :
    P * diagonal a * P⁻¹ = Q * diagonal b * Q⁻¹ := by
  have key : ∀ s ∈ ({t, t'} : Set ℝ), S₁ s = S₂ s →
      exp (s • (P * diagonal a * P⁻¹)) = exp (s • (Q * diagonal b * Q⁻¹)) := by
    intro s hs hSs
    rw [tendsto_nhds_unique (hch₁ s hs) (hS₁ s hs), tendsto_nhds_unique (hch₂ s hs) (hS₂ s hs), hSs]
  exact diagonalizable_generator_unique_two_times ht ht' hirr P Q hP hQ a b
    (key t (by simp) hdata.1) (key t' (by simp) hdata.2)

end Aliasing

/-! ## Part E. The trajectory determines an arbitrary generator -/

section Trajectory

variable {n : Type*} [Fintype n] [DecidableEq n]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- **The trajectory on any interval `(0, ε)` determines the generator**, for arbitrary (not
necessarily diagonalizable) complex matrices. -/
theorem generator_unique_of_trajectory (L₁ L₂ : Matrix n n ℂ) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ s : ℝ, 0 < s → s < ε → exp (s • L₁) = exp (s • L₂)) : L₁ = L₂ := by
  have d₁ : HasDerivWithinAt (fun s : ℝ => exp (s • L₁)) L₁ (Set.Ioi 0) 0 := by
    have := (hasDerivAt_exp_smul_const (𝕂 := ℝ) L₁ 0).hasDerivWithinAt (s := Set.Ioi 0)
    simp only [zero_smul, NormedSpace.exp_zero, one_mul] at this
    exact this
  have d₂ : HasDerivWithinAt (fun s : ℝ => exp (s • L₂)) L₂ (Set.Ioi 0) 0 := by
    have := (hasDerivAt_exp_smul_const (𝕂 := ℝ) L₂ 0).hasDerivWithinAt (s := Set.Ioi 0)
    simp only [zero_smul, NormedSpace.exp_zero, one_mul] at this
    exact this
  have hev : (fun s : ℝ => exp (s • L₂)) =ᶠ[𝓝[Set.Ioi 0] 0] fun s : ℝ => exp (s • L₁) := by
    filter_upwards [Ioo_mem_nhdsGT hε] with s hs
    exact (h s hs.1 hs.2).symm
  have d₁' : HasDerivWithinAt (fun s : ℝ => exp (s • L₂)) L₁ (Set.Ioi 0) 0 :=
    d₁.congr_of_eventuallyEq hev (by simp)
  exact (uniqueDiffWithinAt_Ioi 0).eq_deriv _ d₁' d₂

end Trajectory


end ChernoffProductNotes.InverseChernoffAliasing
