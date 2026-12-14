/-
# The infinite-dimensional Chernoff product theorem on a Banach space

Built on the frac-lap-lean `StronglyContinuousContractionSemigroup E`
(`FracLap.Core.C0Semigroup` / `FracLap.Core.HilleYosidaCorrespondence`,
Mathlib v4.36.0). It depends only on the standard axioms.

Main results:
* `contraction_pow_telescope` — the telescoping contraction estimate
  `‖Cᵏx − Cⁿx‖ ≤ |k − n|·‖Cx − x‖` for any linear contraction `C`.
* `exp_smul_sub_one_apply` — the operator Poisson identity
  `exp(c•(C−1)) x = ∑' k, (e^{-c} cᵏ/k!) • (Cᵏx)`.
* `chernoff_poisson_sqrt_lemma` — Chernoff's Poisson `√n` lemma on ANY Banach space:
  `‖exp(n•(C−1)) x − Cⁿ x‖ ≤ √n · ‖Cx − x‖`.
* `chernoff_product_telescope` — the Duhamel/Chernoff telescoping core comparing
  `(F(t/n))ⁿ` to the semigroup `S t`, bounding the error by a sum of local defects.
* `chernoff_product_self_tendsto` — the non-vacuous instance: the family `F = S` realises
  every hypothesis and the product converges to `S t x`.
* `chernoff_product_theorem_infinite_dim` — the classical theorem for an invariant dense core.
* `chernoff_product_of_dense_resolvent_image` — Chernoff's theorem under the range condition
  `(1 − L) D₀` dense, with no invariance of `D₀` under the semigroup.
* `chernoff_product_uniform_of_dense_resolvent_image`, `chernoff_product_uniform_of_invariant_core`
  — uniform convergence for `t ∈ [0, T]`, `t = 0` included.
* `chernoff_product_quasi_contractive`, `chernoff_product_quasi_contractive_uniform` — families
  with `‖F(τ)‖ ≤ e^{ωτ}`, `ω ∈ ℝ`, via the rescaling `e^{−ωτ} F(τ)`.
-/
module

public import FracLap.Core.HilleYosidaCorrespondence

set_option linter.style.header false
set_option linter.style.show false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

open scoped NNReal
open FracLap Filter Topology

namespace ChernoffProductNotes.InfiniteDimChernoff

/-! ## 1. Scalar Poisson distribution: normalisation, mean, variance and the `√m` moment -/

namespace Poisson

/-- `q m k = mᵏ / k!`, the (unnormalised) Poisson weight. -/
public noncomputable def q (m : ℝ) (k : ℕ) : ℝ := m ^ k / k.factorial

public theorem q_summable (m : ℝ) : Summable (q m) := Real.summable_pow_div_factorial m

public theorem tsum_q (m : ℝ) : ∑' k, q m k = Real.exp m := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  simp only [q, div_eq_inv_mul, smul_eq_mul]

public theorem q_nonneg {m : ℝ} (hm : 0 ≤ m) (k : ℕ) : 0 ≤ q m k := by
  simp only [q]; positivity

public theorem succ_q (m : ℝ) (k : ℕ) : ((k + 1 : ℕ) : ℝ) * q m (k + 1) = m * q m k := by
  simp only [q]
  rw [Nat.factorial_succ]
  push_cast
  rw [pow_succ]
  have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp

public theorem mul_q_summable (m : ℝ) : Summable (fun k : ℕ => (k : ℝ) * q m k) := by
  rw [← summable_nat_add_iff 1]
  have heq : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * q m (k + 1)) = (fun k : ℕ => m * q m k) :=
    funext (succ_q m)
  rw [heq]
  exact (q_summable m).mul_left m

public theorem tsum_mul_q (m : ℝ) : ∑' (k : ℕ), (k : ℝ) * q m k = m * Real.exp m := by
  rw [(mul_q_summable m).tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  rw [tsum_congr (succ_q m), tsum_mul_left, tsum_q]

public theorem succ_sq_q (m : ℝ) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) ^ 2 * q m (k + 1) = m * ((k : ℝ) * q m k + q m k) := by
  have h := succ_q m k
  have hre : ((k + 1 : ℕ) : ℝ) ^ 2 * q m (k + 1)
      = ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * q m (k + 1)) := by ring
  rw [hre, h]; push_cast; ring

public theorem sq_mul_q_summable (m : ℝ) : Summable (fun k : ℕ => (k : ℝ) ^ 2 * q m k) := by
  rw [← summable_nat_add_iff 1]
  have heq : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 2 * q m (k + 1))
      = (fun k : ℕ => m * ((k : ℝ) * q m k + q m k)) := funext (succ_sq_q m)
  rw [heq]
  exact ((mul_q_summable m).add (q_summable m)).mul_left m

public theorem tsum_sq_mul_q (m : ℝ) :
    ∑' (k : ℕ), (k : ℝ) ^ 2 * q m k = (m ^ 2 + m) * Real.exp m := by
  rw [(sq_mul_q_summable m).tsum_eq_zero_add]
  have h0 : ((0 : ℕ) : ℝ) ^ 2 * q m 0 = 0 := by simp
  rw [h0, zero_add, tsum_congr (succ_sq_q m), tsum_mul_left,
    Summable.tsum_add (mul_q_summable m) (q_summable m), tsum_mul_q, tsum_q]
  ring

public theorem q_mul_sq_summable (m : ℝ) :
    Summable (fun k : ℕ => q m k * ((k : ℝ) - m) ^ 2) := by
  have hpt : (fun k : ℕ => q m k * ((k : ℝ) - m) ^ 2)
      = (fun k : ℕ => (k : ℝ) ^ 2 * q m k
          + ((-(2 * m)) * ((k : ℝ) * q m k) + m ^ 2 * q m k)) := by
    funext k; ring
  rw [hpt]
  exact (sq_mul_q_summable m).add
    (((mul_q_summable m).mul_left (-(2 * m))).add ((q_summable m).mul_left (m ^ 2)))

public theorem tsum_q_var (m : ℝ) :
    ∑' (k : ℕ), q m k * ((k : ℝ) - m) ^ 2 = m * Real.exp m := by
  have hpt : ∀ k : ℕ, q m k * ((k : ℝ) - m) ^ 2
      = (k : ℝ) ^ 2 * q m k + ((-(2 * m)) * ((k : ℝ) * q m k) + m ^ 2 * q m k) := by
    intro k; ring
  rw [tsum_congr hpt,
    Summable.tsum_add (sq_mul_q_summable m)
      (((mul_q_summable m).mul_left (-(2 * m))).add ((q_summable m).mul_left (m ^ 2))),
    Summable.tsum_add ((mul_q_summable m).mul_left (-(2 * m))) ((q_summable m).mul_left (m ^ 2)),
    tsum_sq_mul_q, tsum_mul_left, tsum_mul_q, tsum_mul_left, tsum_q]
  ring

/-- The Poisson probability mass function `pois m k = e^{-m} mᵏ / k!`. -/
public noncomputable def pois (m : ℝ) (k : ℕ) : ℝ := Real.exp (-m) * q m k

public theorem pois_summable (m : ℝ) : Summable (pois m) := (q_summable m).mul_left _

public theorem pois_nonneg {m : ℝ} (hm : 0 ≤ m) (k : ℕ) : 0 ≤ pois m k := by
  simp only [pois]; exact mul_nonneg (Real.exp_pos _).le (q_nonneg hm k)

public theorem pois_mul_sq_summable (m : ℝ) :
    Summable (fun k : ℕ => pois m k * ((k : ℝ) - m) ^ 2) := by
  have hpt : (fun k : ℕ => pois m k * ((k : ℝ) - m) ^ 2)
      = (fun k : ℕ => Real.exp (-m) * (q m k * ((k : ℝ) - m) ^ 2)) := by
    funext k; simp only [pois]; ring
  rw [hpt]; exact (q_mul_sq_summable m).mul_left _

/-- **Poisson normalisation**: `∑ₖ pois m k = 1`. -/
public theorem tsum_pois (m : ℝ) : ∑' k, pois m k = 1 := by
  simp only [pois]
  rw [tsum_mul_left, tsum_q, Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero m)]

/-- **Poisson variance** `∑ₖ pois m k · (k − m)² = m`. -/
public theorem tsum_pois_var (m : ℝ) :
    ∑' (k : ℕ), pois m k * ((k : ℝ) - m) ^ 2 = m := by
  have hpt : ∀ k : ℕ, pois m k * ((k : ℝ) - m) ^ 2
      = Real.exp (-m) * (q m k * ((k : ℝ) - m) ^ 2) := by
    intro k; simp only [pois]; ring
  rw [tsum_congr hpt, tsum_mul_left, tsum_q_var, Real.exp_neg]
  field_simp

public theorem pois_mul_abs_summable {m : ℝ} (hm : 0 ≤ m) :
    Summable (fun k : ℕ => pois m k * |(k : ℝ) - m|) := by
  have hdom : Summable (fun k : ℕ => pois m k * ((k : ℝ) + m)) := by
    have h1 : Summable (fun k : ℕ => pois m k * (k : ℝ)) := by
      have heq : (fun k : ℕ => pois m k * (k : ℝ))
          = (fun k : ℕ => Real.exp (-m) * ((k : ℝ) * q m k)) := by
        funext k; simp only [pois]; ring
      rw [heq]; exact (mul_q_summable m).mul_left _
    have h2 : Summable (fun k : ℕ => pois m k * m) := (pois_summable m).mul_right m
    refine (h1.add h2).congr ?_; intro k; ring
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hdom
  · exact mul_nonneg (pois_nonneg hm k) (abs_nonneg _)
  · have habs : |(k : ℝ) - m| ≤ (k : ℝ) + m :=
      abs_le.mpr ⟨by have := Nat.cast_nonneg (α := ℝ) k; linarith, by linarith⟩
    exact mul_le_mul_of_nonneg_left habs (pois_nonneg hm k)

/-- **The `√m` Poisson moment bound** (Cauchy–Schwarz + variance):
`∑ₖ pois m k · |k − m| ≤ √m`. This is the source of the `√n` factor in Chernoff's lemma. -/
public theorem tsum_pois_abs_le_sqrt {m : ℝ} (hm : 0 ≤ m) :
    ∑' (k : ℕ), pois m k * |(k : ℝ) - m| ≤ Real.sqrt m := by
  have hnonneg : ∀ k : ℕ, 0 ≤ pois m k * |(k : ℝ) - m| :=
    fun k => mul_nonneg (pois_nonneg hm k) (abs_nonneg _)
  set f : ℕ → ℝ := fun k => Real.sqrt (pois m k) with hf
  set g : ℕ → ℝ := fun k => Real.sqrt (pois m k) * |(k : ℝ) - m| with hg
  have hfg : ∀ k, f k * g k = pois m k * |(k : ℝ) - m| := by
    intro k; simp only [hf, hg]
    rw [← mul_assoc, Real.mul_self_sqrt (pois_nonneg hm k)]
  have hf2 : ∀ k, f k ^ 2 = pois m k := fun k => Real.sq_sqrt (pois_nonneg hm k)
  have hg2 : ∀ k, g k ^ 2 = pois m k * ((k : ℝ) - m) ^ 2 := by
    intro k; simp only [hg, mul_pow, Real.sq_sqrt (pois_nonneg hm k), sq_abs]
  have hpartial : ∀ N : ℕ, ∑ k ∈ Finset.range N, pois m k * |(k : ℝ) - m| ≤ Real.sqrt m := by
    intro N
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) f g
    rw [Finset.sum_congr rfl (fun k _ => hfg k)] at hcs
    have hb1 : ∑ k ∈ Finset.range N, f k ^ 2 ≤ 1 := by
      simp_rw [hf2]
      calc ∑ k ∈ Finset.range N, pois m k
          ≤ ∑' k, pois m k := (pois_summable m).sum_le_tsum _ (fun i _ => pois_nonneg hm i)
        _ = 1 := tsum_pois m
    have hb2 : ∑ k ∈ Finset.range N, g k ^ 2 ≤ m := by
      simp_rw [hg2]
      calc ∑ k ∈ Finset.range N, pois m k * ((k : ℝ) - m) ^ 2
          ≤ ∑' k, pois m k * ((k : ℝ) - m) ^ 2 :=
            (pois_mul_sq_summable m).sum_le_tsum _
              (fun i _ => mul_nonneg (pois_nonneg hm i) (sq_nonneg _))
        _ = m := tsum_pois_var m
    have hsumnn : (0 : ℝ) ≤ ∑ k ∈ Finset.range N, pois m k * |(k : ℝ) - m| :=
      Finset.sum_nonneg (fun k _ => hnonneg k)
    have hsq : (∑ k ∈ Finset.range N, pois m k * |(k : ℝ) - m|) ^ 2 ≤ m := by
      refine le_trans hcs ?_
      calc (∑ k ∈ Finset.range N, f k ^ 2) * ∑ k ∈ Finset.range N, g k ^ 2
          ≤ 1 * m := mul_le_mul hb1 hb2 (Finset.sum_nonneg (fun k _ => sq_nonneg _)) (by norm_num)
        _ = m := one_mul m
    exact (Real.le_sqrt hsumnn hm).mpr hsq
  exact le_of_tendsto (pois_mul_abs_summable hm).hasSum.tendsto_sum_nat
    (Filter.Eventually.of_forall hpartial)

end Poisson

/-! ## 2. Telescoping contraction estimate, operator Poisson identity and the `√n` lemma -/

section Banach

open Poisson

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Powers of a contraction are contractions: `‖Cⁱ‖ ≤ 1`. -/
public theorem norm_pow_le_one (C : E →L[ℝ] E) (hC : ‖C‖ ≤ 1) (i : ℕ) : ‖C ^ i‖ ≤ 1 := by
  induction i with
  | zero => rw [pow_zero, ContinuousLinearMap.one_def]; exact ContinuousLinearMap.norm_id_le
  | succ k ih =>
      rw [pow_succ]
      exact le_trans (norm_mul_le _ _)
        (by nlinarith [ih, hC, norm_nonneg (C ^ k), norm_nonneg C])

public theorem norm_pow_add_sub_pow_le (C : E →L[ℝ] E) (hC : ‖C‖ ≤ 1) (n m : ℕ) (x : E) :
    ‖(C ^ (n + m)) x - (C ^ n) x‖ ≤ (m : ℝ) * ‖C x - x‖ := by
  induction m with
  | zero => simp
  | succ j ih =>
      have hstep : ‖(C ^ (n + j + 1)) x - (C ^ (n + j)) x‖ ≤ ‖C x - x‖ := by
        have hrw : (C ^ (n + j + 1)) x - (C ^ (n + j)) x = (C ^ (n + j)) (C x - x) := by
          rw [pow_succ, ContinuousLinearMap.mul_apply, map_sub]
        rw [hrw]
        calc ‖(C ^ (n + j)) (C x - x)‖ ≤ ‖C ^ (n + j)‖ * ‖C x - x‖ := (C ^ (n + j)).le_opNorm _
          _ ≤ 1 * ‖C x - x‖ :=
              mul_le_mul_of_nonneg_right (norm_pow_le_one C hC (n + j)) (norm_nonneg _)
          _ = ‖C x - x‖ := one_mul _
      have hsplit : (C ^ (n + (j + 1))) x - (C ^ n) x
          = ((C ^ (n + j + 1)) x - (C ^ (n + j)) x) + ((C ^ (n + j)) x - (C ^ n) x) := by
        rw [← add_assoc]; abel
      calc ‖(C ^ (n + (j + 1))) x - (C ^ n) x‖
          ≤ ‖(C ^ (n + j + 1)) x - (C ^ (n + j)) x‖ + ‖(C ^ (n + j)) x - (C ^ n) x‖ := by
            rw [hsplit]; exact norm_add_le _ _
        _ ≤ ‖C x - x‖ + (j : ℝ) * ‖C x - x‖ := add_le_add hstep ih
        _ = ((j + 1 : ℕ) : ℝ) * ‖C x - x‖ := by push_cast; ring

/-- **Telescoping contraction estimate.** For a linear contraction `C` (`‖C‖ ≤ 1`),
`‖Cᵏx − Cⁿx‖ ≤ |k − n|·‖Cx − x‖`. -/
public theorem contraction_pow_telescope (C : E →L[ℝ] E) (hC : ‖C‖ ≤ 1) (k n : ℕ) (x : E) :
    ‖(C ^ k) x - (C ^ n) x‖ ≤ |(k : ℝ) - (n : ℝ)| * ‖C x - x‖ := by
  rcases le_total n k with h | h
  · obtain ⟨m, rfl⟩ := Nat.le.dest h
    have : |((n + m : ℕ) : ℝ) - (n : ℝ)| = (m : ℝ) := by
      push_cast; rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
    rw [this]; exact norm_pow_add_sub_pow_le C hC n m x
  · obtain ⟨m, rfl⟩ := Nat.le.dest h
    have habs : |((k : ℝ)) - ((k + m : ℕ) : ℝ)| = (m : ℝ) := by
      push_cast; rw [show (k : ℝ) - (k + m) = -(m : ℝ) by ring, abs_neg,
        abs_of_nonneg (by positivity)]
    rw [habs, ← norm_neg, neg_sub]; exact norm_pow_add_sub_pow_le C hC k m x

/-- `exp(c • 1) = (Real.exp c) • 1` in the Banach algebra `E →L[ℝ] E`. -/
public theorem exp_smul_one (c : ℝ) :
    NormedSpace.exp ((c : ℝ) • (1 : E →L[ℝ] E)) = Real.exp c • (1 : E →L[ℝ] E) := by
  have hsum : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ * c ^ k) := by
    have := Real.summable_pow_div_factorial c
    simpa [div_eq_inv_mul] using this
  set L : ℝ →L[ℝ] (E →L[ℝ] E) := (ContinuousLinearMap.id ℝ ℝ).smulRight (1 : E →L[ℝ] E) with hL
  have hLr : ∀ r : ℝ, L r = r • (1 : E →L[ℝ] E) := by intro r; simp [hL]
  rw [NormedSpace.exp_eq_tsum ℝ]
  beta_reduce
  have hterm : ∀ k : ℕ, (k.factorial : ℝ)⁻¹ • ((c : ℝ) • (1 : E →L[ℝ] E)) ^ k
      = L ((k.factorial : ℝ)⁻¹ * c ^ k) := by
    intro k; rw [hLr, smul_pow, one_pow, smul_smul]
  rw [tsum_congr hterm, ← ContinuousLinearMap.map_tsum L hsum, hLr]
  congr 1
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  simp [smul_eq_mul]

public theorem vsummable (C : E →L[ℝ] E) (hC : ‖C‖ ≤ 1) (c : ℝ) (x : E) :
    Summable (fun k : ℕ => q c k • (C ^ k) x) := by
  apply Summable.of_norm_bounded (g := fun k => |q c k| * ‖x‖) ((q_summable c).abs.mul_right ‖x‖)
  intro k
  rw [norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc ‖(C ^ k) x‖ ≤ ‖C ^ k‖ * ‖x‖ := (C ^ k).le_opNorm _
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (norm_pow_le_one C hC k) (norm_nonneg _)
    _ = ‖x‖ := one_mul _

/-- `exp(c•(C−1)) = e^{-c} • exp(c•C)` (the Poisson rescaling of the regularised semigroup). -/
public theorem exp_smul_sub_one (C : E →L[ℝ] E) (c : ℝ) :
    NormedSpace.exp (c • (C - 1)) = Real.exp (-c) • NormedSpace.exp (c • C) := by
  letI : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
  have hsplit : c • (C - 1) = c • C + (-c) • (1 : E →L[ℝ] E) := by
    rw [smul_sub, neg_smul, sub_eq_add_neg]
  have hcomm : Commute (c • C) ((-c) • (1 : E →L[ℝ] E)) :=
    (Commute.one_right (c • C)).smul_right (-c)
  rw [hsplit, NormedSpace.exp_add_of_commute hcomm, exp_smul_one, mul_smul_comm, mul_one]

public theorem exp_smul_apply (C : E →L[ℝ] E) (c : ℝ) (x : E) :
    NormedSpace.exp (c • C) x = ∑' k : ℕ, q c k • (C ^ k) x := by
  have hsumm : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ • (c • C) ^ k) :=
    NormedSpace.expSeries_summable' (c • C)
  have hΦ : (NormedSpace.exp (c • C)) x
      = (ContinuousLinearMap.apply ℝ E x) (NormedSpace.exp (c • C)) := rfl
  rw [hΦ, NormedSpace.exp_eq_tsum ℝ]
  beta_reduce
  rw [ContinuousLinearMap.map_tsum _ hsumm]
  apply tsum_congr
  intro k
  rw [map_smul, ContinuousLinearMap.apply_apply, smul_pow, ContinuousLinearMap.smul_apply, smul_smul]
  simp only [q]
  rw [div_eq_inv_mul]

public theorem pois_smul_pow_summable (C : E →L[ℝ] E) (hC : ‖C‖ ≤ 1) (c : ℝ) (x : E) :
    Summable (fun k : ℕ => pois c k • (C ^ k) x) := by
  apply Summable.of_norm_bounded (g := fun k => |pois c k| * ‖x‖)
    ((pois_summable c).abs.mul_right ‖x‖)
  intro k
  rw [norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc ‖(C ^ k) x‖ ≤ ‖C ^ k‖ * ‖x‖ := (C ^ k).le_opNorm _
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (norm_pow_le_one C hC k) (norm_nonneg _)
    _ = ‖x‖ := one_mul _

/-- **Operator Poisson identity.** For a contraction `C`,
`exp(c•(C−1)) x = ∑' k, pois c k • (Cᵏ x)`. -/
public theorem exp_smul_sub_one_apply (C : E →L[ℝ] E) (hC : ‖C‖ ≤ 1) (c : ℝ) (x : E) :
    NormedSpace.exp (c • (C - 1)) x = ∑' k : ℕ, pois c k • (C ^ k) x := by
  rw [exp_smul_sub_one, ContinuousLinearMap.smul_apply, exp_smul_apply]
  set Lr : E →L[ℝ] E := Real.exp (-c) • ContinuousLinearMap.id ℝ E with hLr
  have hLrv : ∀ v : E, Lr v = Real.exp (-c) • v := by intro v; simp [hLr]
  rw [← hLrv, ContinuousLinearMap.map_tsum Lr (vsummable C hC c x)]
  apply tsum_congr
  intro k
  rw [hLrv, smul_smul]
  congr 1

/-- **Chernoff's Poisson `√n` lemma on an arbitrary Banach space.**
For a linear contraction `C` (`‖C‖ ≤ 1`), any `n : ℕ` and any `x`,
`‖exp(n•(C−1)) x − Cⁿ x‖ ≤ √n · ‖Cx − x‖`. -/
public theorem chernoff_poisson_sqrt_lemma (C : E →L[ℝ] E) (hC : ‖C‖ ≤ 1) (n : ℕ) (x : E) :
    ‖NormedSpace.exp ((n : ℝ) • (C - ContinuousLinearMap.id ℝ E)) x - (C ^ n) x‖
      ≤ Real.sqrt n * ‖C x - x‖ := by
  have hm : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [show ContinuousLinearMap.id ℝ E = (1 : E →L[ℝ] E) from rfl]
  have hRHS : Summable (fun k : ℕ => pois (n : ℝ) k * (|(k : ℝ) - (n : ℝ)| * ‖C x - x‖)) := by
    refine ((pois_mul_abs_summable hm).mul_right ‖C x - x‖).congr ?_
    intro k; ring
  have hLHS : Summable (fun k : ℕ => pois (n : ℝ) k * ‖(C ^ k) x - (C ^ n) x‖) := by
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hRHS
    · exact mul_nonneg (pois_nonneg hm k) (norm_nonneg _)
    · exact mul_le_mul_of_nonneg_left (contraction_pow_telescope C hC k n x) (pois_nonneg hm k)
  have hNorm : Summable (fun k : ℕ => ‖pois (n : ℝ) k • ((C ^ k) x - (C ^ n) x)‖) := by
    refine hLHS.congr (fun k => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pois_nonneg hm k)]
  have hid : NormedSpace.exp ((n : ℝ) • (C - 1)) x = ∑' k : ℕ, pois (n : ℝ) k • (C ^ k) x :=
    exp_smul_sub_one_apply C hC (n : ℝ) x
  have hCn : (C ^ n) x = ∑' k : ℕ, pois (n : ℝ) k • (C ^ n) x := by
    set v := (C ^ n) x with hv
    set L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v with hL
    have hLr : ∀ r : ℝ, L r = r • v := fun r => by simp [hL]
    have hsum : ∑' k : ℕ, pois (n : ℝ) k • v = v := by
      calc ∑' k : ℕ, pois (n : ℝ) k • v
          = ∑' k : ℕ, L (pois (n : ℝ) k) := tsum_congr (fun k => (hLr _).symm)
        _ = L (∑' k : ℕ, pois (n : ℝ) k) :=
            (ContinuousLinearMap.map_tsum L (pois_summable (n : ℝ))).symm
        _ = L 1 := by rw [tsum_pois]
        _ = v := by rw [hLr, one_smul]
    exact hsum.symm
  have hsub : NormedSpace.exp ((n : ℝ) • (C - 1)) x - (C ^ n) x
      = ∑' k : ℕ, pois (n : ℝ) k • ((C ^ k) x - (C ^ n) x) := by
    rw [hid]
    nth_rewrite 1 [hCn]
    rw [← Summable.tsum_sub (pois_smul_pow_summable C hC (n : ℝ) x)
      ((pois_summable (n : ℝ)).smul_const ((C ^ n) x))]
    exact tsum_congr (fun k => (smul_sub (pois (n : ℝ) k) _ _).symm)
  rw [hsub]
  calc ‖∑' k : ℕ, pois (n : ℝ) k • ((C ^ k) x - (C ^ n) x)‖
      ≤ ∑' k : ℕ, ‖pois (n : ℝ) k • ((C ^ k) x - (C ^ n) x)‖ := norm_tsum_le_tsum_norm hNorm
    _ = ∑' k : ℕ, pois (n : ℝ) k * ‖(C ^ k) x - (C ^ n) x‖ := by
        apply tsum_congr; intro k
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pois_nonneg hm k)]
    _ ≤ ∑' k : ℕ, pois (n : ℝ) k * (|(k : ℝ) - (n : ℝ)| * ‖C x - x‖) :=
        Summable.tsum_le_tsum
          (fun k => mul_le_mul_of_nonneg_left (contraction_pow_telescope C hC k n x)
            (pois_nonneg hm k)) hLHS hRHS
    _ = (∑' k : ℕ, pois (n : ℝ) k * |(k : ℝ) - (n : ℝ)|) * ‖C x - x‖ := by
        rw [← tsum_mul_right]; apply tsum_congr; intro k; ring
    _ ≤ Real.sqrt (n : ℝ) * ‖C x - x‖ :=
        mul_le_mul_of_nonneg_right (tsum_pois_abs_le_sqrt hm) (norm_nonneg _)

/-! ## 3. Chernoff/Duhamel telescoping core and comparison with a `C₀` semigroup -/

/-- **Chernoff product telescoping core.** For two contractions `A`, `B`, the error of the
product `Aⁿ` against `Bⁿ` is controlled by the sum of the one-step defects
`A(Bʲx) − B(Bʲx)`:
`‖Aⁿx − Bⁿx‖ ≤ ∑_{j<n} ‖A(Bʲx) − B(Bʲx)‖`.
With `B = S(t/n)` (so `Bⁿx = S t x`) this is the Duhamel engine of Chernoff's theorem. -/
public theorem chernoff_product_telescope (A B : E →L[ℝ] E) (hA : ‖A‖ ≤ 1) (n : ℕ) (x : E) :
    ‖(A ^ n) x - (B ^ n) x‖
      ≤ ∑ j ∈ Finset.range n, ‖A ((B ^ j) x) - B ((B ^ j) x)‖ := by
  set F : ℕ → E := fun j => (A ^ (n - j)) ((B ^ j) x) with hF
  have hF0 : F 0 = (A ^ n) x := by simp [hF]
  have hFn : F n = (B ^ n) x := by simp [hF]
  have htele : (A ^ n) x - (B ^ n) x = ∑ j ∈ Finset.range n, (F j - F (j + 1)) := by
    rw [← hF0, ← hFn]; exact (Finset.sum_range_sub' F n).symm
  rw [htele]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum ?_)
  intro j hj
  have hjn : j < n := Finset.mem_range.mp hj
  have key : F j - F (j + 1) = (A ^ (n - (j + 1))) (A ((B ^ j) x) - B ((B ^ j) x)) := by
    simp only [hF]
    have hnj : n - j = (n - (j + 1)) + 1 := by omega
    have hBsucc : (B ^ (j + 1)) x = B ((B ^ j) x) := by
      rw [pow_succ', ContinuousLinearMap.mul_apply]
    rw [hnj, pow_succ, ContinuousLinearMap.mul_apply, hBsucc, ← map_sub]
  rw [key]
  calc ‖(A ^ (n - (j + 1))) (A ((B ^ j) x) - B ((B ^ j) x))‖
      ≤ ‖A ^ (n - (j + 1))‖ * ‖A ((B ^ j) x) - B ((B ^ j) x)‖ := (A ^ _).le_opNorm _
    _ ≤ 1 * ‖A ((B ^ j) x) - B ((B ^ j) x)‖ :=
        mul_le_mul_of_nonneg_right (norm_pow_le_one A hA _) (norm_nonneg _)
    _ = ‖A ((B ^ j) x) - B ((B ^ j) x)‖ := one_mul _

/-- Power of a semigroup step equals the semigroup at the scaled time:
`(S τ)ⁿ = S (n • τ)`. -/
public theorem semigroup_opPow (S : StronglyContinuousContractionSemigroup E) (τ : ℝ≥0) (n : ℕ) :
    (S τ) ^ n = S (n • τ) := by
  induction n with
  | zero => rw [pow_zero, zero_nsmul, S.zero, ContinuousLinearMap.one_def]
  | succ k ih =>
      rw [pow_succ, ih, succ_nsmul, S.add, ContinuousLinearMap.mul_def]

/-- **Non-vacuous realisation of the Chernoff product theorem.**
Taking the Chernoff family `F := S` itself (a contraction family tangent to the generator
on all of `D(L)`), the product `(S(t/n))ⁿ x` converges to `S t x` — in fact it equals
`S t x` for every `n ≥ 1`. This inhabits the hypotheses and conclusion of the general theorem,
so the statement below is not vacuous. -/
public theorem chernoff_product_self_tendsto (S : StronglyContinuousContractionSemigroup E)
    (t : ℝ≥0) (x : E) :
    Tendsto (fun n : ℕ => ((S (t / (n : ℝ≥0))) ^ n) x) atTop (𝓝 (S t x)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ≥0) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mp hn
  have hnt : n • (t / (n : ℝ≥0)) = t := by rw [nsmul_eq_mul]; field_simp
  rw [semigroup_opPow, hnt]

/-! ## 4. The `ε/3` dense-core passage and the full Chernoff product theorem -/

/-- **Uniform-boundedness density principle (`ε/3`).** If the operators `A n` are uniformly
bounded in norm by `K`, converge pointwise on a dense set `D₀` to an operator `B` with
`‖B‖ ≤ K`, then `A n x → B x` for *every* `x`. This is the equicontinuous `ε/3` passage from a
dense core to all of `E`. -/
public theorem tendsto_of_dense_bddAbove
    (A : ℕ → (E →L[ℝ] E)) (B : E →L[ℝ] E) (K : ℝ) (hK : 0 ≤ K)
    (hA : ∀ᶠ n in atTop, ‖A n‖ ≤ K) (hB : ‖B‖ ≤ K)
    {D₀ : Set E} (hD : Dense D₀)
    (hconv : ∀ y ∈ D₀, Tendsto (fun n => A n y) atTop (𝓝 (B y)))
    (x : E) : Tendsto (fun n => A n x) atTop (𝓝 (B x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hK1 : (0 : ℝ) < K + 1 := by linarith
  have hr : (0 : ℝ) < ε / (3 * (K + 1)) := by positivity
  obtain ⟨y, hyD, hxy⟩ := Metric.mem_closure_iff.mp (hD x) _ hr
  rw [dist_eq_norm] at hxy
  have hKxy : K * ‖x - y‖ < ε / 3 := by
    have hmono : K * ‖x - y‖ ≤ (K + 1) * ‖x - y‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have hlt : (K + 1) * ‖x - y‖ < (K + 1) * (ε / (3 * (K + 1))) :=
      mul_lt_mul_of_pos_left hxy hK1
    have he : (K + 1) * (ε / (3 * (K + 1))) = ε / 3 := by field_simp
    linarith
  have hball : ∀ᶠ n in atTop, dist (A n y) (B y) < ε / 3 :=
    (hconv y hyD).eventually (Metric.ball_mem_nhds (B y) (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hA.and hball)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hAn, hbn⟩ := hN n hn
  rw [dist_eq_norm] at hbn ⊢
  have h1 : ‖A n x - A n y‖ ≤ K * ‖x - y‖ := by
    rw [← map_sub]
    exact le_trans ((A n).le_opNorm (x - y))
      (mul_le_mul_of_nonneg_right hAn (norm_nonneg _))
  have h3 : ‖B y - B x‖ ≤ K * ‖x - y‖ := by
    rw [← map_sub]
    refine le_trans (B.le_opNorm (y - x)) ?_
    rw [norm_sub_rev y x]
    exact mul_le_mul_of_nonneg_right hB (norm_nonneg _)
  have htri : ‖A n x - B x‖
      ≤ ‖A n x - A n y‖ + ‖A n y - B y‖ + ‖B y - B x‖ := by
    have hsplit : A n x - B x = A n x - A n y + (A n y - B y) + (B y - B x) := by abel
    rw [hsplit]
    refine le_trans (norm_add_le _ _) (add_le_add ?_ (le_refl _))
    exact norm_add_le _ _
  linarith

/-- The `ε/3` dense-core passage specialised to *contractions* (`‖A n‖, ‖B‖ ≤ 1`):
pointwise convergence on a dense set extends to all of `E`. -/
public theorem tendsto_of_dense_contractions
    (A : ℕ → (E →L[ℝ] E)) (B : E →L[ℝ] E)
    (hA : ∀ᶠ n in atTop, ‖A n‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    {D₀ : Set E} (hD : Dense D₀)
    (hconv : ∀ y ∈ D₀, Tendsto (fun n => A n y) atTop (𝓝 (B y)))
    (x : E) : Tendsto (fun n => A n x) atTop (𝓝 (B x)) :=
  tendsto_of_dense_bddAbove A B 1 (by norm_num) hA hB hD hconv x

/-- **Full infinite-dimensional Chernoff product theorem via a dense core.**
For a contraction family `F` whose summed one-step Duhamel defects against the semigroup `S`
vanish on a dense set `D₀`, the Chernoff product `(F(t/n))ⁿ x` converges to `S t x` for
*every* `x : E`. -/
public theorem chernoff_product_tendsto_of_dense_core
    (S : StronglyContinuousContractionSemigroup E)
    (F : ℝ≥0 → (E →L[ℝ] E)) (hF : ∀ τ : ℝ≥0, ‖F τ‖ ≤ 1) (t : ℝ≥0)
    {D₀ : Set E} (hD : Dense D₀)
    (hdefect : ∀ y ∈ D₀,
      Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n,
        ‖F (t / (n : ℝ≥0)) (S (j • (t / (n : ℝ≥0))) y)
          - S (t / (n : ℝ≥0)) (S (j • (t / (n : ℝ≥0))) y)‖) atTop (𝓝 0))
    (x : E) :
    Tendsto (fun n : ℕ => ((F (t / (n : ℝ≥0))) ^ n) x) atTop (𝓝 (S t x)) := by
  have hcore : ∀ y ∈ D₀,
      Tendsto (fun n : ℕ => ((F (t / (n : ℝ≥0))) ^ n) y) atTop (𝓝 (S t y)) := by
    intro y hy
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm' ?_ (hdefect y hy)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ≥0) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mp hn
    have hpow : (S (t / (n : ℝ≥0))) ^ n = S t := by
      rw [semigroup_opPow]
      congr 1
      rw [nsmul_eq_mul]
      field_simp
    rw [← hpow]
    refine le_trans
      (chernoff_product_telescope (F (t / (n : ℝ≥0))) (S (t / (n : ℝ≥0))) (hF _) n y)
      (le_of_eq (Finset.sum_congr rfl (fun j hj => ?_)))
    rw [semigroup_opPow]
  exact tendsto_of_dense_contractions
    (fun n => (F (t / (n : ℝ≥0))) ^ n) (S t)
    (Filter.Eventually.of_forall (fun n => norm_pow_le_one _ (hF _) n))
    (S.norm_operator_le_one t) hD hcore x

/-- The Poisson regularisation `exp(m•(C−1))` of a contraction is itself a contraction. -/
public theorem norm_exp_smul_sub_one_le_one (C : E →L[ℝ] E) (hC : ‖C‖ ≤ 1)
    (m : ℝ) (hm : 0 ≤ m) : ‖NormedSpace.exp (m • (C - 1))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun x => ?_)
  rw [exp_smul_sub_one_apply C hC m x, one_mul]
  have hb : ∀ k : ℕ, ‖pois m k • (C ^ k) x‖ ≤ pois m k * ‖x‖ := by
    intro k
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pois_nonneg hm k)]
    refine mul_le_mul_of_nonneg_left ?_ (pois_nonneg hm k)
    calc ‖(C ^ k) x‖ ≤ ‖C ^ k‖ * ‖x‖ := (C ^ k).le_opNorm x
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (norm_pow_le_one C hC k) (norm_nonneg _)
      _ = ‖x‖ := one_mul _
  have hns : Summable (fun k : ℕ => ‖pois m k • (C ^ k) x‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hb ((pois_summable m).mul_right ‖x‖)
  calc ‖∑' k : ℕ, pois m k • (C ^ k) x‖
      ≤ ∑' k : ℕ, ‖pois m k • (C ^ k) x‖ := norm_tsum_le_tsum_norm hns
    _ ≤ ∑' k : ℕ, pois m k * ‖x‖ :=
        Summable.tsum_le_tsum hb hns ((pois_summable m).mul_right ‖x‖)
    _ = (∑' k : ℕ, pois m k) * ‖x‖ := by rw [tsum_mul_right]
    _ = 1 * ‖x‖ := by rw [tsum_pois]
    _ = ‖x‖ := one_mul _

/-- Auxiliary limit `√n · (M / n) = M / √n → 0`, the source of the Poisson–product
comparison rate in Chernoff's equivalence theorem. -/
private theorem tendsto_sqrt_mul_const_div (M : ℝ) :
    Tendsto (fun n : ℕ => Real.sqrt n * (M / n)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hsqrt0 : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ)⁻¹)) atTop (𝓝 0) := by
    have hc : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ)⁻¹)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp h0
    rwa [Real.sqrt_zero] at hc
  have hfinal : Tendsto (fun n : ℕ => M * Real.sqrt ((n : ℝ)⁻¹)) atTop (𝓝 0) := by
    have hcm := hsqrt0.const_mul M
    rwa [mul_zero] at hcm
  refine hfinal.congr (fun n => ?_)
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · have hn' : (0 : ℝ) < n := by exact_mod_cast h
    rw [Real.sqrt_inv]
    set s := Real.sqrt (n : ℝ) with hs
    have hsq : s * s = (n : ℝ) := Real.mul_self_sqrt hn'.le
    have hsne : s ≠ 0 := by rw [hs]; exact Real.sqrt_ne_zero'.mpr hn'
    rw [← hsq]
    field_simp

/-- **Chernoff's equivalence theorem** (Chernoff 1968, JFA, Thm 1.1). On a dense core `D₀`
over which `F τ` has a controlled first-order rate (`‖F(t/n) y − y‖ ≤ M/n`), the Chernoff
product `(F(t/n))ⁿ` and its Poisson regularisation `exp(n•(F(t/n)−1))` share the *same* strong
limit at every `x`: one converges to `S t x` iff the other does. The link is
`‖exp(n•(F(t/n)−1)) y − (F(t/n))ⁿ y‖ ≤ √n·(M/n) = M/√n → 0` on the core, pushed to all of `E`
by the `ε/3` density principle with the uniform bound `≤ 2`. -/
public theorem chernoff_tendsto_iff_poisson_exp_tendsto
    (S : StronglyContinuousContractionSemigroup E)
    (F : ℝ≥0 → (E →L[ℝ] E)) (hF : ∀ τ : ℝ≥0, ‖F τ‖ ≤ 1) (t : ℝ≥0)
    {D₀ : Set E} (hD : Dense D₀)
    (hrate : ∀ y ∈ D₀, ∃ M : ℝ, 0 ≤ M ∧
       ∀ᶠ n : ℕ in atTop, ‖F (t / (n : ℝ≥0)) y - y‖ ≤ M / (n : ℝ))
    (x : E) :
    Tendsto (fun n : ℕ => ((F (t / (n : ℝ≥0))) ^ n) x) atTop (𝓝 (S t x)) ↔
      Tendsto (fun n : ℕ => NormedSpace.exp ((n : ℝ) • (F (t / (n : ℝ≥0)) - 1)) x)
        atTop (𝓝 (S t x)) := by
  set A : ℕ → (E →L[ℝ] E) :=
    fun n => NormedSpace.exp ((n : ℝ) • (F (t / (n : ℝ≥0)) - 1)) - (F (t / (n : ℝ≥0))) ^ n
    with hAdef
  have hAnorm : ∀ n : ℕ, ‖A n‖ ≤ 2 := by
    intro n
    refine le_trans (norm_sub_le _ _) ?_
    have h1 : ‖NormedSpace.exp ((n : ℝ) • (F (t / (n : ℝ≥0)) - 1))‖ ≤ 1 :=
      norm_exp_smul_sub_one_le_one (F (t / (n : ℝ≥0))) (hF _) (n : ℝ) (Nat.cast_nonneg n)
    have h2 : ‖(F (t / (n : ℝ≥0))) ^ n‖ ≤ 1 := norm_pow_le_one _ (hF _) n
    linarith
  have hcore0 : ∀ y ∈ D₀, Tendsto (fun n => A n y) atTop (𝓝 ((0 : E →L[ℝ] E) y)) := by
    intro y hy
    obtain ⟨M, hM0, hMbd⟩ := hrate y hy
    rw [ContinuousLinearMap.zero_apply]
    refine squeeze_zero_norm' ?_ (tendsto_sqrt_mul_const_div M)
    filter_upwards [hMbd, eventually_ge_atTop 1] with n hbd hn
    have hAy : A n y = NormedSpace.exp ((n : ℝ) • (F (t / (n : ℝ≥0)) - 1)) y
        - ((F (t / (n : ℝ≥0))) ^ n) y := by
      simp only [hAdef, ContinuousLinearMap.sub_apply]
    rw [hAy]
    refine le_trans (chernoff_poisson_sqrt_lemma (F (t / (n : ℝ≥0))) (hF _) n y) ?_
    exact mul_le_mul_of_nonneg_left hbd (Real.sqrt_nonneg _)
  have hdiff : ∀ z : E, Tendsto (fun n : ℕ =>
      NormedSpace.exp ((n : ℝ) • (F (t / (n : ℝ≥0)) - 1)) z - ((F (t / (n : ℝ≥0))) ^ n) z)
      atTop (𝓝 0) := by
    intro z
    have hz := tendsto_of_dense_bddAbove A (0 : E →L[ℝ] E) 2 (by norm_num)
      (Filter.Eventually.of_forall hAnorm) (by rw [norm_zero]; norm_num) hD hcore0 z
    rw [ContinuousLinearMap.zero_apply] at hz
    refine hz.congr (fun n => ?_)
    simp only [hAdef, ContinuousLinearMap.sub_apply]
  constructor
  · intro hpow
    have h := hpow.add (hdiff x)
    rw [add_zero] at h
    exact h.congr (fun n => by abel)
  · intro hexp
    have h := hexp.sub (hdiff x)
    rw [sub_zero] at h
    exact h.congr (fun n => by abel)

end Banach


section ChernoffClassical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-! ## 5. Classical Chernoff theorem (tangency to the generator on an invariant dense core) -/

/-- The bounded resolvent `(1 − c•(G − 1))⁻¹ = (1+c)⁻¹ ∑ₖ (c/(1+c) • G)ᵏ` of the bounded
generator `c•(G − 1)` of a contraction `G`. -/
public noncomputable def boundedResolvent (G : E →L[ℝ] E) (c : ℝ) : E →L[ℝ] E :=
  (1 + c)⁻¹ • ∑' k : ℕ, ((c / (1 + c)) • G) ^ k

public theorem norm_div_one_add_smul_lt_one (G : E →L[ℝ] E) (hG : ‖G‖ ≤ 1) {c : ℝ}
    (hc : 0 ≤ c) : ‖(c / (1 + c)) • G‖ < 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 : c / (1 + c) < 1 := by rw [div_lt_one (by linarith)]; linarith
  calc c / (1 + c) * ‖G‖ ≤ c / (1 + c) * 1 := mul_le_mul_of_nonneg_left hG (by positivity)
    _ < 1 := by linarith

public theorem one_sub_smul_sub_one_eq (G : E →L[ℝ] E) {c : ℝ} (hc : 0 ≤ c) :
    (1 : E →L[ℝ] E) - c • (G - 1) = (1 + c) • (1 - (c / (1 + c)) • G) := by
  have h : (1 + c) * (c / (1 + c)) = c := by field_simp
  have h2 : (1 + c) • (1 - (c / (1 + c)) • G) = (1 + c) • (1 : E →L[ℝ] E) - c • G := by
    rw [smul_sub, smul_smul, h]
  rw [h2]
  module

public theorem one_sub_mul_boundedResolvent (G : E →L[ℝ] E) (hG : ‖G‖ ≤ 1) {c : ℝ}
    (hc : 0 ≤ c) : ((1 : E →L[ℝ] E) - c • (G - 1)) * boundedResolvent G c = 1 := by
  have h : (1 + c) ≠ 0 := by linarith
  rw [one_sub_smul_sub_one_eq G hc, boundedResolvent, smul_mul_assoc, mul_smul_comm, smul_smul,
    mul_inv_cancel₀ h, one_smul, mul_neg_geom_series _ (norm_div_one_add_smul_lt_one G hG hc)]

public theorem boundedResolvent_mul_one_sub (G : E →L[ℝ] E) (hG : ‖G‖ ≤ 1) {c : ℝ}
    (hc : 0 ≤ c) : boundedResolvent G c * ((1 : E →L[ℝ] E) - c • (G - 1)) = 1 := by
  have h : (1 + c) ≠ 0 := by linarith
  rw [one_sub_smul_sub_one_eq G hc, boundedResolvent, smul_mul_assoc, mul_smul_comm, smul_smul,
    inv_mul_cancel₀ h, one_smul, geom_series_mul_neg _ (norm_div_one_add_smul_lt_one G hG hc)]

public theorem norm_boundedResolvent_le_one (G : E →L[ℝ] E) (hG : ‖G‖ ≤ 1) {c : ℝ}
    (hc : 0 ≤ c) : ‖boundedResolvent G c‖ ≤ 1 := by
  have hq := norm_div_one_add_smul_lt_one G hG hc
  have hpos : 0 < 1 + c := by linarith
  have hgeom := tsum_geometric_le_of_norm_lt_one _ hq
  have hone : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hxq : ‖(c / (1 + c)) • G‖ ≤ c / (1 + c) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc c / (1 + c) * ‖G‖ ≤ c / (1 + c) * 1 := mul_le_mul_of_nonneg_left hG (by positivity)
      _ = c / (1 + c) := mul_one _
  have h1q : 1 - c / (1 + c) = (1 + c)⁻¹ := by field_simp; ring
  have hinv : (1 - ‖(c / (1 + c)) • G‖)⁻¹ ≤ 1 + c := by
    have hpos' : 0 < 1 - ‖(c / (1 + c)) • G‖ := by linarith
    have hle : (1 + c)⁻¹ ≤ 1 - ‖(c / (1 + c)) • G‖ := by rw [← h1q]; linarith
    calc (1 - ‖(c / (1 + c)) • G‖)⁻¹ ≤ ((1 + c)⁻¹)⁻¹ :=
          inv_anti₀ (by positivity) hle
      _ = 1 + c := inv_inv _
  rw [boundedResolvent, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
  calc (1 + c)⁻¹ * ‖∑' k : ℕ, ((c / (1 + c)) • G) ^ k‖ ≤ (1 + c)⁻¹ * (1 + c) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
    _ = 1 := inv_mul_cancel₀ hpos.ne'

/-- The canonical positive shift `μ = 1`. -/
@[expose] public def shiftOne : PositiveShift := ⟨1, Set.mem_Ioi.mpr one_pos⟩

public theorem shiftOne_coe : ((shiftOne : PositiveShift) : ℝ) = 1 := rfl

/-- **ODE uniqueness lemma for the core.** If a continuous functional `φ` annihilates
`(1 − L) D₀` on an `S`-invariant core `D₀ ⊆ D(L)`, it annihilates `D₀`. Indeed
`g(s) = φ(S(s) y)` solves `g' = g`, so `e^{-s} g(s)` is constant while it tends to `0`. -/
public theorem functional_vanish_of_core (S : StronglyContinuousContractionSemigroup E)
    {D₀ : Set E} (hsub : D₀ ⊆ S.generatorDomain) (hinv : ∀ s : ℝ≥0, ∀ y ∈ D₀, S s y ∈ D₀)
    (φ : E →L[ℝ] ℝ)
    (hφ : ∀ y (hy : y ∈ D₀), φ (y - S.generator ⟨y, hsub hy⟩) = 0)
    {y : E} (hy : y ∈ D₀) : φ y = 0 := by
  set g : ℝ → ℝ := fun s => φ (S (Real.toNNReal s) y) with hg
  set h : ℝ → ℝ := fun s => Real.exp (-s) * g s with hh
  have hgc : Continuous g := φ.continuous.comp (S.continuous_operator_toNNReal y)
  have hhc : Continuous h := (Real.continuous_exp.comp continuous_neg).mul hgc
  have hderiv : ∀ s : ℝ, 0 < s → HasDerivAt h 0 s := by
    intro s hs
    have hS := S.hasDerivAt_operator_toNNReal ⟨y, hsub hy⟩ hs
    have hgd : HasDerivAt g (φ (S (Real.toNNReal s) (S.generator ⟨y, hsub hy⟩))) s :=
      φ.hasFDerivAt.comp_hasDerivAt s hS
    have hw : S (Real.toNNReal s) y ∈ D₀ := hinv _ y hy
    have hgen : S (Real.toNNReal s) (S.generator ⟨y, hsub hy⟩)
        = S.generator ⟨S (Real.toNNReal s) y, hsub hw⟩ :=
      (S.generator_operator ⟨y, hsub hy⟩ (Real.toNNReal s)).symm
    have hval : φ (S (Real.toNNReal s) (S.generator ⟨y, hsub hy⟩)) = g s := by
      rw [hgen]
      have := hφ _ hw
      rw [map_sub, sub_eq_zero] at this
      exact this.symm
    rw [hval] at hgd
    have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-s) * (-1)) s :=
      (hasDerivAt_neg s).exp
    refine (he.mul hgd).congr_deriv ?_
    ring
  have hconst : ∀ b : ℝ, 0 < b → h b = h 0 := by
    intro b hb
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope h (fun _ => (0 : ℝ)) hb
      hhc.continuousOn (fun x hx => hderiv x hx.1)
    have hb' : b - 0 ≠ 0 := by linarith
    rw [eq_div_iff hb', zero_mul] at hc
    linarith
  have h0 : h 0 = φ y := by
    simp [hh, hg]
  have hlim : Tendsto h atTop (𝓝 0) := by
    have hb : ∀ b, ‖h b‖ ≤ Real.exp (-b) * (‖φ‖ * ‖y‖) := by
      intro b
      simp only [hh, hg, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      calc |φ (S (Real.toNNReal b) y)| = ‖φ (S (Real.toNNReal b) y)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖φ‖ * ‖S (Real.toNNReal b) y‖ := φ.le_opNorm _
        _ ≤ ‖φ‖ * ‖y‖ := mul_le_mul_of_nonneg_left (S.norm_apply_le _ y) (norm_nonneg _)
    have ht : Tendsto (fun b : ℝ => Real.exp (-b) * (‖φ‖ * ‖y‖)) atTop (𝓝 0) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (‖φ‖ * ‖y‖)
    exact squeeze_zero_norm hb ht
  have hev : h =ᶠ[atTop] fun _ => φ y := by
    filter_upwards [eventually_gt_atTop 0] with b hb
    rw [hconst b hb, h0]
  exact tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds |>.symm

/-- **The core property.** For an `S`-invariant dense subset `D₀ ⊆ D(L)`, the span of
`(1 − L) D₀` is dense in `E` (Hahn–Banach + `functional_vanish_of_core`). -/
public theorem dense_span_one_sub_generator (S : StronglyContinuousContractionSemigroup E)
    {D₀ : Set E} (hD : Dense D₀) (hsub : D₀ ⊆ S.generatorDomain)
    (hinv : ∀ s : ℝ≥0, ∀ y ∈ D₀, S s y ∈ D₀) :
    Dense (Submodule.span ℝ {w | ∃ y, ∃ hy : y ∈ D₀, w = y - S.generator ⟨y, hsub hy⟩} : Set E) := by
  set V : Submodule ℝ E :=
    Submodule.span ℝ {w | ∃ y, ∃ hy : y ∈ D₀, w = y - S.generator ⟨y, hsub hy⟩} with hV
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx⟩ := hcon
  have hcl : (V.topologicalClosure : Set E) = closure (V : Set E) := V.topologicalClosure_coe
  have hconv : Convex ℝ (V.topologicalClosure : Set E) := V.topologicalClosure.convex
  have hclosed : IsClosed (V.topologicalClosure : Set E) := V.isClosed_topologicalClosure
  rw [← hcl] at hx
  obtain ⟨f, u, hfx, hfb⟩ := geometric_hahn_banach_point_closed hconv hclosed hx
  have hu0 : u < 0 := by simpa using hfb 0 (V.topologicalClosure.zero_mem)
  have hvan : ∀ b ∈ (V.topologicalClosure : Set E), f b = 0 := by
    intro b hb
    by_contra hne
    have hmem : (u / f b) • b ∈ (V.topologicalClosure : Set E) :=
      V.topologicalClosure.smul_mem _ hb
    have := hfb _ hmem
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ u hne] at this
    exact lt_irrefl _ this
  have hφ : ∀ y (hy : y ∈ D₀), f (y - S.generator ⟨y, hsub hy⟩) = 0 := by
    intro y hy
    apply hvan
    apply V.le_topologicalClosure
    exact Submodule.subset_span ⟨y, hy, rfl⟩
  have hD0 : ∀ y ∈ D₀, f y = 0 := fun y hy =>
    functional_vanish_of_core S hsub hinv f hφ hy
  have hall : ∀ z, f z = 0 := by
    intro z
    have hclosedker : IsClosed {z : E | f z = 0} := isClosed_eq f.continuous continuous_const
    have hsubset : closure D₀ ⊆ {z : E | f z = 0} := closure_minimal hD0 hclosedker
    exact hsubset (hD.closure_eq ▸ Set.mem_univ z)
  have := hall x
  linarith

/-- **Trotter–Kato resolvent convergence on a core.** If bounded operators `A n` with
contractive resolvents `Rn n = (1 − A n)⁻¹` converge to the generator on an `S`-invariant dense
core, then `Rn n x → R₁ x` for every `x`. -/
public theorem tendsto_resolvent_of_core (S : StronglyContinuousContractionSemigroup E)
    {D₀ : Set E} (hD : Dense D₀) (hsub : D₀ ⊆ S.generatorDomain)
    (hinv : ∀ s : ℝ≥0, ∀ y ∈ D₀, S s y ∈ D₀)
    (A Rn : ℕ → (E →L[ℝ] E)) (hRn : ∀ n, Rn n * (1 - A n) = 1) (hRnorm : ∀ n, ‖Rn n‖ ≤ 1)
    (hA : ∀ y (hy : y ∈ D₀),
      Tendsto (fun n => A n y) atTop (𝓝 (S.generator ⟨y, hsub hy⟩)))
    (x : E) : Tendsto (fun n => Rn n x) atTop (𝓝 (S.resolvent shiftOne x)) := by
  have hR : ‖S.resolvent shiftOne‖ ≤ 1 := by
    have := S.opNorm_resolvent_le shiftOne
    simpa [shiftOne_coe] using this
  refine tendsto_of_dense_bddAbove Rn (S.resolvent shiftOne) 1 zero_le_one
    (Eventually.of_forall hRnorm) hR (dense_span_one_sub_generator S hD hsub hinv) ?_ x
  intro w hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
      obtain ⟨y, hy, rfl⟩ := hw
      have hres : S.resolvent shiftOne (y - S.generator ⟨y, hsub hy⟩) = y := by
        have := S.resolvent_smul_sub_generator shiftOne ⟨y, hsub hy⟩
        simpa [shiftOne_coe] using this
      rw [hres]
      have hinv' : ∀ n, Rn n (y - A n y) = y := by
        intro n
        have := congrArg (fun T : E →L[ℝ] E => T y) (hRn n)
        simpa [ContinuousLinearMap.mul_apply, map_sub] using this
      rw [← tendsto_sub_nhds_zero_iff]
      have hdiff : ∀ n, Rn n (y - S.generator ⟨y, hsub hy⟩) - y
          = Rn n (A n y - S.generator ⟨y, hsub hy⟩) := by
        intro n
        set Ly := S.generator ⟨y, hsub hy⟩
        calc Rn n (y - Ly) - y = Rn n (y - Ly) - Rn n (y - A n y) := by rw [hinv' n]
          _ = Rn n (A n y - Ly) := by rw [← map_sub]; congr 1; abel
      simp_rw [hdiff]
      have hlim : Tendsto (fun n => ‖A n y - S.generator ⟨y, hsub hy⟩‖) atTop (𝓝 0) := by
        simpa using (tendsto_sub_nhds_zero_iff.mpr (hA y hy)).norm
      refine squeeze_zero_norm (fun n => ?_) hlim
      calc ‖Rn n (A n y - S.generator ⟨y, hsub hy⟩)‖
          ≤ ‖Rn n‖ * ‖A n y - S.generator ⟨y, hsub hy⟩‖ := (Rn n).le_opNorm _
        _ ≤ 1 * ‖A n y - S.generator ⟨y, hsub hy⟩‖ :=
            mul_le_mul_of_nonneg_right (hRnorm n) (norm_nonneg _)
        _ = ‖A n y - S.generator ⟨y, hsub hy⟩‖ := one_mul _
  | zero => simp
  | add a b _ _ ha hb => simpa [map_add] using ha.add hb
  | smul c a _ ha => simpa [map_smul] using ha.const_smul c

/-- **Resolvent-sandwich Duhamel estimate.** For a bounded `A` with `(1 − A) Rn = 1` generating
a contraction group `exp(s•A)`, the sandwiched difference of `exp(t•A)` and `S(t)` is controlled by
the resolvent defect along the orbit:
`‖exp(tA) Rn R₁ x − Rn S(t) R₁ x‖ ≤ ∫₀ᵗ ‖R₁ S(s) x − Rn S(s) x‖ ds`. -/
public theorem norm_exp_resolvent_sub_le (S : StronglyContinuousContractionSemigroup E)
    (A Rn : E →L[ℝ] E) (hRn2 : (1 - A) * Rn = 1)
    (hexp : ∀ s : ℝ, 0 ≤ s → ‖NormedSpace.exp (s • A)‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (x : E) :
    ‖NormedSpace.exp (t • A) (Rn (S.resolvent shiftOne x))
        - Rn (S (Real.toNNReal t) (S.resolvent shiftOne x))‖
      ≤ ∫ s in (0 : ℝ)..t, ‖S.resolvent shiftOne (S (Real.toNNReal s) x)
            - Rn (S (Real.toNNReal s) x)‖ := by
  set R := S.resolvent shiftOne with hRdef
  set c : ℝ → (E →L[ℝ] E) := fun s => NormedSpace.exp ((t - s) • A) with hcdef
  set u : ℝ → E := fun s => Rn (S (Real.toNNReal s) (R x)) with hudef
  set f' : ℝ → E := fun s =>
    c s (R (S (Real.toNNReal s) x) - Rn (S (Real.toNNReal s) x)) with hf'def
  have hcomm : ∀ (h : ℝ≥0) (v : E), S h (R v) = R (S h v) :=
    fun h v => S.operator_resolvent shiftOne h v
  have hkey : ∀ v, A (Rn v) = Rn v - v := by
    intro v
    have h1 : ((1 - A) * Rn) v = v := by rw [hRn2]; rfl
    change (1 - A) (Rn v) = v at h1
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply] at h1
    calc A (Rn v) = Rn v - (Rn v - A (Rn v)) := by abel
      _ = Rn v - v := by rw [h1]
  have hcd : ∀ s : ℝ, HasDerivAt c ((-1 : ℝ) • (NormedSpace.exp ((t - s) • A) * A)) s := by
    intro s
    have hg : HasDerivAt (fun s : ℝ => t - s) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub t
    exact (hasDerivAt_exp_smul_const A (t - s)).scomp s hg
  have hcc : Continuous c := continuous_iff_continuousAt.mpr fun s => (hcd s).continuousAt
  have huc : Continuous u := Rn.continuous.comp (S.continuous_operator_toNNReal (R x))
  have hkc : Continuous (fun s => c s (u s)) := hcc.clm_apply huc
  have hf'c : Continuous f' := hcc.clm_apply
    ((R.continuous.comp (S.continuous_operator_toNNReal x)).sub
      (Rn.continuous.comp (S.continuous_operator_toNNReal x)))
  have hgen : S.generator ⟨R x, S.resolvent_mem_generatorDomain shiftOne x⟩ = R x - x := by
    have := S.generator_resolvent shiftOne x
    simpa [shiftOne_coe] using this
  have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) t, HasDerivAt (fun s => c s (u s)) (f' s) s := by
    intro s hs
    have hu : HasDerivAt u
        (Rn (S (Real.toNNReal s) (S.generator ⟨R x, S.resolvent_mem_generatorDomain shiftOne x⟩))) s :=
      Rn.hasFDerivAt.comp_hasDerivAt s
        (S.hasDerivAt_operator_toNNReal ⟨R x, S.resolvent_mem_generatorDomain shiftOne x⟩ hs.1)
    refine ((hcd s).clm_apply hu).congr_deriv ?_
    rw [hgen, ContinuousLinearMap.smul_apply]
    change (-1 : ℝ) • NormedSpace.exp ((t - s) • A) (A (Rn (S (Real.toNNReal s) (R x))))
      + NormedSpace.exp ((t - s) • A) (Rn (S (Real.toNNReal s) (R x - x))) = f' s
    rw [hkey, hf'def]
    simp only [map_sub, hcomm, hcdef, neg_smul, one_smul]
    abel
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hkc.continuousOn hderiv
    (hf'c.intervalIntegrable 0 t)
  have hkt : c t (u t) = Rn (S (Real.toNNReal t) (R x)) := by
    simp [hcdef, hudef]
  have hk0 : c 0 (u 0) = NormedSpace.exp (t • A) (Rn (R x)) := by
    simp [hcdef, hudef]
  have heq : NormedSpace.exp (t • A) (Rn (R x)) - Rn (S (Real.toNNReal t) (R x))
      = -∫ s in (0 : ℝ)..t, f' s := by
    rw [hFTC, ← hkt, ← hk0]; abel
  rw [heq, norm_neg]
  refine le_trans (intervalIntegral.norm_integral_le_integral_norm ht) ?_
  refine intervalIntegral.integral_mono_on ht (hf'c.norm.intervalIntegrable 0 t)
    (((R.continuous.comp (S.continuous_operator_toNNReal x)).sub
      (Rn.continuous.comp (S.continuous_operator_toNNReal x))).norm.intervalIntegrable 0 t) ?_
  intro s hs
  calc ‖f' s‖ ≤ ‖c s‖ * ‖R (S (Real.toNNReal s) x) - Rn (S (Real.toNNReal s) x)‖ :=
        (c s).le_opNorm _
    _ ≤ 1 * ‖R (S (Real.toNNReal s) x) - Rn (S (Real.toNNReal s) x)‖ :=
        mul_le_mul_of_nonneg_right (hexp (t - s) (by linarith [hs.2])) (norm_nonneg _)
    _ = _ := one_mul _

/-- **Trotter–Kato on a core for bounded generators.** Let `A n` be bounded operators with
contractive resolvents `Rn n = (1 − A n)⁻¹` generating contraction groups `exp(s•A n)`, and
converging to the generator `L` of `S` on an `S`-invariant dense subset `D₀ ⊆ D(L)`. Then
`exp(t•A n) x → S t x` for every `x : E`. -/
public theorem tendsto_exp_of_core (S : StronglyContinuousContractionSemigroup E)
    {D₀ : Set E} (hD : Dense D₀) (hsub : D₀ ⊆ S.generatorDomain)
    (hinv : ∀ s : ℝ≥0, ∀ y ∈ D₀, S s y ∈ D₀)
    (A Rn : ℕ → (E →L[ℝ] E)) (hRn1 : ∀ n, Rn n * (1 - A n) = 1)
    (hRn2 : ∀ n, (1 - A n) * Rn n = 1) (hRnorm : ∀ n, ‖Rn n‖ ≤ 1)
    (hexp : ∀ n, ∀ s : ℝ, 0 ≤ s → ‖NormedSpace.exp (s • A n)‖ ≤ 1)
    (hA : ∀ y (hy : y ∈ D₀),
      Tendsto (fun n => A n y) atTop (𝓝 (S.generator ⟨y, hsub hy⟩)))
    (t : ℝ≥0) (x : E) :
    Tendsto (fun n => NormedSpace.exp ((t : ℝ) • A n) x) atTop (𝓝 (S t x)) := by
  have hRconv := tendsto_resolvent_of_core S hD hsub hinv A Rn hRn1 hRnorm hA
  set R := S.resolvent shiftOne with hRdef
  have hdense : Dense (Set.range (fun z => R (R z))) :=
    DenseRange.comp (S.denseRange_resolvent shiftOne) (S.denseRange_resolvent shiftOne) R.continuous
  refine tendsto_of_dense_contractions (fun n => NormedSpace.exp ((t : ℝ) • A n)) (S t)
    (Eventually.of_forall fun n => hexp n t t.2) (S.norm_operator_le_one t) hdense ?_ x
  rintro _ ⟨z, rfl⟩
  have hRnR : ∀ v : E, Tendsto (fun n => ‖R v - Rn n v‖) atTop (𝓝 0) := by
    intro v
    have := (tendsto_const_nhds (x := R v)).sub (hRconv v)
    simpa using this.norm
  -- term (a)
  have ha : Tendsto (fun n => NormedSpace.exp ((t : ℝ) • A n) (R (R z) - Rn n (R z)))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (hRnR (R z))
    calc ‖NormedSpace.exp ((t : ℝ) • A n) (R (R z) - Rn n (R z))‖
        ≤ ‖NormedSpace.exp ((t : ℝ) • A n)‖ * ‖R (R z) - Rn n (R z)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖R (R z) - Rn n (R z)‖ :=
          mul_le_mul_of_nonneg_right (hexp n t t.2) (norm_nonneg _)
      _ = _ := one_mul _
  -- term (b): Duhamel + dominated convergence
  have hI : Tendsto (fun n => ∫ s in (0 : ℝ)..(t : ℝ),
      ‖R (S (Real.toNNReal s) z) - Rn n (S (Real.toNNReal s) z)‖) atTop (𝓝 0) := by
    have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (μ := MeasureTheory.volume) (a := 0) (b := (t : ℝ)) (l := atTop)
      (F := fun n s => ‖R (S (Real.toNNReal s) z) - Rn n (S (Real.toNNReal s) z)‖)
      (f := fun _ => (0 : ℝ)) (fun _ => 2 * ‖z‖)
      (Eventually.of_forall fun n =>
        (((R.continuous.comp (S.continuous_operator_toNNReal z)).sub
          ((Rn n).continuous.comp (S.continuous_operator_toNNReal z))).norm).aestronglyMeasurable)
      (Eventually.of_forall fun n => Eventually.of_forall fun s _ => by
        rw [norm_norm]
        calc ‖R (S (Real.toNNReal s) z) - Rn n (S (Real.toNNReal s) z)‖
            ≤ ‖R (S (Real.toNNReal s) z)‖ + ‖Rn n (S (Real.toNNReal s) z)‖ := norm_sub_le _ _
          _ ≤ ‖S (Real.toNNReal s) z‖ + ‖S (Real.toNNReal s) z‖ := by
              gcongr
              · calc ‖R (S (Real.toNNReal s) z)‖ ≤ ‖R‖ * ‖S (Real.toNNReal s) z‖ := R.le_opNorm _
                  _ ≤ 1 * ‖S (Real.toNNReal s) z‖ := by
                      gcongr
                      simpa [shiftOne_coe] using S.opNorm_resolvent_le shiftOne
                  _ = _ := one_mul _
              · calc ‖Rn n (S (Real.toNNReal s) z)‖ ≤ ‖Rn n‖ * ‖S (Real.toNNReal s) z‖ :=
                      (Rn n).le_opNorm _
                  _ ≤ 1 * ‖S (Real.toNNReal s) z‖ := by gcongr; exact hRnorm n
                  _ = _ := one_mul _
          _ ≤ ‖z‖ + ‖z‖ := add_le_add (S.norm_apply_le _ z) (S.norm_apply_le _ z)
          _ = 2 * ‖z‖ := by ring)
      intervalIntegrable_const
      (Eventually.of_forall fun s _ => hRnR (S (Real.toNNReal s) z))
    simpa using h
  have hb : Tendsto (fun n => NormedSpace.exp ((t : ℝ) • A n) (Rn n (R z))
      - Rn n (S t (R z))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hI
    have := norm_exp_resolvent_sub_le S (A n) (Rn n) (hRn2 n) (hexp n) t.2 z
    simpa [Real.toNNReal_coe] using this
  -- term (d)
  have hd : Tendsto (fun n => Rn n (S t (R z)) - R (S t (R z))) atTop (𝓝 0) := by
    rw [tendsto_sub_nhds_zero_iff]; exact hRconv _
  rw [← tendsto_sub_nhds_zero_iff]
  refine ((ha.add hb).add hd).congr (fun n => ?_) |>.trans (by simp)
  rw [S.operator_resolvent shiftOne t (R z), map_sub]
  abel

/-- **The classical infinite-dimensional Chernoff product theorem (Chernoff 1968).**
Let `S` be a strongly continuous contraction semigroup on a Banach space `E` with generator `L`,
and `F : ℝ≥0 → (E →L[ℝ] E)` a family of contractions tangent to `L` on a dense subset
`D₀ ⊆ D(L)` invariant under `S`:
`τ⁻¹ (F τ y − y) → L y` as `τ → 0⁺` for every `y ∈ D₀`. Then for every `t > 0` and every
`x : E`, `(F(t/n))ⁿ x → S t x`. -/
public theorem chernoff_product_theorem_infinite_dim
    (S : StronglyContinuousContractionSemigroup E)
    (F : ℝ≥0 → (E →L[ℝ] E)) (hF : ∀ τ : ℝ≥0, ‖F τ‖ ≤ 1)
    {D₀ : Set E} (hD : Dense D₀) (hsub : D₀ ⊆ S.generatorDomain)
    (hinv : ∀ s : ℝ≥0, ∀ y ∈ D₀, S s y ∈ D₀)
    (htan : ∀ y (hy : y ∈ D₀),
      Tendsto (fun τ : ℝ≥0 => (τ : ℝ)⁻¹ • (F τ y - y)) (𝓝[>] 0)
        (𝓝 (S.generator ⟨y, hsub hy⟩)))
    (t : ℝ≥0) (ht : 0 < t) (x : E) :
    Tendsto (fun n : ℕ => ((F (t / (n : ℝ≥0))) ^ n) x) atTop (𝓝 (S t x)) := by
  have htR : (0 : ℝ) < t := ht
  set c : ℕ → ℝ := fun n => (n : ℝ) / t with hcdef
  have hc : ∀ n, 0 ≤ c n := fun n => by positivity
  set A : ℕ → (E →L[ℝ] E) := fun n => c n • (F (t / (n : ℝ≥0)) - 1) with hAdef
  set Rn : ℕ → (E →L[ℝ] E) := fun n => boundedResolvent (F (t / (n : ℝ≥0))) (c n) with hRndef
  have hexp : ∀ n, ∀ s : ℝ, 0 ≤ s → ‖NormedSpace.exp (s • A n)‖ ≤ 1 := by
    intro n s hs
    rw [hAdef]; dsimp only
    rw [smul_smul]
    exact norm_exp_smul_sub_one_le_one _ (hF _) _ (mul_nonneg hs (hc n))
  have hτ : Tendsto (fun n : ℕ => t / (n : ℝ≥0)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat t, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ≥0) < n := by exact_mod_cast hn
    exact div_pos ht hn0
  have hAeq : ∀ n : ℕ, 1 ≤ n → ∀ y : E,
      A n y = (((t / (n : ℝ≥0)) : ℝ≥0) : ℝ)⁻¹ • (F (t / (n : ℝ≥0)) y - y) := by
    intro n hn y
    rw [hAdef, hcdef]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply, NNReal.coe_div, NNReal.coe_natCast, inv_div]
  have hA : ∀ y (hy : y ∈ D₀),
      Tendsto (fun n => A n y) atTop (𝓝 (S.generator ⟨y, hsub hy⟩)) := by
    intro y hy
    refine ((htan y hy).comp hτ).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hAeq n hn y).symm
  have hlim := tendsto_exp_of_core S hD hsub hinv A Rn
    (fun n => boundedResolvent_mul_one_sub _ (hF _) (hc n))
    (fun n => one_sub_mul_boundedResolvent _ (hF _) (hc n))
    (fun n => norm_boundedResolvent_le_one _ (hF _) (hc n)) hexp hA t x
  have hrate : ∀ y ∈ D₀, ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ n : ℕ in atTop, ‖F (t / (n : ℝ≥0)) y - y‖ ≤ M / (n : ℝ) := by
    intro y hy
    refine ⟨t * (‖S.generator ⟨y, hsub hy⟩‖ + 1), by positivity, ?_⟩
    have hball : ∀ᶠ n in atTop, ‖A n y - S.generator ⟨y, hsub hy⟩‖ < 1 := by
      have := (tendsto_sub_nhds_zero_iff.mpr (hA y hy)).norm
      rw [norm_zero] at this
      exact this.eventually (gt_mem_nhds one_pos)
    filter_upwards [hball, eventually_ge_atTop 1] with n hbn hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hAn : ‖A n y‖ ≤ ‖S.generator ⟨y, hsub hy⟩‖ + 1 := by
      have := norm_le_insert' (A n y) (S.generator ⟨y, hsub hy⟩)
      linarith
    have hFy : F (t / (n : ℝ≥0)) y - y = ((t : ℝ) / n) • A n y := by
      rw [hAdef, hcdef]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.one_apply, smul_smul]
      rw [div_mul_div_comm, mul_comm (t : ℝ) n, div_self (by positivity), one_smul]
    rw [hFy, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc (t : ℝ) / n * ‖A n y‖ ≤ (t : ℝ) / n * (‖S.generator ⟨y, hsub hy⟩‖ + 1) :=
          mul_le_mul_of_nonneg_left hAn (by positivity)
      _ = t * (‖S.generator ⟨y, hsub hy⟩‖ + 1) / n := by ring
  refine (chernoff_tendsto_iff_poisson_exp_tendsto S F hF t hD hrate x).mpr ?_
  refine hlim.congr (fun n => ?_)
  congr 2
  rw [hAdef, hcdef]; dsimp only
  rw [smul_smul, mul_div_cancel₀ _ htR.ne']

end ChernoffClassical



section Strengthened

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-! ## 6. Chernoff's theorem without core invariance, uniformly on compact time intervals,
and for quasi-contractive families

Throughout, `W(D₀) = {y − L y : y ∈ D₀}` is the image of the core under `1 − L`. In place of
the invariance `S(s) D₀ ⊆ D₀` we only assume that the linear span of `W(D₀)` is dense; this is
the classical range condition, and it applies directly to non-invariant cores such as
`C_c^∞(ℝ^d)`. Invariant cores satisfy it by `dense_span_one_sub_generator`. -/

/-- The resolvent `R₁ = (1 − L)⁻¹` sends `y − L y` back to `y`. -/
public theorem resolvent_one_sub_generator (S : StronglyContinuousContractionSemigroup E)
    (y : S.generatorDomain) :
    S.resolvent shiftOne ((y : E) - S.generator y) = y := by
  have := S.resolvent_smul_sub_generator shiftOne y
  simpa [shiftOne_coe] using this

/-- **Trotter–Kato resolvent convergence under the range condition.** If bounded operators
`A n` with contractive resolvents `Rn n = (1 − A n)⁻¹` converge to the generator on `D₀`, and
the span of `(1 − L) D₀` is dense, then `Rn n x → R₁ x` for every `x`. No invariance of `D₀`
under the semigroup is needed. -/
public theorem tendsto_resolvent_of_dense_range (S : StronglyContinuousContractionSemigroup E)
    {D₀ : Set E} (hsub : D₀ ⊆ S.generatorDomain)
    (hrange : Dense (Submodule.span ℝ
      {w | ∃ y, ∃ hy : y ∈ D₀, w = y - S.generator ⟨y, hsub hy⟩} : Set E))
    (A Rn : ℕ → (E →L[ℝ] E)) (hRn : ∀ n, Rn n * (1 - A n) = 1) (hRnorm : ∀ n, ‖Rn n‖ ≤ 1)
    (hA : ∀ y (hy : y ∈ D₀),
      Tendsto (fun n => A n y) atTop (𝓝 (S.generator ⟨y, hsub hy⟩)))
    (x : E) : Tendsto (fun n => Rn n x) atTop (𝓝 (S.resolvent shiftOne x)) := by
  have hR : ‖S.resolvent shiftOne‖ ≤ 1 := by
    have := S.opNorm_resolvent_le shiftOne
    simpa [shiftOne_coe] using this
  refine tendsto_of_dense_bddAbove Rn (S.resolvent shiftOne) 1 zero_le_one
    (Eventually.of_forall hRnorm) hR hrange ?_ x
  intro w hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
      obtain ⟨y, hy, rfl⟩ := hw
      rw [resolvent_one_sub_generator S ⟨y, hsub hy⟩]
      have hinv' : ∀ n, Rn n (y - A n y) = y := by
        intro n
        have := congrArg (fun T : E →L[ℝ] E => T y) (hRn n)
        simpa [ContinuousLinearMap.mul_apply, map_sub] using this
      rw [← tendsto_sub_nhds_zero_iff]
      have hdiff : ∀ n, Rn n (y - S.generator ⟨y, hsub hy⟩) - y
          = Rn n (A n y - S.generator ⟨y, hsub hy⟩) := by
        intro n
        set Ly := S.generator ⟨y, hsub hy⟩
        calc Rn n (y - Ly) - y = Rn n (y - Ly) - Rn n (y - A n y) := by rw [hinv' n]
          _ = Rn n (A n y - Ly) := by rw [← map_sub]; congr 1; abel
      simp_rw [hdiff]
      have hlim : Tendsto (fun n => ‖A n y - S.generator ⟨y, hsub hy⟩‖) atTop (𝓝 0) := by
        simpa using (tendsto_sub_nhds_zero_iff.mpr (hA y hy)).norm
      refine squeeze_zero_norm (fun n => ?_) hlim
      calc ‖Rn n (A n y - S.generator ⟨y, hsub hy⟩)‖
          ≤ ‖Rn n‖ * ‖A n y - S.generator ⟨y, hsub hy⟩‖ := (Rn n).le_opNorm _
        _ ≤ 1 * ‖A n y - S.generator ⟨y, hsub hy⟩‖ :=
            mul_le_mul_of_nonneg_right (hRnorm n) (norm_nonneg _)
        _ = ‖A n y - S.generator ⟨y, hsub hy⟩‖ := one_mul _
  | zero => simp
  | add a b _ _ ha hb => simpa [map_add] using ha.add hb
  | smul c a _ ha => simpa [map_smul] using ha.const_smul c

/-- Under the range condition the core itself spans a dense subspace: `R₁` maps the dense
span of `(1 − L) D₀` onto a dense subset of the span of `D₀`. -/
public theorem dense_span_core_of_dense_range (S : StronglyContinuousContractionSemigroup E)
    {D₀ : Set E} (hsub : D₀ ⊆ S.generatorDomain)
    (hrange : Dense (Submodule.span ℝ
      {w | ∃ y, ∃ hy : y ∈ D₀, w = y - S.generator ⟨y, hsub hy⟩} : Set E)) :
    Dense (Submodule.span ℝ D₀ : Set E) := by
  set R := S.resolvent shiftOne with hRdef
  set W : Set E := {w | ∃ y, ∃ hy : y ∈ D₀, w = y - S.generator ⟨y, hsub hy⟩} with hW
  have h1 : Dense (R '' (Submodule.span ℝ W : Set E)) :=
    (S.denseRange_resolvent shiftOne).dense_image R.continuous hrange
  refine h1.mono ?_
  have hmap : Submodule.map (R : E →ₗ[ℝ] E) (Submodule.span ℝ W) ≤ Submodule.span ℝ D₀ := by
    rw [Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have h := resolvent_one_sub_generator S ⟨y, hsub hy⟩
    simp only [ContinuousLinearMap.coe_coe]
    rw [h]
    exact hy
  rintro _ ⟨w, hw, rfl⟩
  exact hmap (Submodule.mem_map_of_mem hw)

/-- **Uniform convergence on compact sets.** Uniformly bounded operators converging strongly
converge uniformly on every compact set: if `v n` stays in a compact `Q`, then
`B n (v n) − C (v n) → 0`. -/
public theorem tendsto_sub_of_mem_compact
    (B : ℕ → (E →L[ℝ] E)) (C : E →L[ℝ] E) (K : ℝ) (hB : ∀ n, ‖B n‖ ≤ K) (hC : ‖C‖ ≤ K)
    (hconv : ∀ v, Tendsto (fun n => B n v) atTop (𝓝 (C v)))
    {Q : Set E} (hQ : IsCompact Q) (v : ℕ → E) (hv : ∀ n, v n ∈ Q) :
    Tendsto (fun n => B n (v n) - C (v n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hK0 : 0 ≤ K := le_trans (norm_nonneg _) hC
  set δ := ε / (3 * (K + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨c, -, hcfin, hcover⟩ := hQ.finite_cover_balls hδ
  have hev : ∀ᶠ n in atTop, ∀ z ∈ c, ‖B n z - C z‖ < ε / 3 := by
    refine hcfin.eventually_all.2 ?_
    intro z _
    have := (tendsto_sub_nhds_zero_iff.mpr (hconv z)).norm
    rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨z, hzc, hvz⟩ := Set.mem_iUnion₂.mp (hcover (hv n))
  rw [Metric.mem_ball, dist_eq_norm] at hvz
  rw [dist_zero_right]
  have hKd : K * ‖v n - z‖ ≤ ε / 3 := by
    have hmono : K * ‖v n - z‖ ≤ (K + 1) * δ := by
      have := mul_le_mul_of_nonneg_right (show K ≤ K + 1 by linarith) (norm_nonneg (v n - z))
      have h2 : (K + 1) * ‖v n - z‖ ≤ (K + 1) * δ :=
        mul_le_mul_of_nonneg_left hvz.le (by linarith)
      linarith
    have he : (K + 1) * δ = ε / 3 := by rw [hδdef]; field_simp
    linarith
  have h1 : ‖B n (v n - z)‖ ≤ K * ‖v n - z‖ :=
    le_trans ((B n).le_opNorm _) (mul_le_mul_of_nonneg_right (hB n) (norm_nonneg _))
  have h3 : ‖C (z - v n)‖ ≤ K * ‖v n - z‖ := by
    refine le_trans (C.le_opNorm _) ?_
    rw [norm_sub_rev z (v n)]
    exact mul_le_mul_of_nonneg_right hC (norm_nonneg _)
  have h2 := hN n hn z hzc
  have hsplit : B n (v n) - C (v n) = B n (v n - z) + (B n z - C z) + C (z - v n) := by
    simp only [map_sub]; abel
  rw [hsplit]
  calc ‖B n (v n - z) + (B n z - C z) + C (z - v n)‖
      ≤ ‖B n (v n - z)‖ + ‖B n z - C z‖ + ‖C (z - v n)‖ := norm_add₃_le
    _ < ε := by linarith

/-- **Trotter–Kato, uniformly on `[0, T]`, under the range condition.** For bounded
generators `A n` of contraction groups with contractive resolvents, converging to `L` on `D₀`
where `(1 − L) D₀` spans a dense subspace, `exp(s n • A n) x − S(s n) x → 0` for every
sequence of times `s n ∈ [0, T]`. -/
public theorem tendsto_exp_sub_semigroup_of_dense_range
    (S : StronglyContinuousContractionSemigroup E)
    {D₀ : Set E} (hsub : D₀ ⊆ S.generatorDomain)
    (hrange : Dense (Submodule.span ℝ
      {w | ∃ y, ∃ hy : y ∈ D₀, w = y - S.generator ⟨y, hsub hy⟩} : Set E))
    (A Rn : ℕ → (E →L[ℝ] E)) (hRn1 : ∀ n, Rn n * (1 - A n) = 1)
    (hRn2 : ∀ n, (1 - A n) * Rn n = 1) (hRnorm : ∀ n, ‖Rn n‖ ≤ 1)
    (hexp : ∀ n, ∀ s : ℝ, 0 ≤ s → ‖NormedSpace.exp (s • A n)‖ ≤ 1)
    (hA : ∀ y (hy : y ∈ D₀),
      Tendsto (fun n => A n y) atTop (𝓝 (S.generator ⟨y, hsub hy⟩)))
    (T : ℝ≥0) (s : ℕ → ℝ≥0) (hs : ∀ n, s n ≤ T) (x : E) :
    Tendsto (fun n => NormedSpace.exp ((s n : ℝ) • A n) x - S (s n) x) atTop (𝓝 0) := by
  have hRconv := tendsto_resolvent_of_dense_range S hsub hrange A Rn hRn1 hRnorm hA
  set R := S.resolvent shiftOne with hRdef
  have hRle : ‖R‖ ≤ 1 := by simpa [shiftOne_coe] using S.opNorm_resolvent_le shiftOne
  have hdense : Dense (Set.range (fun z => R (R z))) :=
    DenseRange.comp (S.denseRange_resolvent shiftOne) (S.denseRange_resolvent shiftOne) R.continuous
  set P : ℕ → (E →L[ℝ] E) := fun n => NormedSpace.exp ((s n : ℝ) • A n) - S (s n) with hPdef
  have hPnorm : ∀ n, ‖P n‖ ≤ 2 := by
    intro n
    refine le_trans (norm_sub_le _ _) ?_
    have h1 := hexp n (s n) (s n).2
    have h2 := S.norm_operator_le_one (s n)
    linarith
  have hgoal := tendsto_of_dense_bddAbove P (0 : E →L[ℝ] E) 2 (by norm_num)
    (Eventually.of_forall hPnorm) (by rw [norm_zero]; norm_num) hdense ?_ x
  · simpa [hPdef] using hgoal
  rintro _ ⟨z, rfl⟩
  rw [ContinuousLinearMap.zero_apply]
  have hRnR : ∀ v : E, Tendsto (fun n => ‖R v - Rn n v‖) atTop (𝓝 0) := by
    intro v
    have := (tendsto_const_nhds (x := R v)).sub (hRconv v)
    simpa using this.norm
  -- (a)
  have ha : Tendsto (fun n => NormedSpace.exp ((s n : ℝ) • A n) (R (R z) - Rn n (R z)))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (hRnR (R z))
    calc ‖NormedSpace.exp ((s n : ℝ) • A n) (R (R z) - Rn n (R z))‖
        ≤ ‖NormedSpace.exp ((s n : ℝ) • A n)‖ * ‖R (R z) - Rn n (R z)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖R (R z) - Rn n (R z)‖ :=
          mul_le_mul_of_nonneg_right (hexp n (s n) (s n).2) (norm_nonneg _)
      _ = _ := one_mul _
  -- (b): Duhamel, bounded by the integral over the whole interval `[0, T]`
  set g : ℕ → ℝ → ℝ := fun n r => ‖R (S (Real.toNNReal r) z) - Rn n (S (Real.toNNReal r) z)‖
    with hgdef
  have hgc : ∀ n, Continuous (g n) := fun n =>
    ((R.continuous.comp (S.continuous_operator_toNNReal z)).sub
      ((Rn n).continuous.comp (S.continuous_operator_toNNReal z))).norm
  have hI : Tendsto (fun n => ∫ r in (0 : ℝ)..(T : ℝ), g n r) atTop (𝓝 0) := by
    have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (μ := MeasureTheory.volume) (a := 0) (b := (T : ℝ)) (l := atTop)
      (F := g) (f := fun _ => (0 : ℝ)) (fun _ => 2 * ‖z‖)
      (Eventually.of_forall fun n => (hgc n).aestronglyMeasurable)
      (Eventually.of_forall fun n => Eventually.of_forall fun r _ => by
        rw [hgdef, norm_norm]
        calc ‖R (S (Real.toNNReal r) z) - Rn n (S (Real.toNNReal r) z)‖
            ≤ ‖R (S (Real.toNNReal r) z)‖ + ‖Rn n (S (Real.toNNReal r) z)‖ := norm_sub_le _ _
          _ ≤ ‖S (Real.toNNReal r) z‖ + ‖S (Real.toNNReal r) z‖ := by
              gcongr
              · calc ‖R (S (Real.toNNReal r) z)‖ ≤ ‖R‖ * ‖S (Real.toNNReal r) z‖ := R.le_opNorm _
                  _ ≤ 1 * ‖S (Real.toNNReal r) z‖ := by gcongr
                  _ = _ := one_mul _
              · calc ‖Rn n (S (Real.toNNReal r) z)‖ ≤ ‖Rn n‖ * ‖S (Real.toNNReal r) z‖ :=
                      (Rn n).le_opNorm _
                  _ ≤ 1 * ‖S (Real.toNNReal r) z‖ := by gcongr; exact hRnorm n
                  _ = _ := one_mul _
          _ ≤ ‖z‖ + ‖z‖ := add_le_add (S.norm_apply_le _ z) (S.norm_apply_le _ z)
          _ = 2 * ‖z‖ := by ring)
      intervalIntegrable_const
      (Eventually.of_forall fun r _ => hRnR (S (Real.toNNReal r) z))
    simpa using h
  have hb : Tendsto (fun n => NormedSpace.exp ((s n : ℝ) • A n) (Rn n (R z))
      - Rn n (S (s n) (R z))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hI
    have hD := norm_exp_resolvent_sub_le S (A n) (Rn n) (hRn2 n) (hexp n) (NNReal.coe_nonneg (s n)) z
    have he : Real.toNNReal ((s n : ℝ≥0) : ℝ) = s n := by simp
    rw [he, ← hRdef] at hD
    refine le_trans hD ?_
    exact intervalIntegral.integral_mono_interval le_rfl (s n).2 (by exact_mod_cast hs n)
      (MeasureTheory.ae_of_all _ fun r => norm_nonneg _) ((hgc n).intervalIntegrable 0 T)
  -- (d): uniform convergence of the resolvents on the compact orbit `{S r (R z) : r ∈ [0, T]}`
  have hd : Tendsto (fun n => Rn n (S (s n) (R z)) - R (S (s n) (R z))) atTop (𝓝 0) := by
    have hQ : IsCompact ((fun r : ℝ => S (Real.toNNReal r) (R z)) '' Set.Icc 0 (T : ℝ)) :=
      isCompact_Icc.image (S.continuous_operator_toNNReal (R z))
    refine tendsto_sub_of_mem_compact Rn R 1 hRnorm hRle hRconv hQ
      (fun n => S (s n) (R z)) (fun n => ⟨(s n : ℝ), ⟨(s n).2, by exact_mod_cast hs n⟩, ?_⟩)
    simp
  refine ((ha.add hb).add hd).congr (fun n => ?_) |>.trans (by simp)
  have hc : S (s n) (R (R z)) = R (S (s n) (R z)) := S.operator_resolvent shiftOne (s n) (R z)
  simp only [hPdef, ContinuousLinearMap.sub_apply, hc, map_sub]
  abel

/-- `√ρₖ · (M / ρₖ) → 0` along any sequence `ρₖ → ∞`. -/
private theorem tendsto_sqrt_mul_const_div_comp (M : ℝ) (ρ : ℕ → ℕ)
    (hρ : Tendsto ρ atTop atTop) :
    Tendsto (fun k : ℕ => Real.sqrt (ρ k) * (M / (ρ k))) atTop (𝓝 0) :=
  (tendsto_sqrt_mul_const_div M).comp hρ

/-- **The Chernoff product along arbitrary sequences of times, under the range condition.**
Let `F` be a family of contractions tangent to `L` on `D₀ ⊆ D(L)`, where the span of
`(1 − L) D₀` is dense. For every `ρₖ → ∞` and every sequence of times `uₖ ∈ (0, T]`,
`F(uₖ/ρₖ)^{ρₖ} x − S(uₖ) x → 0`. This is the sequential form of uniform convergence on `[0, T]`;
no invariance of `D₀` under the semigroup is assumed. -/
public theorem chernoff_product_seq_of_dense_span_resolvent_image
    (S : StronglyContinuousContractionSemigroup E)
    (F : ℝ≥0 → (E →L[ℝ] E)) (hF : ∀ τ : ℝ≥0, ‖F τ‖ ≤ 1)
    {D₀ : Set E} (hsub : D₀ ⊆ S.generatorDomain)
    (hrange : Dense (Submodule.span ℝ
      {w | ∃ y, ∃ hy : y ∈ D₀, w = y - S.generator ⟨y, hsub hy⟩} : Set E))
    (htan : ∀ y (hy : y ∈ D₀),
      Tendsto (fun τ : ℝ≥0 => (τ : ℝ)⁻¹ • (F τ y - y)) (𝓝[>] 0)
        (𝓝 (S.generator ⟨y, hsub hy⟩)))
    (T : ℝ≥0) (ρ : ℕ → ℕ) (hρ : Tendsto ρ atTop atTop)
    (u : ℕ → ℝ≥0) (hu0 : ∀ k, 0 < u k) (huT : ∀ k, u k ≤ T) (x : E) :
    Tendsto (fun k => ((F (u k / (ρ k : ℝ≥0))) ^ ρ k) x - S (u k) x) atTop (𝓝 0) := by
  set τ : ℕ → ℝ≥0 := fun k => u k / (ρ k : ℝ≥0) with hτdef
  set c : ℕ → ℝ := fun k => (ρ k : ℝ) / u k with hcdef
  have hc : ∀ k, 0 ≤ c k := fun k => by positivity
  set A : ℕ → (E →L[ℝ] E) := fun k => c k • (F (τ k) - 1) with hAdef
  set Rn : ℕ → (E →L[ℝ] E) := fun k => boundedResolvent (F (τ k)) (c k) with hRndef
  have hexp : ∀ k, ∀ s : ℝ, 0 ≤ s → ‖NormedSpace.exp (s • A k)‖ ≤ 1 := by
    intro k s hs
    rw [hAdef]; dsimp only
    rw [smul_smul]
    exact norm_exp_smul_sub_one_le_one _ (hF _) _ (mul_nonneg hs (hc k))
  have hρ1 : ∀ᶠ k in atTop, 1 ≤ ρ k := hρ.eventually (eventually_ge_atTop 1)
  -- `τ k → 0⁺`
  have hτR : Tendsto (fun k => ((τ k : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    have hT : Tendsto (fun k => (T : ℝ) / (ρ k : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).comp hρ
    refine squeeze_zero (fun k => by positivity) (fun k => ?_) hT
    simp only [hτdef, NNReal.coe_div, NNReal.coe_natCast]
    exact div_le_div_of_nonneg_right (by exact_mod_cast huT k) (Nat.cast_nonneg _)
  have hτ : Tendsto τ atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · rw [← NNReal.tendsto_coe]; simpa using hτR
    · filter_upwards [hρ1] with k hk
      have hk0 : (0 : ℝ≥0) < (ρ k : ℝ≥0) := by exact_mod_cast hk
      exact div_pos (hu0 k) hk0
  have hτc : ∀ k, 1 ≤ ρ k → ((τ k : ℝ≥0) : ℝ) * c k = 1 := by
    intro k hk
    have hu : (0 : ℝ) < u k := by exact_mod_cast hu0 k
    have hr : (0 : ℝ) < ρ k := by exact_mod_cast hk
    simp only [hτdef, hcdef, NNReal.coe_div, NNReal.coe_natCast]
    field_simp
  have hAeq : ∀ k, 1 ≤ ρ k → ∀ y : E, A k y = ((τ k : ℝ≥0) : ℝ)⁻¹ • (F (τ k) y - y) := by
    intro k hk y
    have hinv : c k = ((τ k : ℝ≥0) : ℝ)⁻¹ := by
      exact eq_inv_of_mul_eq_one_right (hτc k hk)
    simp only [hAdef, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply, hinv]
  have hA : ∀ y (hy : y ∈ D₀),
      Tendsto (fun k => A k y) atTop (𝓝 (S.generator ⟨y, hsub hy⟩)) := by
    intro y hy
    refine ((htan y hy).comp hτ).congr' ?_
    filter_upwards [hρ1] with k hk
    exact (hAeq k hk y).symm
  -- Trotter–Kato along the times `u k`
  have hTK := tendsto_exp_sub_semigroup_of_dense_range S hsub hrange A Rn
    (fun k => boundedResolvent_mul_one_sub _ (hF _) (hc k))
    (fun k => one_sub_mul_boundedResolvent _ (hF _) (hc k))
    (fun k => norm_boundedResolvent_le_one _ (hF _) (hc k)) hexp hA T u huT x
  -- `exp(u k • A k) = exp(ρ k • (F(τ k) − 1))`
  have hexpeq : ∀ k, NormedSpace.exp (((u k : ℝ≥0) : ℝ) • A k)
      = NormedSpace.exp (((ρ k : ℕ) : ℝ) • (F (τ k) - 1)) := by
    intro k
    have hu : ((u k : ℝ≥0) : ℝ) ≠ 0 := by exact_mod_cast (hu0 k).ne'
    rw [hAdef]; dsimp only
    rw [smul_smul, hcdef]; dsimp only
    rw [mul_div_cancel₀ _ hu]
  -- Poisson comparison on the dense span of `D₀`
  have hDspan := dense_span_core_of_dense_range S hsub hrange
  set P : ℕ → (E →L[ℝ] E) := fun k =>
    NormedSpace.exp (((ρ k : ℕ) : ℝ) • (F (τ k) - 1)) - (F (τ k)) ^ ρ k with hPdef
  have hPnorm : ∀ k, ‖P k‖ ≤ 2 := by
    intro k
    refine le_trans (norm_sub_le _ _) ?_
    have h1 := norm_exp_smul_sub_one_le_one (F (τ k)) (hF _) ((ρ k : ℕ) : ℝ) (Nat.cast_nonneg _)
    have h2 : ‖(F (τ k)) ^ ρ k‖ ≤ 1 := norm_pow_le_one _ (hF _) _
    linarith
  have hcore : ∀ y ∈ D₀, Tendsto (fun k => P k y) atTop (𝓝 0) := by
    intro y hy
    set M := (T : ℝ) * (‖S.generator ⟨y, hsub hy⟩‖ + 1) with hMdef
    refine squeeze_zero_norm' ?_ (tendsto_sqrt_mul_const_div_comp M ρ hρ)
    have hball : ∀ᶠ k in atTop, ‖A k y - S.generator ⟨y, hsub hy⟩‖ < 1 := by
      have := (tendsto_sub_nhds_zero_iff.mpr (hA y hy)).norm
      rw [norm_zero] at this
      exact this.eventually (gt_mem_nhds one_pos)
    filter_upwards [hball, hρ1] with k hbk hk
    have hr : (0 : ℝ) < ρ k := by exact_mod_cast hk
    have hAn : ‖A k y‖ ≤ ‖S.generator ⟨y, hsub hy⟩‖ + 1 := by
      have := norm_le_insert' (A k y) (S.generator ⟨y, hsub hy⟩)
      linarith
    have hFy : F (τ k) y - y = ((τ k : ℝ≥0) : ℝ) • A k y := by
      rw [hAeq k hk y, smul_smul]
      have hτ0 : ((τ k : ℝ≥0) : ℝ) ≠ 0 := by
        intro h0; have := hτc k hk; rw [h0, zero_mul] at this; exact zero_ne_one this
      rw [mul_inv_cancel₀ hτ0, one_smul]
    have hbd : ‖F (τ k) y - y‖ ≤ M / (ρ k) := by
      rw [hFy, norm_smul, Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
      have hτle : ((τ k : ℝ≥0) : ℝ) ≤ (T : ℝ) / (ρ k) := by
        simp only [hτdef, NNReal.coe_div, NNReal.coe_natCast]
        exact div_le_div_of_nonneg_right (by exact_mod_cast huT k) (Nat.cast_nonneg _)
      calc ((τ k : ℝ≥0) : ℝ) * ‖A k y‖
          ≤ (T : ℝ) / (ρ k) * (‖S.generator ⟨y, hsub hy⟩‖ + 1) :=
            mul_le_mul hτle hAn (norm_nonneg _) (by positivity)
        _ = M / (ρ k) := by rw [hMdef]; ring
    have hPy : P k y = NormedSpace.exp (((ρ k : ℕ) : ℝ) • (F (τ k) - ContinuousLinearMap.id ℝ E)) y
        - ((F (τ k)) ^ ρ k) y := by
      simp only [hPdef, ContinuousLinearMap.sub_apply]; rfl
    rw [hPy]
    refine le_trans (chernoff_poisson_sqrt_lemma (F (τ k)) (hF _) (ρ k) y) ?_
    exact mul_le_mul_of_nonneg_left hbd (Real.sqrt_nonneg _)
  have hspan : ∀ y ∈ (Submodule.span ℝ D₀ : Set E),
      Tendsto (fun k => P k y) atTop (𝓝 ((0 : E →L[ℝ] E) y)) := by
    intro y hy
    rw [ContinuousLinearMap.zero_apply]
    induction hy using Submodule.span_induction with
    | mem w hw => exact hcore w hw
    | zero => simp
    | add a b _ _ ha hb => simpa [map_add] using ha.add hb
    | smul c a _ ha => simpa [map_smul] using ha.const_smul c
  have hPx := tendsto_of_dense_bddAbove P (0 : E →L[ℝ] E) 2 (by norm_num)
    (Eventually.of_forall hPnorm) (by rw [norm_zero]; norm_num) hDspan hspan x
  rw [ContinuousLinearMap.zero_apply] at hPx
  refine (hTK.sub hPx).congr (fun k => ?_) |>.trans (by simp)
  simp only [hPdef, ContinuousLinearMap.sub_apply, hexpeq]
  abel

/-- **Chernoff's theorem without core invariance (range condition, span form).** -/
public theorem chernoff_product_of_dense_span_resolvent_image
    (S : StronglyContinuousContractionSemigroup E)
    (F : ℝ≥0 → (E →L[ℝ] E)) (hF : ∀ τ : ℝ≥0, ‖F τ‖ ≤ 1)
    {D₀ : Set E} (hsub : D₀ ⊆ S.generatorDomain)
    (hrange : Dense (Submodule.span ℝ
      {w | ∃ y, ∃ hy : y ∈ D₀, w = y - S.generator ⟨y, hsub hy⟩} : Set E))
    (htan : ∀ y (hy : y ∈ D₀),
      Tendsto (fun τ : ℝ≥0 => (τ : ℝ)⁻¹ • (F τ y - y)) (𝓝[>] 0)
        (𝓝 (S.generator ⟨y, hsub hy⟩)))
    (t : ℝ≥0) (ht : 0 < t) (x : E) :
    Tendsto (fun n : ℕ => ((F (t / (n : ℝ≥0))) ^ n) x) atTop (𝓝 (S t x)) := by
  have h := chernoff_product_seq_of_dense_span_resolvent_image S F hF hsub hrange htan t id
    tendsto_id (fun _ => t) (fun _ => ht) (fun _ => le_rfl) x
  rw [← tendsto_sub_nhds_zero_iff]
  simpa using h

/-- **Chernoff's theorem without core invariance (Chernoff 1968, range condition).** Let `S` be
a strongly continuous contraction semigroup with generator `L`, `D₀ ⊆ D(L)` with
`(1 − L) D₀` dense, and `F` a family of contractions with `τ⁻¹ (F τ y − y) → L y` for
`y ∈ D₀`. Then `(F(t/n))ⁿ x → S t x` for every `t > 0` and `x`. -/
public theorem chernoff_product_of_dense_resolvent_image
    (S : StronglyContinuousContractionSemigroup E)
    (F : ℝ≥0 → (E →L[ℝ] E)) (hF : ∀ τ : ℝ≥0, ‖F τ‖ ≤ 1)
    {D₀ : Set E} (hsub : D₀ ⊆ S.generatorDomain)
    (hrange : Dense {w | ∃ y, ∃ hy : y ∈ D₀, w = y - S.generator ⟨y, hsub hy⟩})
    (htan : ∀ y (hy : y ∈ D₀),
      Tendsto (fun τ : ℝ≥0 => (τ : ℝ)⁻¹ • (F τ y - y)) (𝓝[>] 0)
        (𝓝 (S.generator ⟨y, hsub hy⟩)))
    (t : ℝ≥0) (ht : 0 < t) (x : E) :
    Tendsto (fun n : ℕ => ((F (t / (n : ℝ≥0))) ^ n) x) atTop (𝓝 (S t x)) :=
  chernoff_product_of_dense_span_resolvent_image S F hF hsub
    (hrange.mono Submodule.subset_span) htan t ht x

/-- **Uniform convergence on `[0, T]` (span form of the range condition).** If moreover
`F 0 = 1`, then `‖(F(t/n))ⁿ x − S t x‖ < ε` for all `n ≥ N` and all `t ∈ [0, T]`, `t = 0`
included. -/
public theorem chernoff_product_uniform_of_dense_span_resolvent_image
    (S : StronglyContinuousContractionSemigroup E)
    (F : ℝ≥0 → (E →L[ℝ] E)) (hF : ∀ τ : ℝ≥0, ‖F τ‖ ≤ 1) (hF0 : F 0 = 1)
    {D₀ : Set E} (hsub : D₀ ⊆ S.generatorDomain)
    (hrange : Dense (Submodule.span ℝ
      {w | ∃ y, ∃ hy : y ∈ D₀, w = y - S.generator ⟨y, hsub hy⟩} : Set E))
    (htan : ∀ y (hy : y ∈ D₀),
      Tendsto (fun τ : ℝ≥0 => (τ : ℝ)⁻¹ • (F τ y - y)) (𝓝[>] 0)
        (𝓝 (S.generator ⟨y, hsub hy⟩)))
    (T : ℝ≥0) (x : E) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t : ℝ≥0, t ≤ T →
      ‖((F (t / (n : ℝ≥0))) ^ n) x - S t x‖ < ε := by
  intro ε hε
  by_contra hcon
  push Not at hcon
  choose n hn t htT hbad using hcon
  have hpos : ∀ N, 0 < t N := by
    intro N
    by_cases h : t N = 0
    · exfalso
      have hb := hbad N
      rw [h, zero_div, hF0, one_pow, S.zero_apply, ContinuousLinearMap.one_apply,
        sub_self, norm_zero] at hb
      linarith
    · exact pos_iff_ne_zero.mpr h
  have hρ : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  have hseq := chernoff_product_seq_of_dense_span_resolvent_image S F hF hsub hrange htan T n hρ
    t hpos htT x
  have hev := (hseq.norm).eventually (gt_mem_nhds (by rw [norm_zero]; exact hε))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have := hN N le_rfl
  linarith [hbad N]

/-- **Uniform convergence on `[0, T]` under the range condition.** -/
public theorem chernoff_product_uniform_of_dense_resolvent_image
    (S : StronglyContinuousContractionSemigroup E)
    (F : ℝ≥0 → (E →L[ℝ] E)) (hF : ∀ τ : ℝ≥0, ‖F τ‖ ≤ 1) (hF0 : F 0 = 1)
    {D₀ : Set E} (hsub : D₀ ⊆ S.generatorDomain)
    (hrange : Dense {w | ∃ y, ∃ hy : y ∈ D₀, w = y - S.generator ⟨y, hsub hy⟩})
    (htan : ∀ y (hy : y ∈ D₀),
      Tendsto (fun τ : ℝ≥0 => (τ : ℝ)⁻¹ • (F τ y - y)) (𝓝[>] 0)
        (𝓝 (S.generator ⟨y, hsub hy⟩)))
    (T : ℝ≥0) (x : E) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t : ℝ≥0, t ≤ T →
      ‖((F (t / (n : ℝ≥0))) ^ n) x - S t x‖ < ε :=
  chernoff_product_uniform_of_dense_span_resolvent_image S F hF hF0 hsub
    (hrange.mono Submodule.subset_span) htan T x

/-- **Uniform convergence on `[0, T]` for an invariant dense core** (the classical setting of
`chernoff_product_theorem_infinite_dim`, now with uniformity in `t`). -/
public theorem chernoff_product_uniform_of_invariant_core
    (S : StronglyContinuousContractionSemigroup E)
    (F : ℝ≥0 → (E →L[ℝ] E)) (hF : ∀ τ : ℝ≥0, ‖F τ‖ ≤ 1) (hF0 : F 0 = 1)
    {D₀ : Set E} (hD : Dense D₀) (hsub : D₀ ⊆ S.generatorDomain)
    (hinv : ∀ s : ℝ≥0, ∀ y ∈ D₀, S s y ∈ D₀)
    (htan : ∀ y (hy : y ∈ D₀),
      Tendsto (fun τ : ℝ≥0 => (τ : ℝ)⁻¹ • (F τ y - y)) (𝓝[>] 0)
        (𝓝 (S.generator ⟨y, hsub hy⟩)))
    (T : ℝ≥0) (x : E) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t : ℝ≥0, t ≤ T →
      ‖((F (t / (n : ℝ≥0))) ^ n) x - S t x‖ < ε :=
  chernoff_product_uniform_of_dense_span_resolvent_image S F hF hF0 hsub
    (dense_span_one_sub_generator S hD hsub hinv) htan T x

/-! ### Quasi-contractive families `‖F(τ)‖ ≤ e^{ωτ}` -/

/-- `τ⁻¹ (e^{−ωτ} − 1) → −ω` as `τ → 0⁺`. -/
public theorem tendsto_inv_mul_exp_neg_sub_one (ω : ℝ) :
    Tendsto (fun τ : ℝ≥0 => (τ : ℝ)⁻¹ * (Real.exp (-(ω * τ)) - 1)) (𝓝[>] 0) (𝓝 (-ω)) := by
  have hd : HasDerivAt (fun s : ℝ => Real.exp (-(ω * s))) (-ω) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_mul ω).neg.exp
    simpa using h
  have hs := hd.tendsto_slope
  have hc : Tendsto (fun τ : ℝ≥0 => (τ : ℝ)) (𝓝[>] 0) (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun τ : ℝ≥0 => (τ : ℝ)) (𝓝 0) (𝓝 0) := by
        simpa using (NNReal.continuous_coe.tendsto (0 : ℝ≥0))
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact (NNReal.coe_pos.mpr hτ).ne'
  refine (hs.comp hc).congr (fun τ => ?_)
  simp [slope_def_field, div_eq_inv_mul]

/-- **Quasi-contractive rescaling.** If `‖F τ‖ ≤ e^{ωτ}` and `F` is tangent to `L + ω` on
`D₀`, then `G τ = e^{−ωτ} F τ` is a contraction family tangent to `L`. -/
public theorem quasi_rescale_contraction (ω : ℝ) (F : ℝ≥0 → (E →L[ℝ] E))
    (hF : ∀ τ : ℝ≥0, ‖F τ‖ ≤ Real.exp (ω * τ)) (τ : ℝ≥0) :
    ‖Real.exp (-(ω * τ)) • F τ‖ ≤ 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-(ω * τ)) * ‖F τ‖ ≤ Real.exp (-(ω * τ)) * Real.exp (ω * τ) :=
        mul_le_mul_of_nonneg_left (hF τ) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

public theorem quasi_rescale_tangent (ω : ℝ) (F : ℝ≥0 → (E →L[ℝ] E)) (y Ly : E)
    (htan : Tendsto (fun τ : ℝ≥0 => (τ : ℝ)⁻¹ • (F τ y - y)) (𝓝[>] 0) (𝓝 (Ly + ω • y))) :
    Tendsto (fun τ : ℝ≥0 => (τ : ℝ)⁻¹ • ((Real.exp (-(ω * τ)) • F τ) y - y)) (𝓝[>] 0)
      (𝓝 Ly) := by
  have he : Tendsto (fun τ : ℝ≥0 => Real.exp (-(ω * τ))) (𝓝[>] 0) (𝓝 1) := by
    have : Continuous (fun τ : ℝ≥0 => Real.exp (-(ω * τ))) := by fun_prop
    have h := this.tendsto 0
    simp only [NNReal.coe_zero, mul_zero, neg_zero, Real.exp_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h1 := (he.smul htan).add ((tendsto_inv_mul_exp_neg_sub_one ω).smul_const y)
  have hlim : (1 : ℝ) • (Ly + ω • y) + (-ω) • y = Ly := by
    rw [one_smul, neg_smul]; abel
  rw [hlim] at h1
  refine h1.congr (fun τ => ?_)
  simp only [ContinuousLinearMap.smul_apply]
  module

/-- `(e^{−ω t/n} F(t/n))ⁿ = e^{−ωt} F(t/n)ⁿ` for `n ≥ 1`. -/
public theorem quasi_rescale_pow (ω : ℝ) (F : ℝ≥0 → (E →L[ℝ] E)) (t : ℝ≥0) (n : ℕ)
    (hn : n ≠ 0) :
    (Real.exp (-(ω * ((t / (n : ℝ≥0) : ℝ≥0) : ℝ))) • F (t / (n : ℝ≥0))) ^ n
      = Real.exp (-(ω * t)) • (F (t / (n : ℝ≥0))) ^ n := by
  rw [smul_pow, ← Real.exp_nat_mul]
  congr 2
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [NNReal.coe_div, NNReal.coe_natCast]
  field_simp

/-- **Chernoff's theorem for quasi-contractive families.** Let `S` be a strongly continuous
contraction semigroup with generator `L`, `ω ∈ ℝ`, `‖F τ‖ ≤ e^{ωτ}`, and
`τ⁻¹ (F τ y − y) → L y + ω y` on `D₀ ⊆ D(L)` where `(1 − L) D₀` spans a dense subspace. Then
`(F(t/n))ⁿ x → e^{ωt} S t x`, the semigroup generated by `L + ω`, whose norm is `≤ e^{ωt}`. -/
public theorem chernoff_product_quasi_contractive
    (S : StronglyContinuousContractionSemigroup E) (ω : ℝ)
    (F : ℝ≥0 → (E →L[ℝ] E)) (hF : ∀ τ : ℝ≥0, ‖F τ‖ ≤ Real.exp (ω * τ))
    {D₀ : Set E} (hsub : D₀ ⊆ S.generatorDomain)
    (hrange : Dense (Submodule.span ℝ
      {w | ∃ y, ∃ hy : y ∈ D₀, w = y - S.generator ⟨y, hsub hy⟩} : Set E))
    (htan : ∀ y (hy : y ∈ D₀),
      Tendsto (fun τ : ℝ≥0 => (τ : ℝ)⁻¹ • (F τ y - y)) (𝓝[>] 0)
        (𝓝 (S.generator ⟨y, hsub hy⟩ + ω • y)))
    (t : ℝ≥0) (ht : 0 < t) (x : E) :
    Tendsto (fun n : ℕ => ((F (t / (n : ℝ≥0))) ^ n) x) atTop
      (𝓝 (Real.exp (ω * t) • S t x)) := by
  set G : ℝ≥0 → (E →L[ℝ] E) := fun τ => Real.exp (-(ω * τ)) • F τ with hGdef
  have hG := chernoff_product_of_dense_span_resolvent_image S G
    (fun τ => quasi_rescale_contraction ω F hF τ) hsub hrange
    (fun y hy => quasi_rescale_tangent ω F y _ (htan y hy)) t ht x
  have h := hG.const_smul (Real.exp (ω * t))
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [hGdef]; dsimp only
  rw [quasi_rescale_pow ω F t n (by omega), ContinuousLinearMap.smul_apply, smul_smul,
    ← Real.exp_add]
  simp

/-- **Quasi-contractive Chernoff theorem, uniformly on `[0, T]`.** -/
public theorem chernoff_product_quasi_contractive_uniform
    (S : StronglyContinuousContractionSemigroup E) (ω : ℝ)
    (F : ℝ≥0 → (E →L[ℝ] E)) (hF : ∀ τ : ℝ≥0, ‖F τ‖ ≤ Real.exp (ω * τ)) (hF0 : F 0 = 1)
    {D₀ : Set E} (hsub : D₀ ⊆ S.generatorDomain)
    (hrange : Dense (Submodule.span ℝ
      {w | ∃ y, ∃ hy : y ∈ D₀, w = y - S.generator ⟨y, hsub hy⟩} : Set E))
    (htan : ∀ y (hy : y ∈ D₀),
      Tendsto (fun τ : ℝ≥0 => (τ : ℝ)⁻¹ • (F τ y - y)) (𝓝[>] 0)
        (𝓝 (S.generator ⟨y, hsub hy⟩ + ω • y)))
    (T : ℝ≥0) (x : E) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t : ℝ≥0, t ≤ T →
      ‖((F (t / (n : ℝ≥0))) ^ n) x - Real.exp (ω * t) • S t x‖ < ε := by
  intro ε hε
  set G : ℝ≥0 → (E →L[ℝ] E) := fun τ => Real.exp (-(ω * τ)) • F τ with hGdef
  set K : ℝ := Real.exp (|ω| * T) with hKdef
  have hK : 0 < K := Real.exp_pos _
  obtain ⟨N, hN⟩ := chernoff_product_uniform_of_dense_span_resolvent_image S G
    (fun τ => quasi_rescale_contraction ω F hF τ) (by simp [hGdef, hF0]) hsub hrange
    (fun y hy => quasi_rescale_tangent ω F y _ (htan y hy)) T x (ε / K) (by positivity)
  refine ⟨max N 1, fun n hn t htT => ?_⟩
  have hn1 : n ≠ 0 := by omega
  have hb := hN n (le_of_max_le_left hn) t htT
  have hpow : ((F (t / (n : ℝ≥0))) ^ n) x = Real.exp (ω * t) • ((G (t / (n : ℝ≥0))) ^ n) x := by
    rw [hGdef]; dsimp only
    rw [quasi_rescale_pow ω F t n hn1, ContinuousLinearMap.smul_apply, smul_smul,
      ← Real.exp_add]
    simp
  have hexpK : Real.exp (ω * t) ≤ K := by
    rw [hKdef]
    apply Real.exp_le_exp.mpr
    calc ω * t ≤ |ω| * t := mul_le_mul_of_nonneg_right (le_abs_self ω) t.2
      _ ≤ |ω| * T := mul_le_mul_of_nonneg_left (by exact_mod_cast htT) (abs_nonneg ω)
  rw [hpow, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (ω * t) * ‖((G (t / (n : ℝ≥0))) ^ n) x - S t x‖
      ≤ K * ‖((G (t / (n : ℝ≥0))) ^ n) x - S t x‖ :=
        mul_le_mul_of_nonneg_right hexpK (norm_nonneg _)
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hb hK
    _ = ε := by field_simp

end Strengthened

end ChernoffProductNotes.InfiniteDimChernoff
