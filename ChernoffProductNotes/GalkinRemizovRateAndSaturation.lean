/-
# Galkin–Remizov convergence rates, Voronovskaya saturation and Romberg acceleration

On a Banach scale `ι : Y →L[ℝ] E` we prove, by a non-commutative operator telescope:

1. The infinite-dimensional Galkin–Remizov rate `O(t^{m+1}/n^m)` for a Chernoff family with
   local defect of order `m + 1` against a semigroup `T` on `[0, ∞)`
   (`T(s + r) = T(s) T(r)` only for `s, r ≥ 0`, so parabolic semigroups are covered) that
   preserves `Y` (`galkinRemizov_rate`), and its quasi-bounded form with stability constants
   `‖F(τ)ᵏ‖ ≤ M₁ e^{akτ}`, `‖SY(τ)ᵏ‖ ≤ M₂ e^{ωkτ}` and local consistency for `τ ≤ τ₀`
   (`galkinRemizov_rate_quasi`).
2. Lemma 3 and Theorem 1 of Galkin–Remizov with an explicit generator jet
   `∑_{j ≤ m} (τ^j/j!) L_j` on the smoothness space (`galkinRemizov_lemma3`,
   `galkinRemizov_theorem1`), with the explicit Euler instance
   `|(1 − t/n)ⁿ − e^{−t}| ≤ t²/n` (`galkinRemizov_theorem1_euler`).
3. Two-sided Voronovskaya saturation: the rescaled error converges to the principal term,
   with an explicit `O(1/n)` rate and a matching lower bound
   (`galkinRemizov_saturation_rate`, `galkinRemizov_voronovskaya_saturation`,
   `galkinRemizov_general_lower_bound`; nilpotent witness `saturation_nonvacuous`).
4. Dyadic existence: from a two-step-consistent contraction family, with no semigroup given
   in advance, the dyadic products `(F(t/2ᵏ))^{2ᵏ} ι y` form a Cauchy sequence with rate
   `O(2^{−k})` (`dyadic_cauchy_existence`).
5. Inversion-free Richardson–Romberg extrapolation on a normed space: two-point order upgrade
   and `K`-stage combinations of order `O(n^{−K})` (`banach_richardson_order_upgrade`,
   `banach_romberg_k_stage`, `romberg_three_point`).

`import Mathlib` only (Lean 4.36.0, Mathlib v4.36.0); only the standard axioms are used.
-/
import Mathlib

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.longLine false

namespace ChernoffProductNotes.GalkinRemizov

variable {E Y Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-! ### Generic reusable building blocks -/

/-- **Non-commutative operator telescope (applied form).**
`Pⁿ v - Qⁿ v = ∑_{j<n} P^{n-1-j} ((P-Q) (Qʲ v))`. -/
theorem telescope_apply (P Q : E →L[ℝ] E) (N : ℕ) (v : E) :
    (P ^ N) v - (Q ^ N) v
      = ∑ j ∈ Finset.range N, (P ^ (N - 1 - j)) ((P - Q) ((Q ^ j) v)) := by
  have term_eq : ∀ j, j < N →
      (P ^ (N - j)) ((Q ^ j) v) - (P ^ (N - (j + 1))) ((Q ^ (j + 1)) v)
        = (P ^ (N - 1 - j)) ((P - Q) ((Q ^ j) v)) := by
    intro j hj
    have h1 : N - j = (N - 1 - j) + 1 := by omega
    have h2 : N - (j + 1) = N - 1 - j := by omega
    rw [h1, h2, pow_succ, pow_succ' Q j, ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply, ← map_sub, ← ContinuousLinearMap.sub_apply]
  have e0 : (fun i => (P ^ (N - i)) ((Q ^ i) v)) 0 = (P ^ N) v := by simp
  have eN : (fun i => (P ^ (N - i)) ((Q ^ i) v)) N = (Q ^ N) v := by simp
  rw [← e0, ← eN, ← Finset.sum_range_sub' (fun i => (P ^ (N - i)) ((Q ^ i) v)) N]
  exact Finset.sum_congr rfl (fun j hj => term_eq j (Finset.mem_range.mp hj))

/-- Telescope norm bound with a uniform per-term bound `b`. -/
theorem telescope_norm_bound (P Q : E →L[ℝ] E) (N : ℕ) (v : E) (b : ℝ)
    (hterm : ∀ j, j < N → ‖(P ^ (N - 1 - j)) ((P - Q) ((Q ^ j) v))‖ ≤ b) :
    ‖(P ^ N) v - (Q ^ N) v‖ ≤ (N : ℝ) * b := by
  rw [telescope_apply]
  calc ‖∑ j ∈ Finset.range N, (P ^ (N - 1 - j)) ((P - Q) ((Q ^ j) v))‖
      ≤ ∑ j ∈ Finset.range N, ‖(P ^ (N - 1 - j)) ((P - Q) ((Q ^ j) v))‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range N, b :=
        Finset.sum_le_sum (fun j hj => hterm j (Finset.mem_range.mp hj))
    _ = (N : ℝ) * b := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Powers of an operator with `‖P x‖ ≤ c‖x‖` obey `‖Pᵏ x‖ ≤ cᵏ ‖x‖`. -/
theorem pow_apply_norm_le (P : E →L[ℝ] E) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ x, ‖P x‖ ≤ c * ‖x‖) :
    ∀ (k : ℕ) (x : E), ‖(P ^ k) x‖ ≤ c ^ k * ‖x‖ := by
  intro k
  induction k with
  | zero => intro x; simp
  | succ n ih =>
      intro x
      calc ‖(P ^ (n + 1)) x‖ = ‖P ((P ^ n) x)‖ := by
              rw [pow_succ', ContinuousLinearMap.mul_apply]
        _ ≤ c * ‖(P ^ n) x‖ := hc _
        _ ≤ c * (c ^ n * ‖x‖) := mul_le_mul_of_nonneg_left (ih x) hc0
        _ = c ^ (n + 1) * ‖x‖ := by rw [pow_succ]; ring

/-- Intertwining of powers across the scale: if `ι (H y) = G (ι y)` then
`Gᵏ (ι y) = ι (Hᵏ y)`. -/
theorem intertwine_pow (ι : Y →L[ℝ] E) (G : E →L[ℝ] E) (H : Y →L[ℝ] Y)
    (hGH : ∀ y : Y, ι (H y) = G (ι y)) :
    ∀ (k : ℕ) (y : Y), (G ^ k) (ι y) = ι ((H ^ k) y) := by
  intro k
  induction k with
  | zero => intro y; simp
  | succ j ih =>
      intro y
      rw [pow_succ', ContinuousLinearMap.mul_apply, ih y, pow_succ',
        ContinuousLinearMap.mul_apply]
      exact (hGH ((H ^ j) y)).symm

/-! ### Part 1 — the full Galkin–Remizov rate `O(t^(m+1)/n^m)` -/

/-- **Infinite-dimensional operator Galkin–Remizov rate.**
`ι : Y →L[ℝ] E` a continuous scale embedding; `T` an exponentially bounded
semigroup (`‖T τ‖ ≤ exp(aτ)`, `T(s+r) = Ts Tr`, `T 0 = 1`) that preserves `Y`
through `SY` (`ι (SY τ y) = T τ (ι y)`, `‖SY τ‖ ≤ exp(ωτ)`); `F` a Chernoff family
with `‖F τ‖ ≤ exp(aτ)` and local defect of order `m+1`
(`‖F τ (ι y) - T τ (ι y)‖ ≤ C τ^{m+1} ‖y‖`).  Then for all `n ≥ 1`, `t > 0`:
`‖(F (t/n))ⁿ (ι y) - T t (ι y)‖ ≤ C · exp(max a ω · t) · (t^{m+1} / n^m) · ‖y‖`. -/
theorem galkinRemizov_rate
    (ι : Y →L[ℝ] E) (T F : ℝ → (E →L[ℝ] E)) (SY : ℝ → (Y →L[ℝ] Y))
    (a ω Cdef : ℝ) (m : ℕ)
    (ha : 0 ≤ a) (hω : 0 ≤ ω) (hCdef : 0 ≤ Cdef) (_hm : 1 ≤ m)
    (hT0 : T 0 = 1)
    (hTmul : ∀ s r : ℝ, 0 ≤ s → 0 ≤ r → T (s + r) = T s * T r)
    (hFbound : ∀ τ : ℝ, 0 ≤ τ → ‖F τ‖ ≤ Real.exp (a * τ))
    (hSYbound : ∀ τ : ℝ, 0 ≤ τ → ‖SY τ‖ ≤ Real.exp (ω * τ))
    (hInt : ∀ τ : ℝ, 0 ≤ τ → ∀ y : Y, ι (SY τ y) = T τ (ι y))
    (hdef : ∀ τ : ℝ, 0 < τ → ∀ y : Y, ‖F τ (ι y) - T τ (ι y)‖ ≤ Cdef * τ ^ (m + 1) * ‖y‖)
    (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (ht : 0 < t) (y : Y) :
    ‖((F (t / (n : ℝ))) ^ n) (ι y) - T t (ι y)‖
      ≤ Cdef * Real.exp (max a ω * t) * (t ^ (m + 1) / (n : ℝ) ^ m) * ‖y‖ := by
  set τ : ℝ := t / (n : ℝ) with hτdef
  have hn0R : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hτpos : 0 < τ := by rw [hτdef]; positivity
  have hτnn : 0 ≤ τ := le_of_lt hτpos
  have hnτ : (n : ℝ) * τ = t := by rw [hτdef]; field_simp
  -- orbit intertwining on the scale
  have hIntPow : ∀ (k : ℕ), (T τ ^ k) (ι y) = ι ((SY τ ^ k) y) :=
    fun k => intertwine_pow ι (T τ) (SY τ) (hInt τ hτnn) k y
  -- power norm bounds
  have hFpow : ∀ (k : ℕ) (x : E), ‖(F τ ^ k) x‖ ≤ Real.exp (a * τ) ^ k * ‖x‖ :=
    pow_apply_norm_le (F τ) (Real.exp (a * τ)) (Real.exp_nonneg _)
      (fun x => le_trans ((F τ).le_opNorm x)
        (mul_le_mul_of_nonneg_right (hFbound τ hτnn) (norm_nonneg _)))
  have hSYpow : ∀ (k : ℕ) (x : Y), ‖(SY τ ^ k) x‖ ≤ Real.exp (ω * τ) ^ k * ‖x‖ :=
    pow_apply_norm_le (SY τ) (Real.exp (ω * τ)) (Real.exp_nonneg _)
      (fun x => le_trans ((SY τ).le_opNorm x)
        (mul_le_mul_of_nonneg_right (hSYbound τ hτnn) (norm_nonneg _)))
  -- endpoint: (T τ)^n = T t
  have hTpowgen : ∀ k : ℕ, T τ ^ k = T ((k : ℝ) * τ) := by
    intro k
    induction k with
    | zero => simp [hT0]
    | succ j ih =>
        rw [pow_succ, ih, ← hTmul _ _ (mul_nonneg (Nat.cast_nonneg _) hτnn) hτnn]
        congr 1
        push_cast; ring
  have hEnd : T τ ^ n = T t := by rw [hTpowgen n, hnτ]
  -- rewrite the semigroup endpoint
  have hgoal_end : T t (ι y) = (T τ ^ n) (ι y) := by rw [hEnd]
  rw [hgoal_end]
  -- uniform per-term bound
  set b : ℝ := Real.exp (max a ω * t) * Cdef * τ ^ (m + 1) * ‖y‖ with hbdef
  have hterm : ∀ j, j < n →
      ‖(F τ ^ (n - 1 - j)) ((F τ - T τ) ((T τ ^ j) (ι y)))‖ ≤ b := by
    intro j hj
    rw [hIntPow j]
    set yj : Y := (SY τ ^ j) y with hyj
    have hdefj : ‖(F τ - T τ) (ι yj)‖ ≤ Cdef * τ ^ (m + 1) * ‖yj‖ := by
      rw [ContinuousLinearMap.sub_apply]; exact hdef τ hτpos yj
    have hdefj2 : ‖(F τ - T τ) (ι yj)‖
        ≤ Cdef * τ ^ (m + 1) * (Real.exp (ω * τ) ^ j * ‖y‖) :=
      le_trans hdefj (mul_le_mul_of_nonneg_left (hSYpow j y) (by positivity))
    have hexpbound : Real.exp (a * τ) ^ (n - 1 - j) * Real.exp (ω * τ) ^ j
        ≤ Real.exp (max a ω * t) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have ha' : a ≤ max a ω := le_max_left _ _
      have hω' : ω ≤ max a ω := le_max_right _ _
      have hM0 : 0 ≤ max a ω := le_trans ha ha'
      have hjn : ((n - 1 - j : ℕ) : ℝ) + (j : ℝ) ≤ (n : ℝ) := by
        have h : (n - 1 - j) + j ≤ n := by omega
        calc ((n - 1 - j : ℕ) : ℝ) + (j : ℝ) = (((n - 1 - j) + j : ℕ) : ℝ) := by push_cast; ring
          _ ≤ (n : ℝ) := by exact_mod_cast h
      have t1 : ((n - 1 - j : ℕ) : ℝ) * (a * τ) ≤ ((n - 1 - j : ℕ) : ℝ) * (max a ω * τ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha' hτnn) (Nat.cast_nonneg _)
      have t2 : ((j : ℕ) : ℝ) * (ω * τ) ≤ ((j : ℕ) : ℝ) * (max a ω * τ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hω' hτnn) (Nat.cast_nonneg _)
      calc ((n - 1 - j : ℕ) : ℝ) * (a * τ) + (j : ℝ) * (ω * τ)
          ≤ ((n - 1 - j : ℕ) : ℝ) * (max a ω * τ) + (j : ℝ) * (max a ω * τ) := add_le_add t1 t2
        _ = (((n - 1 - j : ℕ) : ℝ) + (j : ℝ)) * (max a ω * τ) := by ring
        _ ≤ (n : ℝ) * (max a ω * τ) := mul_le_mul_of_nonneg_right hjn (mul_nonneg hM0 hτnn)
        _ = max a ω * ((n : ℝ) * τ) := by ring
        _ = max a ω * t := by rw [hnτ]
    calc ‖(F τ ^ (n - 1 - j)) ((F τ - T τ) (ι yj))‖
        ≤ Real.exp (a * τ) ^ (n - 1 - j) * ‖(F τ - T τ) (ι yj)‖ := hFpow (n - 1 - j) _
      _ ≤ Real.exp (a * τ) ^ (n - 1 - j)
            * (Cdef * τ ^ (m + 1) * (Real.exp (ω * τ) ^ j * ‖y‖)) :=
          mul_le_mul_of_nonneg_left hdefj2 (by positivity)
      _ = (Real.exp (a * τ) ^ (n - 1 - j) * Real.exp (ω * τ) ^ j)
            * (Cdef * τ ^ (m + 1) * ‖y‖) := by ring
      _ ≤ Real.exp (max a ω * t) * (Cdef * τ ^ (m + 1) * ‖y‖) :=
          mul_le_mul_of_nonneg_right hexpbound
            (by have : (0:ℝ) ≤ τ ^ (m + 1) := by positivity
                exact mul_nonneg (mul_nonneg hCdef this) (norm_nonneg _))
      _ = b := by rw [hbdef]; ring
  -- assemble
  have hmain := telescope_norm_bound (F τ) (T τ) n (ι y) b hterm
  refine le_trans hmain (le_of_eq ?_)
  have hpow : (n : ℝ) * τ ^ (m + 1) = t ^ (m + 1) / (n : ℝ) ^ m := by
    rw [hτdef, div_pow]; field_simp; ring
  rw [hbdef,
    show (n : ℝ) * (Real.exp (max a ω * t) * Cdef * τ ^ (m + 1) * ‖y‖)
        = Real.exp (max a ω * t) * Cdef * ((n : ℝ) * τ ^ (m + 1)) * ‖y‖ from by ring,
    hpow]
  ring

/-- **Order-one corollary (`m = 1`): the `O(t²/n)` rate.** -/
theorem galkinRemizov_rate_order_one
    (ι : Y →L[ℝ] E) (T F : ℝ → (E →L[ℝ] E)) (SY : ℝ → (Y →L[ℝ] Y))
    (a ω Cdef : ℝ)
    (ha : 0 ≤ a) (hω : 0 ≤ ω) (hCdef : 0 ≤ Cdef)
    (hT0 : T 0 = 1) (hTmul : ∀ s r : ℝ, 0 ≤ s → 0 ≤ r → T (s + r) = T s * T r)
    (hFbound : ∀ τ : ℝ, 0 ≤ τ → ‖F τ‖ ≤ Real.exp (a * τ))
    (hSYbound : ∀ τ : ℝ, 0 ≤ τ → ‖SY τ‖ ≤ Real.exp (ω * τ))
    (hInt : ∀ τ : ℝ, 0 ≤ τ → ∀ y : Y, ι (SY τ y) = T τ (ι y))
    (hdef : ∀ τ : ℝ, 0 < τ → ∀ y : Y, ‖F τ (ι y) - T τ (ι y)‖ ≤ Cdef * τ ^ 2 * ‖y‖)
    (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (ht : 0 < t) (y : Y) :
    ‖((F (t / (n : ℝ))) ^ n) (ι y) - T t (ι y)‖
      ≤ Cdef * Real.exp (max a ω * t) * (t ^ 2 / (n : ℝ)) * ‖y‖ := by
  have H := galkinRemizov_rate ι T F SY a ω Cdef 1 ha hω hCdef le_rfl hT0 hTmul
    hFbound hSYbound hInt (by simpa using hdef) n hn t ht y
  simpa using H

/-- **Order-two corollary (`m = 2`, Vedenin / 5-design schemes): the `O(t³/n²)`
rate.** -/
theorem galkinRemizov_rate_order_two
    (ι : Y →L[ℝ] E) (T F : ℝ → (E →L[ℝ] E)) (SY : ℝ → (Y →L[ℝ] Y))
    (a ω Cdef : ℝ)
    (ha : 0 ≤ a) (hω : 0 ≤ ω) (hCdef : 0 ≤ Cdef)
    (hT0 : T 0 = 1) (hTmul : ∀ s r : ℝ, 0 ≤ s → 0 ≤ r → T (s + r) = T s * T r)
    (hFbound : ∀ τ : ℝ, 0 ≤ τ → ‖F τ‖ ≤ Real.exp (a * τ))
    (hSYbound : ∀ τ : ℝ, 0 ≤ τ → ‖SY τ‖ ≤ Real.exp (ω * τ))
    (hInt : ∀ τ : ℝ, 0 ≤ τ → ∀ y : Y, ι (SY τ y) = T τ (ι y))
    (hdef : ∀ τ : ℝ, 0 < τ → ∀ y : Y, ‖F τ (ι y) - T τ (ι y)‖ ≤ Cdef * τ ^ 3 * ‖y‖)
    (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (ht : 0 < t) (y : Y) :
    ‖((F (t / (n : ℝ))) ^ n) (ι y) - T t (ι y)‖
      ≤ Cdef * Real.exp (max a ω * t) * (t ^ 3 / (n : ℝ) ^ 2) * ‖y‖ := by
  have H := galkinRemizov_rate ι T F SY a ω Cdef 2 ha hω hCdef (by norm_num) hT0 hTmul
    hFbound hSYbound hInt (by simpa using hdef) n hn t ht y
  simpa using H

/-- **Non-vacuity of the Part-1 hypothesis bundle** (identity scale, identity
semigroup, identity Chernoff family).  The hypotheses are satisfiable and the
theorem applies, so the rate theorem is not vacuous. -/
theorem galkinRemizov_rate_nonvacuous (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (ht : 0 < t)
    (y : ℝ) :
    ‖(((fun _ : ℝ => (1 : ℝ →L[ℝ] ℝ)) (t / (n : ℝ))) ^ n) ((ContinuousLinearMap.id ℝ ℝ) y)
        - (1 : ℝ →L[ℝ] ℝ) ((ContinuousLinearMap.id ℝ ℝ) y)‖
      ≤ (1 : ℝ) * Real.exp (max 0 0 * t) * (t ^ (1 + 1) / (n : ℝ) ^ 1) * ‖y‖ :=
  galkinRemizov_rate (ContinuousLinearMap.id ℝ ℝ) (fun _ => 1) (fun _ => 1) (fun _ => 1)
    0 0 1 1 le_rfl le_rfl zero_le_one le_rfl rfl
    (by intro s r _ _; rw [one_mul])
    (by intro τ _; rw [zero_mul, Real.exp_zero, ContinuousLinearMap.one_def]
        exact ContinuousLinearMap.norm_id_le)
    (by intro τ _; rw [zero_mul, Real.exp_zero, ContinuousLinearMap.one_def]
        exact ContinuousLinearMap.norm_id_le)
    (by intro τ _ y; simp)
    (by intro τ _ y; rw [sub_self, norm_zero]; positivity)
    n hn t ht y

/-! ### Part 2 — concrete non-vacuous saturation witness (two-sided law)

Below is the concrete extremal witness (nilpotent principal defect), which is
genuinely non-vacuous (`D v ≠ 0`) and already yields the sharp two-sided law.
The GENERAL abstract three-scale two-sided saturation lower bound (from an
arbitrary `ι₂ : Z →L[ℝ] Y` subscale expansion
`(F τ - T τ)(ι (ι₂ z)) = τ^{m+1} • T τ (ι (D z)) + R` with
`‖R‖ ≤ C₂ τ^{m+2} ‖z‖_Z`) is proved in full in Part 2b. -/

/-- Exact nilpotent binomial: if `D² = 0` then `(1 + c•D)ᵏ = 1 + (k·c)•D`. -/
theorem nilpotent_pow (D : E →L[ℝ] E) (hD2 : D * D = 0) (c : ℝ) :
    ∀ k : ℕ, (1 + c • D) ^ k = 1 + ((k : ℝ) * c) • D := by
  intro k
  induction k with
  | zero => simp
  | succ n ih =>
      have expand : (1 + ((n : ℝ) * c) • D) * (1 + c • D)
          = 1 + (((n : ℝ) * c) • D + c • D) + (((n : ℝ) * c) * c) • (D * D) := by
        simp only [mul_add, add_mul, mul_one, one_mul, smul_mul_smul_comm]
        abel
      rw [pow_succ, ih, expand, hD2, smul_zero, add_zero, ← add_smul,
        show ((n : ℝ) * c + c) = ((n + 1 : ℕ) : ℝ) * c from by push_cast; ring]

/-- **Saturation law (concrete nilpotent principal defect).**
With identity semigroup `S t = 1` and Chernoff family `F τ = 1 + τ²•D` of exact
order 2 (`D² = 0`):
  * the error is exactly `((F (t/n))ⁿ) v - v = (t²/n) • (D v)`;
  * the rescaled error converges EXACTLY to the principal operator `D v`. -/
theorem saturation_nilpotent
    (D : E →L[ℝ] E) (hD2 : D * D = 0) (t : ℝ) (ht : 0 < t) (v : E) :
    (∀ n : ℕ, 1 ≤ n →
        ((1 + (t / (n : ℝ)) ^ 2 • D) ^ n) v - v = (t ^ 2 / (n : ℝ)) • (D v))
    ∧ Filter.Tendsto
        (fun n : ℕ => ((n : ℝ) / t ^ 2) • (((1 + (t / (n : ℝ)) ^ 2 • D) ^ n) v - v))
        Filter.atTop (nhds (D v)) := by
  have ht2 : (t : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt ht)
  have ht0 : (t : ℝ) ≠ 0 := ne_of_gt ht
  have hident : ∀ n : ℕ, 1 ≤ n →
      ((1 + (t / (n : ℝ)) ^ 2 • D) ^ n) v - v = (t ^ 2 / (n : ℝ)) • (D v) := by
    intro n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [nilpotent_pow D hD2 ((t / (n : ℝ)) ^ 2) n, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.one_apply, ContinuousLinearMap.smul_apply, add_sub_cancel_left]
    congr 1
    field_simp
  refine ⟨hident, ?_⟩
  refine Filter.Tendsto.congr' ?_ (tendsto_const_nhds (x := D v))
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hident n hn, smul_smul,
    show ((n : ℝ) / t ^ 2) * (t ^ 2 / (n : ℝ)) = 1 from by field_simp, one_smul]

/-- **Sharp two-sided saturation bound.**  The error norm is EXACTLY `(t²/n)‖Dv‖`,
hence (when `D v ≠ 0`) `c₁/n ≤ ‖·‖ ≤ c₂/n` with `c₁ = c₂ = t²‖Dv‖ > 0`:
convergence can be no faster than `O(1/n)`. -/
theorem saturation_two_sided
    (D : E →L[ℝ] E) (hD2 : D * D = 0) (t : ℝ) (ht : 0 < t) (v : E)
    (n : ℕ) (hn : 1 ≤ n) :
    ‖((1 + (t / (n : ℝ)) ^ 2 • D) ^ n) v - v‖ = (t ^ 2 / (n : ℝ)) * ‖D v‖ := by
  rw [(saturation_nilpotent D hD2 t ht v).1 n hn, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]

/-- A concrete nilpotent operator on `ℝ²`: `(a,b) ↦ (b,0)`, with `D² = 0`. -/
noncomputable def nilpD : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem nilpD_sq : nilpD * nilpD = 0 := by
  ext x <;> simp [nilpD]

theorem nilpD_ne : nilpD ((0, 1) : ℝ × ℝ) ≠ 0 := by
  simp [nilpD, Prod.ext_iff]

/-- **Non-vacuous saturation witness:** on `ℝ²` with `D v ≠ 0` the saturation
limit is a nonzero operator, so the two-sided law is genuinely non-trivial. -/
theorem saturation_nonvacuous (t : ℝ) (ht : 0 < t) :
    Filter.Tendsto
        (fun n : ℕ => ((n : ℝ) / t ^ 2)
          • (((1 + (t / (n : ℝ)) ^ 2 • nilpD) ^ n) ((0, 1) : ℝ × ℝ) - (0, 1)))
        Filter.atTop (nhds (nilpD ((0, 1) : ℝ × ℝ)))
      ∧ nilpD ((0, 1) : ℝ × ℝ) ≠ 0 :=
  ⟨(saturation_nilpotent nilpD nilpD_sq t ht (0, 1)).2, nilpD_ne⟩

/-! ### Part 2b — the GENERAL three-scale Voronovskaya–Galkin–Remizov saturation

On a Banach THREE-scale `ι₂ : Z →L[ℝ] Y`, `ι : Y →L[ℝ] E` with a principal defect
operator `D : Z →L[ℝ] Y` intertwining the scales, the rescaled error
`(n^m / t^{m+1}) • ((F(t/n))ⁿ - T t)(ι (ι₂ z))` converges EXACTLY to the principal
term `T t (ι (D z))`, with an explicit `O(1/n)` rate; and (when that term is
nonzero) the error is bounded BELOW by `(‖T t (ι (D z))‖/2) · t^{m+1}/n^m`,
so convergence is genuinely no faster than `O(n⁻ᵐ)`.  Assembled honestly from the
non-commutative telescope `telescope_apply` and the already-proven
`galkinRemizov_rate` (no new axioms). -/

/-- **General three-scale saturation rate bound.**
In addition to the `galkinRemizov_rate` data (`ι`, `T`, `F`, `SY`, order `m ≥ 1`,
defect of order `m+1`), a smoother subscale `ι₂ : Z →L[ℝ] Y` with semigroup `SZ`
(`‖SZ τ‖ ≤ exp(ωZ τ)`, `ι₂ (SZ τ z) = SY τ (ι₂ z)`) and a principal-term operator
`D : Z →L[ℝ] Y` intertwining the scale (`SY τ (D z) = D (SZ τ z)`) with a local
asymptotic of remainder `O(τ^{m+2})`:
`‖(F τ - T τ)(ι (ι₂ z)) - τ^{m+1} • T τ (ι (D z))‖ ≤ C₂ τ^{m+2} ‖z‖`.
Then for every `n ≥ 1`, `t > 0`:
`‖(n^m/t^{m+1}) • ((F(t/n))ⁿ (ι (ι₂ z)) - T t (ι (ι₂ z))) - T t (ι (D z))‖ ≤ K / n`
with explicit `K = exp(max a ω · t) · (C₂ exp(ωZ t) ‖z‖ t + Cdef exp(ω t) ‖D z‖ t^{m+1})`. -/
theorem galkinRemizov_saturation_rate
    (ι : Y →L[ℝ] E) (ι₂ : Z →L[ℝ] Y)
    (T F : ℝ → (E →L[ℝ] E)) (SY : ℝ → (Y →L[ℝ] Y)) (SZ : ℝ → (Z →L[ℝ] Z))
    (D : Z →L[ℝ] Y)
    (a ω ωZ Cdef C₂ : ℝ) (m : ℕ)
    (ha : 0 ≤ a) (hω : 0 ≤ ω) (hωZ : 0 ≤ ωZ) (hCdef : 0 ≤ Cdef) (hC₂ : 0 ≤ C₂)
    (hm : 1 ≤ m)
    (hT0 : T 0 = 1)
    (hTmul : ∀ s r : ℝ, 0 ≤ s → 0 ≤ r → T (s + r) = T s * T r)
    (hFbound : ∀ τ : ℝ, 0 ≤ τ → ‖F τ‖ ≤ Real.exp (a * τ))
    (hSYbound : ∀ τ : ℝ, 0 ≤ τ → ‖SY τ‖ ≤ Real.exp (ω * τ))
    (hSZbound : ∀ τ : ℝ, 0 ≤ τ → ‖SZ τ‖ ≤ Real.exp (ωZ * τ))
    (hInt : ∀ τ : ℝ, 0 ≤ τ → ∀ y : Y, ι (SY τ y) = T τ (ι y))
    (hInt2 : ∀ τ : ℝ, 0 ≤ τ → ∀ z : Z, ι₂ (SZ τ z) = SY τ (ι₂ z))
    (hDint : ∀ τ : ℝ, 0 ≤ τ → ∀ z : Z, SY τ (D z) = D (SZ τ z))
    (hdef : ∀ τ : ℝ, 0 < τ → ∀ y : Y, ‖F τ (ι y) - T τ (ι y)‖ ≤ Cdef * τ ^ (m + 1) * ‖y‖)
    (hasymp : ∀ τ : ℝ, 0 < τ → ∀ z : Z,
        ‖(F τ - T τ) (ι (ι₂ z)) - τ ^ (m + 1) • T τ (ι (D z))‖ ≤ C₂ * τ ^ (m + 2) * ‖z‖)
    (t : ℝ) (ht : 0 < t) (z : Z) (n : ℕ) (hn : 1 ≤ n) :
    ‖((n : ℝ) ^ m / t ^ (m + 1))
          • (((F (t / (n : ℝ))) ^ n) (ι (ι₂ z)) - T t (ι (ι₂ z))) - T t (ι (D z))‖
      ≤ (Real.exp (max a ω * t)
          * (C₂ * Real.exp (ωZ * t) * ‖z‖ * t
             + Cdef * Real.exp (ω * t) * ‖D z‖ * t ^ (m + 1))) / (n : ℝ) := by
  set τ : ℝ := t / (n : ℝ) with hτdef
  have hn0R : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hτpos : 0 < τ := by rw [hτdef]; positivity
  have hτnn : 0 ≤ τ := le_of_lt hτpos
  have hτne : τ ≠ 0 := ne_of_gt hτpos
  have hnτ : (n : ℝ) * τ = t := by rw [hτdef]; field_simp
  set M : ℝ := max a ω with hMdef
  have hM0 : 0 ≤ M := le_trans ha (le_max_left _ _)
  have htpos : (0 : ℝ) < t ^ (m + 1) := pow_pos ht _
  have hBnn : (0 : ℝ) ≤ Cdef * Real.exp (M * t) * Real.exp (ω * t) * ‖D z‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg hCdef (Real.exp_nonneg _)) (Real.exp_nonneg _)) (norm_nonneg _)
  have hAnn : (0 : ℝ) ≤ Real.exp (M * t) * C₂ * Real.exp (ωZ * t) * ‖z‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg _) hC₂) (Real.exp_nonneg _)) (norm_nonneg _)
  -- semigroup power facts
  have hTpowgen : ∀ k : ℕ, T τ ^ k = T ((k : ℝ) * τ) := by
    intro k
    induction k with
    | zero => simp [hT0]
    | succ j ih => rw [pow_succ, ih, ← hTmul _ _ (mul_nonneg (Nat.cast_nonneg _) hτnn) hτnn]; congr 1; push_cast; ring
  have hEnd : T τ ^ n = T t := by rw [hTpowgen n, hnτ]
  -- orbit intertwinings on the three scales
  have hκpow : ∀ (j : ℕ), (T τ ^ j) (ι (ι₂ z)) = ι (ι₂ ((SZ τ ^ j) z)) := by
    have hκint : ∀ zz : Z, (ι.comp ι₂) (SZ τ zz) = T τ ((ι.comp ι₂) zz) := by
      intro zz
      simp only [ContinuousLinearMap.comp_apply]
      rw [hInt2 τ hτnn zz, hInt τ hτnn (ι₂ zz)]
    intro j
    have h := intertwine_pow (ι.comp ι₂) (T τ) (SZ τ) hκint j z
    simpa only [ContinuousLinearMap.comp_apply] using h
  have hDpow : ∀ (j : ℕ), (SY τ ^ j) (D z) = D ((SZ τ ^ j) z) :=
    fun j => intertwine_pow D (SY τ) (SZ τ) (fun zz => (hDint τ hτnn zz).symm) j z
  have hιDpow : ∀ (j : ℕ), (T τ ^ j) (ι (D z)) = ι ((SY τ ^ j) (D z)) :=
    fun j => intertwine_pow ι (T τ) (SY τ) (hInt τ hτnn) j (D z)
  -- operator-power norm bounds
  have hFpow : ∀ (k : ℕ) (x : E), ‖(F τ ^ k) x‖ ≤ Real.exp (a * τ) ^ k * ‖x‖ :=
    pow_apply_norm_le (F τ) (Real.exp (a * τ)) (Real.exp_nonneg _)
      (fun x => le_trans ((F τ).le_opNorm x)
        (mul_le_mul_of_nonneg_right (hFbound τ hτnn) (norm_nonneg _)))
  have hSYpow : ∀ (k : ℕ) (x : Y), ‖(SY τ ^ k) x‖ ≤ Real.exp (ω * τ) ^ k * ‖x‖ :=
    pow_apply_norm_le (SY τ) (Real.exp (ω * τ)) (Real.exp_nonneg _)
      (fun x => le_trans ((SY τ).le_opNorm x)
        (mul_le_mul_of_nonneg_right (hSYbound τ hτnn) (norm_nonneg _)))
  have hSZpow : ∀ (k : ℕ) (x : Z), ‖(SZ τ ^ k) x‖ ≤ Real.exp (ωZ * τ) ^ k * ‖x‖ :=
    pow_apply_norm_le (SZ τ) (Real.exp (ωZ * τ)) (Real.exp_nonneg _)
      (fun x => le_trans ((SZ τ).le_opNorm x)
        (mul_le_mul_of_nonneg_right (hSZbound τ hτnn) (norm_nonneg _)))
  -- time bookkeeping
  have hkτ_le : ∀ k : ℕ, k ≤ n → (k : ℝ) * τ ≤ t := by
    intro k hk
    calc (k : ℝ) * τ ≤ (n : ℝ) * τ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hτnn
      _ = t := hnτ
  have hFexp : ∀ k : ℕ, k ≤ n → Real.exp (a * τ) ^ k ≤ Real.exp (M * t) := by
    intro k hk
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    calc (k : ℝ) * (a * τ) = a * ((k : ℝ) * τ) := by ring
      _ ≤ M * ((k : ℝ) * τ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (Nat.cast_nonneg _) hτnn)
      _ ≤ M * t := mul_le_mul_of_nonneg_left (hkτ_le k hk) hM0
  have hSYexp : ∀ k : ℕ, k ≤ n → Real.exp (ω * τ) ^ k ≤ Real.exp (ω * t) := by
    intro k hk
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    calc (k : ℝ) * (ω * τ) = ω * ((k : ℝ) * τ) := by ring
      _ ≤ ω * t := mul_le_mul_of_nonneg_left (hkτ_le k hk) hω
  have hSZexp : ∀ k : ℕ, k ≤ n → Real.exp (ωZ * τ) ^ k ≤ Real.exp (ωZ * t) := by
    intro k hk
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    calc (k : ℝ) * (ωZ * τ) = ωZ * ((k : ℝ) * τ) := by ring
      _ ≤ ωZ * t := mul_le_mul_of_nonneg_left (hkτ_le k hk) hωZ
  -- the per-term uniform bound
  set b : ℝ :=
      Real.exp (M * t) * C₂ * Real.exp (ωZ * t) * ‖z‖ * τ ^ (m + 2)
      + Cdef * Real.exp (M * t) * Real.exp (ω * t) * ‖D z‖ * (n : ℝ) * τ ^ (2 * m + 2)
    with hbdef
  have hterm_bound : ∀ j ∈ Finset.range n,
      ‖(F τ ^ (n - 1 - j)) ((F τ - T τ) ((T τ ^ j) (ι (ι₂ z))))
          - τ ^ (m + 1) • T t (ι (D z))‖ ≤ b := by
    intro j hjmem
    have hj : j < n := Finset.mem_range.mp hjmem
    rw [hκpow j]
    set k : ℕ := n - 1 - j with hkdef
    have hk_le : k ≤ n := by omega
    have hkj : k + (j + 1) = n := by omega
    set zj : Z := (SZ τ ^ j) z with hzjdef
    set yj : Y := (SY τ ^ (j + 1)) (D z) with hyjdef
    set Rj : E := (F τ - T τ) (ι (ι₂ zj)) - τ ^ (m + 1) • T τ (ι (D zj)) with hRjdef
    -- principal term identities
    have hDzj : D zj = (SY τ ^ j) (D z) := by rw [hzjdef, hDpow j]
    have hTιDzj : T τ (ι (D zj)) = ι yj := by
      rw [hyjdef, hDzj, ← hιDpow j, ← ContinuousLinearMap.mul_apply, ← pow_succ']
      exact hιDpow (j + 1)
    have hdecomp : (F τ - T τ) (ι (ι₂ zj)) = τ ^ (m + 1) • (ι yj) + Rj := by
      rw [hRjdef, hTιDzj]; abel
    have hTtιDz : T t (ι (D z)) = (T τ ^ k) (ι yj) := by
      rw [← hEnd, ← hkj, pow_add, ContinuousLinearMap.mul_apply, hyjdef, hιDpow (j + 1)]
    -- residual estimate
    have hzj_norm : ‖zj‖ ≤ Real.exp (ωZ * t) * ‖z‖ := by
      rw [hzjdef]
      exact le_trans (hSZpow j z)
        (mul_le_mul_of_nonneg_right (hSZexp j (by omega)) (norm_nonneg _))
    have hRj_norm : ‖Rj‖ ≤ C₂ * τ ^ (m + 2) * ‖zj‖ := by
      rw [hRjdef]; exact hasymp τ hτpos zj
    have hbound1 : ‖(F τ ^ k) Rj‖
        ≤ Real.exp (M * t) * C₂ * Real.exp (ωZ * t) * ‖z‖ * τ ^ (m + 2) := by
      calc ‖(F τ ^ k) Rj‖ ≤ Real.exp (a * τ) ^ k * ‖Rj‖ := hFpow k Rj
        _ ≤ Real.exp (M * t) * ‖Rj‖ :=
            mul_le_mul_of_nonneg_right (hFexp k hk_le) (norm_nonneg _)
        _ ≤ Real.exp (M * t) * (C₂ * τ ^ (m + 2) * (Real.exp (ωZ * t) * ‖z‖)) := by
            apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
            exact le_trans hRj_norm
              (mul_le_mul_of_nonneg_left hzj_norm
                (mul_nonneg hC₂ (pow_nonneg hτnn _)))
        _ = Real.exp (M * t) * C₂ * Real.exp (ωZ * t) * ‖z‖ * τ ^ (m + 2) := by ring
    -- comparison estimate via the already-proven galkinRemizov_rate
    have hyj_norm : ‖yj‖ ≤ Real.exp (ω * t) * ‖D z‖ := by
      rw [hyjdef]
      exact le_trans (hSYpow (j + 1) (D z))
        (mul_le_mul_of_nonneg_right (hSYexp (j + 1) (by omega)) (norm_nonneg _))
    have hcomp : ‖(F τ ^ k) (ι yj) - (T τ ^ k) (ι yj)‖
        ≤ Cdef * Real.exp (M * t) * Real.exp (ω * t) * ‖D z‖ * (n : ℝ) * τ ^ (m + 1) := by
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · rw [hk0]
        simp only [pow_zero, ContinuousLinearMap.one_apply, sub_self, norm_zero]
        exact mul_nonneg (mul_nonneg hBnn (Nat.cast_nonneg _)) (pow_nonneg hτnn _)
      · have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
        have hkm : (k : ℝ) ^ m ≠ 0 := pow_ne_zero m (ne_of_gt hkR)
        have hdivk : (k : ℝ) * τ / (k : ℝ) = τ := by field_simp
        have hrate := galkinRemizov_rate ι T F SY a ω Cdef m ha hω hCdef hm hT0 hTmul
          hFbound hSYbound hInt hdef k hkpos ((k : ℝ) * τ) (mul_pos hkR hτpos) yj
        rw [hdivk, ← hTpowgen k] at hrate
        have hkpow : ((k : ℝ) * τ) ^ (m + 1) / (k : ℝ) ^ m = (k : ℝ) * τ ^ (m + 1) := by
          rw [pow_succ, mul_pow]; field_simp; ring
        calc ‖(F τ ^ k) (ι yj) - (T τ ^ k) (ι yj)‖
            ≤ Cdef * Real.exp (M * ((k : ℝ) * τ)) * (((k : ℝ) * τ) ^ (m + 1) / (k : ℝ) ^ m)
                * ‖yj‖ := hrate
          _ = Cdef * Real.exp (M * ((k : ℝ) * τ)) * ((k : ℝ) * τ ^ (m + 1)) * ‖yj‖ := by
              rw [hkpow]
          _ ≤ Cdef * Real.exp (M * t) * ((n : ℝ) * τ ^ (m + 1)) * (Real.exp (ω * t) * ‖D z‖) := by
              have e1 : Real.exp (M * ((k : ℝ) * τ)) ≤ Real.exp (M * t) :=
                Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hkτ_le k hk_le) hM0)
              have e2 : (k : ℝ) * τ ^ (m + 1) ≤ (n : ℝ) * τ ^ (m + 1) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hk_le) (pow_nonneg hτnn _)
              have t1 : Cdef * Real.exp (M * ((k : ℝ) * τ)) ≤ Cdef * Real.exp (M * t) :=
                mul_le_mul_of_nonneg_left e1 hCdef
              have t2 : Cdef * Real.exp (M * ((k : ℝ) * τ)) * ((k : ℝ) * τ ^ (m + 1))
                  ≤ Cdef * Real.exp (M * t) * ((n : ℝ) * τ ^ (m + 1)) :=
                mul_le_mul t1 e2 (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hτnn _))
                  (mul_nonneg hCdef (Real.exp_nonneg _))
              exact mul_le_mul t2 hyj_norm (norm_nonneg _)
                (mul_nonneg (mul_nonneg hCdef (Real.exp_nonneg _))
                  (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hτnn _)))
          _ = Cdef * Real.exp (M * t) * Real.exp (ω * t) * ‖D z‖ * (n : ℝ) * τ ^ (m + 1) := by ring
    have hbound2 : τ ^ (m + 1) * ‖(F τ ^ k) (ι yj) - (T τ ^ k) (ι yj)‖
        ≤ Cdef * Real.exp (M * t) * Real.exp (ω * t) * ‖D z‖ * (n : ℝ) * τ ^ (2 * m + 2) := by
      calc τ ^ (m + 1) * ‖(F τ ^ k) (ι yj) - (T τ ^ k) (ι yj)‖
          ≤ τ ^ (m + 1)
              * (Cdef * Real.exp (M * t) * Real.exp (ω * t) * ‖D z‖ * (n : ℝ) * τ ^ (m + 1)) :=
            mul_le_mul_of_nonneg_left hcomp (pow_nonneg hτnn _)
        _ = Cdef * Real.exp (M * t) * Real.exp (ω * t) * ‖D z‖ * (n : ℝ) * τ ^ (2 * m + 2) := by
            ring
    -- assemble the j-th summand
    rw [hdecomp, map_add, map_smul, hTtιDz]
    have hrearrange :
        τ ^ (m + 1) • (F τ ^ k) (ι yj) + (F τ ^ k) Rj - τ ^ (m + 1) • (T τ ^ k) (ι yj)
          = τ ^ (m + 1) • ((F τ ^ k) (ι yj) - (T τ ^ k) (ι yj)) + (F τ ^ k) Rj := by
      rw [smul_sub]; abel
    rw [hrearrange]
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hτnn _)]
    calc τ ^ (m + 1) * ‖(F τ ^ k) (ι yj) - (T τ ^ k) (ι yj)‖ + ‖(F τ ^ k) Rj‖
        ≤ (Cdef * Real.exp (M * t) * Real.exp (ω * t) * ‖D z‖ * (n : ℝ) * τ ^ (2 * m + 2))
            + (Real.exp (M * t) * C₂ * Real.exp (ωZ * t) * ‖z‖ * τ ^ (m + 2)) :=
          add_le_add hbound2 hbound1
      _ = b := by rw [hbdef]; ring
  -- telescope into the exact principal term plus controlled error
  have htel : ((F τ) ^ n) (ι (ι₂ z)) - T t (ι (ι₂ z))
      = ∑ j ∈ Finset.range n,
          (F τ ^ (n - 1 - j)) ((F τ - T τ) ((T τ ^ j) (ι (ι₂ z)))) := by
    rw [← hEnd]; exact telescope_apply (F τ) (T τ) n (ι (ι₂ z))
  have hlead : (∑ _j ∈ Finset.range n, (τ ^ (m + 1) • T t (ι (D z))))
      = ((n : ℝ) * τ ^ (m + 1)) • T t (ι (D z)) := by
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hpow : (n : ℝ) * τ ^ (m + 1) = t ^ (m + 1) / (n : ℝ) ^ m := by
    rw [hτdef, div_pow]; field_simp; ring
  have hmaindiff :
      (((F τ) ^ n) (ι (ι₂ z)) - T t (ι (ι₂ z))) - (t ^ (m + 1) / (n : ℝ) ^ m) • T t (ι (D z))
        = ∑ j ∈ Finset.range n,
            ((F τ ^ (n - 1 - j)) ((F τ - T τ) ((T τ ^ j) (ι (ι₂ z))))
              - τ ^ (m + 1) • T t (ι (D z))) := by
    rw [Finset.sum_sub_distrib, ← htel, hlead, hpow]
  have hsum_le : ‖∑ j ∈ Finset.range n,
        ((F τ ^ (n - 1 - j)) ((F τ - T τ) ((T τ ^ j) (ι (ι₂ z))))
          - τ ^ (m + 1) • T t (ι (D z)))‖ ≤ (n : ℝ) * b := by
    calc ‖∑ j ∈ Finset.range n,
            ((F τ ^ (n - 1 - j)) ((F τ - T τ) ((T τ ^ j) (ι (ι₂ z))))
              - τ ^ (m + 1) • T t (ι (D z)))‖
        ≤ ∑ j ∈ Finset.range n,
            ‖(F τ ^ (n - 1 - j)) ((F τ - T τ) ((T τ ^ j) (ι (ι₂ z))))
              - τ ^ (m + 1) • T t (ι (D z))‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range n, b := Finset.sum_le_sum hterm_bound
      _ = (n : ℝ) * b := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hABS :
      ‖(((F τ) ^ n) (ι (ι₂ z)) - T t (ι (ι₂ z)))
          - (t ^ (m + 1) / (n : ℝ) ^ m) • T t (ι (D z))‖ ≤ (n : ℝ) * b := by
    rw [hmaindiff]; exact hsum_le
  -- rescale and relax `1/nᵐ ≤ 1/n`
  generalize hEng : (((F τ) ^ n) (ι (ι₂ z)) - T t (ι (ι₂ z))) = En at hABS ⊢
  have hc_nn : (0 : ℝ) ≤ (n : ℝ) ^ m / t ^ (m + 1) :=
    div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (le_of_lt htpos)
  have hcd : ((n : ℝ) ^ m / t ^ (m + 1)) * (t ^ (m + 1) / (n : ℝ) ^ m) = 1 := by
    have h1 : (n : ℝ) ^ m ≠ 0 := pow_ne_zero _ hn0R
    field_simp
  have hsplit :
      ((n : ℝ) ^ m / t ^ (m + 1)) • En - T t (ι (D z))
        = ((n : ℝ) ^ m / t ^ (m + 1)) • (En - (t ^ (m + 1) / (n : ℝ) ^ m) • T t (ι (D z))) := by
    rw [smul_sub, smul_smul, hcd, one_smul]
  rw [hsplit, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc_nn]
  refine le_trans (mul_le_mul_of_nonneg_left hABS hc_nn) ?_
  -- final algebra, kept symbolic in τ via `t = n·τ`
  have ht_eq : t ^ (m + 1) = (n : ℝ) ^ (m + 1) * τ ^ (m + 1) := by
    rw [← hnτ, mul_pow]
  have hnm1 : (n : ℝ) ^ (m + 1) ≠ 0 := pow_ne_zero _ hn0R
  have hτm1 : τ ^ (m + 1) ≠ 0 := pow_ne_zero _ hτne
  have hLHS_eq : ((n : ℝ) ^ m / t ^ (m + 1)) * ((n : ℝ) * b)
      = (Real.exp (M * t) * C₂ * Real.exp (ωZ * t) * ‖z‖) * τ
        + (Cdef * Real.exp (M * t) * Real.exp (ω * t) * ‖D z‖) * (n : ℝ) * τ ^ (m + 1) := by
    rw [hbdef, ht_eq]
    field_simp
    ring
  have hRHS_eq :
      (Real.exp (M * t)
          * (C₂ * Real.exp (ωZ * t) * ‖z‖ * t
             + Cdef * Real.exp (ω * t) * ‖D z‖ * t ^ (m + 1))) / (n : ℝ)
        = (Real.exp (M * t) * C₂ * Real.exp (ωZ * t) * ‖z‖) * τ
          + (Cdef * Real.exp (M * t) * Real.exp (ω * t) * ‖D z‖) * (n : ℝ) ^ m * τ ^ (m + 1) := by
    rw [ht_eq, ← hnτ]
    field_simp
    ring
  rw [hLHS_eq, hRHS_eq]
  have hnlem : (n : ℝ) ≤ (n : ℝ) ^ m := by
    calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (n : ℝ) ^ m := pow_le_pow_right₀ (by exact_mod_cast hn) hm
  have hBτ : (0 : ℝ) ≤ (Cdef * Real.exp (M * t) * Real.exp (ω * t) * ‖D z‖) * τ ^ (m + 1) :=
    mul_nonneg hBnn (pow_nonneg hτnn _)
  have hstep :
      (Cdef * Real.exp (M * t) * Real.exp (ω * t) * ‖D z‖) * (n : ℝ) * τ ^ (m + 1)
        ≤ (Cdef * Real.exp (M * t) * Real.exp (ω * t) * ‖D z‖) * (n : ℝ) ^ m * τ ^ (m + 1) := by
    have h := mul_le_mul_of_nonneg_right hnlem hBτ
    calc (Cdef * Real.exp (M * t) * Real.exp (ω * t) * ‖D z‖) * (n : ℝ) * τ ^ (m + 1)
        = (n : ℝ) * ((Cdef * Real.exp (M * t) * Real.exp (ω * t) * ‖D z‖) * τ ^ (m + 1)) := by
          ring
      _ ≤ (n : ℝ) ^ m * ((Cdef * Real.exp (M * t) * Real.exp (ω * t) * ‖D z‖) * τ ^ (m + 1)) := h
      _ = (Cdef * Real.exp (M * t) * Real.exp (ω * t) * ‖D z‖) * (n : ℝ) ^ m * τ ^ (m + 1) := by
          ring
  linarith [hstep]

/-- **General three-scale Voronovskaya–Galkin–Remizov saturation (exact limit).**
The rescaled error converges EXACTLY to the principal operator `T t (ι (D z))`
(with the explicit `O(1/n)` rate of `galkinRemizov_saturation_rate`). -/
theorem galkinRemizov_voronovskaya_saturation
    (ι : Y →L[ℝ] E) (ι₂ : Z →L[ℝ] Y)
    (T F : ℝ → (E →L[ℝ] E)) (SY : ℝ → (Y →L[ℝ] Y)) (SZ : ℝ → (Z →L[ℝ] Z))
    (D : Z →L[ℝ] Y)
    (a ω ωZ Cdef C₂ : ℝ) (m : ℕ)
    (ha : 0 ≤ a) (hω : 0 ≤ ω) (hωZ : 0 ≤ ωZ) (hCdef : 0 ≤ Cdef) (hC₂ : 0 ≤ C₂)
    (hm : 1 ≤ m)
    (hT0 : T 0 = 1)
    (hTmul : ∀ s r : ℝ, 0 ≤ s → 0 ≤ r → T (s + r) = T s * T r)
    (hFbound : ∀ τ : ℝ, 0 ≤ τ → ‖F τ‖ ≤ Real.exp (a * τ))
    (hSYbound : ∀ τ : ℝ, 0 ≤ τ → ‖SY τ‖ ≤ Real.exp (ω * τ))
    (hSZbound : ∀ τ : ℝ, 0 ≤ τ → ‖SZ τ‖ ≤ Real.exp (ωZ * τ))
    (hInt : ∀ τ : ℝ, 0 ≤ τ → ∀ y : Y, ι (SY τ y) = T τ (ι y))
    (hInt2 : ∀ τ : ℝ, 0 ≤ τ → ∀ z : Z, ι₂ (SZ τ z) = SY τ (ι₂ z))
    (hDint : ∀ τ : ℝ, 0 ≤ τ → ∀ z : Z, SY τ (D z) = D (SZ τ z))
    (hdef : ∀ τ : ℝ, 0 < τ → ∀ y : Y, ‖F τ (ι y) - T τ (ι y)‖ ≤ Cdef * τ ^ (m + 1) * ‖y‖)
    (hasymp : ∀ τ : ℝ, 0 < τ → ∀ z : Z,
        ‖(F τ - T τ) (ι (ι₂ z)) - τ ^ (m + 1) • T τ (ι (D z))‖ ≤ C₂ * τ ^ (m + 2) * ‖z‖)
    (t : ℝ) (ht : 0 < t) (z : Z) :
    Filter.Tendsto
        (fun n : ℕ => ((n : ℝ) ^ m / t ^ (m + 1))
          • (((F (t / (n : ℝ))) ^ n) (ι (ι₂ z)) - T t (ι (ι₂ z))))
        Filter.atTop (nhds (T t (ι (D z)))) := by
  set K : ℝ := Real.exp (max a ω * t)
      * (C₂ * Real.exp (ωZ * t) * ‖z‖ * t
         + Cdef * Real.exp (ω * t) * ‖D z‖ * t ^ (m + 1)) with hKdef
  have g0 : Filter.Tendsto (fun n : ℕ => K / (n : ℝ)) Filter.atTop (nhds 0) := by
    have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul K
    simpa only [mul_one_div, mul_zero] using h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall (fun n => norm_nonneg _)) ?_ g0
  refine Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩
  exact galkinRemizov_saturation_rate ι ι₂ T F SY SZ D a ω ωZ Cdef C₂ m
    ha hω hωZ hCdef hC₂ hm hT0 hTmul hFbound hSYbound hSZbound hInt hInt2 hDint hdef hasymp
    t ht z n hn

/-- **General three-scale saturation lower bound (impossibility of faster rate).**
If the principal term `T t (ι (D z))` is nonzero, the error is bounded BELOW by
`(‖T t (ι (D z))‖/2) · t^{m+1}/n^m` for all large `n`: convergence is genuinely no
faster than `O(n⁻ᵐ)`. -/
theorem galkinRemizov_general_lower_bound
    (ι : Y →L[ℝ] E) (ι₂ : Z →L[ℝ] Y)
    (T F : ℝ → (E →L[ℝ] E)) (SY : ℝ → (Y →L[ℝ] Y)) (SZ : ℝ → (Z →L[ℝ] Z))
    (D : Z →L[ℝ] Y)
    (a ω ωZ Cdef C₂ : ℝ) (m : ℕ)
    (ha : 0 ≤ a) (hω : 0 ≤ ω) (hωZ : 0 ≤ ωZ) (hCdef : 0 ≤ Cdef) (hC₂ : 0 ≤ C₂)
    (hm : 1 ≤ m)
    (hT0 : T 0 = 1)
    (hTmul : ∀ s r : ℝ, 0 ≤ s → 0 ≤ r → T (s + r) = T s * T r)
    (hFbound : ∀ τ : ℝ, 0 ≤ τ → ‖F τ‖ ≤ Real.exp (a * τ))
    (hSYbound : ∀ τ : ℝ, 0 ≤ τ → ‖SY τ‖ ≤ Real.exp (ω * τ))
    (hSZbound : ∀ τ : ℝ, 0 ≤ τ → ‖SZ τ‖ ≤ Real.exp (ωZ * τ))
    (hInt : ∀ τ : ℝ, 0 ≤ τ → ∀ y : Y, ι (SY τ y) = T τ (ι y))
    (hInt2 : ∀ τ : ℝ, 0 ≤ τ → ∀ z : Z, ι₂ (SZ τ z) = SY τ (ι₂ z))
    (hDint : ∀ τ : ℝ, 0 ≤ τ → ∀ z : Z, SY τ (D z) = D (SZ τ z))
    (hdef : ∀ τ : ℝ, 0 < τ → ∀ y : Y, ‖F τ (ι y) - T τ (ι y)‖ ≤ Cdef * τ ^ (m + 1) * ‖y‖)
    (hasymp : ∀ τ : ℝ, 0 < τ → ∀ z : Z,
        ‖(F τ - T τ) (ι (ι₂ z)) - τ ^ (m + 1) • T τ (ι (D z))‖ ≤ C₂ * τ ^ (m + 2) * ‖z‖)
    (t : ℝ) (ht : 0 < t) (z : Z) (hne : T t (ι (D z)) ≠ 0) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (‖T t (ι (D z))‖ / 2) * (t ^ (m + 1) / (n : ℝ) ^ m)
        ≤ ‖((F (t / (n : ℝ))) ^ n) (ι (ι₂ z)) - T t (ι (ι₂ z))‖ := by
  set K : ℝ := Real.exp (max a ω * t)
      * (C₂ * Real.exp (ωZ * t) * ‖z‖ * t
         + Cdef * Real.exp (ω * t) * ‖D z‖ * t ^ (m + 1)) with hKdef
  have hLpos : 0 < ‖T t (ι (D z))‖ := norm_pos_iff.mpr hne
  have g0 : Filter.Tendsto (fun n : ℕ => K / (n : ℝ)) Filter.atTop (nhds 0) := by
    have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul K
    simpa only [mul_one_div, mul_zero] using h
  have hev1 : ∀ᶠ n : ℕ in Filter.atTop, K / (n : ℝ) ≤ ‖T t (ι (D z))‖ / 2 :=
    g0.eventually_le_const (half_pos hLpos)
  filter_upwards [hev1, Filter.eventually_ge_atTop 1] with n hn1 hn
  have hmaster := galkinRemizov_saturation_rate ι ι₂ T F SY SZ D a ω ωZ Cdef C₂ m
    ha hω hωZ hCdef hC₂ hm hT0 hTmul hFbound hSYbound hSZbound hInt hInt2 hDint hdef hasymp
    t ht z n hn
  rw [← hKdef] at hmaster
  have hc_pos : (0 : ℝ) < (n : ℝ) ^ m / t ^ (m + 1) :=
    div_pos (pow_pos (by exact_mod_cast hn) m) (pow_pos ht _)
  have hrev : ‖T t (ι (D z))‖
        - ‖((n : ℝ) ^ m / t ^ (m + 1))
            • (((F (t / (n : ℝ))) ^ n) (ι (ι₂ z)) - T t (ι (ι₂ z)))‖
      ≤ ‖((n : ℝ) ^ m / t ^ (m + 1))
            • (((F (t / (n : ℝ))) ^ n) (ι (ι₂ z)) - T t (ι (ι₂ z))) - T t (ι (D z))‖ := by
    have h := norm_sub_norm_le (T t (ι (D z)))
      (((n : ℝ) ^ m / t ^ (m + 1)) • (((F (t / (n : ℝ))) ^ n) (ι (ι₂ z)) - T t (ι (ι₂ z))))
    rwa [norm_sub_rev] at h
  have hge : ‖T t (ι (D z))‖ / 2
      ≤ ‖((n : ℝ) ^ m / t ^ (m + 1))
          • (((F (t / (n : ℝ))) ^ n) (ι (ι₂ z)) - T t (ι (ι₂ z)))‖ := by
    have hchain := le_trans hrev (le_trans hmaster hn1)
    linarith [hchain]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos] at hge
  have hfac : (0 : ℝ) < t ^ (m + 1) / (n : ℝ) ^ m :=
    div_pos (pow_pos ht _) (pow_pos (by exact_mod_cast hn) m)
  calc (‖T t (ι (D z))‖ / 2) * (t ^ (m + 1) / (n : ℝ) ^ m)
      ≤ (((n : ℝ) ^ m / t ^ (m + 1))
          * ‖((F (t / (n : ℝ))) ^ n) (ι (ι₂ z)) - T t (ι (ι₂ z))‖)
          * (t ^ (m + 1) / (n : ℝ) ^ m) := mul_le_mul_of_nonneg_right hge (le_of_lt hfac)
    _ = ‖((F (t / (n : ℝ))) ^ n) (ι (ι₂ z)) - T t (ι (ι₂ z))‖ := by
        have h1 : (n : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast Nat.one_le_iff_ne_zero.mp hn)
        have h2 : t ^ (m + 1) ≠ 0 := ne_of_gt (pow_pos ht _)
        field_simp

/-! ### Part 3 — autonomous dyadic existence of the Cauchy semigroup  -/

/-- **Autonomous dyadic Cauchy existence.**
No semigroup is given a priori: only a contraction family `F` (`‖F τ‖ ≤ 1`)
preserving `Y` (`ι (FY τ y) = F τ (ι y)`, `‖FY τ‖ ≤ exp(ωτ)`) with two-step
consistency `‖F(2τ)(ι y) - (F τ F τ)(ι y)‖ ≤ K τ² ‖y‖`.  In a complete `E` the
dyadic sequence `u k = (F (t/2ᵏ))^{2ᵏ} (ι y)` is Cauchy and converges to a limit
`L = U(t) y` with rate `‖u k - L‖ ≤ (K/2) t² exp(ωt) ‖y‖ / 2ᵏ`. -/
theorem dyadic_cauchy_existence [CompleteSpace E]
    (ι : Y →L[ℝ] E) (F : ℝ → (E →L[ℝ] E)) (FY : ℝ → (Y →L[ℝ] Y))
    (ω K : ℝ) (hω : 0 ≤ ω) (hK : 0 ≤ K)
    (hFcontr : ∀ τ : ℝ, 0 ≤ τ → ‖F τ‖ ≤ 1)
    (hFYbound : ∀ τ : ℝ, 0 ≤ τ → ‖FY τ‖ ≤ Real.exp (ω * τ))
    (hIntF : ∀ τ : ℝ, 0 ≤ τ → ∀ y : Y, ι (FY τ y) = F τ (ι y))
    (hcons : ∀ τ : ℝ, 0 ≤ τ → ∀ y : Y, ‖F (2 * τ) (ι y) - (F τ * F τ) (ι y)‖ ≤ K * τ ^ 2 * ‖y‖)
    (t : ℝ) (ht : 0 < t) (y : Y) :
    ∃ L : E,
      Filter.Tendsto (fun k : ℕ => ((F (t / 2 ^ k)) ^ (2 ^ k)) (ι y)) Filter.atTop (nhds L)
      ∧ ∀ k : ℕ, ‖((F (t / 2 ^ k)) ^ (2 ^ k)) (ι y) - L‖
          ≤ (K / 2) * t ^ 2 * Real.exp (ω * t) * ‖y‖ / 2 ^ k := by
  set u : ℕ → E := fun k => ((F (t / 2 ^ k)) ^ (2 ^ k)) (ι y) with hudef
  set C0 : ℝ := (K / 4) * t ^ 2 * Real.exp (ω * t) * ‖y‖ with hC0def
  have hC0nn : 0 ≤ C0 := by
    rw [hC0def]
    have : (0:ℝ) ≤ K / 4 := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg this (by positivity)) (Real.exp_nonneg _))
      (norm_nonneg _)
  -- the key per-step geometric bound
  have hstep : ∀ k : ℕ, dist (u k) (u (k + 1)) ≤ C0 * (1 / 2) ^ k := by
    intro k
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    set τk : ℝ := t / 2 ^ k with hτk
    have hτknn : 0 ≤ τk := by rw [hτk]; positivity
    have hτk2nn : 0 ≤ τk / 2 := by positivity
    -- P = (F (τk/2))^2 , Q = F τk ; u(k+1) = P^(2^k)(ιy), u k = Q^(2^k)(ιy)
    set P : E →L[ℝ] E := (F (τk / 2)) ^ 2 with hP
    set Q : E →L[ℝ] E := F τk with hQ
    have huk : u k = (Q ^ (2 ^ k)) (ι y) := by simp only [hudef, hQ, hτk]
    have hukk : u (k + 1) = (P ^ (2 ^ k)) (ι y) := by
      have harg : t / 2 ^ (k + 1) = τk / 2 := by rw [hτk, pow_succ]; field_simp
      have hexp : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
      simp only [hudef]
      rw [harg, hexp, pow_mul, ← hP]
    -- contraction of P
    have hPcontr : ∀ x : E, ‖P x‖ ≤ 1 * ‖x‖ := by
      intro x
      rw [hP, one_mul, pow_two, ContinuousLinearMap.mul_apply]
      calc ‖F (τk / 2) (F (τk / 2) x)‖
          ≤ ‖F (τk / 2)‖ * ‖F (τk / 2) x‖ := (F (τk / 2)).le_opNorm _
        _ ≤ 1 * ‖F (τk / 2) x‖ := mul_le_mul_of_nonneg_right (hFcontr _ hτk2nn) (norm_nonneg _)
        _ = ‖F (τk / 2) x‖ := one_mul _
        _ ≤ ‖F (τk / 2)‖ * ‖x‖ := (F (τk / 2)).le_opNorm _
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (hFcontr _ hτk2nn) (norm_nonneg _)
        _ = ‖x‖ := one_mul _
    have hPpow : ∀ (i : ℕ) (x : E), ‖(P ^ i) x‖ ≤ ‖x‖ := by
      intro i x
      have := pow_apply_norm_le P 1 zero_le_one hPcontr i x
      simpa using this
    -- intertwining for Q = F τk
    have hQpow : ∀ (j : ℕ), (Q ^ j) (ι y) = ι ((FY τk ^ j) y) := by
      intro j
      rw [hQ]
      exact intertwine_pow ι (F τk) (FY τk) (hIntF τk hτknn) j y
    have hFYpow : ∀ (j : ℕ) (x : Y), ‖(FY τk ^ j) x‖ ≤ Real.exp (ω * τk) ^ j * ‖x‖ :=
      pow_apply_norm_le (FY τk) (Real.exp (ω * τk)) (Real.exp_nonneg _)
        (fun x => le_trans ((FY τk).le_opNorm x)
          (mul_le_mul_of_nonneg_right (hFYbound τk hτknn) (norm_nonneg _)))
    -- per-term bound
    set bb : ℝ := K * (τk / 2) ^ 2 * (Real.exp (ω * t) * ‖y‖) with hbb
    have hone_le : (1 : ℝ) ≤ Real.exp (ω * τk) := Real.one_le_exp (mul_nonneg hω hτknn)
    have hexpjt : ∀ j : ℕ, j < 2 ^ k → Real.exp (ω * τk) ^ j ≤ Real.exp (ω * t) := by
      intro j hj
      calc Real.exp (ω * τk) ^ j ≤ Real.exp (ω * τk) ^ (2 ^ k) :=
            pow_le_pow_right₀ hone_le (le_of_lt hj)
        _ = Real.exp ((2 ^ k : ℕ) * (ω * τk)) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (ω * t) := by
            congr 1
            rw [hτk]
            push_cast
            field_simp
    have hterm : ∀ j, j < 2 ^ k →
        ‖(P ^ (2 ^ k - 1 - j)) ((P - Q) ((Q ^ j) (ι y)))‖ ≤ bb := by
      intro j hj
      rw [hQpow j]
      set yj : Y := (FY τk ^ j) y with hyj
      -- (P - Q)(ι yj) : two-step consistency
      have hcons' : ‖(P - Q) (ι yj)‖ ≤ K * (τk / 2) ^ 2 * ‖yj‖ := by
        rw [ContinuousLinearMap.sub_apply, norm_sub_rev]
        have h2 : (2 : ℝ) * (τk / 2) = τk := by ring
        have := hcons (τk / 2) hτk2nn yj
        rw [h2] at this
        rw [hP, hQ, pow_two]
        exact this
      have hyjb : ‖yj‖ ≤ Real.exp (ω * t) * ‖y‖ := by
        rw [hyj]
        exact le_trans (hFYpow j y) (mul_le_mul_of_nonneg_right (hexpjt j hj) (norm_nonneg _))
      calc ‖(P ^ (2 ^ k - 1 - j)) ((P - Q) (ι yj))‖
          ≤ ‖(P - Q) (ι yj)‖ := hPpow _ _
        _ ≤ K * (τk / 2) ^ 2 * ‖yj‖ := hcons'
        _ ≤ K * (τk / 2) ^ 2 * (Real.exp (ω * t) * ‖y‖) :=
            mul_le_mul_of_nonneg_left hyjb (by positivity)
        _ = bb := by rw [hbb]
    -- telescope
    have hmain := telescope_norm_bound P Q (2 ^ k) (ι y) bb hterm
    rw [← huk, ← hukk] at hmain
    -- bound dist by the telescoped sum
    rw [dist_eq_norm, norm_sub_rev]
    refine le_trans hmain (le_of_eq ?_)
    -- (2^k) * bb = C0 * (1/2)^k
    rw [hbb, hC0def, hτk, show ((1 : ℝ) / 2) ^ k = 1 / 2 ^ k from by rw [div_pow, one_pow]]
    push_cast
    field_simp
    ring
  -- conclude: Cauchy ⇒ convergent, with geometric rate to the limit
  have hcauchy : CauchySeq u := cauchySeq_of_le_geometric (1 / 2) C0 (by norm_num) hstep
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨L, hL, ?_⟩
  intro k
  have hrate := dist_le_of_le_geometric_of_tendsto (1 / 2) C0 (by norm_num) hstep hL k
  rw [dist_eq_norm] at hrate
  -- C0 * (1/2)^k / (1 - 1/2) = (K/2) t² exp(ωt) ‖y‖ / 2^k
  refine le_trans hrate (le_of_eq ?_)
  rw [hC0def, show ((1 : ℝ) / 2) ^ k = 1 / 2 ^ k from by rw [div_pow, one_pow]]
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  field_simp
  ring


/-! ### Part 4 — quasi-bounded stability constants and local consistency -/

/-- **Galkin–Remizov rate with quasi-bounded stability constants.** The Chernoff family is
assumed stable in the general form `‖F(τ)ᵏ‖ ≤ M₁ e^{a k τ}`, the semigroup on the smoothness
space in the form `‖SY(τ)ᵏ‖ ≤ M₂ e^{ω k τ}`, with arbitrary `M₁, M₂ ≥ 0` and `a, ω ∈ ℝ`; the
consistency estimate of order `m + 1` is only required for `0 < τ ≤ τ₀`. Then for
`t / n ≤ τ₀`:
`‖F(t/n)ⁿ ι y − T(t) ι y‖ ≤ M₁ M₂ C e^{max(a, ω, 0) t} (t^{m+1}/n^m) ‖y‖`. -/
theorem galkinRemizov_rate_quasi
    (ι : Y →L[ℝ] E) (T F : ℝ → (E →L[ℝ] E)) (SY : ℝ → (Y →L[ℝ] Y))
    (a ω M₁ M₂ Cdef τ₀ : ℝ) (m : ℕ)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hCdef : 0 ≤ Cdef)
    (hT0 : T 0 = 1)
    (hTmul : ∀ s r : ℝ, 0 ≤ s → 0 ≤ r → T (s + r) = T s * T r)
    (hFpow : ∀ τ : ℝ, 0 ≤ τ → τ ≤ τ₀ → ∀ k : ℕ, ‖F τ ^ k‖ ≤ M₁ * Real.exp (a * (k * τ)))
    (hSYpow : ∀ τ : ℝ, 0 ≤ τ → τ ≤ τ₀ → ∀ k : ℕ, ‖SY τ ^ k‖ ≤ M₂ * Real.exp (ω * (k * τ)))
    (hInt : ∀ τ : ℝ, 0 ≤ τ → ∀ y : Y, ι (SY τ y) = T τ (ι y))
    (hdef : ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ y : Y,
      ‖F τ (ι y) - T τ (ι y)‖ ≤ Cdef * τ ^ (m + 1) * ‖y‖)
    (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (ht : 0 < t) (htn : t / (n : ℝ) ≤ τ₀) (y : Y) :
    ‖((F (t / (n : ℝ))) ^ n) (ι y) - T t (ι y)‖
      ≤ M₁ * M₂ * Cdef * Real.exp (max (max a ω) 0 * t) * (t ^ (m + 1) / (n : ℝ) ^ m)
          * ‖y‖ := by
  set τ : ℝ := t / (n : ℝ) with hτdef
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hτpos : 0 < τ := by rw [hτdef]; positivity
  have hτnn : 0 ≤ τ := le_of_lt hτpos
  have hnτ : (n : ℝ) * τ = t := by rw [hτdef]; field_simp
  set M : ℝ := max (max a ω) 0 with hMdef
  have haM : a ≤ M := le_trans (le_max_left a ω) (le_max_left _ _)
  have hωM : ω ≤ M := le_trans (le_max_right a ω) (le_max_left _ _)
  have hM0 : 0 ≤ M := le_max_right _ _
  have hIntPow : ∀ (k : ℕ), (T τ ^ k) (ι y) = ι ((SY τ ^ k) y) :=
    fun k => intertwine_pow ι (T τ) (SY τ) (hInt τ hτnn) k y
  have hTpowgen : ∀ k : ℕ, T τ ^ k = T ((k : ℝ) * τ) := by
    intro k
    induction k with
    | zero => simp [hT0]
    | succ j ih =>
        rw [pow_succ, ih, ← hTmul _ _ (mul_nonneg (Nat.cast_nonneg _) hτnn) hτnn]
        congr 1
        push_cast; ring
  have hEnd : T τ ^ n = T t := by rw [hTpowgen n, hnτ]
  rw [show T t (ι y) = (T τ ^ n) (ι y) by rw [hEnd]]
  set b : ℝ := M₁ * M₂ * Cdef * Real.exp (M * t) * τ ^ (m + 1) * ‖y‖ with hbdef
  have hterm : ∀ j, j < n →
      ‖(F τ ^ (n - 1 - j)) ((F τ - T τ) ((T τ ^ j) (ι y)))‖ ≤ b := by
    intro j hj
    rw [hIntPow j]
    set yj : Y := (SY τ ^ j) y with hyj
    have hyjb : ‖yj‖ ≤ M₂ * Real.exp (ω * (j * τ)) * ‖y‖ :=
      le_trans ((SY τ ^ j).le_opNorm y)
        (mul_le_mul_of_nonneg_right (hSYpow τ hτnn htn j) (norm_nonneg _))
    have hdefj : ‖(F τ - T τ) (ι yj)‖ ≤ Cdef * τ ^ (m + 1) * ‖yj‖ := by
      rw [ContinuousLinearMap.sub_apply]; exact hdef τ hτpos htn yj
    have hexpbound : Real.exp (a * (((n - 1 - j : ℕ) : ℝ) * τ)) * Real.exp (ω * (j * τ))
        ≤ Real.exp (M * t) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hjn : ((n - 1 - j : ℕ) : ℝ) + (j : ℝ) ≤ (n : ℝ) := by
        have h : (n - 1 - j) + j ≤ n := by omega
        exact_mod_cast h
      have h1 : a * (((n - 1 - j : ℕ) : ℝ) * τ) ≤ M * (((n - 1 - j : ℕ) : ℝ) * τ) :=
        mul_le_mul_of_nonneg_right haM (mul_nonneg (Nat.cast_nonneg _) hτnn)
      have h2 : ω * ((j : ℝ) * τ) ≤ M * ((j : ℝ) * τ) :=
        mul_le_mul_of_nonneg_right hωM (mul_nonneg (Nat.cast_nonneg _) hτnn)
      have h3 : M * ((((n - 1 - j : ℕ) : ℝ) + (j : ℝ)) * τ) ≤ M * ((n : ℝ) * τ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hjn hτnn) hM0
      rw [hnτ] at h3
      nlinarith
    calc ‖(F τ ^ (n - 1 - j)) ((F τ - T τ) (ι yj))‖
        ≤ ‖F τ ^ (n - 1 - j)‖ * ‖(F τ - T τ) (ι yj)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M₁ * Real.exp (a * (((n - 1 - j : ℕ) : ℝ) * τ)))
            * (Cdef * τ ^ (m + 1) * (M₂ * Real.exp (ω * (j * τ)) * ‖y‖)) := by
          apply mul_le_mul (hFpow τ hτnn htn _) _ (norm_nonneg _) (by positivity)
          exact le_trans hdefj (mul_le_mul_of_nonneg_left hyjb (by positivity))
      _ = M₁ * M₂ * Cdef * τ ^ (m + 1) * ‖y‖
            * (Real.exp (a * (((n - 1 - j : ℕ) : ℝ) * τ)) * Real.exp (ω * (j * τ))) := by ring
      _ ≤ M₁ * M₂ * Cdef * τ ^ (m + 1) * ‖y‖ * Real.exp (M * t) :=
          mul_le_mul_of_nonneg_left hexpbound (by positivity)
      _ = b := by rw [hbdef]; ring
  have hmain := telescope_norm_bound (F τ) (T τ) n (ι y) b hterm
  refine le_trans hmain (le_of_eq ?_)
  have hpow : (n : ℝ) * τ ^ (m + 1) = t ^ (m + 1) / (n : ℝ) ^ m := by
    rw [hτdef, div_pow]; field_simp; ring
  rw [hbdef,
    show (n : ℝ) * (M₁ * M₂ * Cdef * Real.exp (M * t) * τ ^ (m + 1) * ‖y‖)
        = M₁ * M₂ * Cdef * Real.exp (M * t) * ((n : ℝ) * τ ^ (m + 1)) * ‖y‖ by ring, hpow]

/-! ### Part 5 — Lemma 3 and Theorem 1 of Galkin–Remizov with an explicit generator jet

The smoothness space `Y ↪ E` carries operators `L₀, …, L_m : Y →L[ℝ] E` representing
`I, L, …, L^m` on `Y`. If both the Chernoff family and the semigroup have the same Taylor
polynomial `∑_{j ≤ m} (τ^j / j!) L_j y` up to `O(τ^{m+1} ‖y‖_Y)`, their difference is
`O(τ^{m+1})` on `Y` (Lemma 3), and the Chernoff products converge at the rate
`O(t^{m+1}/n^m)` (Theorem 1). -/

/-- The common Taylor polynomial `∑_{j ≤ m} (τ^j / j!) • L_j y`. -/
noncomputable def jetPoly (Ljet : ℕ → (Y →L[ℝ] E)) (m : ℕ) (τ : ℝ) (y : Y) : E :=
  ∑ j ∈ Finset.range (m + 1), (τ ^ j / (j.factorial : ℝ)) • Ljet j y

/-- **Lemma 3 (Galkin–Remizov).** If `F(τ)` and `T(τ)` share the Taylor polynomial
`∑_{j ≤ m} (τ^j/j!) L_j y` with remainders `≤ C_F τ^{m+1} ‖y‖_Y` and `≤ C_T τ^{m+1} ‖y‖_Y`,
then `‖F(τ) ι y − T(τ) ι y‖ ≤ (C_F + C_T) τ^{m+1} ‖y‖_Y`. -/
theorem galkinRemizov_lemma3
    (ι : Y →L[ℝ] E) (T F : ℝ → (E →L[ℝ] E)) (Ljet : ℕ → (Y →L[ℝ] E)) (m : ℕ)
    (CF CT τ₀ : ℝ)
    (hFjet : ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ y : Y,
      ‖F τ (ι y) - jetPoly Ljet m τ y‖ ≤ CF * τ ^ (m + 1) * ‖y‖)
    (hTjet : ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ y : Y,
      ‖T τ (ι y) - jetPoly Ljet m τ y‖ ≤ CT * τ ^ (m + 1) * ‖y‖)
    (τ : ℝ) (hτ : 0 < τ) (hτ₀ : τ ≤ τ₀) (y : Y) :
    ‖F τ (ι y) - T τ (ι y)‖ ≤ (CF + CT) * τ ^ (m + 1) * ‖y‖ := by
  have h1 := hFjet τ hτ hτ₀ y
  have h2 := hTjet τ hτ hτ₀ y
  calc ‖F τ (ι y) - T τ (ι y)‖
      = ‖(F τ (ι y) - jetPoly Ljet m τ y) - (T τ (ι y) - jetPoly Ljet m τ y)‖ := by
        congr 1; abel
    _ ≤ ‖F τ (ι y) - jetPoly Ljet m τ y‖ + ‖T τ (ι y) - jetPoly Ljet m τ y‖ := norm_sub_le _ _
    _ ≤ CF * τ ^ (m + 1) * ‖y‖ + CT * τ ^ (m + 1) * ‖y‖ := add_le_add h1 h2
    _ = (CF + CT) * τ ^ (m + 1) * ‖y‖ := by ring

/-- Powers of a semigroup with `‖SY(s)‖ ≤ M e^{ωs}`: `‖SY(τ)ᵏ‖ ≤ M e^{ω k τ}`. -/
theorem semigroup_pow_norm_le (SY : ℝ → (Y →L[ℝ] Y)) (MY ω : ℝ)
    (hSY0 : SY 0 = 1) (hSYmul : ∀ s r : ℝ, 0 ≤ s → 0 ≤ r → SY (s + r) = SY s * SY r)
    (hSYbd : ∀ s : ℝ, 0 ≤ s → ‖SY s‖ ≤ MY * Real.exp (ω * s))
    (τ : ℝ) (hτ : 0 ≤ τ) (k : ℕ) : ‖SY τ ^ k‖ ≤ MY * Real.exp (ω * (k * τ)) := by
  have hpow : ∀ k : ℕ, SY τ ^ k = SY ((k : ℝ) * τ) := by
    intro k
    induction k with
    | zero => simp [hSY0]
    | succ j ih =>
        rw [pow_succ, ih, ← hSYmul _ _ (mul_nonneg (Nat.cast_nonneg _) hτ) hτ]
        congr 1
        push_cast; ring
  rw [hpow k]
  exact hSYbd _ (mul_nonneg (Nat.cast_nonneg _) hτ)

/-- **Theorem 1 (Galkin–Remizov), on a smoothness space `Y ↪ E`.** Let `T` be a semigroup on
`E` (`T(s + r) = T(s) T(r)` for `s, r ≥ 0`, `T(0) = I`) whose restriction to `Y` is a semigroup
`SY` with `‖SY(s)‖ ≤ M_Y e^{ωs}`, and let `F` be a Chernoff family with
`‖F(τ)ᵏ‖ ≤ M₁ e^{a k τ}`. If `F` and `T` share the Taylor jet `∑_{j ≤ m} (τ^j/j!) L_j` on `Y`
up to `O(τ^{m+1})` for `0 < τ ≤ τ₀`, then for `t / n ≤ τ₀`
`‖F(t/n)ⁿ ι y − T(t) ι y‖ ≤ M₁ M_Y (C_F + C_T) e^{max(a, ω, 0) t} (t^{m+1}/n^m) ‖y‖_Y`. -/
theorem galkinRemizov_theorem1
    (ι : Y →L[ℝ] E) (T F : ℝ → (E →L[ℝ] E)) (SY : ℝ → (Y →L[ℝ] Y))
    (Ljet : ℕ → (Y →L[ℝ] E)) (a ω M₁ MY CF CT τ₀ : ℝ) (m : ℕ)
    (hM₁ : 0 ≤ M₁) (hMY : 0 ≤ MY) (hCF : 0 ≤ CF) (hCT : 0 ≤ CT)
    (hT0 : T 0 = 1) (hTmul : ∀ s r : ℝ, 0 ≤ s → 0 ≤ r → T (s + r) = T s * T r)
    (hSY0 : SY 0 = 1) (hSYmul : ∀ s r : ℝ, 0 ≤ s → 0 ≤ r → SY (s + r) = SY s * SY r)
    (hSYbd : ∀ s : ℝ, 0 ≤ s → ‖SY s‖ ≤ MY * Real.exp (ω * s))
    (hFpow : ∀ τ : ℝ, 0 ≤ τ → τ ≤ τ₀ → ∀ k : ℕ, ‖F τ ^ k‖ ≤ M₁ * Real.exp (a * (k * τ)))
    (hInt : ∀ τ : ℝ, 0 ≤ τ → ∀ y : Y, ι (SY τ y) = T τ (ι y))
    (hFjet : ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ y : Y,
      ‖F τ (ι y) - jetPoly Ljet m τ y‖ ≤ CF * τ ^ (m + 1) * ‖y‖)
    (hTjet : ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ y : Y,
      ‖T τ (ι y) - jetPoly Ljet m τ y‖ ≤ CT * τ ^ (m + 1) * ‖y‖)
    (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (ht : 0 < t) (htn : t / (n : ℝ) ≤ τ₀) (y : Y) :
    ‖((F (t / (n : ℝ))) ^ n) (ι y) - T t (ι y)‖
      ≤ M₁ * MY * (CF + CT) * Real.exp (max (max a ω) 0 * t) * (t ^ (m + 1) / (n : ℝ) ^ m)
          * ‖y‖ :=
  galkinRemizov_rate_quasi ι T F SY a ω M₁ MY (CF + CT) τ₀ m hM₁ hMY (add_nonneg hCF hCT)
    hT0 hTmul hFpow
    (fun τ hτ _ k => semigroup_pow_norm_le SY MY ω hSY0 hSYmul hSYbd τ hτ k) hInt
    (fun τ hτ hτ₀ y => galkinRemizov_lemma3 ι T F Ljet m CF CT τ₀ hFjet hTjet τ hτ hτ₀ y)
    n hn t ht htn y

/-- **A non-vacuous instance of Theorem 1: the explicit Euler scheme for `e^{−t}`.** On
`E = Y = ℝ` with `T(τ) = e^{−τ}`, `F(τ) = 1 − τ` and the jet `L₀ = 1`, `L₁ = −1` (`m = 1`,
`τ₀ = 1`), Theorem 1 gives `|(1 − t/n)ⁿ − e^{−t}| ≤ (t²/n) |y|` whenever `t ≤ n`. -/
theorem galkinRemizov_theorem1_euler (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (ht : 0 < t)
    (htn : t / (n : ℝ) ≤ 1) (y : ℝ) :
    |(1 - t / n) ^ n * y - Real.exp (-t) * y| ≤ t ^ 2 / n * |y| := by
  set T : ℝ → (ℝ →L[ℝ] ℝ) := fun τ => Real.exp (-τ) • ContinuousLinearMap.id ℝ ℝ with hTdef
  set Ljet : ℕ → (ℝ →L[ℝ] ℝ) := fun j =>
    if j = 0 then ContinuousLinearMap.id ℝ ℝ else (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    with hLdef
  have hjet : ∀ τ y, jetPoly Ljet 1 τ y = (1 - τ) * y := by
    intro τ y
    simp [jetPoly, Finset.sum_range_succ, hLdef]
    ring
  have hTmul : ∀ s r : ℝ, 0 ≤ s → 0 ≤ r → T (s + r) = T s * T r := by
    intro s r _ _
    ext
    simp [hTdef, Real.exp_add]
  have h := galkinRemizov_theorem1 (ContinuousLinearMap.id ℝ ℝ) T
    (fun τ => (1 - τ) • ContinuousLinearMap.id ℝ ℝ) T Ljet 0 0 1 1 0 1 1 1
    zero_le_one zero_le_one le_rfl zero_le_one
    (by ext; simp [hTdef]) hTmul (by ext; simp [hTdef]) hTmul
    (by
      intro s hs
      rw [hTdef]; dsimp only
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), zero_mul, Real.exp_zero,
        one_mul]
      calc Real.exp (-s) * ‖ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 * 1 :=
            mul_le_mul (by rw [Real.exp_le_one_iff]; linarith) ContinuousLinearMap.norm_id_le
              (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1)
    (by
      intro τ hτ hτ1 k
      rw [zero_mul, Real.exp_zero, one_mul, smul_pow, norm_smul, norm_pow, Real.norm_eq_abs,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - τ)]
      have h1 : ‖(ContinuousLinearMap.id ℝ ℝ) ^ k‖ ≤ 1 := by
        rw [show ContinuousLinearMap.id ℝ ℝ = (1 : ℝ →L[ℝ] ℝ) from rfl, one_pow]
        exact ContinuousLinearMap.norm_id_le
      calc (1 - τ) ^ k * ‖(ContinuousLinearMap.id ℝ ℝ) ^ k‖ ≤ 1 * 1 :=
            mul_le_mul (pow_le_one₀ (by linarith) (by linarith)) h1 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1)
    (fun τ _ y => rfl)
    (by
      intro τ hτ _ y
      rw [hjet]
      simp)
    (by
      intro τ hτ hτ1 y
      rw [hjet]
      simp only [hTdef, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, Real.norm_eq_abs]
      have hb := Real.abs_exp_sub_one_sub_id_le (x := -τ) (by rw [abs_neg, abs_of_pos hτ]; exact hτ1)
      calc |Real.exp (-τ) * y - (1 - τ) * y| = |Real.exp (-τ) - 1 - -τ| * |y| := by
            rw [← abs_mul]; congr 1; ring
        _ ≤ (-τ) ^ 2 * |y| := mul_le_mul_of_nonneg_right hb (abs_nonneg _)
        _ = 1 * τ ^ (1 + 1) * |y| := by ring)
    n hn t ht htn y
  have hpow : ((1 - t / n) • ContinuousLinearMap.id ℝ ℝ) ^ n
      = (1 - t / n) ^ n • (1 : ℝ →L[ℝ] ℝ) := by
    rw [smul_pow, show ContinuousLinearMap.id ℝ ℝ = (1 : ℝ →L[ℝ] ℝ) from rfl, one_pow]
  simp only [hTdef, hpow, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, Real.norm_eq_abs] at h
  simpa using h


/-! ### Part 6 — inversion-free Richardson–Romberg acceleration on a Banach space -/

section Romberg
open Finset

/-- **Two-point Richardson extrapolation on an arbitrary normed space.** If
`‖U n − L − n^{-m} • v‖ ≤ C / n^{m+1}` (a Voronovskaya–Galkin–Remizov expansion, `m ≥ 1`),
then `R(n) = (2^m/(2^m−1)) • U(2n) − (1/(2^m−1)) • U n` cancels the principal term:
`‖R(n) − L‖ ≤ (3C / (2(2^m−1))) / n^{m+1}`. -/
theorem banach_richardson_order_upgrade (U : ℕ → E) (L v : E) (C : ℝ) (m : ℕ) (hm : 1 ≤ m)
    (hU : ∀ n : ℕ, 1 ≤ n → ‖U n - L - ((n : ℝ) ^ m)⁻¹ • v‖ ≤ C / (n : ℝ) ^ (m + 1))
    (n : ℕ) (hn : 1 ≤ n) :
    ‖((2 : ℝ) ^ m / ((2 : ℝ) ^ m - 1)) • U (2 * n) - (1 / ((2 : ℝ) ^ m - 1)) • U n - L‖
      ≤ 3 * C / (2 * ((2 : ℝ) ^ m - 1)) / (n : ℝ) ^ (m + 1) := by
  have h2m : (2 : ℝ) ≤ 2 ^ m := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
  have hD : (0 : ℝ) < 2 ^ m - 1 := by linarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h2n := hU (2 * n) (by omega)
  have h1 := hU n hn
  push_cast at h2n
  have hc1 : (2 : ℝ) ^ m / (2 ^ m - 1) - 1 / (2 ^ m - 1) = 1 := by
    rw [div_sub_div_same, div_self hD.ne']
  have hc2 : (2 : ℝ) ^ m / (2 ^ m - 1) * ((2 * (n : ℝ)) ^ m)⁻¹
      - 1 / (2 ^ m - 1) * ((n : ℝ) ^ m)⁻¹ = 0 := by
    rw [mul_pow]
    have : (2 : ℝ) ^ m ≠ 0 := by positivity
    have : (n : ℝ) ^ m ≠ 0 := by positivity
    field_simp
    ring
  have hid : ((2 : ℝ) ^ m / ((2 : ℝ) ^ m - 1)) • U (2 * n) - (1 / ((2 : ℝ) ^ m - 1)) • U n - L
      = ((2 : ℝ) ^ m / ((2 : ℝ) ^ m - 1)) • (U (2 * n) - L - ((2 * (n : ℝ)) ^ m)⁻¹ • v)
        - (1 / ((2 : ℝ) ^ m - 1)) • (U n - L - ((n : ℝ) ^ m)⁻¹ • v) := by
    have hexp : ((2 : ℝ) ^ m / ((2 : ℝ) ^ m - 1)) • (U (2 * n) - L - ((2 * (n : ℝ)) ^ m)⁻¹ • v)
        - (1 / ((2 : ℝ) ^ m - 1)) • (U n - L - ((n : ℝ) ^ m)⁻¹ • v)
        = ((2 : ℝ) ^ m / ((2 : ℝ) ^ m - 1)) • U (2 * n) - (1 / ((2 : ℝ) ^ m - 1)) • U n
          - ((2 : ℝ) ^ m / (2 ^ m - 1) - 1 / (2 ^ m - 1)) • L
          - ((2 : ℝ) ^ m / (2 ^ m - 1) * ((2 * (n : ℝ)) ^ m)⁻¹
              - 1 / (2 ^ m - 1) * ((n : ℝ) ^ m)⁻¹) • v := by
      module
    rw [hexp, hc1, hc2, one_smul, zero_smul, sub_zero]
  rw [hid]
  have hα : (0 : ℝ) < (2 : ℝ) ^ m / ((2 : ℝ) ^ m - 1) := by positivity
  have hβ : (0 : ℝ) < 1 / ((2 : ℝ) ^ m - 1) := by positivity
  calc _ ≤ ‖((2 : ℝ) ^ m / ((2 : ℝ) ^ m - 1)) • (U (2 * n) - L - ((2 * (n : ℝ)) ^ m)⁻¹ • v)‖
        + ‖(1 / ((2 : ℝ) ^ m - 1)) • (U n - L - ((n : ℝ) ^ m)⁻¹ • v)‖ := norm_sub_le _ _
    _ = (2 : ℝ) ^ m / ((2 : ℝ) ^ m - 1) * ‖U (2 * n) - L - ((2 * (n : ℝ)) ^ m)⁻¹ • v‖
        + 1 / ((2 : ℝ) ^ m - 1) * ‖U n - L - ((n : ℝ) ^ m)⁻¹ • v‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hα,
          abs_of_pos hβ]
    _ ≤ (2 : ℝ) ^ m / ((2 : ℝ) ^ m - 1) * (C / (2 * (n : ℝ)) ^ (m + 1))
        + 1 / ((2 : ℝ) ^ m - 1) * (C / (n : ℝ) ^ (m + 1)) := by
        gcongr
    _ = 3 * C / (2 * ((2 : ℝ) ^ m - 1)) / (n : ℝ) ^ (m + 1) := by
        rw [mul_pow, pow_succ (2 : ℝ) m]
        field_simp
        ring

/-- **`K`-stage Romberg acceleration without operator inversion.** If
`U n = L + ∑_{j=1}^{K-1} n^{-j} • v_j + O(C n^{-K})` and the weights satisfy
`∑_{r<K} γ_r = 1` and `∑_{r<K} γ_r 2^{-rj} = 0` for `1 ≤ j ≤ K−1`, then
`‖∑_{r<K} γ_r • U(2^r n) − L‖ ≤ (∑_{r<K} |γ_r| 2^{-rK}) · C / n^K`. -/
theorem banach_romberg_k_stage (U : ℕ → E) (L : E) (v : ℕ → E) (C : ℝ) (K : ℕ)
    (hU : ∀ n : ℕ, 1 ≤ n →
      ‖U n - L - ∑ j ∈ Icc 1 (K - 1), ((n : ℝ) ^ j)⁻¹ • v j‖ ≤ C / (n : ℝ) ^ K)
    (γ : ℕ → ℝ) (hγ1 : ∑ r ∈ range K, γ r = 1)
    (hγ : ∀ j ∈ Icc 1 (K - 1), ∑ r ∈ range K, γ r / (2 : ℝ) ^ (r * j) = 0)
    (n : ℕ) (hn : 1 ≤ n) :
    ‖∑ r ∈ range K, γ r • U (2 ^ r * n) - L‖
      ≤ (∑ r ∈ range K, |γ r| / (2 : ℝ) ^ (r * K)) * C / (n : ℝ) ^ K := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set P : ℕ → E := fun N => ∑ j ∈ Icc 1 (K - 1), ((N : ℝ) ^ j)⁻¹ • v j with hPdef
  set e : ℕ → E := fun N => U N - L - P N with hedef
  have hsplit : ∑ r ∈ range K, γ r • U (2 ^ r * n) - L
      = ∑ r ∈ range K, γ r • e (2 ^ r * n) + ∑ r ∈ range K, γ r • P (2 ^ r * n) := by
    have hL : L = ∑ r ∈ range K, γ r • L := by rw [← Finset.sum_smul, hγ1, one_smul]
    conv_lhs => rw [hL]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [hedef]
    rw [smul_sub, smul_sub]
    abel
  have hP0 : ∑ r ∈ range K, γ r • P (2 ^ r * n) = 0 := by
    simp only [hPdef, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [← Finset.sum_smul]
    have hsc : ∑ r ∈ range K, γ r * ((((2 ^ r * n : ℕ)) : ℝ) ^ j)⁻¹
        = ((n : ℝ) ^ j)⁻¹ * ∑ r ∈ range K, γ r / (2 : ℝ) ^ (r * j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      push_cast
      rw [mul_pow, ← pow_mul, mul_inv]
      ring
    rw [hsc, hγ j hj, mul_zero, zero_smul]
  rw [hsplit, hP0, add_zero]
  have hterm : ∀ r ∈ range K, ‖γ r • e (2 ^ r * n)‖
      ≤ |γ r| / (2 : ℝ) ^ (r * K) * C / (n : ℝ) ^ K := by
    intro r _
    have h1 : 1 ≤ 2 ^ r * n := by
      have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      nlinarith
    have hb := hU (2 ^ r * n) h1
    rw [norm_smul, Real.norm_eq_abs]
    calc |γ r| * ‖e (2 ^ r * n)‖ ≤ |γ r| * (C / (((2 ^ r * n : ℕ)) : ℝ) ^ K) :=
          mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ = |γ r| / (2 : ℝ) ^ (r * K) * C / (n : ℝ) ^ K := by
          push_cast
          rw [mul_pow, ← pow_mul]
          have : (2 : ℝ) ^ (r * K) ≠ 0 := by positivity
          have : (n : ℝ) ^ K ≠ 0 := by positivity
          field_simp
  calc ‖∑ r ∈ range K, γ r • e (2 ^ r * n)‖
      ≤ ∑ r ∈ range K, ‖γ r • e (2 ^ r * n)‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ range K, |γ r| / (2 : ℝ) ^ (r * K) * C / (n : ℝ) ^ K := Finset.sum_le_sum hterm
    _ = (∑ r ∈ range K, |γ r| / (2 : ℝ) ^ (r * K)) * C / (n : ℝ) ^ K := by
        rw [Finset.sum_mul, Finset.sum_div]

/-- The explicit three-point Romberg weights `γ₀ = 1/3, γ₁ = −2, γ₂ = 8/3`. -/
noncomputable def rombergThree (r : ℕ) : ℝ :=
  if r = 0 then 1 / 3 else if r = 1 then -2 else 8 / 3

/-- **Explicit three-point Romberg instance of order `O(n^{-3})`.** If
`‖U n − L − n⁻¹ • v₁ − n⁻² • v₂‖ ≤ C / n³`, then
`‖(8/3) • U(4n) − 2 • U(2n) + (1/3) • U n − L‖ ≤ (5/8) · C / n³`. -/
theorem romberg_three_point (U : ℕ → E) (L : E) (v : ℕ → E) (C : ℝ)
    (hU : ∀ n : ℕ, 1 ≤ n →
      ‖U n - L - ((n : ℝ))⁻¹ • v 1 - ((n : ℝ) ^ 2)⁻¹ • v 2‖ ≤ C / (n : ℝ) ^ 3)
    (n : ℕ) (hn : 1 ≤ n) :
    ‖(8 / 3 : ℝ) • U (4 * n) - (2 : ℝ) • U (2 * n) + (1 / 3 : ℝ) • U n - L‖
      ≤ 5 / 8 * C / (n : ℝ) ^ 3 := by
  have hIcc : Icc 1 (3 - 1) = ({1, 2} : Finset ℕ) := by decide
  have hU' : ∀ n : ℕ, 1 ≤ n →
      ‖U n - L - ∑ j ∈ Icc 1 (3 - 1), ((n : ℝ) ^ j)⁻¹ • v j‖ ≤ C / (n : ℝ) ^ 3 := by
    intro n hn
    rw [hIcc, Finset.sum_pair (by norm_num), pow_one, ← sub_sub]
    exact hU n hn
  have hγ1 : ∑ r ∈ range 3, rombergThree r = 1 := by
    simp [Finset.sum_range_succ, rombergThree]; norm_num
  have hγ : ∀ j ∈ Icc 1 (3 - 1), ∑ r ∈ range 3, rombergThree r / (2 : ℝ) ^ (r * j) = 0 := by
    intro j hj
    rw [hIcc] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> simp [Finset.sum_range_succ, rombergThree] <;> norm_num
  have h := banach_romberg_k_stage U L v C 3 hU' rombergThree hγ1 hγ n hn
  have hlhs : ∑ r ∈ range 3, rombergThree r • U (2 ^ r * n)
      = (8 / 3 : ℝ) • U (4 * n) - (2 : ℝ) • U (2 * n) + (1 / 3 : ℝ) • U n := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, rombergThree]
    norm_num
    module
  have hconst : ∑ r ∈ range 3, |rombergThree r| / (2 : ℝ) ^ (r * 3) = 5 / 8 := by
    simp [Finset.sum_range_succ, rombergThree]; norm_num
  rw [hlhs, hconst] at h
  exact h

end Romberg



end ChernoffProductNotes.GalkinRemizov
