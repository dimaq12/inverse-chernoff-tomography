import Mathlib

/-!
# The Hankel determinant of the first Gaussian moments

An auxiliary algebraic check used in the discussion of jet-based Gauss–Christoffel quadrature
schemes: the `4 × 4` Hankel matrix of the standard Gaussian moments `1, 0, 1, 0, 3, 0, 15` has
determinant `0!·1!·2!·3! = 12`, not the pairwise product `∏_{0 ≤ i < j < 4} (j − i)! = 24`.
-/

open Finset BigOperators

namespace ChernoffProductNotes.GaussianMomentHankel

/-- The `4 × 4` Hankel matrix of the standard Gaussian moments `1, 0, 1, 0, 3, 0, 15` has
determinant `0!·1!·2!·3! = 12`; the pairwise product `∏_{0 ≤ i < j < 4} (j − i)! = 24` differs. -/
theorem gaussian_hankel_four_det :
    Matrix.det !![(1 : ℝ), 0, 1, 0; 0, 1, 0, 3; 1, 0, 3, 0; 0, 3, 0, 15] = 12 ∧
      (∏ i ∈ range 4, ∏ j ∈ Finset.Ico (i + 1) 4, ((j - i).factorial : ℝ)) = 24 := by
  constructor
  · have h : Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 := by decide
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, h]
    norm_num
  · simp [Finset.prod_range_succ, Finset.prod_Ico_eq_prod_range, Nat.factorial]
    norm_num

end ChernoffProductNotes.GaussianMomentHankel
