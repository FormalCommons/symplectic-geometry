/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Bessel and Parseval bounds for orthonormal families and Hilbert bases

Estimates on the coefficients `⟪v i, z⟫` of a vector `z` along an orthonormal family `v` of a real
inner product space, in a form suited to bounding a norm through finite partial sums:

* each coefficient has absolute value at most `‖z‖`;
* the Cauchy–Schwarz inequality for a finite sum, combined with Bessel's inequality
  (`Orthonormal.sum_inner_products_le`), bounds `∑ i ∈ T, a i * (w i * ⟪v i, z⟫)` by the
  Euclidean norm of `a` on `T` times `W * ‖z‖` when every weight `|w i|` is at most `W`;
* for a Hilbert basis, Parseval's identity (`HilbertBasis.tsum_inner_mul_inner`) bounds `‖x‖` by
  `R` once every finite partial sum of the squares `⟪b i, x⟫ ^ 2` is at most `R ^ 2`.

## Main results

* `Orthonormal.norm_inner_le_norm`
* `Orthonormal.abs_sum_mul_mul_inner_le`
* `HilbertBasis.norm_le_of_sum_sq_inner_le`
-/

public section

open scoped RealInnerProductSpace

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace Orthonormal

/-- A coefficient of `z` along an orthonormal family has norm at most `‖z‖`. -/
theorem norm_inner_le_norm {v : ι → H} (hv : Orthonormal ℝ v) (i : ι) (z : H) :
    ‖⟪v i, z⟫‖ ≤ ‖z‖ := by
  simpa [hv.1 i] using _root_.norm_inner_le_norm (𝕜 := ℝ) (v i) z

/-- The Cauchy–Schwarz and Bessel inequalities together: for an orthonormal family `v` and weights
`w i` of absolute value at most `W` on `T`, the sum `∑ i ∈ T, a i * (w i * ⟪v i, z⟫)` has absolute
value at most the Euclidean norm of `a` on `T` times `W * ‖z‖`. -/
theorem abs_sum_mul_mul_inner_le {v : ι → H} (hv : Orthonormal ℝ v) (T : Finset ι)
    (a w : ι → ℝ) {W : ℝ} (hw : ∀ i ∈ T, |w i| ≤ W) (z : H) :
    |∑ i ∈ T, a i * (w i * ⟪v i, z⟫)| ≤ √(∑ i ∈ T, a i ^ 2) * (W * ‖z‖) := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
  · simp
  have hW : 0 ≤ W := (abs_nonneg _).trans (hw j hj)
  rw [← Real.sqrt_sq (mul_nonneg hW (norm_nonneg z)),
    ← Real.sqrt_mul (Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i))]
  refine Real.abs_le_sqrt ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i))
  calc ∑ i ∈ T, (w i * ⟪v i, z⟫) ^ 2 ≤ ∑ i ∈ T, W ^ 2 * ‖⟪v i, z⟫‖ ^ 2 := by
        gcongr with i hi
        rw [mul_pow, Real.norm_eq_abs, sq_abs]
        exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 (hw i hi)).1 (abs_le.1 (hw i hi)).2)
          (sq_nonneg _)
    _ ≤ (W * ‖z‖) ^ 2 := by
        rw [← Finset.mul_sum, mul_pow]
        gcongr
        exact hv.sum_inner_products_le z

end Orthonormal

namespace HilbertBasis

/-- **Parseval**, as a bound: if every finite partial sum of the squares of the coefficients of `x`
along a Hilbert basis is at most `R ^ 2`, with `0 ≤ R`, then `‖x‖ ≤ R`. -/
theorem norm_le_of_sum_sq_inner_le (b : HilbertBasis ι ℝ H) {x : H} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ T : Finset ι, ∑ i ∈ T, ⟪b i, x⟫ ^ 2 ≤ R ^ 2) : ‖x‖ ≤ R := by
  have hsum : ‖x‖ ^ 2 = ∑' i, ⟪b i, x⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← b.tsum_inner_mul_inner]
    congr 1
    ext i
    rw [sq, real_inner_comm]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hR two_ne_zero).1
    (hsum ▸ Real.tsum_le_of_sum_le (fun i ↦ sq_nonneg _) h)

end HilbertBasis
