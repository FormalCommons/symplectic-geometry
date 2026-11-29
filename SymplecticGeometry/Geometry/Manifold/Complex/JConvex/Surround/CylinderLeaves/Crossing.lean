/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax

/-!
# The cylinder leaves at their crossing

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`), for the leaves `u ≥ u_T`
past `u₀ + η`. There the curve `q u` is built with the profile `P_u R = P (R - R_p u) + …`
(`CylinderLeaves/BelowCrossing.lean`), where `R_p u = smoothedMax w_R (R₀ u) (R_a u - a)`,
`R₀ u = R_T` and `R_a u` is the height of the leaf `u` at the radius `rₐ`. The constants are
`R_q = 8 (r₀ + 2 δ)`, `R_T = 5 R_q`, `C_L = 6 R_q`, the slope `s₀ = 7 / 4` and `N = 100`, with
`0 ≤ a ≤ δ` and `0 < w_R ≤ δ / 100`.

This file collects the numerical facts about the radii in the first case of the crossing, the
leaves with `R_a u - a ≤ R_T + w_R`. They are stated for real numbers, the values at a leaf `u`.

* `SymplecticGeometry.smoothedMax_mem_Icc_of_sub_le_add`: then `R_T ≤ R_p u ≤ R_T + 2 w_R`, by
  `le_smoothedMax_left` and `smoothedMax_le_max_add`.
* `SymplecticGeometry.lt_mul_add_sub_of_sub_le_add`: then `R_a u < N (r₀ + δ) - 2 δ`, for every
  `N ≥ 100`.
* `SymplecticGeometry.le_sub_of_sub_le_add`: hence `u ≤ u_B - ε`, given that the leaves past
  `u_B - ε` have `N (r₀ + δ) - 2 δ ≤ R_a`, as `exists_pos_forall_le_apply_of_sub_lt`
  (`CylinderLeaves/LowCorner.lean`) gives. So `deriv_leafOverR_lt_of_le_sub` applies at `u`: the
  slope of the leaf over `R` is below `1.55` above `R_a u`.
* `SymplecticGeometry.div_mem_Icc_of_mem_Icc`: the radius
  `R_x = (s₀ (R_p u + a) + r₀ + 2 δ) / (s₀ - 1 / 8)`, from which on the curve is above the leaf
  by the width, lies in `[R_p u + a, C_L]`.
* `SymplecticGeometry.mul_sub_le_div_two_of_le`: the margin
  `s₀ (R_x - R_p u) ≤ (R_x - 3 R_q) / 2`, which compares the profile `P_u` with `Q` before `R_x`.

The construction follows the surrounding foliation of Cieliebak and Eliashberg, §4.5–4.6, but
the book has no counterpart of this step.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.5 and §4.6.
-/

public section

open Set

namespace SymplecticGeometry

variable {r₀ δ a w_R R_p : ℝ}

/-- **The radius `R_p u` at the crossing.** For `w_R > 0`, if `R_a - a ≤ R_T + w_R`, then the
smoothed maximum `smoothedMax w_R R_T (R_a - a)` lies in `[R_T, R_T + 2 w_R]`. -/
theorem smoothedMax_mem_Icc_of_sub_le_add {R_T R_a : ℝ} (hw_R : 0 < w_R)
    (h : R_a - a ≤ R_T + w_R) : smoothedMax w_R R_T (R_a - a) ∈ Icc R_T (R_T + 2 * w_R) :=
  ⟨le_smoothedMax_left hw_R _ _, (smoothedMax_le_max_add hw_R _ _).trans
    (by linarith [max_le (show R_T ≤ R_T + w_R by linarith) h])⟩

/-- **The height `R_a u` at the crossing.** For `0 ≤ r₀`, `0 < δ`, `a ≤ δ`, `w_R ≤ δ / 100` and
`100 ≤ N`, if `R_a - a ≤ 40 (r₀ + 2 δ) + w_R`, then `R_a < N (r₀ + δ) - 2 δ`. -/
theorem lt_mul_add_sub_of_sub_le_add {N R_a : ℝ} (hr₀ : 0 ≤ r₀) (hδ : 0 < δ) (ha : a ≤ δ)
    (hw_R : w_R ≤ δ / 100) (hN : 100 ≤ N) (h : R_a - a ≤ 40 * (r₀ + 2 * δ) + w_R) :
    R_a < N * (r₀ + δ) - 2 * δ := by
  nlinarith [mul_le_mul_of_nonneg_right hN (by linarith : 0 ≤ r₀ + δ)]

/-- **The leaves at the crossing are below `u_B - ε`.** Let the heights `R_a u'` be at least
`N (r₀ + δ) - 2 δ` for every `u' > u_B - ε`. Under the hypotheses of
`lt_mul_add_sub_of_sub_le_add`, a leaf `u` with `R_a u - a ≤ 40 (r₀ + 2 δ) + w_R` has
`u ≤ u_B - ε`. -/
theorem le_sub_of_sub_le_add {N uB ε u : ℝ} {R_a : ℝ → ℝ} (hr₀ : 0 ≤ r₀) (hδ : 0 < δ)
    (ha : a ≤ δ) (hw_R : w_R ≤ δ / 100) (hN : 100 ≤ N)
    (hB : ∀ u', uB - ε < u' → N * (r₀ + δ) - 2 * δ ≤ R_a u')
    (h : R_a u - a ≤ 40 * (r₀ + 2 * δ) + w_R) : u ≤ uB - ε :=
  not_lt.1 fun hu ↦ (hB u hu).not_gt (lt_mul_add_sub_of_sub_le_add hr₀ hδ ha hw_R hN h)

/-- **The radius `R_x` of the crossing.** For `0 ≤ r₀`, `0 ≤ a ≤ δ`, `w_R ≤ δ / 100` and
`R_p ∈ [40 (r₀ + 2 δ), 40 (r₀ + 2 δ) + 2 w_R]`, the radius
`R_x = (7 / 4 (R_p + a) + r₀ + 2 δ) / (7 / 4 - 1 / 8)` lies in `[R_p + a, 48 (r₀ + 2 δ)]`. -/
theorem div_mem_Icc_of_mem_Icc (hr₀ : 0 ≤ r₀) (ha₀ : 0 ≤ a) (ha : a ≤ δ)
    (hw_R : w_R ≤ δ / 100)
    (hR_p : R_p ∈ Icc (40 * (r₀ + 2 * δ)) (40 * (r₀ + 2 * δ) + 2 * w_R)) :
    (7 / 4 * (R_p + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8) ∈
      Icc (R_p + a) (48 * (r₀ + 2 * δ)) := by
  obtain ⟨h₁, h₂⟩ := hR_p
  constructor <;> rw [div_eq_mul_inv] <;> norm_num <;> linarith

/-- **The margin at `R_x`.** For `0 ≤ r₀`, `0 ≤ a ≤ δ` and `40 (r₀ + 2 δ) ≤ R_p`, the radius
`R_x = (7 / 4 (R_p + a) + r₀ + 2 δ) / (7 / 4 - 1 / 8)` satisfies
`7 / 4 (R_x - R_p) ≤ (R_x - 24 (r₀ + 2 δ)) / 2`. -/
theorem mul_sub_le_div_two_of_le (hr₀ : 0 ≤ r₀) (ha₀ : 0 ≤ a) (ha : a ≤ δ)
    (hR_p : 40 * (r₀ + 2 * δ) ≤ R_p) :
    7 / 4 * ((7 / 4 * (R_p + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8) - R_p) ≤
      ((7 / 4 * (R_p + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8) - 24 * (r₀ + 2 * δ)) / 2 := by
  rw [div_eq_mul_inv]
  norm_num
  linarith

end SymplecticGeometry

end
