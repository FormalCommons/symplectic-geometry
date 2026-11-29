/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Curve
import Mathlib.Analysis.Calculus.Deriv.MeanValue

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

Before `R_x`, the curve `q u` of a leaf `u ≥ u_V`, where the step `V u` vanishes, is
`c u + P_u`. Here `P` is the bend profile, which vanishes on `(-∞, 0]` and has slope at most `s₀`,
and `S` vanishes on `(-∞, 0]`.

* `SymplecticGeometry.cylinderProfile_eq_zero_of_le`: `P_u R = 0` for `R ≤ R_p u` and
  `R ≤ R_s u`.
* `SymplecticGeometry.cylinderProfile_le_mul_sub`: `P_u R ≤ s₀ (R - R_p u)` for
  `R_p u ≤ R ≤ R_s u`, by the mean value theorem `image_sub_le_mul_sub_of_deriv_le`.
* `SymplecticGeometry.cylinderProfile_le_of_le`: hence `P_u R ≤ Q R` up to a radius at which
  `s (R - R_p u) ≤ (R - 3 R_q) / 2`, when `(x - 3 R_q) / 2 ≤ Q x`, `0 ≤ Q x` and `1 / 2 ≤ s`: the
  difference of the two sides grows with `R`.
* `SymplecticGeometry.cylinderProfile_le_of_le_div`: so `P_u ≤ Q` up to `R_x`, as `R_x ≤ C_L` and
  `C_L ≤ R_s u` (which `le_smoothedMax_left` gives for `R_s u = smoothedMax w C_L (R_p u + d)`).
  `SymplecticGeometry.eventually_cylinderProfile_le_of_lt_div`: the same near each `R < R_x`, as
  the criterion over `R` needs (`isConvexShapeOverRAt_cylinderCurve_iff_add_right`).
* `SymplecticGeometry.cylinderCurve_eq_add_of_le_div`: `q u R = c u + P_u R` for `R ≤ R_x`, by
  `cylinderCurve_eq_add_right`.

The construction follows the surrounding foliation of Cieliebak and Eliashberg, §4.5–4.6, but
the book has no counterpart of this step.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.5 and §4.6.
-/

public section

open Set Filter Topology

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

/-! ### The curve before `R_x` -/

/-- Where `P` and `S` vanish on `(-∞, 0]`, the profile `P (R - R_p) + S (R - R_s)` vanishes for
`R ≤ R_p` and `R ≤ R_s`. -/
theorem cylinderProfile_eq_zero_of_le {P S : ℝ → ℝ} {R_s R : ℝ} (hP0 : EqOn P 0 (Iic 0))
    (hS : EqOn S 0 (Iic 0)) (hR : R ≤ R_p) (hRs : R ≤ R_s) : P (R - R_p) + S (R - R_s) = 0 := by
  simp [hP0 (mem_Iic.2 (by linarith : R - R_p ≤ 0)), hS (mem_Iic.2 (by linarith : R - R_s ≤ 0))]

/-- If `P` is differentiable, vanishes on `(-∞, 0]` and has slope at most `s`, and `S` vanishes on
`(-∞, 0]`, then for `R_p ≤ R ≤ R_s` the profile `P (R - R_p) + S (R - R_s)` is at most
`s (R - R_p)`. -/
theorem cylinderProfile_le_mul_sub {P S : ℝ → ℝ} {s R_s R : ℝ} (hP : Differentiable ℝ P)
    (hP0 : EqOn P 0 (Iic 0)) (hP' : ∀ x, deriv P x ≤ s) (hS : EqOn S 0 (Iic 0)) (hR : R_p ≤ R)
    (hRs : R ≤ R_s) : P (R - R_p) + S (R - R_s) ≤ s * (R - R_p) := by
  have h := image_sub_le_mul_sub_of_deriv_le hP hP' (show (0 : ℝ) ≤ R - R_p by linarith)
  rw [hP0 (mem_Iic.2 le_rfl), Pi.zero_apply, sub_zero, sub_zero] at h
  rw [hS (mem_Iic.2 (by linarith)), Pi.zero_apply, add_zero]
  exact h

/-- **The profile below `Q`.** Let `P` be differentiable, vanish on `(-∞, 0]` and have slope at
most `s ≥ 1 / 2`, let `S` vanish on `(-∞, 0]`, and let `Q` be nonnegative with
`(x - 3 R_q) / 2 ≤ Q x`. If `s (R_x - R_p) ≤ (R_x - 3 R_q) / 2`, then
`P (R - R_p) + S (R - R_s) ≤ Q R` for `R ≤ R_x` and `R ≤ R_s`. -/
theorem cylinderProfile_le_of_le {P S Q : ℝ → ℝ} {s R_q R_s R_x R : ℝ} (hP : Differentiable ℝ P)
    (hP0 : EqOn P 0 (Iic 0)) (hP' : ∀ x, deriv P x ≤ s) (hs : 1 / 2 ≤ s) (hS : EqOn S 0 (Iic 0))
    (hQ : ∀ x, (x - 3 * R_q) / 2 ≤ Q x) (hQ0 : ∀ x, 0 ≤ Q x)
    (hx : s * (R_x - R_p) ≤ (R_x - 3 * R_q) / 2) (hR : R ≤ R_x) (hRs : R ≤ R_s) :
    P (R - R_p) + S (R - R_s) ≤ Q R := by
  rcases le_total R R_p with h | h
  · rw [cylinderProfile_eq_zero_of_le hP0 hS h hRs]
    exact hQ0 R
  · refine (cylinderProfile_le_mul_sub hP hP0 hP' hS h hRs).trans (le_trans ?_ (hQ R))
    -- `s (R - R_p) - (R - 3 R_q) / 2` is nondecreasing in `R`, as `s ≥ 1 / 2`.
    nlinarith [mul_nonneg (sub_nonneg.2 hs) (sub_nonneg.2 hR)]

/-- **The profile below `Q` before `R_x`.** For `0 ≤ r₀`, `0 ≤ a ≤ δ`, `w_R ≤ δ / 100` and
`R_p ∈ [40 (r₀ + 2 δ), 40 (r₀ + 2 δ) + 2 w_R]`, let `P` be differentiable, vanish on `(-∞, 0]`,
and have monotone slope equal to `7 / 4` on `[a, ∞)`, let `S` vanish on `(-∞, 0]`, and let `Q` be
nonnegative with `(x - 3 (8 (r₀ + 2 δ))) / 2 ≤ Q x`. If `48 (r₀ + 2 δ) ≤ R_s`, then
`P (R - R_p) + S (R - R_s) ≤ Q R` for every `R ≤ R_x`, where
`R_x = (7 / 4 (R_p + a) + r₀ + 2 δ) / (7 / 4 - 1 / 8)`. -/
theorem cylinderProfile_le_of_le_div {P S Q : ℝ → ℝ} {R_s R : ℝ} (hr₀ : 0 ≤ r₀) (ha₀ : 0 ≤ a)
    (ha : a ≤ δ) (hw_R : w_R ≤ δ / 100)
    (hR_p : R_p ∈ Icc (40 * (r₀ + 2 * δ)) (40 * (r₀ + 2 * δ) + 2 * w_R))
    (hP : Differentiable ℝ P) (hP0 : EqOn P 0 (Iic 0)) (hdP : Monotone (deriv P))
    (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a)) (hS : EqOn S 0 (Iic 0))
    (hQ : ∀ x, (x - 3 * (8 * (r₀ + 2 * δ))) / 2 ≤ Q x) (hQ0 : ∀ x, 0 ≤ Q x)
    (hRs : 48 * (r₀ + 2 * δ) ≤ R_s)
    (hR : R ≤ (7 / 4 * (R_p + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8)) :
    P (R - R_p) + S (R - R_s) ≤ Q R :=
  cylinderProfile_le_of_le hP hP0
    (fun x ↦ (hdP (le_max_left x a)).trans_eq (hdPa (mem_Ici.2 (le_max_right x a))))
    (by norm_num) hS hQ hQ0 (by linarith [mul_sub_le_div_two_of_le hr₀ ha₀ ha hR_p.1]) hR
    (hR.trans ((div_mem_Icc_of_mem_Icc hr₀ ha₀ ha hw_R hR_p).2.trans hRs))

/-- **The profile below `Q` near each radius before `R_x`.** Under the hypotheses of
`cylinderProfile_le_of_le_div`, for `R < R_x` the bound `P (R' - R_p) + S (R' - R_s) ≤ Q R'`
holds for every `R'` near `R`. -/
theorem eventually_cylinderProfile_le_of_lt_div {P S Q : ℝ → ℝ} {R_s R : ℝ} (hr₀ : 0 ≤ r₀)
    (ha₀ : 0 ≤ a) (ha : a ≤ δ) (hw_R : w_R ≤ δ / 100)
    (hR_p : R_p ∈ Icc (40 * (r₀ + 2 * δ)) (40 * (r₀ + 2 * δ) + 2 * w_R))
    (hP : Differentiable ℝ P) (hP0 : EqOn P 0 (Iic 0)) (hdP : Monotone (deriv P))
    (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a)) (hS : EqOn S 0 (Iic 0))
    (hQ : ∀ x, (x - 3 * (8 * (r₀ + 2 * δ))) / 2 ≤ Q x) (hQ0 : ∀ x, 0 ≤ Q x)
    (hRs : 48 * (r₀ + 2 * δ) ≤ R_s)
    (hR : R < (7 / 4 * (R_p + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8)) :
    ∀ᶠ R' in 𝓝 R, P (R' - R_p) + S (R' - R_s) ≤ Q R' := by
  filter_upwards [Iio_mem_nhds hR] with R' hR'
  exact cylinderProfile_le_of_le_div hr₀ ha₀ ha hw_R hR_p hP hP0 hdP hdPa hS hQ hQ0 hRs hR'.le

/-- **The curve before `R_x`.** Where the step `V u` vanishes, under the hypotheses of
`cylinderProfile_le_of_le_div` for `R_p u` and `R_s u`, the curve with the profile
`P_u R = P (R - R_p u) + S (R - R_s u)` is `c u + P_u R` at every `R ≤ R_x`, where
`R_x = (7 / 4 (R_p u + a) + r₀ + 2 δ) / (7 / 4 - 1 / 8)`. -/
theorem cylinderCurve_eq_add_of_le_div {w_Q : ℝ} (hw_Q : 0 < w_Q) {c V Q P S R_p R_s : ℝ → ℝ}
    {u R : ℝ} (hr₀ : 0 ≤ r₀) (ha₀ : 0 ≤ a) (ha : a ≤ δ) (hw_R : w_R ≤ δ / 100)
    (hR_p : R_p u ∈ Icc (40 * (r₀ + 2 * δ)) (40 * (r₀ + 2 * δ) + 2 * w_R))
    (hP : Differentiable ℝ P) (hP0 : EqOn P 0 (Iic 0)) (hdP : Monotone (deriv P))
    (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a)) (hS : EqOn S 0 (Iic 0))
    (hQ : ∀ x, (x - 3 * (8 * (r₀ + 2 * δ))) / 2 ≤ Q x) (hQ0 : ∀ x, 0 ≤ Q x)
    (hRs : 48 * (r₀ + 2 * δ) ≤ R_s u) (hV : V u = 0)
    (hR : R ≤ (7 / 4 * (R_p u + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8)) :
    cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R =
      c u + (P (R - R_p u) + S (R - R_s u)) :=
  cylinderCurve_eq_add_right hw_Q c hV
    (cylinderProfile_le_of_le_div hr₀ ha₀ ha hw_R hR_p hP hP0 hdP hdPa hS hQ hQ0 hRs hR)

end SymplecticGeometry

end
