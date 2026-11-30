/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Curve
import SymplecticGeometry.Analysis.Calculus.Deriv.MeanValue
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.SmoothedMax
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.BelowCrossing
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Profile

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
  `le_smoothedMax_left` and `smoothedMax_le_of_le_sub`.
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
and `S` vanishes on `(-∞, 0]`. The general bounds on `P_u` that this uses, among them the
comparison `cylinderProfile_le_of_le` with `Q`, are in `CylinderLeaves/Profile.lean`.

* `SymplecticGeometry.cylinderProfile_le_of_le_div`: `P_u ≤ Q` up to `R_x`, as `R_x ≤ C_L` and
  `C_L ≤ R_s u` (which `le_smoothedMax_left` gives for `R_s u = smoothedMax w C_L (R_p u + d)`).
  `SymplecticGeometry.eventually_cylinderProfile_le_of_lt_div`: the same near each `R < R_x`, as
  the criterion over `R` needs (`isConvexShapeOverRAt_cylinderCurve_iff_add_right`).
* `SymplecticGeometry.cylinderProfile_nonneg_of_le_div`: `0 ≤ P_u R` for `R ≤ R_x`, when `P` is
  nonnegative.
* `SymplecticGeometry.cylinderCurve_eq_add_of_le_div`: `q u R = c u + P_u R` for `R ≤ R_x`, by
  `cylinderCurve_eq_add_right`.

On the straight part `[R_p u + a, R_x]` of `c u + P_u`, where the slope of `P` is `s₀`:

* `SymplecticGeometry.div_add_add_two_mul_le_cylinderCurve`: at `R_x` the curve is at least
  `R_x / 8 + r₀ + 2 δ`, which is `δ` above the bound `R_x / 8 + r₀ + δ` on the leaf over `R`
  there (`leafOverR_le`, `CylinderLeaves/RadiusBound.lean`).
* `SymplecticGeometry.isConvexShapeOverRAt_cylinderCurve_of_lt_add`: the criterion over `R` at
  each `R ∈ (R_p u + a, R_x)` where `q u R < R / 8 + r₀ + 2 δ`, by
  `isConvexShapeOverRAt_cylinderCurve_of_iteratedDeriv_two_nonpos_right`. Up to `R_p u + a`,
  the bend, it is `isConvexShapeOverRAt_cylinderCurve_of_le_add`
  (`CylinderLeaves/BelowCrossing.lean`).

The leaf is `ρ u R = smoothedMin w (g R) (q u R)`, for a curve `g` over `R` that stands for
`ρ̂ u`: past `R_a u`, the leaf over `R`. Up to `R_x`:

* `SymplecticGeometry.hasDerivAt_cylinderCurve_of_lt_div`: on the straight part the slope of the
  curve is `7 / 4`.
* `SymplecticGeometry.isConvexShapeOverRAt_smoothedMin_cylinderCurve_of_le_div`: on
  `(R_p u + a, R_x]` the leaf satisfies the criterion over `R`, for `g` a shape over `R` with
  `δ ≤ g ≤ R / 8 + r₀ + δ` and `|g'| ≤ 31 / 20`: where the two curves are within `w`, the width
  hypotheses of `isConvexShapeOverRAt_smoothedMin` hold, as `w (7 / 4 + 31 / 20) ≤ 2 R`.
* `SymplecticGeometry.smoothedMin_cylinderCurve_le_of_le_div` and
  `SymplecticGeometry.smoothedMin_cylinderCurve_lt_of_le_div`: up to `R_x` the leaf is at most
  `C_L / 8 + r₀ + δ = 7 r₀ + 13 δ`, which is below `γ` for `8 r₀ < γ` and `104 δ < γ`; so the
  leaf is standard wherever `γ ≤ ρ u R`, since such `R` lie beyond `R_x`.

The signs `∂ρ/∂R ≥ 0` and `∂ρ/∂u < 0`, at every `R` and wherever `g` has the same signs, are
`deriv_smoothedMin_cylinderCurve_nonneg` and `deriv_smoothedMin_cylinderCurve_neg`
(`CylinderLeaves/Curve.lean`), with `monotone_cylinderProfile` and `antitone_cylinderProfile`
for the profile.

The slope, the criterion and the width hypotheses on the straight part need only
`R_p u + a < R < R_s u`, `40 (r₀ + 2 δ) ≤ R_p u` and `P_u ≤ Q` near `R`; they are
`SymplecticGeometry.hasDerivAt_cylinderCurve_of_lt_of_lt`,
`SymplecticGeometry.isConvexShapeOverRAt_cylinderCurve_of_lt_of_lt` and
`SymplecticGeometry.isConvexShapeOverRAt_smoothedMin_cylinderCurve_of_lt_of_lt`, and the first
case's lemmas above are their instances up to `R_x`.

In the second case, `R_a u - a > R_T + w_R`, `smoothedMax_eq_right` gives `R_p u = R_a u - a`,
so the straight part starts at `R_a u`, and `S` starts only at
`R_s u ≥ R_p u + a + 6 δ / 5` (`le_smoothedMax_right`). Up to `R_p u + a + 6 δ / 5`:

* `SymplecticGeometry.cylinderProfile_le_of_le_add_add_div` and
  `SymplecticGeometry.eventually_cylinderProfile_le_of_lt_add_add_div`: `P_u ≤ Q`, as
  `R_p u ≥ 40 (r₀ + 2 δ)`; so `SymplecticGeometry.cylinderCurve_eq_add_of_le_add_add_div`:
  `q u R = c u + P (R - R_p u)`.
* `SymplecticGeometry.add_add_mul_sub_le_cylinderCurve`: the curve is at least
  `c u + P a + 7 / 4 (R - R_a u)`; with `3 δ / 5 ≤ P a`,
  `SymplecticGeometry.add_two_mul_le_cylinderCurve`: from `R_a u + 23 δ / 20` on it is `2 w`
  above every `y ≤ 5 δ / 4 + 15 / 14 (R - R_a u)`. The leaf over `R` is such a `y` up to
  `R_a u + 49 δ / 30`, where it stays in `(5 δ / 4, 3 δ]`: this is
  `leafOverR_mem_Ioc_and_le_add_div` (`CylinderLeaves/OverR.lean`) with the slope `14 / 15` of
  `fourteen_div_fifteen_le_deriv_of_eq_gluedLeafFamily` (`CylinderLeaves/StruweSlope.lean`).
* `SymplecticGeometry.isConvexShapeOverRAt_smoothedMin_cylinderCurve_of_lt_add_add_div`: on
  `(R_a u, R_p u + a + 6 δ / 5)` the leaf satisfies the criterion over `R`, for `g` as in the
  first case.

After the crossing, from `R_x` in the first case and from `R_p u + a + 23 δ / 20` in the
second, the curve stays at least `w` above the leaf over `R`, so the leaf `ρ u` is the leaf over
`R` from there on:

* `SymplecticGeometry.add_le_cylinderCurve_of_monotoneOn`: where `V u = 0`, the curve is at least
  `c u + min (Q + w_Q) P_u - w_Q / 2`; so at `R ≥ R₀` it is `w` above `g` if both
  `c u + Q` and `c u + P_u` are there, the second as it starts `w + w_Q / 2` above `g` at `R₀`
  and its gap to `g` grows.
* `SymplecticGeometry.add_le_add_add_div`: at `R ≥ 40 (r₀ + 2 δ)`, `Q` is above `g + w` if
  `g R ≤ R / 8 + r₀ + δ`, as `Q R - g R ≥ 3 R / 8 - 3 R_q / 2 - r₀ - δ`.
* `SymplecticGeometry.monotoneOn_add_cylinderProfile_sub`: the gap `c u + P_u - g` grows past
  `R_p u + a` while the slope of `g` is at most `7 / 4`, and past `R_s u + δ / 5`, where `S`
  has its full slope, while it is at most `M₀`.
* `SymplecticGeometry.smoothedMin_cylinderCurve_eq_of_div_le`: in the first case,
  `ρ u R = g R` for `R ≥ R_x`, for `g` of slope at most `7 / 4` (the leaves `u ≤ u_B - ε`).
  With the lemma up to `R_x`, this gives
  `SymplecticGeometry.isConvexShapeOverRAt_smoothedMin_cylinderCurve_of_add_lt_of_mem_Icc`: in
  the first case the leaf satisfies the criterion over `R` at every `R > R_p u + a`.
* `SymplecticGeometry.smoothedMax_eq_add_add_div`: in the second case, for the leaves
  `u > u_B - ε`, `R_s u = R_p u + a + 6 δ / 5`, so `S` has its full slope from
  `R_a u + 7 δ / 5` on, before the leaf over `R` reaches `3 δ`.
* `SymplecticGeometry.smoothedMin_cylinderCurve_eq_of_add_add_div_le`: in the second case,
  `ρ u R = g R` for `R ≥ R_p u + a + 23 δ / 20`, for `g` of slope at most `7 / 4` up to a
  height `R₃ ≥ R_s u + δ / 5` and at most `M₀` beyond.
* `SymplecticGeometry.isConvexShapeOverRAt_smoothedMin_cylinderCurve_of_add_lt`: so in the second
  case the leaf satisfies the criterion over `R` at every `R > R_a u`, the two ranges overlapping
  as `23 / 20 < 6 / 5`.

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
  ⟨le_smoothedMax_left hw_R _ _, smoothedMax_le_of_le_sub hw_R (by linarith) (by linarith)⟩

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

/-- **The profile below `Q` before `R_x`.** For `0 ≤ r₀`, `0 ≤ a ≤ δ`, `w_R ≤ δ / 100` and
`R_p u ∈ [40 (r₀ + 2 δ), 40 (r₀ + 2 δ) + 2 w_R]`, let `P` be differentiable, vanish on
`(-∞, 0]`, and have monotone slope equal to `7 / 4` on `[a, ∞)`, let `S` vanish on `(-∞, 0]`, and
let `Q` be nonnegative with `(x - 3 (8 (r₀ + 2 δ))) / 2 ≤ Q x`. If `48 (r₀ + 2 δ) ≤ R_s u`, then
`cylinderProfile P S R_p R_s u R ≤ Q R` for every `R ≤ R_x`, where
`R_x = (7 / 4 (R_p u + a) + r₀ + 2 δ) / (7 / 4 - 1 / 8)`. -/
theorem cylinderProfile_le_of_le_div {P S Q R_p R_s : ℝ → ℝ} {u R : ℝ} (hr₀ : 0 ≤ r₀)
    (ha₀ : 0 ≤ a) (ha : a ≤ δ) (hw_R : w_R ≤ δ / 100)
    (hR_p : R_p u ∈ Icc (40 * (r₀ + 2 * δ)) (40 * (r₀ + 2 * δ) + 2 * w_R))
    (hP : Differentiable ℝ P) (hP0 : EqOn P 0 (Iic 0)) (hdP : Monotone (deriv P))
    (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a)) (hS : EqOn S 0 (Iic 0))
    (hQ : ∀ x, (x - 3 * (8 * (r₀ + 2 * δ))) / 2 ≤ Q x) (hQ0 : ∀ x, 0 ≤ Q x)
    (hRs : 48 * (r₀ + 2 * δ) ≤ R_s u)
    (hR : R ≤ (7 / 4 * (R_p u + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8)) :
    cylinderProfile P S R_p R_s u R ≤ Q R :=
  cylinderProfile_le_of_le hP hP0
    (fun x ↦ (hdP (le_max_left x a)).trans_eq (hdPa (mem_Ici.2 (le_max_right x a))))
    (by norm_num) hS hQ hQ0 (by linarith [mul_sub_le_div_two_of_le hr₀ ha₀ ha hR_p.1]) hR
    (hR.trans ((div_mem_Icc_of_mem_Icc hr₀ ha₀ ha hw_R hR_p).2.trans hRs))

/-- **The profile below `Q` near each radius before `R_x`.** Under the hypotheses of
`cylinderProfile_le_of_le_div`, for `R < R_x` the bound `cylinderProfile P S R_p R_s u R' ≤ Q R'`
holds for every `R'` near `R`. -/
theorem eventually_cylinderProfile_le_of_lt_div {P S Q R_p R_s : ℝ → ℝ} {u R : ℝ}
    (hr₀ : 0 ≤ r₀) (ha₀ : 0 ≤ a) (ha : a ≤ δ) (hw_R : w_R ≤ δ / 100)
    (hR_p : R_p u ∈ Icc (40 * (r₀ + 2 * δ)) (40 * (r₀ + 2 * δ) + 2 * w_R))
    (hP : Differentiable ℝ P) (hP0 : EqOn P 0 (Iic 0)) (hdP : Monotone (deriv P))
    (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a)) (hS : EqOn S 0 (Iic 0))
    (hQ : ∀ x, (x - 3 * (8 * (r₀ + 2 * δ))) / 2 ≤ Q x) (hQ0 : ∀ x, 0 ≤ Q x)
    (hRs : 48 * (r₀ + 2 * δ) ≤ R_s u)
    (hR : R < (7 / 4 * (R_p u + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8)) :
    ∀ᶠ R' in 𝓝 R, cylinderProfile P S R_p R_s u R' ≤ Q R' := by
  filter_upwards [Iio_mem_nhds hR] with R' hR'
  exact cylinderProfile_le_of_le_div hr₀ ha₀ ha hw_R hR_p hP hP0 hdP hdPa hS hQ hQ0 hRs hR'.le

/-- **The profile is nonnegative before `R_x`.** For `0 ≤ r₀`, `0 ≤ a ≤ δ`, `w_R ≤ δ / 100` and
`R_p u ∈ [40 (r₀ + 2 δ), 40 (r₀ + 2 δ) + 2 w_R]`, let `P` be nonnegative and let `S` vanish on
`(-∞, 0]`. If `48 (r₀ + 2 δ) ≤ R_s u`, then `0 ≤ cylinderProfile P S R_p R_s u R` for every
`R ≤ R_x`, where `R_x = (7 / 4 (R_p u + a) + r₀ + 2 δ) / (7 / 4 - 1 / 8)`. -/
theorem cylinderProfile_nonneg_of_le_div {P S R_p R_s : ℝ → ℝ} {u R : ℝ} (hr₀ : 0 ≤ r₀)
    (ha₀ : 0 ≤ a) (ha : a ≤ δ) (hw_R : w_R ≤ δ / 100)
    (hR_p : R_p u ∈ Icc (40 * (r₀ + 2 * δ)) (40 * (r₀ + 2 * δ) + 2 * w_R))
    (hP : ∀ x, 0 ≤ P x) (hS : EqOn S 0 (Iic 0)) (hRs : 48 * (r₀ + 2 * δ) ≤ R_s u)
    (hR : R ≤ (7 / 4 * (R_p u + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8)) :
    0 ≤ cylinderProfile P S R_p R_s u R :=
  cylinderProfile_nonneg_of_le hP hS
    (hR.trans ((div_mem_Icc_of_mem_Icc hr₀ ha₀ ha hw_R hR_p).2.trans hRs))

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
  cylinderCurve_eq_add_right hw_Q c hV <| by
    simpa only [cylinderProfile_def] using
      cylinderProfile_le_of_le_div hr₀ ha₀ ha hw_R hR_p hP hP0 hdP hdPa hS hQ hQ0 hRs hR

/-! ### The straight part, before `R_s u`

These hold in both cases of the crossing: they ask only that `R < R_s u`, so that `S` adds
nothing near `R`, and that `P_u ≤ Q` near `R`. -/

/-- **The slope of the curve on its straight part.** Where the step `V u` vanishes, let `P` be
differentiable with slope `7 / 4` on `[a, ∞)`, and let `S` vanish on `(-∞, 0]`. At every `R` with
`R_p u + a < R < R_s u` near which `P (R' - R_p u) + S (R' - R_s u) ≤ Q R'`, the curve with the
profile `P_u R = P (R - R_p u) + S (R - R_s u)` has derivative `7 / 4` in `R`. -/
theorem hasDerivAt_cylinderCurve_of_lt_of_lt {w_Q : ℝ} (hw_Q : 0 < w_Q)
    {c V Q P S R_p R_s : ℝ → ℝ} {u R : ℝ} (hP : Differentiable ℝ P)
    (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a)) (hS : EqOn S 0 (Iic 0))
    (hPQ : ∀ᶠ R' in 𝓝 R, P (R' - R_p u) + S (R' - R_s u) ≤ Q R') (hV : V u = 0)
    (hRa : R_p u + a < R) (hRs : R < R_s u) :
    HasDerivAt (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u) (7 / 4)
      R := by
  -- Near `R`, the curve is `c u + P (· - R_p u)`, as `S` vanishes below `R_s u`.
  have he : cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u =ᶠ[𝓝 R]
      fun R' ↦ c u + P (R' - R_p u) := by
    filter_upwards [hPQ, Iio_mem_nhds hRs] with R' h₁ h₂
    have e := cylinderProfile_eq_of_le (P := P) (R_p := R_p) hS (mem_Iio.1 h₂).le
    simp only [cylinderProfile_def] at e
    rw [cylinderCurve_eq_add_right hw_Q c hV h₁, e]
  have hd := (hP (R - R_p u)).hasDerivAt
  rw [hdPa (mem_Ici.2 (by linarith))] at hd
  exact ((hd.comp_sub_const R (R_p u)).const_add (c u)).congr_of_eventuallyEq he

/-- **The criterion over `R` on the straight part.** Where the step `V u` vanishes, with
`0 < c u`, let `P` be differentiable, vanish on `(-∞, 0]`, and have monotone slope equal to
`7 / 4` on `[a, ∞)`, and let `S` vanish on `(-∞, 0]`. Let `0 ≤ a`,
`40 (r₀ + 2 δ) ≤ R_p u` and `R_p u + a < R < R_s u`, and let
`P (R' - R_p u) + S (R' - R_s u) ≤ Q R'` near `R`. If the curve is below `R / 8 + r₀ + 2 δ` at
`R`, then it satisfies the criterion over `R` at `R`: near `R` it is `c u + P_u`, with
`P_u' = 7 / 4` and `P_u'' = 0`, and `7 / 4 q < R` and `(7 / 4)³ q < R`. -/
theorem isConvexShapeOverRAt_cylinderCurve_of_lt_of_lt {w_Q : ℝ} (hw_Q : 0 < w_Q)
    {c V Q P S R_p R_s : ℝ → ℝ} {u R : ℝ} (ha₀ : 0 ≤ a)
    (hR_p : 40 * (r₀ + 2 * δ) ≤ R_p u) (hP : Differentiable ℝ P) (hP0 : EqOn P 0 (Iic 0))
    (hdP : Monotone (deriv P)) (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a))
    (hS : EqOn S 0 (Iic 0)) (hPQ : ∀ᶠ R' in 𝓝 R, P (R' - R_p u) + S (R' - R_s u) ≤ Q R')
    (hV : V u = 0) (hc : 0 < c u) (hRa : R_p u + a < R) (hRs : R < R_s u)
    (hq : cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R <
      R / 8 + r₀ + 2 * δ) :
    IsConvexShapeOverRAt
      (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u) R := by
  rw [cylinderCurve_eq_add_right hw_Q c hV hPQ.self_of_nhds] at hq
  -- Near `R`, the profile is `P (· - R_p u)`, and its slope is `7 / 4`.
  have hd : deriv (fun R' ↦ P (R' - R_p u) + S (R' - R_s u)) =ᶠ[𝓝 R] fun _ ↦ 7 / 4 := by
    filter_upwards [Iio_mem_nhds hRs, Ioi_mem_nhds hRa] with R' h₁ h₂
    have e := deriv_cylinderProfile_of_lt (P := P) (R_p := R_p) hS h₁
    simp only [cylinderProfile_def] at e
    rw [e, hdPa (mem_Ici.2 (by linarith [mem_Ioi.1 h₂]))]
  have hq₀ : 0 ≤ P (R - R_p u) + S (R - R_s u) := by
    simpa only [cylinderProfile_def] using
      cylinderProfile_nonneg_of_le (R_p := R_p) (le_of_eqOn_Iic_of_monotone_deriv hP hP0 hdP) hS
        hRs.le
  refine isConvexShapeOverRAt_cylinderCurve_of_iteratedDeriv_two_nonpos_right hw_Q c hV hPQ
    (by linarith) (by linarith) ?_ ?_ ?_
  · rw [iteratedDeriv_succ, iteratedDeriv_one, hd.deriv_eq, deriv_const]
  · rw [hd.eq_of_nhds]
    linarith
  · rw [hd.eq_of_nhds]
    linarith

/-- **The leaf on the straight part.** Under the hypotheses of
`isConvexShapeOverRAt_cylinderCurve_of_lt_of_lt` but the bound on the curve, let `0 ≤ r₀`, and
let `0 < w` with `2 w ≤ δ`. Let `g` and the curve `q u` be `C²` at `R`, and let `g` satisfy the
criterion over `R` at `R`, with `δ ≤ g R ≤ R / 8 + r₀ + δ` and `|g' R| ≤ 31 / 20`.
Then the leaf `R ↦ smoothedMin w (g R) (q u R)` satisfies the criterion over `R` at `R`. Where
`|q u R - g R| ≤ w`, the curve satisfies it by `isConvexShapeOverRAt_cylinderCurve_of_lt_of_lt`,
both curves are at least `w`, and `w (|g' R| + 7 / 4) ≤ 2 R`, so
`isConvexShapeOverRAt_smoothedMin` applies. -/
theorem isConvexShapeOverRAt_smoothedMin_cylinderCurve_of_lt_of_lt {w_Q w : ℝ} (hw_Q : 0 < w_Q)
    {c V Q P S R_p R_s g : ℝ → ℝ} {u R : ℝ} (hr₀ : 0 ≤ r₀) (ha₀ : 0 ≤ a)
    (hR_p : 40 * (r₀ + 2 * δ) ≤ R_p u) (hP : Differentiable ℝ P) (hP0 : EqOn P 0 (Iic 0))
    (hdP : Monotone (deriv P)) (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a))
    (hS : EqOn S 0 (Iic 0)) (hPQ : ∀ᶠ R' in 𝓝 R, P (R' - R_p u) + S (R' - R_s u) ≤ Q R')
    (hV : V u = 0) (hc : 0 < c u) (hw : 0 < w) (hwδ : 2 * w ≤ δ) (hRa : R_p u + a < R)
    (hRs : R < R_s u)
    (hq : ContDiffAt ℝ 2 (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u) R)
    (hg : ContDiffAt ℝ 2 g R) (hgc : IsConvexShapeOverRAt g R) (hgδ : δ ≤ g R)
    (hgR : g R ≤ R / 8 + r₀ + δ) (hdg : |deriv g R| ≤ 31 / 20) :
    IsConvexShapeOverRAt (fun R ↦ smoothedMin w (g R)
      (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R)) R := by
  have hd := (hasDerivAt_cylinderCurve_of_lt_of_lt (c := c) hw_Q hP hdPa hS hPQ hV hRa
    hRs).deriv
  refine isConvexShapeOverRAt_smoothedMin_of_imp hg hq hw (fun _ ↦ hgc) (fun h ↦
    isConvexShapeOverRAt_cylinderCurve_of_lt_of_lt hw_Q ha₀ hR_p hP hP0 hdP hdPa
      hS hPQ hV hc hRa hRs (by linarith)) fun h ↦ ?_
  obtain ⟨-, h₂⟩ := abs_le.1 h
  refine ⟨by linarith, by linarith, ?_⟩
  rw [hd, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 4)]
  nlinarith [mul_le_mul_of_nonneg_left hdg hw.le]

/-! ### The straight part, from `R_p u + a` to `R_x` -/

/-- **The curve at `R_x`.** Under the hypotheses of `cylinderCurve_eq_add_of_le_div`, with
`0 ≤ c u`, the curve at
`R_x = (7 / 4 (R_p u + a) + r₀ + 2 δ) / (7 / 4 - 1 / 8)` is at least `R_x / 8 + r₀ + 2 δ`:
there `P_u R_x ≥ 7 / 4 (R_x - R_p u - a)`, which is `R_x / 8 + r₀ + 2 δ`. -/
theorem div_add_add_two_mul_le_cylinderCurve {w_Q : ℝ} (hw_Q : 0 < w_Q)
    {c V Q P S R_p R_s : ℝ → ℝ} {u : ℝ} (hr₀ : 0 ≤ r₀) (ha₀ : 0 ≤ a) (ha : a ≤ δ)
    (hw_R : w_R ≤ δ / 100)
    (hR_p : R_p u ∈ Icc (40 * (r₀ + 2 * δ)) (40 * (r₀ + 2 * δ) + 2 * w_R))
    (hP : Differentiable ℝ P) (hP0 : EqOn P 0 (Iic 0)) (hdP : Monotone (deriv P))
    (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a)) (hS : EqOn S 0 (Iic 0))
    (hQ : ∀ x, (x - 3 * (8 * (r₀ + 2 * δ))) / 2 ≤ Q x) (hQ0 : ∀ x, 0 ≤ Q x)
    (hRs : 48 * (r₀ + 2 * δ) ≤ R_s u) (hV : V u = 0) (hc : 0 ≤ c u) :
    (7 / 4 * (R_p u + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8) / 8 + r₀ + 2 * δ ≤
      cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u
        ((7 / 4 * (R_p u + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8)) := by
  have hx := div_mem_Icc_of_mem_Icc hr₀ ha₀ ha hw_R hR_p
  have e := cylinderProfile_eq_of_le (P := P) (R_p := R_p) (R_s := R_s) (u := u)
    (R := (7 / 4 * (R_p u + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8)) hS (by linarith [hx.2])
  simp only [cylinderProfile_def] at e
  rw [cylinderCurve_eq_add_of_le_div hw_Q hr₀ ha₀ ha hw_R hR_p hP hP0 hdP hdPa hS hQ hQ0 hRs hV
    le_rfl, e]
  set R_x := (7 / 4 * (R_p u + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8) with hR_x
  -- The slope of `P` is `7 / 4` from `a` on.
  have hPx := add_mul_sub_le_of_le_deriv_Ioi hP.continuous.continuousOn hP.differentiableOn
    (fun y hy ↦ (hdPa (mem_Ici_of_Ioi hy)).ge) (show a ≤ R_x - R_p u by linarith [hx.1])
  have e : 7 / 4 * (R_x - R_p u - a) = R_x / 8 + r₀ + 2 * δ := by
    rw [hR_x]
    field_simp
    ring
  linarith [le_of_eqOn_Iic_of_monotone_deriv (c := 0) hP hP0 hdP a]

/-- **The criterion over `R` on the straight part.** Under the hypotheses of
`cylinderCurve_eq_add_of_le_div`, with `0 < c u`, let
`R_p u + a < R < R_x`, where `R_x = (7 / 4 (R_p u + a) + r₀ + 2 δ) / (7 / 4 - 1 / 8)`. If the
curve is below `R / 8 + r₀ + 2 δ` at `R`, then it satisfies the criterion over `R` at `R`: near
`R` it is `c u + P_u`, with `P_u' = 7 / 4` and `P_u'' = 0`, and `R ≥ 40 (r₀ + 2 δ)` gives
`7 / 4 q < R` and `(7 / 4)³ q < R`. The bound on the curve holds where it is below `g + w`, for
`g ≤ R / 8 + r₀ + δ` (as `leafOverR_le` gives for the leaf over `R`) and `w ≤ δ`. -/
theorem isConvexShapeOverRAt_cylinderCurve_of_lt_add {w_Q : ℝ} (hw_Q : 0 < w_Q)
    {c V Q P S R_p R_s : ℝ → ℝ} {u R : ℝ} (hr₀ : 0 ≤ r₀) (ha₀ : 0 ≤ a) (ha : a ≤ δ)
    (hw_R : w_R ≤ δ / 100)
    (hR_p : R_p u ∈ Icc (40 * (r₀ + 2 * δ)) (40 * (r₀ + 2 * δ) + 2 * w_R))
    (hP : Differentiable ℝ P) (hP0 : EqOn P 0 (Iic 0)) (hdP : Monotone (deriv P))
    (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a)) (hS : EqOn S 0 (Iic 0))
    (hQ : ∀ x, (x - 3 * (8 * (r₀ + 2 * δ))) / 2 ≤ Q x) (hQ0 : ∀ x, 0 ≤ Q x)
    (hRs : 48 * (r₀ + 2 * δ) ≤ R_s u) (hV : V u = 0) (hc : 0 < c u) (hRa : R_p u + a < R)
    (hR : R < (7 / 4 * (R_p u + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8))
    (hq : cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R <
      R / 8 + r₀ + 2 * δ) :
    IsConvexShapeOverRAt
      (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u) R := by
  have hx := div_mem_Icc_of_mem_Icc hr₀ ha₀ ha hw_R hR_p
  exact isConvexShapeOverRAt_cylinderCurve_of_lt_of_lt hw_Q ha₀ hR_p.1 hP hP0 hdP hdPa hS
    (by simpa only [cylinderProfile_def] using
      eventually_cylinderProfile_le_of_lt_div hr₀ ha₀ ha hw_R hR_p hP hP0 hdP hdPa hS hQ hQ0 hRs hR)
    hV hc hRa (by linarith [hx.2]) hq

/-! ### The leaf up to `R_x` -/

/-- **The slope of the curve on the straight part.** Under the hypotheses of
`cylinderCurve_eq_add_of_le_div`, at every `R` with `R_p u + a < R < R_x`, where
`R_x = (7 / 4 (R_p u + a) + r₀ + 2 δ) / (7 / 4 - 1 / 8)`, the curve has derivative `7 / 4` in `R`:
near `R` it is `c u + P (· - R_p u)`. -/
theorem hasDerivAt_cylinderCurve_of_lt_div {w_Q : ℝ} (hw_Q : 0 < w_Q)
    {c V Q P S R_p R_s : ℝ → ℝ} {u R : ℝ} (hr₀ : 0 ≤ r₀) (ha₀ : 0 ≤ a) (ha : a ≤ δ)
    (hw_R : w_R ≤ δ / 100)
    (hR_p : R_p u ∈ Icc (40 * (r₀ + 2 * δ)) (40 * (r₀ + 2 * δ) + 2 * w_R))
    (hP : Differentiable ℝ P) (hP0 : EqOn P 0 (Iic 0)) (hdP : Monotone (deriv P))
    (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a)) (hS : EqOn S 0 (Iic 0))
    (hQ : ∀ x, (x - 3 * (8 * (r₀ + 2 * δ))) / 2 ≤ Q x) (hQ0 : ∀ x, 0 ≤ Q x)
    (hRs : 48 * (r₀ + 2 * δ) ≤ R_s u) (hV : V u = 0) (hRa : R_p u + a < R)
    (hR : R < (7 / 4 * (R_p u + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8)) :
    HasDerivAt (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u) (7 / 4)
      R := by
  have hx := div_mem_Icc_of_mem_Icc hr₀ ha₀ ha hw_R hR_p
  exact hasDerivAt_cylinderCurve_of_lt_of_lt hw_Q hP hdPa hS
    (by simpa only [cylinderProfile_def] using
      eventually_cylinderProfile_le_of_lt_div hr₀ ha₀ ha hw_R hR_p hP hP0 hdP hdPa hS hQ hQ0 hRs hR)
    hV hRa (by linarith [hx.2])

/-- **The leaf is a shape over `R` up to `R_x`.** Under the hypotheses of
`cylinderCurve_eq_add_of_le_div`, with `0 < c u`, let `0 < w` with
`2 w ≤ δ`, and let `R_p u + a < R ≤ R_x`, where
`R_x = (7 / 4 (R_p u + a) + r₀ + 2 δ) / (7 / 4 - 1 / 8)`. Let `g` and the curve `q u` be `C²` at
`R`, and let `g` satisfy the criterion over `R` at `R`, with `δ ≤ g R ≤ R / 8 + r₀ + δ` and
`|g' R| ≤ 31 / 20`. Then the leaf `R ↦ smoothedMin w (g R) (q u R)` satisfies the criterion over
`R` at `R`. Where `|q u R - g R| ≤ w`, the curve satisfies it by
`isConvexShapeOverRAt_cylinderCurve_of_lt_add`, both curves are at least `w`, and
`w (|g' R| + 7 / 4) ≤ 2 R`, so `isConvexShapeOverRAt_smoothedMin` applies; at `R_x` the curve is
more than `w` above `g`. -/
theorem isConvexShapeOverRAt_smoothedMin_cylinderCurve_of_le_div {w_Q w : ℝ} (hw_Q : 0 < w_Q)
    {c V Q P S R_p R_s g : ℝ → ℝ} {u R : ℝ} (hr₀ : 0 ≤ r₀) (ha₀ : 0 ≤ a) (ha : a ≤ δ)
    (hw_R : w_R ≤ δ / 100)
    (hR_p : R_p u ∈ Icc (40 * (r₀ + 2 * δ)) (40 * (r₀ + 2 * δ) + 2 * w_R))
    (hP : Differentiable ℝ P) (hP0 : EqOn P 0 (Iic 0)) (hdP : Monotone (deriv P))
    (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a)) (hS : EqOn S 0 (Iic 0))
    (hQ : ∀ x, (x - 3 * (8 * (r₀ + 2 * δ))) / 2 ≤ Q x) (hQ0 : ∀ x, 0 ≤ Q x)
    (hRs : 48 * (r₀ + 2 * δ) ≤ R_s u) (hV : V u = 0) (hc : 0 < c u) (hw : 0 < w)
    (hwδ : 2 * w ≤ δ) (hRa : R_p u + a < R)
    (hR : R ≤ (7 / 4 * (R_p u + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8))
    (hq : ContDiffAt ℝ 2 (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u) R)
    (hg : ContDiffAt ℝ 2 g R) (hgc : IsConvexShapeOverRAt g R) (hgδ : δ ≤ g R)
    (hgR : g R ≤ R / 8 + r₀ + δ) (hdg : |deriv g R| ≤ 31 / 20) :
    IsConvexShapeOverRAt (fun R ↦ smoothedMin w (g R)
      (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R)) R := by
  rcases hR.lt_or_eq with hR | rfl
  · have hx := div_mem_Icc_of_mem_Icc hr₀ ha₀ ha hw_R hR_p
    exact isConvexShapeOverRAt_smoothedMin_cylinderCurve_of_lt_of_lt hw_Q hr₀ ha₀ hR_p.1 hP hP0
      hdP hdPa hS
      (by simpa only [cylinderProfile_def] using
        eventually_cylinderProfile_le_of_lt_div hr₀ ha₀ ha hw_R hR_p hP hP0 hdP hdPa hS hQ hQ0 hRs
            hR)
      hV hc hw hwδ hRa (by linarith [hx.2]) hq hg hgc hgδ hgR hdg
  · -- At `R_x` the curve is at least `R_x / 8 + r₀ + 2 δ`, more than `w` above `g`.
    have hx := div_add_add_two_mul_le_cylinderCurve hw_Q hr₀ ha₀ ha hw_R hR_p hP hP0 hdP hdPa
      hS hQ hQ0 hRs hV hc.le
    exact hgc.congr_of_eventuallyEq (smoothedMin_eventuallyEq_left_of_continuousAt hw
      hg.continuousAt hq.continuousAt (by linarith))

/-- **The leaf is low up to `R_x`.** For `0 ≤ r₀`, `0 ≤ a ≤ δ`, `w_R ≤ δ / 100` and
`R_p u ∈ [40 (r₀ + 2 δ), 40 (r₀ + 2 δ) + 2 w_R]`, let `0 < w_Q ≤ w / 1000` and `w ≤ δ / 16`, let
`P` be nondecreasing with `P a ≤ 7 δ / 8`, let `S` vanish on `(-∞, 0]`, and let `c u ≤ δ / 32`,
`V u ≤ 2 w_Q + δ / 160` and `48 (r₀ + 2 δ) ≤ R_s u`. Let `R ≤ R_x`, where
`R_x = (7 / 4 (R_p u + a) + r₀ + 2 δ) / (7 / 4 - 1 / 8)`, and let `g R ≤ R / 8 + r₀ + δ` if
`R_p u + a ≤ R`. Then the leaf `smoothedMin w (g R) (q u R)` is at most `7 r₀ + 13 δ`, which is
`C_L / 8 + r₀ + δ` for `C_L = 48 (r₀ + 2 δ)`: up to `R_p u + a` the curve is below `δ - w`, and
beyond, `g R ≤ R_x / 8 + r₀ + δ`. -/
theorem smoothedMin_cylinderCurve_le_of_le_div {w_Q w : ℝ} (hw_Q : 0 < w_Q)
    (hw_Qw : w_Q ≤ w / 1000) (hwδ : w ≤ δ / 16) {c V Q P S R_p R_s g : ℝ → ℝ} {u R : ℝ}
    (hr₀ : 0 ≤ r₀) (ha₀ : 0 ≤ a) (ha : a ≤ δ) (hw_R : w_R ≤ δ / 100)
    (hR_p : R_p u ∈ Icc (40 * (r₀ + 2 * δ)) (40 * (r₀ + 2 * δ) + 2 * w_R))
    (hP : Monotone P) (hPa : P a ≤ 7 * δ / 8) (hS : EqOn S 0 (Iic 0)) (hc : c u ≤ δ / 32)
    (hV : V u ≤ 2 * w_Q + δ / 160) (hRs : 48 * (r₀ + 2 * δ) ≤ R_s u)
    (hR : R ≤ (7 / 4 * (R_p u + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8))
    (hg : R_p u + a ≤ R → g R ≤ R / 8 + r₀ + δ) :
    smoothedMin w (g R)
      (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R) ≤
        7 * r₀ + 13 * δ := by
  have hw : 0 < w := by linarith
  have hx := div_mem_Icc_of_mem_Icc hr₀ ha₀ ha hw_R hR_p
  rcases le_total R (R_p u + a) with h | h
  · linarith [smoothedMin_cylinderCurve_lt_sub_of_le_add (g := g) (Q := Q) (R_s := R_s) hw_Q
      hw_Qw hwδ hP hS hPa hc hV h (by linarith [hx.2])]
  · linarith [smoothedMin_le_left hw (g R)
      (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R), hg h, hx.2]

/-- **The leaf is below `γ` up to `R_x`.** Under the hypotheses of
`smoothedMin_cylinderCurve_le_of_le_div`, if `8 r₀ < γ` and `104 δ < γ`, the leaf
`smoothedMin w (g R) (q u R)` is below `γ` at every `R ≤ R_x`; so every point where it is at
least `γ` lies beyond `R_x`. -/
theorem smoothedMin_cylinderCurve_lt_of_le_div {w_Q w γ : ℝ} (hw_Q : 0 < w_Q)
    (hw_Qw : w_Q ≤ w / 1000) (hwδ : w ≤ δ / 16) {c V Q P S R_p R_s g : ℝ → ℝ} {u R : ℝ}
    (hr₀ : 0 ≤ r₀) (ha₀ : 0 ≤ a) (ha : a ≤ δ) (hw_R : w_R ≤ δ / 100)
    (hR_p : R_p u ∈ Icc (40 * (r₀ + 2 * δ)) (40 * (r₀ + 2 * δ) + 2 * w_R))
    (hP : Monotone P) (hPa : P a ≤ 7 * δ / 8) (hS : EqOn S 0 (Iic 0)) (hc : c u ≤ δ / 32)
    (hV : V u ≤ 2 * w_Q + δ / 160) (hRs : 48 * (r₀ + 2 * δ) ≤ R_s u)
    (hR : R ≤ (7 / 4 * (R_p u + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8))
    (hg : R_p u + a ≤ R → g R ≤ R / 8 + r₀ + δ) (hγr₀ : 8 * r₀ < γ) (hγδ : 104 * δ < γ) :
    smoothedMin w (g R)
      (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R) < γ := by
  linarith [smoothedMin_cylinderCurve_le_of_le_div (Q := Q) hw_Q hw_Qw hwδ hr₀ ha₀ ha hw_R hR_p hP
    hPa hS hc hV hRs hR hg]

/-! ### The second case of the crossing

The leaves with `R_a u - a > R_T + w_R`. Then `R_p u = R_a u - a`, by `smoothedMax_eq_right`, so
the straight part of `c u + P_u` starts at `R_p u + a = R_a u`, and `R_p u ≥ 40 (r₀ + 2 δ)`. The
crossing ends before `R_p u + a + 6 δ / 5`, where `S` starts (`R_s u ≥ R_p u + a + 6 δ / 5`, by
`le_smoothedMax_right`). -/

/-- **The profile below `Q` in the second case.** For `0 ≤ r₀`, `0 ≤ a ≤ δ` and
`40 (r₀ + 2 δ) ≤ R_p u`, let `P` be differentiable, vanish on `(-∞, 0]`, and have monotone slope
equal to `7 / 4` on `[a, ∞)`, let `S` vanish on `(-∞, 0]`, and let `Q` be nonnegative with
`(x - 3 (8 (r₀ + 2 δ))) / 2 ≤ Q x`. If `R_p u + a + 6 δ / 5 ≤ R_s u`, then
`cylinderProfile P S R_p R_s u R ≤ Q R` for every `R ≤ R_p u + a + 6 δ / 5`. -/
theorem cylinderProfile_le_of_le_add_add_div {P S Q R_p R_s : ℝ → ℝ} {u R : ℝ} (hr₀ : 0 ≤ r₀)
    (ha₀ : 0 ≤ a) (ha : a ≤ δ) (hR_p : 40 * (r₀ + 2 * δ) ≤ R_p u) (hP : Differentiable ℝ P)
    (hP0 : EqOn P 0 (Iic 0)) (hdP : Monotone (deriv P))
    (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a)) (hS : EqOn S 0 (Iic 0))
    (hQ : ∀ x, (x - 3 * (8 * (r₀ + 2 * δ))) / 2 ≤ Q x) (hQ0 : ∀ x, 0 ≤ Q x)
    (hRs : R_p u + a + 6 * δ / 5 ≤ R_s u) (hR : R ≤ R_p u + a + 6 * δ / 5) :
    cylinderProfile P S R_p R_s u R ≤ Q R :=
  cylinderProfile_le_of_le hP hP0
    (fun x ↦ (hdP (le_max_left x a)).trans_eq (hdPa (mem_Ici.2 (le_max_right x a))))
    (by norm_num) hS hQ hQ0 (by linarith) hR (hR.trans hRs)

/-- **The profile below `Q` near each radius, in the second case.** Under the hypotheses of
`cylinderProfile_le_of_le_add_add_div`, for `R < R_p u + a + 6 δ / 5` the bound
`cylinderProfile P S R_p R_s u R' ≤ Q R'` holds for every `R'` near `R`. -/
theorem eventually_cylinderProfile_le_of_lt_add_add_div {P S Q R_p R_s : ℝ → ℝ} {u R : ℝ}
    (hr₀ : 0 ≤ r₀) (ha₀ : 0 ≤ a) (ha : a ≤ δ) (hR_p : 40 * (r₀ + 2 * δ) ≤ R_p u)
    (hP : Differentiable ℝ P) (hP0 : EqOn P 0 (Iic 0)) (hdP : Monotone (deriv P))
    (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a)) (hS : EqOn S 0 (Iic 0))
    (hQ : ∀ x, (x - 3 * (8 * (r₀ + 2 * δ))) / 2 ≤ Q x) (hQ0 : ∀ x, 0 ≤ Q x)
    (hRs : R_p u + a + 6 * δ / 5 ≤ R_s u) (hR : R < R_p u + a + 6 * δ / 5) :
    ∀ᶠ R' in 𝓝 R, cylinderProfile P S R_p R_s u R' ≤ Q R' := by
  filter_upwards [Iio_mem_nhds hR] with R' hR'
  exact cylinderProfile_le_of_le_add_add_div hr₀ ha₀ ha hR_p hP hP0 hdP hdPa hS hQ hQ0 hRs hR'.le

/-- **The curve in the second case.** Where the step `V u` vanishes, under the hypotheses of
`cylinderProfile_le_of_le_add_add_div` for `R_p u` and `R_s u`, the curve with the profile
`P_u R = P (R - R_p u) + S (R - R_s u)` is `c u + P (R - R_p u)` at every
`R ≤ R_p u + a + 6 δ / 5`. -/
theorem cylinderCurve_eq_add_of_le_add_add_div {w_Q : ℝ} (hw_Q : 0 < w_Q)
    {c V Q P S R_p R_s : ℝ → ℝ} {u R : ℝ} (hr₀ : 0 ≤ r₀) (ha₀ : 0 ≤ a) (ha : a ≤ δ)
    (hR_p : 40 * (r₀ + 2 * δ) ≤ R_p u) (hP : Differentiable ℝ P) (hP0 : EqOn P 0 (Iic 0))
    (hdP : Monotone (deriv P)) (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a))
    (hS : EqOn S 0 (Iic 0)) (hQ : ∀ x, (x - 3 * (8 * (r₀ + 2 * δ))) / 2 ≤ Q x)
    (hQ0 : ∀ x, 0 ≤ Q x) (hRs : R_p u + a + 6 * δ / 5 ≤ R_s u) (hV : V u = 0)
    (hR : R ≤ R_p u + a + 6 * δ / 5) :
    cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R =
      c u + P (R - R_p u) := by
  have h := cylinderProfile_le_of_le_add_add_div hr₀ ha₀ ha hR_p hP hP0 hdP hdPa hS hQ hQ0 hRs hR
  have e := cylinderProfile_eq_of_le (P := P) (R_p := R_p) hS (hR.trans hRs)
  simp only [cylinderProfile_def] at h e
  rw [cylinderCurve_eq_add_right hw_Q c hV h, e]

/-- **The curve rises at slope `7 / 4` in the second case.** Under the hypotheses of
`cylinderCurve_eq_add_of_le_add_add_div`, for `R_p u + a ≤ R ≤ R_p u + a + 6 δ / 5` the curve is
at least `c u + P a + 7 / 4 (R - (R_p u + a))`. -/
theorem add_add_mul_sub_le_cylinderCurve {w_Q : ℝ} (hw_Q : 0 < w_Q)
    {c V Q P S R_p R_s : ℝ → ℝ} {u R : ℝ} (hr₀ : 0 ≤ r₀) (ha₀ : 0 ≤ a) (ha : a ≤ δ)
    (hR_p : 40 * (r₀ + 2 * δ) ≤ R_p u) (hP : Differentiable ℝ P) (hP0 : EqOn P 0 (Iic 0))
    (hdP : Monotone (deriv P)) (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a))
    (hS : EqOn S 0 (Iic 0)) (hQ : ∀ x, (x - 3 * (8 * (r₀ + 2 * δ))) / 2 ≤ Q x)
    (hQ0 : ∀ x, 0 ≤ Q x) (hRs : R_p u + a + 6 * δ / 5 ≤ R_s u) (hV : V u = 0)
    (hR : R ∈ Icc (R_p u + a) (R_p u + a + 6 * δ / 5)) :
    c u + P a + 7 / 4 * (R - (R_p u + a)) ≤
      cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R := by
  rw [cylinderCurve_eq_add_of_le_add_add_div hw_Q hr₀ ha₀ ha hR_p hP hP0 hdP hdPa hS hQ hQ0 hRs hV
    hR.2]
  -- The slope of `P` is `7 / 4` from `a` on.
  linarith [add_mul_sub_le_of_le_deriv_Ioi hP.continuous.continuousOn hP.differentiableOn
    (fun y hy ↦ (hdPa (mem_Ici_of_Ioi hy)).ge) (show a ≤ R - R_p u by linarith [hR.1])]

/-- **The crossing in the second case.** Under the hypotheses of
`cylinderCurve_eq_add_of_le_add_add_div`, let `0 ≤ c u`, `3 δ / 5 ≤ P a` and `w ≤ δ / 16`. Let
`R_p u + a + 23 δ / 20 ≤ R ≤ R_p u + a + 6 δ / 5`, and let
`y ≤ 5 δ / 4 + 15 / 14 (R - (R_p u + a))`. This holds for the value `y` at `R` of the leaf over
`R`, which starts at `rₐ = 5 δ / 4` at `R_a u = R_p u + a` and has slope at most `15 / 14` below
`3 δ` (`leafOverR_mem_Ioc_and_le_add_div` with `m = 14 / 15`). Then `y + 2 w` is at most the
curve at `R`: the gap closes at rate at least `7 / 4 - 15 / 14`. -/
theorem add_two_mul_le_cylinderCurve {w_Q w y : ℝ} (hw_Q : 0 < w_Q)
    {c V Q P S R_p R_s : ℝ → ℝ} {u R : ℝ} (hr₀ : 0 ≤ r₀) (ha₀ : 0 ≤ a) (ha : a ≤ δ)
    (hR_p : 40 * (r₀ + 2 * δ) ≤ R_p u) (hP : Differentiable ℝ P) (hP0 : EqOn P 0 (Iic 0))
    (hdP : Monotone (deriv P)) (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a))
    (hS : EqOn S 0 (Iic 0)) (hQ : ∀ x, (x - 3 * (8 * (r₀ + 2 * δ))) / 2 ≤ Q x)
    (hQ0 : ∀ x, 0 ≤ Q x) (hRs : R_p u + a + 6 * δ / 5 ≤ R_s u) (hV : V u = 0) (hc : 0 ≤ c u)
    (hPa : 3 * δ / 5 ≤ P a) (hwδ : w ≤ δ / 16)
    (hR : R ∈ Icc (R_p u + a + 23 * δ / 20) (R_p u + a + 6 * δ / 5))
    (hy : y ≤ 5 * δ / 4 + 15 / 14 * (R - (R_p u + a))) :
    y + 2 * w ≤ cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R := by
  linarith [add_add_mul_sub_le_cylinderCurve (c := c) hw_Q hr₀ ha₀ ha hR_p hP hP0 hdP hdPa hS hQ
    hQ0 hRs hV ⟨by linarith [hR.1], hR.2⟩, hR.1]

/-- **The leaf is a shape over `R` in the second case.** Under the hypotheses of
`cylinderCurve_eq_add_of_le_add_add_div`, with `0 < c u`, let `0 < w` with `2 w ≤ δ`, and let
`R_p u + a < R < R_p u + a + 6 δ / 5`. Let `g` and the curve `q u` be `C²` at `R`, and let `g`
satisfy the criterion over `R` at `R`, with `δ ≤ g R ≤ R / 8 + r₀ + δ` and `|g' R| ≤ 31 / 20`.
Then the leaf `R ↦ smoothedMin w (g R) (q u R)` satisfies the criterion over `R` at `R`, by
`isConvexShapeOverRAt_smoothedMin_cylinderCurve_of_lt_of_lt`. -/
theorem isConvexShapeOverRAt_smoothedMin_cylinderCurve_of_lt_add_add_div {w_Q w : ℝ}
    (hw_Q : 0 < w_Q) {c V Q P S R_p R_s g : ℝ → ℝ} {u R : ℝ} (hr₀ : 0 ≤ r₀) (ha₀ : 0 ≤ a)
    (ha : a ≤ δ) (hR_p : 40 * (r₀ + 2 * δ) ≤ R_p u) (hP : Differentiable ℝ P)
    (hP0 : EqOn P 0 (Iic 0)) (hdP : Monotone (deriv P))
    (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a)) (hS : EqOn S 0 (Iic 0))
    (hQ : ∀ x, (x - 3 * (8 * (r₀ + 2 * δ))) / 2 ≤ Q x) (hQ0 : ∀ x, 0 ≤ Q x)
    (hRs : R_p u + a + 6 * δ / 5 ≤ R_s u) (hV : V u = 0) (hc : 0 < c u) (hw : 0 < w)
    (hwδ : 2 * w ≤ δ) (hRa : R_p u + a < R) (hR : R < R_p u + a + 6 * δ / 5)
    (hq : ContDiffAt ℝ 2 (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u) R)
    (hg : ContDiffAt ℝ 2 g R) (hgc : IsConvexShapeOverRAt g R) (hgδ : δ ≤ g R)
    (hgR : g R ≤ R / 8 + r₀ + δ) (hdg : |deriv g R| ≤ 31 / 20) :
    IsConvexShapeOverRAt (fun R ↦ smoothedMin w (g R)
      (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R)) R :=
  isConvexShapeOverRAt_smoothedMin_cylinderCurve_of_lt_of_lt hw_Q hr₀ ha₀ hR_p hP hP0 hdP hdPa hS
    (by simpa only [cylinderProfile_def] using
      eventually_cylinderProfile_le_of_lt_add_add_div hr₀ ha₀ ha hR_p hP hP0 hdP hdPa hS hQ hQ0 hRs
          hR) hV hc hw hwδ hRa (hR.trans_le hRs) hq hg hgc hgδ hgR hdg

/-! ### After the crossing, for good

From the end of the crossing on, `R_x` in the first case and `R_p u + a + 23 δ / 20` in the
second, the curve stays at least `w` above the leaf over `R`, so the leaf is the leaf over `R`
there (`smoothedMin_eq_left`). Both arguments of the smoothed minimum in the curve are then above
`g + w`: `Q` as `Q - g ≥ 3 R / 8 - 3 R_q / 2 - r₀ - δ` for `R ≥ R_T`, and `c u + P_u` as its gap
to `g` grows. -/

/-- **The curve above `g + w`.** Where the step `V u` vanishes, let `R₀ ≤ R`, let
`R ↦ c u + P u R - g R` be monotone on `[R₀, ∞)` with `g R₀ + w + w_Q / 2 ≤ c u + P u R₀`, and let
`g R + w ≤ c u + Q R + w_Q / 2`. Then `g R + w` is at most the curve of width `w_Q` at
`R`, which is at least `c u + min (Q R + w_Q) (P u R) - w_Q / 2`. -/
theorem add_le_cylinderCurve_of_monotoneOn {w_Q w R₀ R : ℝ} (hw_Q : 0 < w_Q)
    {c V Q g : ℝ → ℝ} {P : ℝ → ℝ → ℝ} {u : ℝ} (hV : V u = 0)
    (hmono : MonotoneOn (fun R ↦ c u + P u R - g R) (Ici R₀))
    (h₀ : g R₀ + w + w_Q / 2 ≤ c u + P u R₀)
    (hQ : g R + w ≤ c u + Q R + w_Q / 2) (hR : R₀ ≤ R) :
    g R + w ≤ cylinderCurve w_Q c V Q P u R := by
  rw [cylinderCurve_eq_of_step_eq_zero hw_Q c hV]
  have h₂ : c u + P u R₀ - g R₀ ≤ c u + P u R - g R :=
    hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hR) hR
  linarith [le_smoothedMin_of_add_le (c := g R + w - c u) hw_Q (a := Q R + w_Q) (b := P u R)
    (by linarith) (by linarith)]

/-- **The gap to a gentler curve grows past the bend.** Let `P` be differentiable with slope
`7 / 4` on `[a, ∞)`, and `S` differentiable with nonnegative slope, at least `M₀ - 7 / 4` on
`[δ / 5, ∞)`. Let `R_p u + a ≤ R₀` and `R_s u + δ / 5 ≤ R₃`, and let `g` be continuous on
`[R₀, ∞)` and differentiable on `(R₀, ∞)`, with slope at most `7 / 4` on `(R₀, R₃)` and at most
`M₀` on `[R₃, ∞) ∩ (R₀, ∞)`. Then `R ↦ c + cylinderProfile P S R_p R_s u R - g R` is monotone
on `[R₀, ∞)`. -/
theorem monotoneOn_add_cylinderProfile_sub {P S g R_p R_s : ℝ → ℝ} {c M₀ u R₀ R₃ : ℝ}
    (hP : Differentiable ℝ P) (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a))
    (hSd : Differentiable ℝ S) (hS0 : ∀ x, 0 ≤ deriv S x)
    (hS' : ∀ x, δ / 5 ≤ x → M₀ - 7 / 4 ≤ deriv S x) (hR₀ : R_p u + a ≤ R₀)
    (hR₃ : R_s u + δ / 5 ≤ R₃) (hg : ContinuousOn g (Ici R₀))
    (hg' : DifferentiableOn ℝ g (Ioi R₀)) (hdg : ∀ R ∈ Ioo R₀ R₃, deriv g R ≤ 7 / 4)
    (hdg' : ∀ R, R₀ < R → R₃ ≤ R → deriv g R ≤ M₀) :
    MonotoneOn (fun R ↦ c + cylinderProfile P S R_p R_s u R - g R) (Ici R₀) := by
  have hd : ∀ x ∈ interior (Ici R₀), deriv g x ≤ deriv P (x - R_p u) + deriv S (x - R_s u) := by
    intro x hx
    rw [interior_Ici, mem_Ioi] at hx
    rw [hdPa (mem_Ici.2 (by linarith : a ≤ x - R_p u))]
    rcases lt_or_ge x R₃ with h | h
    · linarith [hdg x ⟨hx, h⟩, hS0 (x - R_s u)]
    · linarith [hdg' x hx h, hS' (x - R_s u) (by linarith)]
  simpa only [add_sub_assoc] using
    (monotoneOn_cylinderProfile_sub hP hSd (convex_Ici R₀) hg (by rwa [interior_Ici]) hd).const_add
      c

/-- **`Q` above the leaf over `R`.** For `0 ≤ r₀`, `0 ≤ δ`, `0 ≤ c`, `0 ≤ w_Q` and `2 w ≤ δ`,
let `R ≥ 40 (r₀ + 2 δ)`, `(R - 3 (8 (r₀ + 2 δ))) / 2 ≤ Q R` and `g R ≤ R / 8 + r₀ + δ`. Then
`g R + w ≤ c + Q R + w_Q / 2`: the gap `Q R - g R` is at least
`3 R / 8 - 3 R_q / 2 - r₀ - δ ≥ 2 r₀ + 5 δ`, with `R_q = 8 (r₀ + 2 δ)`. -/
theorem add_le_add_add_div {w_Q w R c : ℝ} {Q g : ℝ → ℝ} (hr₀ : 0 ≤ r₀)
    (hδ : 0 ≤ δ) (hR : 40 * (r₀ + 2 * δ) ≤ R) (hQ : (R - 3 * (8 * (r₀ + 2 * δ))) / 2 ≤ Q R)
    (hc : 0 ≤ c) (hw_Q : 0 ≤ w_Q) (hwδ : 2 * w ≤ δ) (hgR : g R ≤ R / 8 + r₀ + δ) :
    g R + w ≤ c + Q R + w_Q / 2 := by
  linarith

/-- **The leaf after the crossing, first case.** Under the hypotheses of
`div_add_add_two_mul_le_cylinderCurve`, let `S` be differentiable with nonnegative slope, let
`0 < w`, `w_Q ≤ w` and `2 w ≤ δ`, and let `g` be continuous on `[R_x, ∞)` and differentiable on
`(R_x, ∞)`, with slope at most `7 / 4` and `g R ≤ R / 8 + r₀ + δ` there, where
`R_x = (7 / 4 (R_p u + a) + r₀ + 2 δ) / (7 / 4 - 1 / 8)`. This holds for the leaf over `R` of a
leaf `u ≤ u_B - ε` (`deriv_leafOverR_lt_of_le_sub`, `leafOverR_le`). Then from `R_x` on the leaf
`R ↦ smoothedMin w (g R) (q u R)` is `g`. -/
theorem smoothedMin_cylinderCurve_eq_of_div_le {w_Q w : ℝ} (hw_Q : 0 < w_Q)
    {c V Q P S R_p R_s g : ℝ → ℝ} {u R : ℝ} (hr₀ : 0 ≤ r₀) (ha₀ : 0 ≤ a) (ha : a ≤ δ)
    (hw_R : w_R ≤ δ / 100)
    (hR_p : R_p u ∈ Icc (40 * (r₀ + 2 * δ)) (40 * (r₀ + 2 * δ) + 2 * w_R))
    (hP : Differentiable ℝ P) (hP0 : EqOn P 0 (Iic 0)) (hdP : Monotone (deriv P))
    (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a)) (hS : EqOn S 0 (Iic 0))
    (hSd : Differentiable ℝ S) (hS0 : ∀ x, 0 ≤ deriv S x)
    (hQ : ∀ x, (x - 3 * (8 * (r₀ + 2 * δ))) / 2 ≤ Q x) (hQ0 : ∀ x, 0 ≤ Q x)
    (hRs : 48 * (r₀ + 2 * δ) ≤ R_s u) (hV : V u = 0) (hc : 0 ≤ c u) (hw : 0 < w)
    (hw_Qw : w_Q ≤ w) (hwδ : 2 * w ≤ δ)
    (hg : ContinuousOn g (Ici ((7 / 4 * (R_p u + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8))))
    (hg' : DifferentiableOn ℝ g (Ioi ((7 / 4 * (R_p u + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8))))
    (hdg : ∀ R, (7 / 4 * (R_p u + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8) < R → deriv g R ≤ 7 / 4)
    (hgR : ∀ R, (7 / 4 * (R_p u + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8) ≤ R →
      g R ≤ R / 8 + r₀ + δ)
    (hR : (7 / 4 * (R_p u + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8) ≤ R) :
    smoothedMin w (g R)
      (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R) = g R := by
  have hx := div_mem_Icc_of_mem_Icc hr₀ ha₀ ha hw_R hR_p
  have h₀ := div_add_add_two_mul_le_cylinderCurve (c := c) hw_Q hr₀ ha₀ ha hw_R hR_p hP hP0 hdP
    hdPa hS hQ hQ0 hRs hV hc
  rw [cylinderCurve_eq_add_of_le_div hw_Q hr₀ ha₀ ha hw_R hR_p hP hP0 hdP hdPa hS hQ hQ0 hRs hV
    le_rfl] at h₀
  set R_x := (7 / 4 * (R_p u + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8)
  -- With `M₀ = 7 / 4`, the slope of `g` is at most that of `P_u` past `R_x`.
  have hmono := monotoneOn_add_cylinderProfile_sub (c := c u) (M₀ := 7 / 4)
    (R₃ := max R_x (R_s u + δ / 5)) hP hdPa hSd hS0 (fun x _ ↦ by linarith [hS0 x]) hx.1
    (le_max_right _ _) hg hg' (fun R hR ↦ hdg R hR.1) fun R hR _ ↦ hdg R hR
  simp only [cylinderProfile_def] at hmono
  refine smoothedMin_eq_left hw (add_le_cylinderCurve_of_monotoneOn hw_Q hV hmono ?_
    (add_le_add_add_div hr₀ (ha₀.trans ha) (by linarith [hx.1, hR_p.1]) (hQ R) hc hw_Q.le hwδ
      (hgR R hR)) hR)
  linarith [hgR R_x le_rfl]

/-- **The leaf is a shape over `R` past the bend, first case.** Under the hypotheses of
`isConvexShapeOverRAt_smoothedMin_cylinderCurve_of_le_div`, let moreover `S` be differentiable
with nonnegative slope and `w_Q ≤ w`. Let `g` be `C²` at every `R' > R_p u + a`, with
`g R' ≤ R' / 8 + r₀ + δ` and `|g' R'| ≤ 31 / 20` there. Let `R > R_p u + a` be a point where the
curve `q u` is `C²`, `g` satisfies the criterion over `R`, and `δ ≤ g R`. Then the leaf
`R ↦ smoothedMin w (g R) (q u R)` satisfies the criterion over `R` at `R`: for
`R ≤ R_x = (7 / 4 (R_p u + a) + r₀ + 2 δ) / (7 / 4 - 1 / 8)` by
`isConvexShapeOverRAt_smoothedMin_cylinderCurve_of_le_div`, and for `R > R_x` as `g` does, since
near `R` the leaf is `g` by `smoothedMin_cylinderCurve_eq_of_div_le`. -/
theorem isConvexShapeOverRAt_smoothedMin_cylinderCurve_of_add_lt_of_mem_Icc {w_Q w : ℝ}
    (hw_Q : 0 < w_Q) {c V Q P S R_p R_s g : ℝ → ℝ} {u R : ℝ} (hr₀ : 0 ≤ r₀) (ha₀ : 0 ≤ a)
    (ha : a ≤ δ) (hw_R : w_R ≤ δ / 100)
    (hR_p : R_p u ∈ Icc (40 * (r₀ + 2 * δ)) (40 * (r₀ + 2 * δ) + 2 * w_R))
    (hP : Differentiable ℝ P) (hP0 : EqOn P 0 (Iic 0)) (hdP : Monotone (deriv P))
    (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a)) (hS : EqOn S 0 (Iic 0))
    (hSd : Differentiable ℝ S) (hS0 : ∀ x, 0 ≤ deriv S x)
    (hQ : ∀ x, (x - 3 * (8 * (r₀ + 2 * δ))) / 2 ≤ Q x) (hQ0 : ∀ x, 0 ≤ Q x)
    (hRs : 48 * (r₀ + 2 * δ) ≤ R_s u) (hV : V u = 0) (hc : 0 < c u) (hw : 0 < w)
    (hw_Qw : w_Q ≤ w) (hwδ : 2 * w ≤ δ)
    (hq : ContDiffAt ℝ 2
      (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u) R)
    (hg : ∀ R, R_p u + a < R → ContDiffAt ℝ 2 g R) (hgc : IsConvexShapeOverRAt g R)
    (hgδ : δ ≤ g R) (hgR : ∀ R, R_p u + a < R → g R ≤ R / 8 + r₀ + δ)
    (hdg : ∀ R, R_p u + a < R → |deriv g R| ≤ 31 / 20) (hR : R_p u + a < R) :
    IsConvexShapeOverRAt (fun R ↦ smoothedMin w (g R)
      (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R)) R := by
  rcases le_or_gt R ((7 / 4 * (R_p u + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8)) with hRx | hRx
  · exact isConvexShapeOverRAt_smoothedMin_cylinderCurve_of_le_div hw_Q hr₀ ha₀ ha hw_R hR_p hP
      hP0 hdP hdPa hS hQ hQ0 hRs hV hc hw hwδ hR hRx hq (hg R hR) hgc hgδ (hgR R hR)
      (hdg R hR)
  -- Past `R_x`, which is past `R_p u + a` as `δ > 0`, the leaf is `g`.
  have hRx₀ : R_p u + a < (7 / 4 * (R_p u + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8) := by
    rw [lt_div_iff₀ (by norm_num)]
    linarith [hR_p.1]
  have hx : ∀ x, (7 / 4 * (R_p u + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8) ≤ x → R_p u + a < x :=
    fun x hx ↦ hRx₀.trans_le hx
  refine hgc.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hRx] with y hy
  exact smoothedMin_cylinderCurve_eq_of_div_le hw_Q hr₀ ha₀ ha hw_R hR_p hP hP0 hdP hdPa hS hSd
    hS0 hQ hQ0 hRs hV hc.le hw hw_Qw hwδ
    (fun z hz ↦ (hg z (hx z hz)).continuousAt.continuousWithinAt)
    (fun z hz ↦ ((hg z (hx z (le_of_lt hz))).differentiableAt
      (by norm_num)).differentiableWithinAt)
    (fun z hz ↦ by linarith [(abs_le.1 (hdg z (hx z hz.le))).2])
    (fun z hz ↦ hgR z (hx z hz)) (le_of_lt hy)

/-- **The radius `R_s u` of a high leaf.** For `0 ≤ r₀`, `0 < w_R ≤ δ / 100` and
`100 ≤ N`, if `N (r₀ + δ) - 2 δ ≤ R_p + a`, then
`smoothedMax w_R (48 (r₀ + 2 δ)) (R_p + a + 6 δ / 5) = R_p + a + 6 δ / 5`. In the second case
of the crossing, `R_p u + a = R_a u`, and the leaves `u > u_B - ε` have
`N (r₀ + δ) - 2 δ ≤ R_a u` (`exists_pos_forall_le_apply_of_sub_lt`); so `S` takes its full slope
from `R_a u + 7 δ / 5` on. -/
theorem smoothedMax_eq_add_add_div {N : ℝ} (hr₀ : 0 ≤ r₀) (hw_R : 0 < w_R)
    (hw_Rδ : w_R ≤ δ / 100) (hN : 100 ≤ N) (h : N * (r₀ + δ) - 2 * δ ≤ R_p + a) :
    smoothedMax w_R (48 * (r₀ + 2 * δ)) (R_p + a + 6 * δ / 5) = R_p + a + 6 * δ / 5 :=
  smoothedMax_eq_right hw_R (by nlinarith [mul_nonneg (sub_nonneg.2 hN) (by linarith : 0 ≤ r₀ + δ)])

/-- **The leaf after the crossing, second case.** Under the hypotheses of
`add_two_mul_le_cylinderCurve`, let `S` be differentiable with nonnegative slope, at least
`M₀ - 7 / 4` on `[δ / 5, ∞)`, let `0 < w`, `w_Q ≤ w` and `w ≤ δ / 16`, and let
`R₀ = R_p u + a + 23 δ / 20`. Let `g` be continuous on `[R₀, ∞)` and differentiable on
`(R₀, ∞)`, with `g R ≤ R / 8 + r₀ + δ` there and `g R₀ ≤ 5 δ / 4 + 15 / 14 (23 δ / 20)`, and
with slope at most `7 / 4` up to a height `R₃ ≥ R_s u + δ / 5` and at most `M₀` beyond. This
holds for the leaf over `R`: for `u ≤ u_B - ε` with slope below `1.55` throughout
(`deriv_leafOverR_lt_of_le_sub`); for `u > u_B - ε` with `R₃` the height where it reaches
`3 δ`, below which its slope is at most `15 / 14`, and above which it is at most `M₀`
(`exists_deriv_leafOverR_le`), as then `R_s u = R_p u + a + 6 δ / 5`
(`smoothedMax_eq_add_add_div`). Then from `R₀` on the leaf `R ↦ smoothedMin w (g R) (q u R)` is
`g`. -/
theorem smoothedMin_cylinderCurve_eq_of_add_add_div_le {w_Q w M₀ R₃ : ℝ} (hw_Q : 0 < w_Q)
    {c V Q P S R_p R_s g : ℝ → ℝ} {u R : ℝ} (hr₀ : 0 ≤ r₀) (ha₀ : 0 ≤ a) (ha : a ≤ δ)
    (hR_p : 40 * (r₀ + 2 * δ) ≤ R_p u) (hP : Differentiable ℝ P) (hP0 : EqOn P 0 (Iic 0))
    (hdP : Monotone (deriv P)) (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a))
    (hS : EqOn S 0 (Iic 0)) (hSd : Differentiable ℝ S) (hS0 : ∀ x, 0 ≤ deriv S x)
    (hS' : ∀ x, δ / 5 ≤ x → M₀ - 7 / 4 ≤ deriv S x)
    (hQ : ∀ x, (x - 3 * (8 * (r₀ + 2 * δ))) / 2 ≤ Q x) (hQ0 : ∀ x, 0 ≤ Q x)
    (hRs : R_p u + a + 6 * δ / 5 ≤ R_s u) (hV : V u = 0) (hc : 0 ≤ c u)
    (hPa : 3 * δ / 5 ≤ P a) (hw : 0 < w) (hw_Qw : w_Q ≤ w) (hwδ : w ≤ δ / 16)
    (hR₃ : R_s u + δ / 5 ≤ R₃) (hg : ContinuousOn g (Ici (R_p u + a + 23 * δ / 20)))
    (hg' : DifferentiableOn ℝ g (Ioi (R_p u + a + 23 * δ / 20)))
    (hdg : ∀ R ∈ Ioo (R_p u + a + 23 * δ / 20) R₃, deriv g R ≤ 7 / 4)
    (hdg' : ∀ R, R_p u + a + 23 * δ / 20 < R → R₃ ≤ R → deriv g R ≤ M₀)
    (hy : g (R_p u + a + 23 * δ / 20) ≤ 5 * δ / 4 + 15 / 14 * (23 * δ / 20))
    (hgR : ∀ R, R_p u + a + 23 * δ / 20 ≤ R → g R ≤ R / 8 + r₀ + δ)
    (hR : R_p u + a + 23 * δ / 20 ≤ R) :
    smoothedMin w (g R)
      (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R) = g R := by
  have hδ : 0 ≤ δ := ha₀.trans ha
  have h₀ := add_two_mul_le_cylinderCurve (c := c) (w := w)
    (y := g (R_p u + a + 23 * δ / 20)) (R := R_p u + a + 23 * δ / 20) hw_Q hr₀ ha₀ ha hR_p hP
    hP0 hdP hdPa hS hQ hQ0 hRs hV hc hPa hwδ ⟨le_rfl, by linarith⟩ (by linarith)
  rw [cylinderCurve_eq_add_of_le_add_add_div hw_Q hr₀ ha₀ ha hR_p hP hP0 hdP hdPa hS hQ hQ0 hRs
    hV (by linarith)] at h₀
  have e := cylinderProfile_eq_of_le (P := P) (R_p := R_p) (R_s := R_s) (u := u)
    (R := R_p u + a + 23 * δ / 20) hS (by linarith)
  have hmono := monotoneOn_add_cylinderProfile_sub (c := c u) (R_p := R_p) (R_s := R_s) hP hdPa
    hSd hS0 hS' (by linarith) hR₃ hg hg' hdg hdg'
  simp only [cylinderProfile_def] at e hmono
  refine smoothedMin_eq_left hw (add_le_cylinderCurve_of_monotoneOn hw_Q hV hmono ?_
    (add_le_add_add_div hr₀ hδ (by linarith) (hQ R) hc hw_Q.le (by linarith) (hgR R hR)) hR)
  linarith

/-- **The leaf is a shape over `R` past `R_a u`, in the second case.** Under the hypotheses of
`smoothedMin_cylinderCurve_eq_of_add_add_div_le` on `P`, `S`, `Q`, the widths and the slopes and
the value at `R_p u + a + 23 δ / 20` of `g`, with `0 < c u`, let `g` be `C²` at every
`R' > R_p u + a`, with `g R' ≤ R' / 8 + r₀ + δ` there. Let `R > R_p u + a` be a point where the
curve `q u` is `C²` and `g` satisfies the criterion over `R`, with `δ ≤ g R` and
`|g' R| ≤ 31 / 20` if `R < R_p u + a + 6 δ / 5`. Then the leaf `R ↦ smoothedMin w (g R) (q u R)`
satisfies the criterion over `R` at `R`: before `R_p u + a + 6 δ / 5` by
`isConvexShapeOverRAt_smoothedMin_cylinderCurve_of_lt_add_add_div`, and past
`R_p u + a + 23 δ / 20` as there it is `g`, by `smoothedMin_cylinderCurve_eq_of_add_add_div_le`.
-/
theorem isConvexShapeOverRAt_smoothedMin_cylinderCurve_of_add_lt {w_Q w M₀ R₃ : ℝ}
    (hw_Q : 0 < w_Q) {c V Q P S R_p R_s g : ℝ → ℝ} {u R : ℝ} (hr₀ : 0 ≤ r₀) (ha₀ : 0 ≤ a)
    (ha : a ≤ δ) (hR_p : 40 * (r₀ + 2 * δ) ≤ R_p u) (hP : Differentiable ℝ P)
    (hP0 : EqOn P 0 (Iic 0)) (hdP : Monotone (deriv P))
    (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a)) (hS : EqOn S 0 (Iic 0))
    (hSd : Differentiable ℝ S) (hS0 : ∀ x, 0 ≤ deriv S x)
    (hS' : ∀ x, δ / 5 ≤ x → M₀ - 7 / 4 ≤ deriv S x)
    (hQ : ∀ x, (x - 3 * (8 * (r₀ + 2 * δ))) / 2 ≤ Q x) (hQ0 : ∀ x, 0 ≤ Q x)
    (hRs : R_p u + a + 6 * δ / 5 ≤ R_s u) (hV : V u = 0) (hc : 0 < c u)
    (hPa : 3 * δ / 5 ≤ P a) (hw : 0 < w) (hw_Qw : w_Q ≤ w) (hwδ : w ≤ δ / 16)
    (hR₃ : R_s u + δ / 5 ≤ R₃)
    (hq : ContDiffAt ℝ 2
      (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u) R)
    (hg : ∀ R, R_p u + a < R → ContDiffAt ℝ 2 g R) (hgc : IsConvexShapeOverRAt g R)
    (hgR : ∀ R, R_p u + a < R → g R ≤ R / 8 + r₀ + δ)
    (hgδ : R < R_p u + a + 6 * δ / 5 → δ ≤ g R)
    (hdg₀ : R < R_p u + a + 6 * δ / 5 → |deriv g R| ≤ 31 / 20)
    (hdg : ∀ R ∈ Ioo (R_p u + a + 23 * δ / 20) R₃, deriv g R ≤ 7 / 4)
    (hdg' : ∀ R, R_p u + a + 23 * δ / 20 < R → R₃ ≤ R → deriv g R ≤ M₀)
    (hy : g (R_p u + a + 23 * δ / 20) ≤ 5 * δ / 4 + 15 / 14 * (23 * δ / 20))
    (hR : R_p u + a < R) :
    IsConvexShapeOverRAt (fun R ↦ smoothedMin w (g R)
      (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R)) R := by
  rcases lt_or_ge R (R_p u + a + 6 * δ / 5) with h | h
  · exact isConvexShapeOverRAt_smoothedMin_cylinderCurve_of_lt_add_add_div hw_Q hr₀ ha₀ ha hR_p
      hP hP0 hdP hdPa hS hQ hQ0 hRs hV hc hw (by linarith) hR h hq (hg R hR) hgc (hgδ h)
      (hgR R hR) (hdg₀ h)
  -- Past `R_p u + a + 23 δ / 20`, the leaf is `g`, so it is `g` near `R`.
  have h₀ : R_p u + a < R_p u + a + 23 * δ / 20 := by linarith
  refine hgc.congr_of_eventuallyEq ?_
  filter_upwards [Ici_mem_nhds (by linarith : R_p u + a + 23 * δ / 20 < R)] with R' hR'
  exact smoothedMin_cylinderCurve_eq_of_add_add_div_le hw_Q hr₀ ha₀ ha hR_p hP hP0 hdP hdPa hS hSd
    hS0 hS' hQ hQ0 hRs hV hc.le hPa hw hw_Qw hwδ hR₃
    (fun x hx ↦ (hg x (h₀.trans_le hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ ((hg x (h₀.trans hx)).differentiableAt (by norm_num)).differentiableWithinAt)
    hdg hdg' hy (fun x hx ↦ hgR x (h₀.trans_le hx)) hR'

end SymplecticGeometry

end
