/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Curve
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

* `SymplecticGeometry.monotoneOn_cylinderCurve_sub`: `q u - g` is monotone there for every curve
  `g` of slope at most `s₀`, such as the leaf over `R`, whose slope is below `1.55`
  (`deriv_leafOverR_lt_of_le_sub`).
* `SymplecticGeometry.add_two_mul_le_cylinderCurve`: at `R_x` the curve is at least
  `R_x / 8 + r₀ + 2 δ`, so at least `y + 2 w` for each `y ≤ R_x / 8 + r₀ + δ`, such as the value
  of the leaf over `R` there (`leafOverR_le`, `CylinderLeaves/RadiusBound.lean`).
* `SymplecticGeometry.isConvexShapeOverRAt_cylinderCurve_of_lt_add`: the criterion over `R` at
  each `R ∈ (R_p u + a, R_x)` where `q u R < R / 8 + r₀ + 2 δ`, by
  `isConvexShapeOverRAt_cylinderCurve_of_iteratedDeriv_two_nonpos_right`. Up to `R_p u + a`,
  the bend, it is `isConvexShapeOverRAt_cylinderCurve_of_le_add`
  (`CylinderLeaves/BelowCrossing.lean`).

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

/-- **The profile is nonnegative before `R_x`.** For `0 ≤ r₀`, `0 ≤ a ≤ δ`, `w_R ≤ δ / 100` and
`R_p ∈ [40 (r₀ + 2 δ), 40 (r₀ + 2 δ) + 2 w_R]`, let `P` be nonnegative and let `S` vanish on
`(-∞, 0]`. If `48 (r₀ + 2 δ) ≤ R_s`, then `0 ≤ P (R - R_p) + S (R - R_s)` for every `R ≤ R_x`,
where `R_x = (7 / 4 (R_p + a) + r₀ + 2 δ) / (7 / 4 - 1 / 8)`. -/
theorem cylinderProfile_nonneg_of_le_div {P S : ℝ → ℝ} {R_s R : ℝ} (hr₀ : 0 ≤ r₀) (ha₀ : 0 ≤ a)
    (ha : a ≤ δ) (hw_R : w_R ≤ δ / 100)
    (hR_p : R_p ∈ Icc (40 * (r₀ + 2 * δ)) (40 * (r₀ + 2 * δ) + 2 * w_R))
    (hP : ∀ x, 0 ≤ P x) (hS : EqOn S 0 (Iic 0)) (hRs : 48 * (r₀ + 2 * δ) ≤ R_s)
    (hR : R ≤ (7 / 4 * (R_p + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8)) :
    0 ≤ P (R - R_p) + S (R - R_s) :=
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
  cylinderCurve_eq_add_right hw_Q c hV
    (cylinderProfile_le_of_le_div hr₀ ha₀ ha hw_R hR_p hP hP0 hdP hdPa hS hQ hQ0 hRs hR)

/-! ### The straight part, from `R_p u + a` to `R_x` -/

/-- **The curve against a gentler curve on the straight part.** Under the hypotheses of
`cylinderCurve_eq_add_of_le_div`, let `g` be continuous on `[R_p u + a, R_x]` and
differentiable on its interior, with slope at most `7 / 4` there, where
`R_x = (7 / 4 (R_p u + a) + r₀ + 2 δ) / (7 / 4 - 1 / 8)`. Then `q u - g` is monotone on
`[R_p u + a, R_x]`, for the curve `q u`, whose slope is `7 / 4` there. -/
theorem monotoneOn_cylinderCurve_sub {w_Q : ℝ} (hw_Q : 0 < w_Q) {c V Q P S R_p R_s g : ℝ → ℝ}
    {u : ℝ} (hr₀ : 0 ≤ r₀) (ha₀ : 0 ≤ a) (ha : a ≤ δ) (hw_R : w_R ≤ δ / 100)
    (hR_p : R_p u ∈ Icc (40 * (r₀ + 2 * δ)) (40 * (r₀ + 2 * δ) + 2 * w_R))
    (hP : Differentiable ℝ P) (hP0 : EqOn P 0 (Iic 0)) (hdP : Monotone (deriv P))
    (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a)) (hS : EqOn S 0 (Iic 0))
    (hQ : ∀ x, (x - 3 * (8 * (r₀ + 2 * δ))) / 2 ≤ Q x) (hQ0 : ∀ x, 0 ≤ Q x)
    (hRs : 48 * (r₀ + 2 * δ) ≤ R_s u) (hV : V u = 0)
    (hg : ContinuousOn g (Icc (R_p u + a) ((7 / 4 * (R_p u + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8))))
    (hg' : DifferentiableOn ℝ g
      (Ioo (R_p u + a) ((7 / 4 * (R_p u + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8))))
    (hdg : ∀ R ∈ Ioo (R_p u + a) ((7 / 4 * (R_p u + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8)),
      deriv g R ≤ 7 / 4) :
    MonotoneOn
      (fun R ↦ cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R - g R)
      (Icc (R_p u + a) ((7 / 4 * (R_p u + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8))) := by
  have hx := div_mem_Icc_of_mem_Icc hr₀ ha₀ ha hw_R hR_p
  -- On the interval the curve is `c u + P (· - R_p u)`, as `S` vanishes below `R_s u`.
  refine MonotoneOn.congr (f₁ := fun R ↦ c u + P (R - R_p u) - g R) ?_ fun R hR ↦ ?_
  · have hPc : Differentiable ℝ fun R ↦ c u + P (R - R_p u) :=
      (differentiable_const _).add (hP.comp (differentiable_id.sub_const _))
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hPc.continuous.continuousOn.sub hg)
      (by rw [interior_Icc]; exact hPc.differentiableOn.sub hg') fun R hR ↦ ?_
    rw [interior_Icc] at hR
    rw [deriv_fun_sub (hPc R) (hg'.differentiableAt (isOpen_Ioo.mem_nhds hR)), deriv_const_add,
      deriv_comp_sub_const, hdPa (mem_Ici.2 (by linarith [hR.1]))]
    linarith [hdg R hR]
  · rw [cylinderCurve_eq_add_of_le_div hw_Q hr₀ ha₀ ha hw_R hR_p hP hP0 hdP hdPa hS hQ hQ0 hRs hV
      hR.2, hS (mem_Iic.2 (by linarith [hR.2, hx.2])), Pi.zero_apply, add_zero]

/-- **The curve at `R_x`.** Under the hypotheses of `cylinderCurve_eq_add_of_le_div`, with
`0 ≤ c u` and `P` nonnegative, the curve at
`R_x = (7 / 4 (R_p u + a) + r₀ + 2 δ) / (7 / 4 - 1 / 8)` is at least `y + 2 w` for every
`y ≤ R_x / 8 + r₀ + δ` and `w ≤ δ / 16`: there `P_u R_x ≥ 7 / 4 (R_x - R_p u - a)`, which is
`R_x / 8 + r₀ + 2 δ`. -/
theorem add_two_mul_le_cylinderCurve {w_Q w y : ℝ} (hw_Q : 0 < w_Q) {c V Q P S R_p R_s : ℝ → ℝ}
    {u : ℝ} (hr₀ : 0 ≤ r₀) (ha₀ : 0 ≤ a) (ha : a ≤ δ) (hw_R : w_R ≤ δ / 100)
    (hR_p : R_p u ∈ Icc (40 * (r₀ + 2 * δ)) (40 * (r₀ + 2 * δ) + 2 * w_R))
    (hP : Differentiable ℝ P) (hP0 : EqOn P 0 (Iic 0)) (hdP : Monotone (deriv P))
    (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a)) (hP₀ : ∀ x, 0 ≤ P x) (hS : EqOn S 0 (Iic 0))
    (hQ : ∀ x, (x - 3 * (8 * (r₀ + 2 * δ))) / 2 ≤ Q x) (hQ0 : ∀ x, 0 ≤ Q x)
    (hRs : 48 * (r₀ + 2 * δ) ≤ R_s u) (hV : V u = 0) (hc : 0 ≤ c u) (hw : w ≤ δ / 16)
    (hy : y ≤ (7 / 4 * (R_p u + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8) / 8 + r₀ + δ) :
    y + 2 * w ≤ cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u
      ((7 / 4 * (R_p u + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8)) := by
  have hx := div_mem_Icc_of_mem_Icc hr₀ ha₀ ha hw_R hR_p
  rw [cylinderCurve_eq_add_of_le_div hw_Q hr₀ ha₀ ha hw_R hR_p hP hP0 hdP hdPa hS hQ hQ0 hRs hV
    le_rfl, hS (mem_Iic.2 (by linarith [hx.2])), Pi.zero_apply, add_zero]
  set R_x := (7 / 4 * (R_p u + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8) with hR_x
  -- The slope of `P` is `7 / 4` from `a` on.
  have hPx := (convex_Ici a).mul_sub_le_image_sub_of_le_deriv hP.continuous.continuousOn
    hP.differentiableOn (fun x hx ↦ (hdPa (interior_subset hx)).ge) a (mem_Ici.2 le_rfl)
    (R_x - R_p u) (mem_Ici.2 (by linarith [hx.1])) (by linarith [hx.1])
  have e : 7 / 4 * (R_x - R_p u - a) = R_x / 8 + r₀ + 2 * δ := by
    rw [hR_x]
    field_simp
    ring
  linarith [hP₀ a]

/-- **The criterion over `R` on the straight part.** Under the hypotheses of
`cylinderCurve_eq_add_of_le_div`, with `0 < c u` and `P` nonnegative, let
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
    (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a)) (hP₀ : ∀ x, 0 ≤ P x) (hS : EqOn S 0 (Iic 0))
    (hQ : ∀ x, (x - 3 * (8 * (r₀ + 2 * δ))) / 2 ≤ Q x) (hQ0 : ∀ x, 0 ≤ Q x)
    (hRs : 48 * (r₀ + 2 * δ) ≤ R_s u) (hV : V u = 0) (hc : 0 < c u) (hRa : R_p u + a < R)
    (hR : R < (7 / 4 * (R_p u + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8))
    (hq : cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R <
      R / 8 + r₀ + 2 * δ) :
    IsConvexShapeOverRAt
      (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u) R := by
  have hx := div_mem_Icc_of_mem_Icc hr₀ ha₀ ha hw_R hR_p
  have hRs' : R < R_s u := by linarith [hx.2]
  rw [cylinderCurve_eq_add_of_le_div hw_Q hr₀ ha₀ ha hw_R hR_p hP hP0 hdP hdPa hS hQ hQ0 hRs hV
    hR.le] at hq
  -- Near `R`, the profile is `P (· - R_p u)`, and its slope is `7 / 4`.
  have he : (fun R' ↦ P (R' - R_p u) + S (R' - R_s u)) =ᶠ[𝓝 R] fun R' ↦ P (R' - R_p u) := by
    filter_upwards [Iio_mem_nhds hRs'] with R' hR'
    rw [hS (mem_Iic.2 (by linarith [mem_Iio.1 hR'])), Pi.zero_apply, add_zero]
  have hd : deriv (fun R' ↦ P (R' - R_p u) + S (R' - R_s u)) =ᶠ[𝓝 R] fun _ ↦ 7 / 4 := by
    filter_upwards [he.eventuallyEq_nhds, Ioi_mem_nhds hRa] with R' h₁ h₂
    rw [h₁.deriv_eq, deriv_comp_sub_const, hdPa (mem_Ici.2 (by linarith [mem_Ioi.1 h₂]))]
  have hq₀ : 0 ≤ P (R - R_p u) + S (R - R_s u) :=
    cylinderProfile_nonneg_of_le hP₀ hS hRs'.le
  have hR₀ : 40 * (r₀ + 2 * δ) < R := by linarith [hR_p.1]
  refine isConvexShapeOverRAt_cylinderCurve_of_iteratedDeriv_two_nonpos_right hw_Q c hV
    (eventually_cylinderProfile_le_of_lt_div hr₀ ha₀ ha hw_R hR_p hP hP0 hdP hdPa hS hQ hQ0 hRs hR)
    (by linarith) (by linarith) ?_ ?_ ?_
  · rw [iteratedDeriv_succ, iteratedDeriv_one, hd.deriv_eq, deriv_const]
  · rw [hd.eq_of_nhds]
    linarith
  · rw [hd.eq_of_nhds]
    linarith

end SymplecticGeometry

end
