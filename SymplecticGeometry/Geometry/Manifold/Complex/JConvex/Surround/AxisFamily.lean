/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.AxisStretch
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.StruweStretch
import SymplecticGeometry.Analysis.Calculus.ContDiff.Piecewise
import SymplecticGeometry.Order.Interval.Set.Piecewise
import SymplecticGeometry.Topology.Order.Piecewise

/-!
# The family near the axis: one profile for the whole leaf

The leaf near the axis, `SymplecticGeometry.axisLeaf`, follows Struwe's shape read over the
height, `SymplecticGeometry.struweOverR`, on `[1 / 10, 3 / 20]`
(`SymplecticGeometry.axisLeaf_eqOn_struweOverR`), and the Struwe piece goes on past that
interval. This file puts the two together into one profile of a leaf, read over the height
`y = c + v`.

* `SymplecticGeometry.axisStruweLeaf`: `axisLeaf v` for `v ≤ 1 / 8` and `struweOverR v` for
  `1 / 8 < v` (`SymplecticGeometry.axisStruweLeaf_of_le`,
  `SymplecticGeometry.axisStruweLeaf_of_lt`). As the two pieces agree on `[1 / 10, 3 / 20]`, it
  is `axisLeaf` on `(-∞, 3 / 20]` and `struweOverR` on `[1 / 10, ∞)`
  (`SymplecticGeometry.axisStruweLeaf_eqOn_axisLeaf`,
  `SymplecticGeometry.axisStruweLeaf_eqOn_struweOverR`), and so smooth on all of `ℝ`
  (`SymplecticGeometry.contDiff_axisStruweLeaf`).
* Its values: the cylinder `κ₀ = SymplecticGeometry.axisTurnRadius` on `(-∞, -2 / 9]`, at most
  `999 / 1000` on `(-∞, 0]`, at most `2` on `(-∞, 1]`, more than `1` on `[1 / 10, ∞)`, at
  least `0.986` everywhere, and the inverse of Struwe's shape `struweShape 1 1 0` from
  `v = 1 / 10` on.
* Its slope: nonnegative, so that it is monotone (`SymplecticGeometry.monotone_axisStruweLeaf`),
  `√(log (struweOverR v))` for `v > 1 / 10`, and in `[0, 3 / 7]` for
  `v ≤ struweShape 1 1 0 (exp (9 / 49))`
  (`SymplecticGeometry.deriv_axisStruweLeaf_mem_Icc`).
* Its second derivative: `0` below `-2 / 9`, `1 / (2 * struweOverR v)` above `1 / 10`, and so
  bounded on all of `ℝ` (`SymplecticGeometry.exists_abs_iteratedDeriv_two_axisStruweLeaf_le`),
  by compactness on `[-1, 1]`.
* `SymplecticGeometry.isShapeLevelMarginAt_axisStruweLeaf`: for `c ∈ [7, 8]` the curve
  `r = axisStruweLeaf (y - c)` over the height has the margin `1 / 10` at every `y > 0` with
  `y - c ≤ struweShape 1 1 0 (exp (9 / c ^ 2))`: below `3 / 20` it is the margin of `axisLeaf`
  (`SymplecticGeometry.isShapeLevelMarginAt_axisLeaf`), above `1 / 10` that of the Struwe piece
  (`SymplecticGeometry.isShapeLevelMarginAt_struweOverR_of_le_exp`). Two forms of the bound on
  `y - c` follow: up to the end of the Struwe stretch, `struweShape 1 1 0 (struweStretchEnd γ c)`
  (`SymplecticGeometry.isShapeLevelMarginAt_axisStruweLeaf_of_le_struweStretchEnd`), and
  `y - c ≤ 1 / 5` (`SymplecticGeometry.isShapeLevelMarginAt_axisStruweLeaf_of_le_one_fifth`),
  free of `γ`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.7, Lemma 4.31 and Proposition 4.30.
-/

public section

noncomputable section

namespace SymplecticGeometry

open Filter Real Set Topology
open scoped ContDiff

/-- **The profile of a leaf near the axis.** The leaf near the axis
`SymplecticGeometry.axisLeaf v` for `v ≤ 1 / 8`, and Struwe's shape read over the height,
`SymplecticGeometry.struweOverR v`, for `1 / 8 < v`. Read over the height `y = c + v`, it runs
along the cylinder `r = κ₀` for `v ≤ -2 / 9`, turns up, and follows Struwe's shape from
`v = 1 / 10` on. -/
def axisStruweLeaf (v : ℝ) : ℝ :=
  if v ≤ 1 / 8 then axisLeaf v else struweOverR v

/-- The definition of `SymplecticGeometry.axisStruweLeaf`. -/
theorem axisStruweLeaf_def (v : ℝ) :
    axisStruweLeaf v = if v ≤ 1 / 8 then axisLeaf v else struweOverR v :=
  (rfl)

/-- For `v ≤ 1 / 8` the profile is the leaf near the axis. -/
theorem axisStruweLeaf_of_le {v : ℝ} (hv : v ≤ 1 / 8) : axisStruweLeaf v = axisLeaf v := by
  rw [axisStruweLeaf_def, ite_eq_left hv]

/-- For `1 / 8 < v` the profile is the Struwe piece. -/
theorem axisStruweLeaf_of_lt {v : ℝ} (hv : 1 / 8 < v) : axisStruweLeaf v = struweOverR v := by
  rw [axisStruweLeaf_def, ite_eq_right hv.not_ge]

/-- On `(-∞, 3 / 20]` the profile is the leaf near the axis, since that leaf is `struweOverR` on
`[1 / 10, 3 / 20]`. -/
theorem axisStruweLeaf_eqOn_axisLeaf : EqOn axisStruweLeaf axisLeaf (Iic (3 / 20)) :=
  EqOn.eqOn_ite_le_left fun _ h ↦ axisLeaf_eqOn_struweOverR ⟨by linarith [h.2.out], h.1⟩

/-- On `[1 / 10, ∞)` the profile is the Struwe piece, since the leaf near the axis is
`struweOverR` on `[1 / 10, 3 / 20]`. -/
theorem axisStruweLeaf_eqOn_struweOverR : EqOn axisStruweLeaf struweOverR (Ici (1 / 10)) :=
  EqOn.eqOn_ite_le_right fun _ h ↦ axisLeaf_eqOn_struweOverR ⟨h.1, by linarith [h.2.out]⟩

/-- Near each `v < 3 / 20` the profile is the leaf near the axis. -/
theorem axisStruweLeaf_eventuallyEq_axisLeaf {v : ℝ} (hv : v < 3 / 20) :
    axisStruweLeaf =ᶠ[𝓝 v] axisLeaf :=
  (axisLeaf_eqOn_struweOverR.mono Ioo_subset_Icc_self).eventuallyEq_ite_le_left (by norm_num) hv

/-- Near each `v > 1 / 10` the profile is the Struwe piece. -/
theorem axisStruweLeaf_eventuallyEq_struweOverR {v : ℝ} (hv : 1 / 10 < v) :
    axisStruweLeaf =ᶠ[𝓝 v] struweOverR :=
  (axisLeaf_eqOn_struweOverR.mono Ioo_subset_Icc_self).eventuallyEq_ite_le_right (by norm_num) hv

/-- **The profile is smooth on all of `ℝ`**: near `v < 3 / 20` it is the smooth leaf near the
axis, and near `v > 1 / 10` the Struwe piece, smooth on `(0, ∞)`. -/
theorem contDiff_axisStruweLeaf : ContDiff ℝ ∞ axisStruweLeaf :=
  contDiff_ite_le_of_eqOn (a := 1 / 10) (b := 3 / 20) (fun _ _ ↦ contDiff_axisLeaf.contDiffAt)
    (fun _ h ↦ contDiffAt_struweOverR (by linarith))
    (axisLeaf_eqOn_struweOverR.mono Ioo_subset_Icc_self).symm ⟨by norm_num, by norm_num⟩

/-- **The cylinder near the axis.** On `(-∞, -2 / 9]` the profile is the constant
`κ₀ = SymplecticGeometry.axisTurnRadius`. -/
theorem axisStruweLeaf_eqOn_Iic : EqOn axisStruweLeaf (fun _ ↦ axisTurnRadius) (Iic (-2 / 9)) :=
  fun v hv ↦ by
    have hv' : v ≤ -2 / 9 := hv
    rw [axisStruweLeaf_eqOn_axisLeaf (show v ≤ 3 / 20 by linarith), axisLeaf_eqOn_Iic hv]

/-- On `(-∞, 0]` the profile stays at most `999 / 1000`. -/
theorem axisStruweLeaf_le_of_nonpos {v : ℝ} (hv : v ≤ 0) : axisStruweLeaf v ≤ 999 / 1000 := by
  rw [axisStruweLeaf_eqOn_axisLeaf (show v ≤ 3 / 20 by linarith)]
  exact axisLeaf_le_of_nonpos hv

/-- The profile is at least `0.986` everywhere. -/
theorem le_axisStruweLeaf (v : ℝ) : (0.986 : ℝ) ≤ axisStruweLeaf v := by
  rcases le_or_gt v (1 / 8) with h | h
  · rw [axisStruweLeaf_of_le h]
    exact (axisLeaf_mem_Icc v).1
  · rw [axisStruweLeaf_of_lt h]
    exact le_trans (by norm_num) (one_lt_struweOverR (by linarith)).le

/-- For `1 / 10 ≤ v`, Struwe's shape `struweShape 1 1 0` takes the value `v` at the profile. -/
theorem struweShape_axisStruweLeaf {v : ℝ} (hv : 1 / 10 ≤ v) :
    struweShape 1 1 0 (axisStruweLeaf v) = v := by
  rw [axisStruweLeaf_eqOn_struweOverR hv, struweShape_struweOverR (by linarith)]

/-- For `x > 1` with `1 / 10 ≤ struweShape 1 1 0 x`, the profile recovers `x` from the value of
Struwe's shape there. -/
theorem axisStruweLeaf_struweShape {x : ℝ} (hx : 1 < x) (h : 1 / 10 ≤ struweShape 1 1 0 x) :
    axisStruweLeaf (struweShape 1 1 0 x) = x := by
  rw [axisStruweLeaf_eqOn_struweOverR h, struweOverR_struweShape hx]

/-- For `v > 1 / 10` the slope of the profile is `√(log (struweOverR v))`. -/
theorem deriv_axisStruweLeaf_of_lt {v : ℝ} (hv : 1 / 10 < v) :
    deriv axisStruweLeaf v = √(log (struweOverR v)) := by
  rw [(axisStruweLeaf_eventuallyEq_struweOverR hv).deriv_eq, deriv_struweOverR (by linarith)]

/-- For `v < 3 / 20` the slope of the profile is that of the leaf near the axis. -/
theorem deriv_axisStruweLeaf_eq_deriv_axisLeaf {v : ℝ} (hv : v < 3 / 20) :
    deriv axisStruweLeaf v = deriv axisLeaf v :=
  (axisStruweLeaf_eventuallyEq_axisLeaf hv).deriv_eq

/-- The profile is flat on `(-∞, -2 / 9]`. -/
theorem deriv_axisStruweLeaf_eq_zero {v : ℝ} (hv : v ≤ -2 / 9) : deriv axisStruweLeaf v = 0 := by
  rw [deriv_axisStruweLeaf_eq_deriv_axisLeaf (by linarith)]
  exact deriv_axisLeaf_eq_zero fun h ↦ (not_lt.2 hv) h.1

/-- The slope of the profile is nonnegative. -/
theorem deriv_axisStruweLeaf_nonneg (v : ℝ) : 0 ≤ deriv axisStruweLeaf v := by
  rcases lt_or_ge v (3 / 20) with h | h
  · rw [deriv_axisStruweLeaf_eq_deriv_axisLeaf h]
    exact (deriv_axisLeaf_mem_Icc v).1
  · rw [deriv_axisStruweLeaf_of_lt (by linarith)]
    exact sqrt_nonneg _

/-- The profile is monotone, as its slope is nonnegative. -/
theorem monotone_axisStruweLeaf : Monotone axisStruweLeaf :=
  monotone_of_deriv_nonneg (contDiff_axisStruweLeaf.differentiable (by simp))
    deriv_axisStruweLeaf_nonneg

/-- Up to `v = 1` the profile stays at most `2`: it is monotone, and
`struweOverR 1 ≤ exp (1 / 4) < 2`. -/
theorem axisStruweLeaf_le_two {v : ℝ} (hv : v ≤ 1) : axisStruweLeaf v ≤ 2 := by
  refine (monotone_axisStruweLeaf hv).trans ?_
  rw [axisStruweLeaf_eqOn_struweOverR (by norm_num : (1 : ℝ) ∈ Ici (1 / 10))]
  refine (struweOverR_le_exp one_pos).trans ?_
  have := exp_bound_div_one_sub_of_interval' (x := 1 ^ 2 / 4) (by norm_num) (by norm_num)
  norm_num at this ⊢
  linarith

/-- From `v = 1 / 10` on the profile is more than `1`, as `struweOverR` is there. -/
theorem one_lt_axisStruweLeaf {v : ℝ} (hv : 1 / 10 ≤ v) : 1 < axisStruweLeaf v :=
  axisStruweLeaf_eqOn_struweOverR hv ▸ one_lt_struweOverR (by linarith)

/-- **The slope of the profile up to `struweShape 1 1 0 (exp (9 / 49))`** lies in `[0, 3 / 7]`:
below `3 / 20` it is that of the leaf near the axis, at most `0.109`; above `1 / 10` it is
`√(log (struweOverR v))`, and `struweOverR v ≤ exp (9 / 49)` there. -/
theorem deriv_axisStruweLeaf_mem_Icc {v : ℝ} (hv : v ≤ struweShape 1 1 0 (exp (9 / 49))) :
    deriv axisStruweLeaf v ∈ Icc (0 : ℝ) (3 / 7) := by
  refine ⟨deriv_axisStruweLeaf_nonneg v, ?_⟩
  rcases lt_or_ge v (3 / 20) with h | h
  · rw [deriv_axisStruweLeaf_eq_deriv_axisLeaf h]
    exact (deriv_axisLeaf_mem_Icc v).2.trans (by norm_num)
  have hv₀ : 0 < v := by linarith
  have hσ := (struweOverR_le_iff_le_struweShape hv₀ (one_le_exp (by norm_num))).2 hv
  rw [deriv_axisStruweLeaf_of_lt (by linarith),
    show (3 / 7 : ℝ) = √(9 / 49) by rw [show (9 / 49 : ℝ) = (3 / 7) ^ 2 by norm_num,
      sqrt_sq (by norm_num)]]
  exact sqrt_le_sqrt ((log_le_iff_le_exp (zero_lt_one.trans (one_lt_struweOverR hv₀))).2 hσ)

/-- For `v > 1 / 10` the second derivative of the profile is `1 / (2 * struweOverR v)`. -/
theorem iteratedDeriv_two_axisStruweLeaf_of_lt {v : ℝ} (hv : 1 / 10 < v) :
    iteratedDeriv 2 axisStruweLeaf v = 1 / (2 * struweOverR v) := by
  rw [(axisStruweLeaf_eventuallyEq_struweOverR hv).iteratedDeriv_eq,
    iteratedDeriv_two_struweOverR (by linarith)]

/-- For `v < -2 / 9` the second derivative of the profile vanishes, as it is constant near
`v`. -/
theorem iteratedDeriv_two_axisStruweLeaf_eq_zero {v : ℝ} (hv : v < -2 / 9) :
    iteratedDeriv 2 axisStruweLeaf v = 0 := by
  have h : axisStruweLeaf =ᶠ[𝓝 v] fun _ ↦ axisTurnRadius :=
    axisStruweLeaf_eqOn_Iic.eventuallyEq_of_mem (Iic_mem_nhds hv)
  rw [h.iteratedDeriv_eq, iteratedDeriv_const, ite_eq_right two_ne_zero]

/-- **The second derivative of the profile is bounded.** It vanishes below `-2 / 9`, is
`1 / (2 * struweOverR v) ≤ 1 / 2` above `1 / 10`, and is continuous, so bounded on `[-1, 1]`. -/
theorem exists_abs_iteratedDeriv_two_axisStruweLeaf_le :
    ∃ C, ∀ v, |iteratedDeriv 2 axisStruweLeaf v| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (contDiff_axisStruweLeaf.continuous_iteratedDeriv 2 (by simp)).continuousOn
  refine ⟨max C (1 / 2), fun v ↦ ?_⟩
  rcases lt_or_ge v (-1) with h | h
  · rw [iteratedDeriv_two_axisStruweLeaf_eq_zero (by linarith), abs_zero]
    exact le_max_of_le_right (by norm_num)
  rcases le_or_gt v 1 with h' | h'
  · exact le_max_of_le_left (by simpa using hC v ⟨h, h'⟩)
  have hσ := one_lt_struweOverR (show 0 < v by linarith)
  rw [iteratedDeriv_two_axisStruweLeaf_of_lt (by linarith), abs_of_pos (by positivity)]
  refine le_max_of_le_right ?_
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- **The margin of the profile.** For `c ∈ [7, 8]` the curve `r = axisStruweLeaf (y - c)` over
the height `y` has the margin `1 / 10` at every point `(y ^ 2, axisStruweLeaf (y - c) ^ 2)` with
`y > 0` and `y - c ≤ struweShape 1 1 0 (exp (9 / c ^ 2))`. Below `y - c = 3 / 20` it is the leaf
near the axis; above `1 / 10` it is the Struwe piece, with `struweOverR (y - c) ≤ exp (9 / c ^ 2)`.
-/
theorem isShapeLevelMarginAt_axisStruweLeaf {c y : ℝ} (hc : c ∈ Icc (7 : ℝ) 8) (hy : 0 < y)
    (hv : y - c ≤ struweShape 1 1 0 (exp (9 / c ^ 2))) :
    IsShapeLevelMarginAt (1 / 10) (shapeGraphOverR fun y ↦ axisStruweLeaf (y - c))
      (y ^ 2, axisStruweLeaf (y - c) ^ 2) := by
  have hsub : Tendsto (fun y ↦ y - c) (𝓝 y) (𝓝 (y - c)) :=
    (continuous_id.sub continuous_const).tendsto y
  rcases lt_or_ge (y - c) (3 / 20) with h | h
  · have he : (fun y ↦ axisStruweLeaf (y - c)) =ᶠ[𝓝 y] fun y ↦ axisLeaf (y - c) :=
      (axisStruweLeaf_eventuallyEq_axisLeaf h).comp_tendsto hsub
    exact (isShapeLevelMarginAt_axisLeaf hc hy).congr_of_eventuallyEq_shapeGraphOverR he hy.le
  · have hv₀ : 0 < y - c := by linarith
    have he : (fun y ↦ axisStruweLeaf (y - c)) =ᶠ[𝓝 y] fun y ↦ struweOverR (y - c) :=
      (axisStruweLeaf_eventuallyEq_struweOverR (by linarith)).comp_tendsto hsub
    have hσ := (struweOverR_le_iff_le_struweShape hv₀ (one_le_exp (by positivity))).2 hv
    have hm := isShapeLevelMarginAt_struweOverR_of_le_exp hc.1 hv₀ hσ
    rw [add_sub_cancel] at hm
    exact hm.congr_of_eventuallyEq_shapeGraphOverR he hy.le

/-- **The margin of the profile up to the end of the Struwe stretch.** For `γ ∈ (0, 1)` and
`c ∈ [7, 8]`, the curve `r = axisStruweLeaf (y - c)` over the height `y` has the margin `1 / 10`
at every point with `y > 0` and `y - c ≤ struweShape 1 1 0 (struweStretchEnd γ c)`. -/
theorem isShapeLevelMarginAt_axisStruweLeaf_of_le_struweStretchEnd {γ c y : ℝ}
    (hγ : γ ∈ Ioo 0 1) (hc : c ∈ Icc (7 : ℝ) 8) (hy : 0 < y)
    (hv : y - c ≤ struweShape 1 1 0 (struweStretchEnd γ c)) :
    IsShapeLevelMarginAt (1 / 10) (shapeGraphOverR fun y ↦ axisStruweLeaf (y - c))
      (y ^ 2, axisStruweLeaf (y - c) ^ 2) := by
  obtain ⟨h₁, h₂⟩ := struweStretchEnd_mem_Ioc hγ hc.1
  refine isShapeLevelMarginAt_axisStruweLeaf hc hy (hv.trans ?_)
  exact (strictMonoOn_struweShape one_pos le_rfl 0).monotoneOn (show _ ∈ Ici (1 : ℝ) from h₁.le)
    (show _ ∈ Ici (1 : ℝ) from one_le_exp (by positivity)) h₂

/-- **The margin of the profile up to `y - c = 1 / 5`.** For `c ∈ [7, 8]`, the curve
`r = axisStruweLeaf (y - c)` over the height `y` has the margin `1 / 10` at every point with
`y > 0` and `y - c ≤ 1 / 5`, as `1 / 5 ≤ 2 * √(9 / c ^ 2) ≤ struweShape 1 1 0 (exp (9 / c ^ 2))`.
-/
theorem isShapeLevelMarginAt_axisStruweLeaf_of_le_one_fifth {c y : ℝ} (hc : c ∈ Icc (7 : ℝ) 8)
    (hy : 0 < y) (hv : y - c ≤ 1 / 5) :
    IsShapeLevelMarginAt (1 / 10) (shapeGraphOverR fun y ↦ axisStruweLeaf (y - c))
      (y ^ 2, axisStruweLeaf (y - c) ^ 2) := by
  refine isShapeLevelMarginAt_axisStruweLeaf hc hy (hv.trans ?_)
  have hP := two_mul_sqrt_log_le_struweShape (one_le_exp (show 0 ≤ 9 / c ^ 2 by positivity))
  rw [log_exp] at hP
  have hs : 1 / 10 ≤ √(9 / c ^ 2) := by
    rw [le_sqrt (by norm_num) (by positivity), le_div_iff₀ (by nlinarith [hc.1])]
    nlinarith [hc.1, hc.2]
  linarith

end SymplecticGeometry

end
