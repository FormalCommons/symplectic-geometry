/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CutoffLeaf

import SymplecticGeometry.Analysis.SpecialFunctions.Log.Bounds
import SymplecticGeometry.Analysis.SpecialFunctions.Sqrt
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.SmoothedMax
import TauCeti.Analysis.Real.Sqrt

/-!
# The bridge leaves

The bridge leaves of Cieliebak and Eliashberg's family of §4.6 lie between the Struwe switch leaf
`7 δ` (`SymplecticGeometry.struweSwitchLeaf`) and the leaves of
`SymplecticGeometry.exists_convexShapeFamily_struweShape`. They are built under one fixed shape,
raised by a constant `t`: `SymplecticGeometry.struweLineShape δ`, the smoothed maximum of width
`δ / 4` of Struwe's shape `S = struweShape δ 4 0`, with value `0` at `4 δ`, and the line
`2 r - 8 δ`, which meet at `4 δ`.

* `S δ ∈ [-√30 δ, 0]` (`SymplecticGeometry.struweShape_four_zero_self_mem_Icc`), from the bound
  `struweShape_sub_struweShape_one_mem_Icc` on the rise of Struwe's shape near the cylinder.
* `S - (2 r - 8 δ) ≥ δ / 4` on `[δ, 7 δ / 2]`, since that difference is concave and at least
  `δ / 4` at both ends, and `2 r - 8 δ - S ≥ δ / 4` from `9 δ / 2` on, since the slope of `S` is
  at most `3 / 2` from `4 δ` on. So the shape is `S` on `[δ, 7 δ / 2]`
  (`SymplecticGeometry.struweLineShape_eq_struweShape`) and the line from `9 δ / 2` on
  (`SymplecticGeometry.struweLineShape_eq_linear`).
* `SymplecticGeometry.isConvexShapeAt_struweLineShape_add`: the raised shape
  `r ↦ struweLineShape δ r + t` is an `i`-convex shape at `r > δ` once it exceeds the two
  quantities of `isConvexShapeAt_struweShape_of_lt` by `2 δ` where `r ≤ 9 δ / 2`, and
  `r < 8 (t - 8 δ)` where `r ≥ 7 δ / 2`. On `[7 δ / 2, 9 δ / 2]` both pieces are `i`-convex
  shapes and `isConvexShapeAt_smoothedMax` applies; elsewhere the shape is one of the pieces
  near `r`. `SymplecticGeometry.isConvexShapeAt_struweLineShape_add_of_le` replaces the first two
  conditions by a height of `22 δ`, since `√(log (r / δ)) ≤ 13 / 10` up to `9 δ / 2`.
* The standard leaf `√(64 r² + ℓ²)` is at least `8 r`
  (`SymplecticGeometry.eight_mul_le_sqrt_sixtyFour_mul_sq_add`) and has slope at most `8`
  (`SymplecticGeometry.deriv_sqrt_sixtyFour_mul_sq_add_le`).

Every bridge leaf is `SymplecticGeometry.bridgeLeaf δ η G t`, the smoothed maximum of width `η` of
a shape `G` and `r ↦ struweLineShape δ r + t`; it is `G` or the raised shape where one of them is
`η` above the other (`SymplecticGeometry.bridgeLeaf_eq_left`,
`SymplecticGeometry.bridgeLeaf_eq_right`).

* `SymplecticGeometry.isConvexShapeAt_bridgeLeaf_sqrtAddLeaf`: for `G = sqrtAddLeaf L δ ℓ` with
  `ℓ ∈ [7 δ, 15 δ / 2]` and `L` as in `isConvexShapeAt_sqrtAddLeaf`, `η = δ / 200` and
  `65 δ / 8 ≤ S δ + t`, the bridge leaf is an `i`-convex shape at every `r > δ`. Where the raised
  shape is used it is at least `G r - η`, which is at least `7 δ` up to `2 δ` and `8 r - 5 δ / 2`
  from there on; that gives the conditions of `isConvexShapeAt_struweLineShape_add`. Where the two
  pieces are within `η`, below `2 δ` the raised shape is at least `65 δ / 8` and `G` is
  `δ / 8 + ℓ + 8 w`, `w = √(r² - δ²)`, so `w ≥ δ / 40`, against slopes `8 r / w` and
  `√2 r / w` (`deriv_struweLineShape_of_lt`, `Real.one_div_sqrt_log_div_le`); from
  `2 δ` on the slopes are at most `11` and `2`.
* `SymplecticGeometry.isConvexShapeAt_bridgeLeaf_sqrt`: for the standard leaf
  `G r = √(64 r² + ℓ²)`, `0 < η ≤ δ / 200` and `3 ℓ + 30 δ ≤ S δ + t`, the bridge leaf is an
  `i`-convex shape at every `r > δ`. Where the raised shape is used it is at least `30 δ`, and there
  `8 r ≤ G r ≤ 2 r + t + δ / 8 + η`, which gives `r < 8 (t - 8 δ)`; the two pieces are
  within `η` only beyond `7 δ / 2`, where their slopes are at most `8` and `2`
  (`SymplecticGeometry.isConvexShapeAt_smoothedMax_of_imp`).
* `SymplecticGeometry.bridgeLeaf_sqrtAddLeaf_eqOn_struweSwitchLeaf`: with
  `G = sqrtAddLeaf L δ (7 δ)`, `η = δ / 200` and `t = 65 δ / 8 - S δ`, the bridge leaf is
  `struweSwitchLeaf L δ (7 δ)` on `(δ, ∞)`. Up to `7 δ / 2` the raised shape is the Struwe
  shape of that leaf, since Struwe's shapes over one cylinder differ by constants; beyond,
  both leaves are `G`, which is at least `8 r - 3 δ` there, while the raised shape is at
  most `2 r + 14 δ`.
* `SymplecticGeometry.bridgeLeaf_sqrtAddLeaf_eqOn_sqrt`: once `3 ℓ + 8 (3 + L) δ ≤ S δ + t`, the
  cutoff region `r < (2 + L) δ` of `sqrtAddLeaf L δ ℓ` lies under the raised shape, so in the
  bridge leaf of width `δ / 200` the standard leaf may replace it.
* `SymplecticGeometry.isConvexShapeAt_bridgeLeaf_of_eq_struweShape`: for a shape `G` that is a
  Struwe shape `c₀ + S` up to `9 δ / 2`, at least `ℓ ≥ 24 δ`, the standard leaf from `ℓ / 4` on,
  and of slope at most `M ≥ 8` on `[3 δ, ℓ / 4]`, the bridge leaf of width
  `η ≤ 6 δ / (2 + M)` is an `i`-convex shape at every `r > δ`, for every `t`. Up to `7 δ / 2`
  it is `G` plus a nonnegative constant; beyond, the raised shape is used only where it is at
  least `ℓ - η`, and there `r < 8 (t - 8 δ)` because `G` is at least `ℓ ≥ 4 r` or `8 r`; the
  two pieces have slopes at most `M` and `2`, and `η (M + 2) ≤ 6 δ ≤ 2 r`.
* `SymplecticGeometry.bridgeLeaf_eq_of_le`: for `t ≤ 8 δ` the raised shape, at most
  `2 r + 8 δ + δ / 8`, lies at least `η ≤ 3 δ` below such a `G`, so the bridge leaf is `G`.
* `SymplecticGeometry.bridgeLeaf_sqrt_eq`: once `3 ℓ + η ≤ S δ + t`, the raised shape lies at
  least `η` above both `G` and the standard leaf up to `ℓ / 4`, where both are at most
  `√5 ℓ ≤ 3 ℓ`, so in the bridge leaf `G` may replace the standard leaf.

`SymplecticGeometry.bridgeFamily L δ ℓ₀ M F` glues the three stages into one family of leaves
`ℓ ∈ [7 δ, 2 ℓ₀]`, with `ℓ₀ ≥ 24 δ` and shapes `F ℓ` for the last stage. Along `ℓ`, smooth
transitions first raise the shape of the first stage from `t₀ = 65 δ / 8 - S δ` to the height
`t₁ = SymplecticGeometry.bridgeHeight L δ ℓ₀`, then narrow the width of the second stage from
`δ / 200` to `η₁ = SymplecticGeometry.bridgeWidth δ M`, and last lower the shape of the third
stage from `t₁` to `8 δ`.

* `SymplecticGeometry.bridgeFamily_of_le`, `SymplecticGeometry.bridgeFamily_of_lt_of_le` and
  `SymplecticGeometry.bridgeFamily_of_lt`: the leaves `ℓ ≤ 15 δ / 2`, `15 δ / 2 < ℓ ≤ ℓ₀` and
  `ℓ₀ < ℓ` are, as functions on all of `ℝ`, the formulas of the first, second and last stage.
* `SymplecticGeometry.bridgeFamily_seven_mul_eqOn`, `SymplecticGeometry.bridgeFamily_eqOn_sqrt`,
  `SymplecticGeometry.bridgeFamily_eqOn_of_ge` and `SymplecticGeometry.bridgeFamily_two_mul_eqOn`:
  on `(δ, ∞)` the leaf `7 δ` is `struweSwitchLeaf L δ (7 δ)`, the leaves of the closed second
  and last stages are given by that stage's formula, so that consecutive stages agree at
  `15 δ / 2` and at `ℓ₀`, and the leaf `2 ℓ₀` is `F (2 ℓ₀)`.
* `SymplecticGeometry.isConvexShapeAt_bridgeFamily`: every leaf is an `i`-convex shape at every
  `r > δ`, stage by stage.

The regularity of the family, which the gluing of `exists_convexShapeFamily_surround` needs:

* `SymplecticGeometry.contDiffAt_bridgeLeaf`: a bridge leaf whose width, height and shape depend
  smoothly on `ℓ` is smooth in `(ℓ, r)` where `r > δ` and the width is nonzero
  (`SymplecticGeometry.contDiffAt_smoothedMax`). So are the formulas of the three stages
  (`SymplecticGeometry.contDiffAt_bridgeLeaf_sqrtAddLeaf`,
  `SymplecticGeometry.contDiffAt_bridgeLeaf_sqrt` and
  `SymplecticGeometry.contDiffAt_bridgeLeaf_bridgeWidth`), on all of
  `ℝ × (δ, ∞)` for the first two and where `(ℓ, r) ↦ F ℓ r` is smooth for the last.
* `SymplecticGeometry.exists_eqOn_bridgeFamily_struweShape`: on some `[δ, u)`, each leaf is a
  Struwe shape `struweShape δ 4 c`. In the first two stages the raised shape starts more than the
  width above the other shape at `δ` (`SymplecticGeometry.exists_eqOn_bridgeLeaf_struweShape`); in
  the last, `F ℓ` is itself a Struwe shape plus a constant there. Hence the slope of each leaf
  tends to `+∞` at `δ` (`SymplecticGeometry.tendsto_deriv_bridgeFamily`) and each leaf is
  continuous on `[δ, ∞)` (`SymplecticGeometry.continuousOn_bridgeFamily`).
* `SymplecticGeometry.contDiffOn_bridgeFamily`: each leaf is as smooth on `(δ, ∞)` as the
  shapes `F ℓ` are, the other shapes of the bridge leaves being smooth there.
* `SymplecticGeometry.bridgeFamily_eq_sqrt`: from `max R ((t₁ + 2 δ) / 6)` on, where every `F ℓ`
  is standard from `R` on, each leaf is the standard leaf, since there the raised shape lies more
  than the width below `8 r` (`SymplecticGeometry.bridgeLeaf_eq_sqrt`); for the first two stages
  this holds from `(t₁ + 2 δ) / 6` on (`SymplecticGeometry.bridgeFamily_eq_sqrt_of_le`).
* `SymplecticGeometry.bridgeFamily_le_or_eq`: on `[δ, (t₁ + 2 δ) / 6)` each leaf is at most
  `2 t₁ + 9 (2 ℓ₀)`, or, in the last stage, equal to `F ℓ`.
* Slopes: the leaves `ℓ ∈ [7 δ, 2 ℓ₀]` have at least the Struwe slope on `(δ, 3 δ]`, and
  those with `ℓ ≤ ℓ₀` have slope at least `2 / 3` on `(δ, ∞)`, as the slope of a smoothed
  maximum is at least the smaller slope of its pieces
  (`SymplecticGeometry.one_div_sqrt_log_le_deriv_bridgeFamily`,
  `SymplecticGeometry.two_div_three_le_deriv_bridgeFamily`, from
  `SymplecticGeometry.two_div_three_le_deriv_struweLineShape`); the leaves `ℓ ∈ [ℓ₀, 2 ℓ₀]`
  exceed `ℓ₀` at `δ` (`SymplecticGeometry.lt_bridgeFamily_self`).
* `SymplecticGeometry.bridgeFamily_le_sqrt_or_eq`: from `(t₁ + 2 δ) / 6` on, every leaf is at most
  the standard leaf `√(64 r² + ℓ²)`, or, in the last stage, equal to `F ℓ`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.6, Proposition 4.27.
-/

public section

noncomputable section

namespace SymplecticGeometry

open Real Set Filter Topology
open scoped ContDiff

variable {δ : ℝ}

/-! ### Bounds on Struwe's shape based at `4 δ` -/

/-- For `δ > 0`, Struwe's shape with value `0` at `4 δ` takes at `δ` a value in `[-√30 δ, 0]`: it
rises by at most `√2 √(4² - 1) δ = √30 δ` from `δ` to `4 δ`. -/
theorem struweShape_four_zero_self_mem_Icc (hδ : 0 < δ) :
    struweShape δ 4 0 δ ∈ Icc (-(√30 * δ)) 0 := by
  have e := congrFun (struweShape_eq_mul_struweShape_one hδ.ne' 4 0) δ
  rw [zero_div, div_self hδ.ne'] at e
  have h := struweShape_sub_struweShape_one_mem_Icc (by norm_num : (1 : ℝ) ≤ 4) 0
    (by norm_num : (1 : ℝ) ≤ 4)
  have h4 : struweShape 1 4 0 4 = 0 := by simpa using struweShape_apply_mul 1 4 0
  rw [h4, ← sqrt_mul zero_le_two] at h
  norm_num at h
  rw [e]
  constructor <;> nlinarith [h.1, h.2]

/-- For `δ > 0`, Struwe's shape with value `0` at `4 δ` is at least `-3 δ / 4` at `7 δ / 2`. -/
private theorem neg_le_struweShape_four_zero (hδ : 0 < δ) :
    -(3 * δ / 4) ≤ struweShape δ 4 0 (7 * δ / 2) := by
  have h := struweShape_sub_struweShape_le hδ (by norm_num : (1 : ℝ) ≤ 4) 0
    (by linarith : δ < 7 * δ / 2) (by linarith : 7 * δ / 2 ≤ 4 * δ)
  rw [struweShape_apply_mul] at h
  have hs := two_div_three_le_sqrt_log_div hδ (by linarith : 2 * δ ≤ 7 * δ / 2)
  have : (4 * δ - 7 * δ / 2) / √(log (7 * δ / 2 / δ)) ≤ (4 * δ - 7 * δ / 2) / (2 / 3) :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) hs
  linarith

/-- For `δ > 0` and `r ≥ 4 δ`, Struwe's shape with value `0` at `4 δ` is at most
`3 / 2 (r - 4 δ)`. -/
private theorem struweShape_four_zero_le (hδ : 0 < δ) {r : ℝ} (hr : 4 * δ ≤ r) :
    struweShape δ 4 0 r ≤ 3 / 2 * (r - 4 * δ) := by
  have h := struweShape_sub_struweShape_le hδ (by norm_num : (1 : ℝ) ≤ 4) 0
    (by linarith : δ < 4 * δ) hr
  rw [struweShape_apply_mul, sub_zero] at h
  have hs := two_div_three_le_sqrt_log_div hδ (by linarith : 2 * δ ≤ 4 * δ)
  have : (r - 4 * δ) / √(log (4 * δ / δ)) ≤ (r - 4 * δ) / (2 / 3) :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) hs
  linarith

/-- For `δ > 0` and `r ≥ 2 δ`, the slope of Struwe's shape based at `4 δ` is at most `3 / 2`. -/
private theorem deriv_struweShape_four_zero_le (hδ : 0 < δ) {r : ℝ} (hr : 2 * δ ≤ r) :
    deriv (struweShape δ 4 0) r ≤ 3 / 2 := by
  rw [deriv_struweShape hδ (by norm_num) 0 (by linarith)]
  have hs := two_div_three_le_sqrt_log_div hδ hr
  calc 1 / √(log (r / δ)) ≤ 1 / (2 / 3) := one_div_le_one_div_of_le (by norm_num) hs
    _ = 3 / 2 := by norm_num

/-- For `δ > 0`, Struwe's shape based at `4 δ` exceeds the line `2 r - 8 δ` by at least `δ / 4`
on `[δ, 7 δ / 2]`: the difference is concave, and at least `δ / 4` at both ends. -/
private theorem linear_add_le_struweShape (hδ : 0 < δ) {r : ℝ} (hr : r ∈ Icc δ (7 * δ / 2)) :
    2 * r - 8 * δ + δ / 4 ≤ struweShape δ 4 0 r := by
  have hc : ConcaveOn ℝ (Ici δ) (fun x ↦ struweShape δ 4 0 x - (2 * x - 8 * δ)) :=
    (strictConcaveOn_struweShape hδ (by norm_num) 0).concaveOn.sub
      (convexOn_id (convex_Ici δ) |>.smul (by norm_num : (0 : ℝ) ≤ 2) |>.sub
        (concaveOn_const _ (convex_Ici δ)))
  have h := hc.ge_on_segment (x := δ) (y := 7 * δ / 2) self_mem_Ici
    (mem_Ici.2 (by linarith)) (by rw [segment_eq_Icc (by linarith)]; exact hr)
  have h₁ := (struweShape_four_zero_self_mem_Icc hδ).1
  have h₂ := neg_le_struweShape_four_zero hδ
  have h30 : √30 ≤ 23 / 4 := by rw [sqrt_le_left (by norm_num)]; norm_num
  have hm : δ / 4 ≤ min (struweShape δ 4 0 δ - (2 * δ - 8 * δ))
      (struweShape δ 4 0 (7 * δ / 2) - (2 * (7 * δ / 2) - 8 * δ)) :=
    le_min (by nlinarith) (by linarith)
  linarith

/-- For `δ > 0`, the line `2 r - 8 δ` exceeds Struwe's shape based at `4 δ` by at least `δ / 4`
from `9 δ / 2` on. -/
private theorem struweShape_add_le_linear (hδ : 0 < δ) {r : ℝ} (hr : 9 * δ / 2 ≤ r) :
    struweShape δ 4 0 r + δ / 4 ≤ 2 * r - 8 * δ := by
  linarith [struweShape_four_zero_le hδ (by linarith : 4 * δ ≤ r)]

/-- For `δ > 0` and `r ≥ 7 δ / 2`, the line `2 r - 8 δ` exceeds Struwe's shape based at `4 δ`
by at most `7 δ / 4` up to `9 δ / 2`. -/
private theorem linear_le_struweShape_add (hδ : 0 < δ) {r : ℝ}
    (hr : r ∈ Icc (7 * δ / 2) (9 * δ / 2)) :
    2 * r - 8 * δ ≤ struweShape δ 4 0 r + 7 * δ / 4 := by
  have hm := (strictMonoOn_struweShape hδ (by norm_num : (1 : ℝ) ≤ 4) 0).monotoneOn
    (mem_Ici.2 (by linarith : δ ≤ 7 * δ / 2)) (mem_Ici.2 (by linarith [hr.1])) hr.1
  linarith [neg_le_struweShape_four_zero hδ, hr.2]

/-! ### The raised Struwe/line shape -/

/-- **The Struwe/line shape** over the cylinder of radius `δ`: the smoothed maximum, of width
`δ / 4`, of Struwe's shape with value `0` at `4 δ` and the line `2 r - 8 δ`. For `δ > 0` it is
Struwe's shape on `[δ, 7 δ / 2]` and the line from `9 δ / 2` on. -/
def struweLineShape (δ r : ℝ) : ℝ :=
  smoothedMax (δ / 4) (struweShape δ 4 0 r) (2 * r - 8 * δ)

theorem struweLineShape_def (δ r : ℝ) :
    struweLineShape δ r = smoothedMax (δ / 4) (struweShape δ 4 0 r) (2 * r - 8 * δ) :=
  (rfl)

/-- For `δ > 0`, the Struwe/line shape is Struwe's shape with value `0` at `4 δ` on
`[δ, 7 δ / 2]`. -/
theorem struweLineShape_eq_struweShape (hδ : 0 < δ) {r : ℝ} (hr : r ∈ Icc δ (7 * δ / 2)) :
    struweLineShape δ r = struweShape δ 4 0 r := by
  rw [struweLineShape_def]
  exact smoothedMax_eq_left (by positivity) (linear_add_le_struweShape hδ hr)

/-- For `δ > 0`, the Struwe/line shape is the line `2 r - 8 δ` from `9 δ / 2` on. -/
theorem struweLineShape_eq_linear (hδ : 0 < δ) {r : ℝ} (hr : 9 * δ / 2 ≤ r) :
    struweLineShape δ r = 2 * r - 8 * δ := by
  rw [struweLineShape_def]
  exact smoothedMax_eq_right (by positivity) (struweShape_add_le_linear hδ hr)

/-- For `δ > 0`, the Struwe/line shape is `Cⁿ` on `(δ, ∞)`, for every `n`. -/
theorem contDiffOn_struweLineShape {n : ℕ∞} (hδ : 0 < δ) :
    ContDiffOn ℝ n (struweLineShape δ) (Ioi δ) := by
  have h : ContDiffOn ℝ n (fun r ↦ (struweShape δ 4 0 r, 2 * r - 8 * δ)) (Ioi δ) :=
    (contDiffOn_struweShape hδ (by norm_num) 0).prodMk (by fun_prop)
  exact (contDiff_smoothedMax (δ / 4)).comp_contDiffOn h

/-- For `δ > 0`, the Struwe/line shape lies above Struwe's shape with value `0` at `4 δ`. -/
theorem struweShape_le_struweLineShape (hδ : 0 < δ) (r : ℝ) :
    struweShape δ 4 0 r ≤ struweLineShape δ r := by
  rw [struweLineShape_def]
  exact (le_max_left _ _).trans (max_le_smoothedMax (by positivity) _ _)

/-- For `δ > 0`, the Struwe/line shape exceeds the larger of its two pieces by at most `δ / 8`. -/
theorem struweLineShape_le (hδ : 0 < δ) (r : ℝ) :
    struweLineShape δ r ≤ max (struweShape δ 4 0 r) (2 * r - 8 * δ) + δ / 8 := by
  rw [struweLineShape_def]
  linarith [smoothedMax_le_max_add (by positivity : 0 < δ / 4) (struweShape δ 4 0 r)
    (2 * r - 8 * δ)]

/-- For `δ > 0` and `r ≥ δ`, Struwe's shape based at `4 δ` is at most `2 r`. -/
private theorem struweShape_four_zero_le_two_mul (hδ : 0 < δ) {r : ℝ} (hr : δ ≤ r) :
    struweShape δ 4 0 r ≤ 2 * r := by
  rcases le_total r (4 * δ) with h | h
  · have hm := (strictMonoOn_struweShape hδ (by norm_num : (1 : ℝ) ≤ 4) 0).monotoneOn
      (mem_Ici.2 hr) (mem_Ici.2 (by linarith)) h
    rw [struweShape_apply_mul] at hm
    linarith
  · linarith [struweShape_four_zero_le hδ h]

/-- For `δ > 0` and `r ≥ δ`, the Struwe/line shape is at most `2 r + δ / 8`. -/
theorem struweLineShape_le_two_mul_add (hδ : 0 < δ) {r : ℝ} (hr : δ ≤ r) :
    struweLineShape δ r ≤ 2 * r + δ / 8 := by
  have h := struweLineShape_le hδ r
  have : max (struweShape δ 4 0 r) (2 * r - 8 * δ) ≤ 2 * r :=
    max_le (struweShape_four_zero_le_two_mul hδ hr) (by linarith)
  linarith

/-- For `δ > 0`, the slope of the Struwe/line shape is at most `2` from `2 δ` on. -/
theorem deriv_struweLineShape_le (hδ : 0 < δ) {r : ℝ} (hr : 2 * δ ≤ r) :
    deriv (struweLineShape δ) r ≤ 2 := by
  have hS : DifferentiableAt ℝ (struweShape δ 4 0) r :=
    (hasDerivAt_struweShape hδ (by norm_num) 0 (by linarith)).differentiableAt
  have hl : HasDerivAt (fun x ↦ 2 * x - 8 * δ) 2 r := by
    simpa using ((hasDerivAt_id r).const_mul 2).sub_const (8 * δ)
  have h := deriv_smoothedMax_le_max (δ := δ / 4) hS hl.differentiableAt
  rw [hl.deriv] at h
  rw [show struweLineShape δ = _ from funext (struweLineShape_def δ)]
  refine h.trans (max_le ?_ le_rfl)
  linarith [deriv_struweShape_four_zero_le hδ hr]

/-- For `δ > 0`, the slope of the Struwe/line shape on `(δ, 7 δ / 2)` is the Struwe slope
`1 / √(log (r / δ))`. -/
theorem deriv_struweLineShape_of_lt (hδ : 0 < δ) {r : ℝ} (hr : δ < r) (hr₇ : r < 7 * δ / 2) :
    deriv (struweLineShape δ) r = 1 / √(log (r / δ)) := by
  rw [← deriv_struweShape hδ (by norm_num : (1 : ℝ) ≤ 4) 0 hr]
  refine EventuallyEq.deriv_eq ?_
  filter_upwards [Ioo_mem_nhds hr hr₇] with x hx
  exact struweLineShape_eq_struweShape hδ ⟨hx.1.le, hx.2.le⟩

/-- For `δ > 0`, the Struwe/line shape lies above the line `2 r - 8 δ`. -/
theorem two_mul_sub_le_struweLineShape (hδ : 0 < δ) (r : ℝ) :
    2 * r - 8 * δ ≤ struweLineShape δ r := by
  rw [struweLineShape_def]
  exact (le_max_right _ _).trans (max_le_smoothedMax (by positivity) _ _)

/-- For `δ > 0`, the slope of the Struwe/line shape is at least `2 / 3` at every `r > δ`: up to
`9 δ / 2` its two pieces have slopes at least `2 / 3`, and beyond it is the line. -/
theorem two_div_three_le_deriv_struweLineShape (hδ : 0 < δ) {r : ℝ} (hr : δ < r) :
    2 / 3 ≤ deriv (struweLineShape δ) r := by
  have hl : HasDerivAt (fun x ↦ 2 * x - 8 * δ) 2 r := by
    simpa using ((hasDerivAt_id r).const_mul 2).sub_const (8 * δ)
  rcases lt_or_ge (9 * δ / 2) r with hr₉ | hr₉
  · have e : struweLineShape δ =ᶠ[𝓝 r] fun x ↦ 2 * x - 8 * δ := by
      filter_upwards [Ioi_mem_nhds hr₉] with x hx using struweLineShape_eq_linear hδ hx.le
    exact le_of_le_of_eq (by norm_num) (e.deriv_eq.trans hl.deriv).symm
  have hS := hasDerivAt_struweShape hδ (by norm_num : (1 : ℝ) ≤ 4) 0 hr
  have h := min_deriv_le_deriv_smoothedMax (δ := δ / 4) hS.differentiableAt hl.differentiableAt
  rw [hS.deriv, hl.deriv] at h
  rw [show struweLineShape δ = _ from funext (struweLineShape_def δ)]
  refine le_trans (le_min ?_ (by norm_num)) h
  have hs := sqrt_log_div_le_thirteen_div_ten hδ (hδ.trans hr) hr₉
  rw [le_div_iff₀ (sqrt_pos.2 (log_pos ((one_lt_div hδ).2 hr)))]
  linarith

/-- **The raised Struwe/line shape is an `i`-convex shape.** Let `δ > 0`, `r > δ` and `t` be such
that, with `L = log (r / δ)`, `struweLineShape δ r + t` exceeds `r √L + 2 δ` and
`2 r √L³ + 2 δ` if `r ≤ 9 δ / 2`, and `r < 8 (t - 8 δ)` if `7 δ / 2 ≤ r`. Then
`r ↦ struweLineShape δ r + t` is an `i`-convex shape at `r`. -/
theorem isConvexShapeAt_struweLineShape_add (hδ : 0 < δ) {t r : ℝ} (hr : δ < r)
    (h₁ : r ≤ 9 * δ / 2 → r * √(log (r / δ)) + 2 * δ < struweLineShape δ r + t)
    (h₂ : r ≤ 9 * δ / 2 → 2 * r * √(log (r / δ)) ^ 3 + 2 * δ < struweLineShape δ r + t)
    (h₃ : 7 * δ / 2 ≤ r → r < 8 * (t - 8 * δ)) :
    IsConvexShapeAt (fun r ↦ struweLineShape δ r + t) r := by
  have hr₀ : 0 < r := hδ.trans hr
  have hT : ∀ x, struweShape δ 4 0 x + t = struweShape δ 4 t x := fun x ↦ by
    rw [← add_zero t, struweShape_add, add_comm, add_zero]
  have hl : ∀ x, 2 * x - 8 * δ + t = t - 8 * δ + 2 * x := fun x ↦ by ring
  -- Struwe's shape raised by `t` is an `i`-convex shape at `r ≤ 9 δ / 2`, with `2 δ` to spare
  -- when `struweLineShape δ r` is within `2 δ` of it.
  have hTc : r ≤ 9 * δ / 2 → struweLineShape δ r < struweShape δ 4 0 r + 2 * δ →
      IsConvexShapeAt (struweShape δ 4 t) r := fun hr₉ hle ↦
    isConvexShapeAt_struweShape_of_lt hδ (by norm_num) hr (by linarith [hT r, h₁ hr₉])
      (by linarith [hT r, h₂ hr₉])
  -- The raised line is an `i`-convex shape at `r ≥ 7 δ / 2`.
  have hLc : 7 * δ / 2 ≤ r → IsConvexShapeAt (fun x ↦ t - 8 * δ + 2 * x) r := fun hr₇ ↦ by
    have h := h₃ hr₇
    exact isConvexShapeAt_linear (by linarith) two_pos ⟨hr₀, by linarith⟩
  rcases lt_or_ge r (7 * δ / 2) with hr₇ | hr₇
  · -- Near `r < 7 δ / 2` the shape is Struwe's.
    have hS := struweLineShape_eq_struweShape hδ ⟨hr.le, hr₇.le⟩
    refine (hTc (by linarith) (by linarith)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hr hr₇] with x hx
    rw [struweLineShape_eq_struweShape hδ ⟨hx.1.le, hx.2.le⟩, hT]
  rcases lt_or_ge (9 * δ / 2) r with hr₉ | hr₉
  · -- Near `r > 9 δ / 2` the shape is the line.
    refine (hLc hr₇).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr₉] with x hx
    rw [struweLineShape_eq_linear hδ (le_of_lt hx), hl]
  -- On `[7 δ / 2, 9 δ / 2]`, the smoothed maximum of two `i`-convex shapes.
  have e : (fun x ↦ struweLineShape δ x + t) =
      fun x ↦ smoothedMax (δ / 4) (struweShape δ 4 t x) (t - 8 * δ + 2 * x) := by
    ext x
    rw [struweLineShape_def, ← smoothedMax_add_add_right, hT, hl]
  have hle : struweLineShape δ r < struweShape δ 4 0 r + 2 * δ := by
    have h := struweLineShape_le hδ r
    have h' := linear_le_struweShape_add hδ ⟨hr₇, hr₉⟩
    have : max (struweShape δ 4 0 r) (2 * r - 8 * δ) ≤ struweShape δ 4 0 r + 7 * δ / 4 :=
      max_le (by linarith) h'
    linarith
  have hd : deriv (struweShape δ 4 t) r ≤ 3 / 2 := by
    rw [← funext hT]
    rw [deriv_add_const]
    exact deriv_struweShape_four_zero_le hδ (by linarith)
  have hdl : deriv (fun x ↦ t - 8 * δ + 2 * x) r = 2 := by
    simp
  rw [e]
  refine isConvexShapeAt_smoothedMax
    ((contDiffOn_struweShape hδ (by norm_num) t).contDiffAt (Ioi_mem_nhds hr))
    (by fun_prop) (by positivity) (hTc hr₉ hle) (hLc hr₇) ?_
  rw [hdl]
  nlinarith

/-- **A raised Struwe/line shape of height `22 δ` is an `i`-convex shape.** Let `δ > 0`, `r > δ`
and `t` be such that `struweLineShape δ r + t ≥ 22 δ` if `r ≤ 9 δ / 2`, and
`r < 8 (t - 8 δ)` if `7 δ / 2 ≤ r`. Then `r ↦ struweLineShape δ r + t` is an `i`-convex shape
at `r`. -/
theorem isConvexShapeAt_struweLineShape_add_of_le (hδ : 0 < δ) {t r : ℝ} (hr : δ < r)
    (h : r ≤ 9 * δ / 2 → 22 * δ ≤ struweLineShape δ r + t)
    (h₃ : 7 * δ / 2 ≤ r → r < 8 * (t - 8 * δ)) :
    IsConvexShapeAt (fun r ↦ struweLineShape δ r + t) r := by
  -- Up to `9 δ / 2`, `√(log (r / δ)) ≤ 13 / 10` and `9 (13 / 10)³ + 2 < 22`.
  have hlog : r ≤ 9 * δ / 2 → √(log (r / δ)) ≤ 13 / 10 :=
    sqrt_log_div_le_thirteen_div_ten hδ (hδ.trans hr)
  refine isConvexShapeAt_struweLineShape_add hδ hr (fun hr₉ ↦ ?_) (fun hr₉ ↦ ?_) h₃
  · have : r * √(log (r / δ)) ≤ 9 * δ / 2 * (13 / 10) :=
      mul_le_mul hr₉ (hlog hr₉) (sqrt_nonneg _) (by positivity)
    linarith [h hr₉]
  · have h3 : √(log (r / δ)) ^ 3 ≤ (13 / 10) ^ 3 :=
      pow_le_pow_left₀ (sqrt_nonneg _) (hlog hr₉) 3
    have : 2 * r * √(log (r / δ)) ^ 3 ≤ 2 * (9 * δ / 2) * (13 / 10) ^ 3 :=
      mul_le_mul (by linarith) h3 (by positivity) (by positivity)
    linarith [h hr₉]

/-! ### The standard leaf -/

/-- The standard leaf `√(64 r² + ℓ²)` is at least `8 r`. -/
theorem eight_mul_le_sqrt_sixtyFour_mul_sq_add (ℓ r : ℝ) : 8 * r ≤ √(64 * r ^ 2 + ℓ ^ 2) :=
  le_sqrt_of_sq_le (by nlinarith [sq_nonneg ℓ])

/-- The slope of the standard leaf `r ↦ √(64 r² + ℓ²)` is at most `8`. -/
theorem deriv_sqrt_sixtyFour_mul_sq_add_le (ℓ r : ℝ) :
    deriv (fun x ↦ √(64 * x ^ 2 + ℓ ^ 2)) r ≤ 8 :=
  (deriv_sqrt_mul_sq_add_le (by norm_num) (sq_nonneg ℓ)).trans_eq
    (by rw [show (64 : ℝ) = 8 ^ 2 by norm_num]; exact sqrt_sq (by norm_num))

/-! ### The bridge leaves -/

/-- **The bridge leaf** over the cylinder of radius `δ`: the smoothed maximum, of width `η`, of a
shape `G` and the Struwe/line shape raised by `t`. Every stage of the bridge is of this form, for
its own `G`, `η` and `t`. -/
def bridgeLeaf (δ η : ℝ) (G : ℝ → ℝ) (t r : ℝ) : ℝ :=
  smoothedMax η (G r) (struweLineShape δ r + t)

theorem bridgeLeaf_def (δ η : ℝ) (G : ℝ → ℝ) (t r : ℝ) :
    bridgeLeaf δ η G t r = smoothedMax η (G r) (struweLineShape δ r + t) :=
  (rfl)

/-- For `η > 0`, the bridge leaf is `G` at a radius where the raised Struwe/line shape lies at
least `η` below `G`. -/
theorem bridgeLeaf_eq_left {η : ℝ} (hη : 0 < η) {G : ℝ → ℝ} {t r : ℝ}
    (h : struweLineShape δ r + t + η ≤ G r) : bridgeLeaf δ η G t r = G r := by
  rw [bridgeLeaf_def]
  exact smoothedMax_eq_left hη h

/-- For `η > 0`, the bridge leaf is the raised Struwe/line shape at a radius where `G` lies at
least `η` below it. -/
theorem bridgeLeaf_eq_right {η : ℝ} (hη : 0 < η) {G : ℝ → ℝ} {t r : ℝ}
    (h : G r + η ≤ struweLineShape δ r + t) :
    bridgeLeaf δ η G t r = struweLineShape δ r + t := by
  rw [bridgeLeaf_def]
  exact smoothedMax_eq_right hη h

/-- For `η > 0`, the bridge leaf lies above `G`. -/
theorem le_bridgeLeaf_left {η : ℝ} (hη : 0 < η) (G : ℝ → ℝ) (t r : ℝ) :
    G r ≤ bridgeLeaf δ η G t r := by
  rw [bridgeLeaf_def]
  exact (le_max_left _ _).trans (max_le_smoothedMax hη _ _)

/-- For `δ < r` and `G` differentiable at `r`, the slope of the bridge leaf at `r` is at least the
smaller of the slopes of `G` and of the Struwe/line shape there, whatever the width `η`. -/
theorem min_deriv_le_deriv_bridgeLeaf (hδ : 0 < δ) (η : ℝ) {G : ℝ → ℝ} (t : ℝ) {r : ℝ}
    (hr : δ < r) (hG : DifferentiableAt ℝ G r) :
    min (deriv G r) (deriv (struweLineShape δ) r) ≤ deriv (bridgeLeaf δ η G t) r := by
  have hP : DifferentiableAt ℝ (fun x ↦ struweLineShape δ x + t) r :=
    (((contDiffOn_struweLineShape (n := 1) hδ).contDiffAt (Ioi_mem_nhds hr)).differentiableAt
      one_ne_zero).add_const t
  have h := min_deriv_le_deriv_smoothedMax (δ := η) hG hP
  rw [deriv_add_const] at h
  rwa [show bridgeLeaf δ η G t = _ from funext (bridgeLeaf_def δ η G t)]

/-- For `δ < r` and `η > 0`, if `G` is continuous at `r` and lies more than `η` below the raised
Struwe/line shape there, then the bridge leaf has at `r` the slope of the Struwe/line shape. -/
theorem deriv_bridgeLeaf_of_lt (hδ : 0 < δ) {η : ℝ} (hη : 0 < η) {G : ℝ → ℝ} {t r : ℝ}
    (hr : δ < r) (hG : ContinuousAt G r) (h : G r + η < struweLineShape δ r + t) :
    deriv (bridgeLeaf δ η G t) r = deriv (struweLineShape δ) r := by
  have hP : ContinuousAt (fun x ↦ struweLineShape δ x + t) r :=
    ((contDiffOn_struweLineShape (n := 0) hδ).continuousOn.continuousAt
      (Ioi_mem_nhds hr)).add continuousAt_const
  rw [show bridgeLeaf δ η G t = _ from funext (bridgeLeaf_def δ η G t)]
  exact (smoothedMax_eventuallyEq_right_of_continuousAt hη hG hP h).deriv_eq.trans
    (deriv_add_const t)

/-- For `η > 0`, the bridge leaf at `r` is `G r`, or at most `3 η / 2` above the raised
Struwe/line shape: unless `G` lies `η` above that shape, both arguments of the smoothed maximum
are below the shape plus `η`. -/
theorem bridgeLeaf_le_add_or_eq {η : ℝ} (hη : 0 < η) (G : ℝ → ℝ) (t r : ℝ) :
    bridgeLeaf δ η G t r ≤ struweLineShape δ r + t + 3 * η / 2 ∨ bridgeLeaf δ η G t r = G r := by
  rcases le_or_gt (struweLineShape δ r + t + η) (G r) with hG | hG
  · exact Or.inr (bridgeLeaf_eq_left hη hG)
  · left
    rw [bridgeLeaf_def]
    linarith [smoothedMax_le_max_add hη (G r) (struweLineShape δ r + t),
      max_le (a := G r) (b := struweLineShape δ r + t) (c := struweLineShape δ r + t + η) hG.le
        (by linarith)]

/-- For `δ > 0` and `G` of class `Cⁿ` on `(δ, ∞)`, the bridge leaf is of class `Cⁿ` on
`(δ, ∞)`. -/
theorem contDiffOn_bridgeLeaf {n : ℕ∞} (hδ : 0 < δ) (η : ℝ) {G : ℝ → ℝ}
    (hG : ContDiffOn ℝ n G (Ioi δ)) (t : ℝ) : ContDiffOn ℝ n (bridgeLeaf δ η G t) (Ioi δ) := by
  have hS : ContDiffOn ℝ n (struweLineShape δ) (Ioi δ) := contDiffOn_struweLineShape hδ
  have h : ContDiffOn ℝ n (fun r ↦ (G r, struweLineShape δ r + t)) (Ioi δ) :=
    hG.prodMk (hS.add contDiffOn_const)
  exact (contDiff_smoothedMax η).comp_contDiffOn h

/-- **The first bridge stage.** Let `δ > 0`, `ℓ ∈ [7 δ, 15 δ / 2]` and `t ≥ 65 δ / 8 - S δ`,
where `S = struweShape δ 4 0`. Then the bridge leaf of width `δ / 200` of `sqrtAddLeaf L δ ℓ` and
the Struwe/line shape raised by `t` is an `i`-convex shape at every `r > δ` when `L` is a
cutoff scale. -/
theorem isConvexShapeAt_bridgeLeaf_sqrtAddLeaf {L ℓ t r : ℝ}
    (hL : IsCutoffScale L) (hδ : 0 < δ)
    (hℓ : ℓ ∈ Icc (7 * δ) (15 * δ / 2)) (ht : 65 * δ / 8 - struweShape δ 4 0 δ ≤ t)
    (hr : δ < r) : IsConvexShapeAt (bridgeLeaf δ (δ / 200) (sqrtAddLeaf L δ ℓ) t) r := by
  obtain ⟨hℓ₇, hℓ₁₅⟩ := hℓ
  have hL₁ := hL.one_le
  have hr₀ : 0 < r := hδ.trans hr
  have hη : (0 : ℝ) < δ / 200 := by positivity
  have hAc : ContDiffAt ℝ 2 (sqrtAddLeaf L δ ℓ) r :=
    (contDiffOn_sqrtAddLeaf L hδ.le ℓ).contDiffAt (Ioi_mem_nhds hr)
  have hPc : ContDiffAt ℝ 2 (fun x ↦ struweLineShape δ x + t) r :=
    ((contDiffOn_struweLineShape hδ).contDiffAt (Ioi_mem_nhds hr)).add
      contDiffAt_const
  set w := √(r ^ 2 - δ ^ 2)
  have hw₀ : 0 < w := sqrt_pos.2 (by nlinarith)
  -- The leaf `A = sqrtAddLeaf L δ ℓ` is at least `8 w`, and `δ / 8 + ℓ + 8 w` up to `2 δ`; from
  -- `2 δ` on, `8 w ≥ 8 r - 5 δ / 2`.
  have hA8 := eight_mul_sqrt_le_sqrtAddLeaf L hδ.le (by linarith : 0 ≤ ℓ) r
  have hA₂ : r ≤ 2 * δ → sqrtAddLeaf L δ ℓ r = 8 * w + (δ / 8 + ℓ) :=
    sqrtAddLeaf_eq_eight_mul_sqrt_add_of_le (by linarith) hδ.le
  have hw₂ : 2 * δ ≤ r → 8 * r - 5 * δ / 2 ≤ 8 * w := fun h ↦ by
    have : r - 5 * δ / 16 ≤ w := le_sqrt_of_sq_le (by nlinarith)
    linarith
  rw [show bridgeLeaf δ (δ / 200) (sqrtAddLeaf L δ ℓ) t = _ from
    funext (bridgeLeaf_def δ (δ / 200) _ t)]
  refine isConvexShapeAt_smoothedMax_of_imp hAc hPc hη
    (fun _ ↦ isConvexShapeAt_sqrtAddLeaf hL hδ ⟨by linarith, hℓ₁₅⟩ hr)
    (fun h ↦ ?_) (fun h ↦ ?_)
  · -- Where the raised Struwe/line shape is used, it is high enough to be an `i`-convex shape.
    have hs₀ : 0 ≤ √(log (r / δ)) := sqrt_nonneg _
    have hH : r ≤ 9 * δ / 2 → r * √(log (r / δ)) + 2 * δ < struweLineShape δ r + t ∧
        2 * r * √(log (r / δ)) ^ 3 + 2 * δ < struweLineShape δ r + t := fun hr₉ ↦ by
      rcases le_total r (2 * δ) with h2 | h2
      · -- Up to `2 δ`, `√(log (r / δ)) ≤ 1` and the leaf is at least `δ / 8 + ℓ ≥ 7 δ`.
        have hs : √(log (r / δ)) ≤ 1 := by
          refine sqrt_le_one.2 ((log_le_sub_one_of_pos (div_pos hr₀ hδ)).trans ?_)
          rw [sub_le_iff_le_add, div_le_iff₀ hδ]
          linarith
        have h3 : √(log (r / δ)) ^ 3 ≤ 1 := pow_le_one₀ hs₀ hs
        have e₁ : r * √(log (r / δ)) ≤ r := mul_le_of_le_one_right hr₀.le hs
        have e₂ : 2 * r * √(log (r / δ)) ^ 3 ≤ 2 * r :=
          mul_le_of_le_one_right (by positivity) h3
        have := hA₂ h2
        constructor <;> nlinarith
      · -- From `2 δ` on, `√(log (r / δ)) ≤ 13 / 10` and the leaf is at least `8 r - 5 δ / 2`.
        have hs := sqrt_log_div_le_thirteen_div_ten hδ (hδ.trans hr) hr₉
        have h3 : √(log (r / δ)) ^ 3 ≤ (13 / 10) ^ 3 := pow_le_pow_left₀ hs₀ hs 3
        have e₁ : r * √(log (r / δ)) ≤ r * (13 / 10) :=
          mul_le_mul_of_nonneg_left hs hr₀.le
        have e₂ : 2 * r * √(log (r / δ)) ^ 3 ≤ 2 * r * (13 / 10) ^ 3 :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
        have := hw₂ h2
        constructor <;> nlinarith
    refine isConvexShapeAt_struweLineShape_add hδ hr (fun hr₉ ↦ (hH hr₉).1)
      (fun hr₉ ↦ (hH hr₉).2) (fun hr₇ ↦ ?_)
    -- Beyond `7 δ / 2`, `8 r - 5 δ / 2 ≤ A ≤ 2 r + δ / 8 + t + δ / 200` makes `t` large.
    have := hw₂ (by linarith)
    have := struweLineShape_le_two_mul_add hδ hr.le
    linarith
  · -- The width condition where the two pieces are within `δ / 200` of each other.
    obtain ⟨h₁, -⟩ := abs_le.1 h
    rcases lt_or_ge r (2 * δ) with h2 | h2
    · -- Below `2 δ`, the slopes are at most `8 r / w` and `√2 r / w`, and `w ≥ δ / 40`.
      have hdA : deriv (sqrtAddLeaf L δ ℓ) r = 8 * r / w :=
        deriv_sqrtAddLeaf_of_lt (by linarith) hδ.le hr h2
      have hdP : deriv (fun x ↦ struweLineShape δ x + t) r ≤ √2 * r / w := by
        rw [deriv_add_const, deriv_struweLineShape_of_lt hδ hr (by linarith)]
        exact Real.one_div_sqrt_log_div_le hδ hr
      -- `P r ≥ S δ + t ≥ 65 δ / 8`, so `A r ≥ P r - δ / 200` gives `w ≥ δ / 40`.
      have hSr := (strictMonoOn_struweShape hδ (by norm_num : (1 : ℝ) ≤ 4) 0).monotoneOn
        self_mem_Ici (mem_Ici.2 hr.le) hr.le
      have hP := struweShape_le_struweLineShape hδ r
      have hwδ : δ / 40 ≤ w := by linarith [hA₂ h2.le]
      have h2' : √2 < 2 := by rw [sqrt_lt' two_pos]; norm_num
      calc δ / 200 * (deriv (sqrtAddLeaf L δ ℓ) r + deriv (fun x ↦ struweLineShape δ x + t) r)
          ≤ δ / 200 * (8 * r / w + √2 * r / w) := by rw [hdA]; gcongr
        _ = δ / 40 * ((8 + √2) / 5 * r) / w := by ring
        _ ≤ w * (2 * r) / w := by
          gcongr
          nlinarith
        _ = 2 * r := by field_simp
    · -- From `2 δ` on, the slopes are at most `11` and `2`.
      have hdA := deriv_sqrtAddLeaf_le hL hδ ⟨by linarith, hℓ₁₅⟩ h2
      have hdP : deriv (fun x ↦ struweLineShape δ x + t) r ≤ 2 := by
        rw [deriv_add_const]
        exact deriv_struweLineShape_le hδ h2
      have : δ / 200 * (deriv (sqrtAddLeaf L δ ℓ) r +
          deriv (fun x ↦ struweLineShape δ x + t) r) ≤ δ / 200 * 13 :=
        mul_le_mul_of_nonneg_left (by linarith) hη.le
      linarith

/-- **The second bridge stage.** Let `δ > 0`, `ℓ ≥ 0`, `0 < η ≤ δ / 200`, and `t` with
`3 ℓ + 30 δ ≤ S δ + t`, where `S = struweShape δ 4 0`. Then the bridge leaf of the standard leaf
`r ↦ √(64 r² + ℓ²)` and the Struwe/line shape raised by `t` is an `i`-convex shape at every
`r > δ`. -/
theorem isConvexShapeAt_bridgeLeaf_sqrt (hδ : 0 < δ) {ℓ η t r : ℝ} (hℓ : 0 ≤ ℓ)
    (hη : η ∈ Ioc 0 (δ / 200)) (ht : 3 * ℓ + 30 * δ ≤ struweShape δ 4 0 δ + t) (hr : δ < r) :
    IsConvexShapeAt (bridgeLeaf δ η (fun r ↦ √(64 * r ^ 2 + ℓ ^ 2)) t) r := by
  obtain ⟨hη₀, hη₁⟩ := hη
  have hr₀ : 0 < r := hδ.trans hr
  have hQe : (fun x ↦ √(64 * x ^ 2 + ℓ ^ 2)) = fun x ↦ √(64 * x ^ 2 - -ℓ ^ 2) := by
    simp only [sub_neg_eq_add]
  have hpos : 0 < 64 * r ^ 2 - -ℓ ^ 2 := by nlinarith [sq_nonneg ℓ]
  have hQc : ContDiffAt ℝ 2 (fun x ↦ √(64 * x ^ 2 + ℓ ^ 2)) r := by
    rw [hQe]
    exact (by fun_prop : ContDiffAt ℝ 2 (fun x ↦ 64 * x ^ 2 - -ℓ ^ 2) r).sqrt hpos.ne'
  have hS2 : ContDiffAt ℝ 2 (struweLineShape δ) r :=
    (contDiffOn_struweLineShape hδ).contDiffAt (Ioi_mem_nhds hr)
  have hPc : ContDiffAt ℝ 2 (fun x ↦ struweLineShape δ x + t) r :=
    hS2.add contDiffAt_const
  -- The standard leaf lies between `8 r` and `8 r + ℓ`, with slope at most `8`.
  have hQ8 := eight_mul_le_sqrt_sixtyFour_mul_sq_add ℓ r
  have hQle : √(64 * r ^ 2 + ℓ ^ 2) ≤ 8 * r + ℓ :=
    (sqrt_le_left (by positivity)).2 (by nlinarith)
  have hdQ := deriv_sqrt_sixtyFour_mul_sq_add_le ℓ r
  -- The raised Struwe/line shape lies between `3 ℓ + 30 δ` and `2 r + δ / 8 + t`.
  have hSδ := (struweShape_four_zero_self_mem_Icc hδ).2
  have hSr := (strictMonoOn_struweShape hδ (by norm_num : (1 : ℝ) ≤ 4) 0).monotoneOn
    self_mem_Ici (mem_Ici.2 hr.le) hr.le
  have hP30 : 3 * ℓ + 30 * δ ≤ struweLineShape δ r + t := by
    linarith [struweShape_le_struweLineShape hδ r]
  have hPle : struweLineShape δ r + t ≤ 2 * r + δ / 8 + t := by
    linarith [struweLineShape_le_two_mul_add hδ hr.le]
  rw [show bridgeLeaf δ η (fun r ↦ √(64 * r ^ 2 + ℓ ^ 2)) t = _ from
    funext (bridgeLeaf_def δ η _ t)]
  refine isConvexShapeAt_smoothedMax_of_imp hQc hPc hη₀ (fun _ ↦ ?_) (fun h ↦ ?_) (fun h ↦ ?_)
  · rw [show (fun x ↦ √(64 * x ^ 2 + ℓ ^ 2)) = fun x ↦ √(ℓ ^ 2 + 64 * x ^ 2) from
      funext fun x ↦ by rw [add_comm]]
    exact isConvexShapeAt_sqrt (by norm_num) hr₀
  · -- Where the raised Struwe/line shape is used, it is high enough to be an `i`-convex shape.
    exact isConvexShapeAt_struweLineShape_add_of_le hδ hr (fun _ ↦ by linarith)
      (fun _ ↦ by linarith)
  · -- The two pieces are within `η` of each other only beyond `7 δ / 2`, where their slopes are
    -- at most `8` and `2`.
    have h' := (abs_le.1 h).1
    have hr₇ : 7 * δ / 2 ≤ r := by
      by_contra! hr₇
      linarith
    have hdP : deriv (fun x ↦ struweLineShape δ x + t) r ≤ 2 := by
      rw [deriv_add_const]
      exact deriv_struweLineShape_le hδ (by linarith [hr₇])
    have : η * (deriv (fun x ↦ √(64 * x ^ 2 + ℓ ^ 2)) r +
        deriv (fun x ↦ struweLineShape δ x + t) r) ≤ η * 10 :=
      mul_le_mul_of_nonneg_left (by linarith) hη₀.le
    linarith

/-- **The first bridge stage starts at the Struwe switch leaf `7 δ`.** For `δ > 0`, with
`S = struweShape δ 4 0` and `t₀ = 65 δ / 8 - S δ`, the bridge leaf of width `δ / 200` of
`sqrtAddLeaf L δ (7 δ)` and the Struwe/line shape raised by `t₀` is
`struweSwitchLeaf L δ (7 δ)` on `(δ, ∞)`. -/
theorem bridgeLeaf_sqrtAddLeaf_eqOn_struweSwitchLeaf (L : ℝ) (hδ : 0 < δ) :
    EqOn (bridgeLeaf δ (δ / 200) (sqrtAddLeaf L δ (7 * δ)) (65 * δ / 8 - struweShape δ 4 0 δ))
      (struweSwitchLeaf L δ (7 * δ)) (Ioi δ) := by
  intro r hr
  rw [mem_Ioi] at hr
  rcases le_or_gt r (7 * δ / 2) with hr₇ | hr₇
  · -- Up to `7 δ / 2` the raised shape is the Struwe shape of `struweSwitchLeaf L δ (7 δ)`.
    have hT : struweLineShape δ r + (65 * δ / 8 - struweShape δ 4 0 δ) =
        struweShape δ 1 (2 * (7 * δ) - 47 * δ / 8) r := by
      rw [struweLineShape_eq_struweShape hδ ⟨hr.le, hr₇⟩,
        struweShape_eq_struweShape_apply_mul hδ (by norm_num) le_rfl 0 hr.le, one_mul,
        add_comm, ← struweShape_add]
      congr 1
      ring
    rw [bridgeLeaf_def, struweSwitchLeaf_of_lt (by linarith), hT]
    congr 1
    ring
  · -- Beyond `7 δ / 2` both leaves are `sqrtAddLeaf L δ (7 δ)`.
    have hA := eight_mul_sqrt_le_sqrtAddLeaf L hδ.le (by positivity : (0 : ℝ) ≤ 7 * δ) r
    have hs : r - 3 * δ / 8 ≤ √(r ^ 2 - δ ^ 2) := le_sqrt_of_sq_le (by nlinarith)
    have hP := struweLineShape_le_two_mul_add hδ hr.le
    have hSδ := (struweShape_four_zero_self_mem_Icc hδ).1
    have h30 : √30 ≤ 23 / 4 := by rw [sqrt_le_left (by norm_num)]; norm_num
    rw [struweSwitchLeaf_of_two_mul_le L hδ ⟨by positivity, le_rfl⟩ (by linarith)]
    exact bridgeLeaf_eq_left (by positivity) (by nlinarith)

/-- **A high enough raised shape hides the cutoff region of `sqrtAddLeaf`.** Let `L, δ > 0`,
`ℓ ≥ 0` and `t` with `3 ℓ + 8 (3 + L) δ ≤ S δ + t`, where `S = struweShape δ 4 0`. Then on
`(δ, ∞)` the bridge leaf of width `δ / 200` of `sqrtAddLeaf L δ ℓ` and the Struwe/line shape
raised by `t` is the bridge leaf of the standard leaf `r ↦ √(64 r² + ℓ²)`. -/
theorem bridgeLeaf_sqrtAddLeaf_eqOn_sqrt {L : ℝ} (hL : 0 < L) (hδ : 0 < δ) {ℓ t : ℝ} (hℓ : 0 ≤ ℓ)
    (ht : 3 * ℓ + 8 * (3 + L) * δ ≤ struweShape δ 4 0 δ + t) :
    EqOn (bridgeLeaf δ (δ / 200) (sqrtAddLeaf L δ ℓ) t)
      (bridgeLeaf δ (δ / 200) (fun r ↦ √(64 * r ^ 2 + ℓ ^ 2)) t) (Ioi δ) := by
  intro r hr
  rw [mem_Ioi] at hr
  rcases le_or_gt ((2 + L) * δ) r with hrL | hrL
  · -- From `(2 + L) δ` on, `sqrtAddLeaf L δ ℓ` is the standard leaf.
    rw [bridgeLeaf_def, bridgeLeaf_def, sqrtAddLeaf_of_ge hL hδ hrL]
  · -- Below `(2 + L) δ`, both shapes lie more than `δ / 200` below the raised shape.
    have hSr := (strictMonoOn_struweShape hδ (by norm_num : (1 : ℝ) ≤ 4) 0).monotoneOn
      self_mem_Ici (mem_Ici.2 hr.le) hr.le
    have hP := struweShape_le_struweLineShape hδ r
    have hA := sqrtAddLeaf_le L hδ.le hℓ (hδ.trans hr).le
    have hQ : √(64 * r ^ 2 + ℓ ^ 2) ≤ 8 * r + ℓ :=
      (sqrt_le_left (by nlinarith)).2 (by nlinarith)
    rw [bridgeLeaf_eq_right (by positivity) (by nlinarith),
      bridgeLeaf_eq_right (by positivity) (by nlinarith)]

/-- **The last bridge stage.** Let `δ > 0`, `ℓ ≥ 24 δ`, `M ≥ 8`, and let `G` be `C²` on
`(δ, ∞)` and an `i`-convex shape at every `r > δ`, with `G = c₀ + S` on `(δ, 9 δ / 2]`, where
`S = struweShape δ 4 0`, `G ≥ ℓ` on `(δ, ∞)`, `G r = √(64 r² + ℓ²)` for `r ≥ ℓ / 4`, and
`|G'| ≤ M` on `[3 δ, ℓ / 4]`. Then for `0 < η ≤ 6 δ / (2 + M)` and every `t`, the bridge leaf of
width `η` of `G` and the Struwe/line shape raised by `t` is an `i`-convex shape at every
`r > δ`. -/
theorem isConvexShapeAt_bridgeLeaf_of_eq_struweShape (hδ : 0 < δ) {ℓ M c₀ η t r : ℝ}
    {G : ℝ → ℝ} (hℓ : 24 * δ ≤ ℓ) (hM : 8 ≤ M) (hGc : ∀ r, δ < r → IsConvexShapeAt G r)
    (hG2 : ContDiffOn ℝ 2 G (Ioi δ))
    (hGS : ∀ r ∈ Ioc δ (9 * δ / 2), G r = c₀ + struweShape δ 4 0 r)
    (hGℓ : ∀ r, δ < r → ℓ ≤ G r) (hGs : ∀ r, ℓ / 4 ≤ r → G r = √(64 * r ^ 2 + ℓ ^ 2))
    (hGd : ∀ r ∈ Icc (3 * δ) (ℓ / 4), |deriv G r| ≤ M) (hη : η ∈ Ioc 0 (6 * δ / (2 + M)))
    (hr : δ < r) : IsConvexShapeAt (bridgeLeaf δ η G t) r := by
  obtain ⟨hη₀, hη₁⟩ := hη
  have hη6 : η * (2 + M) ≤ 6 * δ := (le_div_iff₀ (by linarith)).1 hη₁
  have hηδ : η ≤ 3 * δ / 5 := by nlinarith
  rcases lt_or_ge r (7 * δ / 2) with hr₇ | hr₇
  · -- Up to `7 δ / 2` both pieces are Struwe's shape plus constants, so the leaf is `G` plus the
    -- constant `smoothedMax η c₀ t - c₀ ≥ 0`.
    have hc : 0 ≤ smoothedMax η c₀ t - c₀ := by
      linarith [le_max_left c₀ t, max_le_smoothedMax hη₀ c₀ t]
    refine ((hGc r hr).add_const hc).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hr hr₇] with x hx
    rw [bridgeLeaf_def, struweLineShape_eq_struweShape hδ ⟨hx.1.le, hx.2.le⟩,
      hGS x ⟨hx.1, by linarith [hx.2]⟩, add_comm (struweShape δ 4 0 x) t,
      smoothedMax_add_add_right]
    ring
  have hG2r : ContDiffAt ℝ 2 G r := hG2.contDiffAt (Ioi_mem_nhds hr)
  have hPc : ContDiffAt ℝ 2 (fun x ↦ struweLineShape δ x + t) r :=
    ((contDiffOn_struweLineShape hδ).contDiffAt (Ioi_mem_nhds hr)).add
      contDiffAt_const
  -- Beyond `ℓ / 4`, `G` is the standard leaf: at least `8 r`, with slope at most `8`.
  have hG8 : ℓ / 4 ≤ r → 8 * r ≤ G r := fun h ↦
    (hGs r h).symm ▸ eight_mul_le_sqrt_sixtyFour_mul_sq_add ℓ r
  have hdG : deriv G r ≤ M := by
    rcases le_or_gt r (ℓ / 4) with h | h
    · exact (le_abs_self _).trans (hGd r ⟨by linarith, h⟩)
    · have e : G =ᶠ[𝓝 r] fun x ↦ √(64 * x ^ 2 + ℓ ^ 2) := by
        filter_upwards [Ioi_mem_nhds h] with x hx using hGs x hx.le
      rw [e.deriv_eq]
      exact (deriv_sqrt_sixtyFour_mul_sq_add_le ℓ r).trans hM
  have hP := struweLineShape_le_two_mul_add hδ hr.le
  rw [show bridgeLeaf δ η G t = _ from funext (bridgeLeaf_def δ η G t)]
  refine isConvexShapeAt_smoothedMax_of_imp hG2r hPc hη₀ (fun _ ↦ hGc r hr) (fun h ↦ ?_)
    (fun _ ↦ ?_)
  · -- Where the raised Struwe/line shape is used, it is at least `ℓ - η ≥ 22 δ`, which gives the
    -- conditions of `isConvexShapeAt_struweLineShape_add_of_le`.
    have hGr := hGℓ r hr
    refine isConvexShapeAt_struweLineShape_add_of_le hδ hr (fun _ ↦ by linarith) (fun _ ↦ ?_)
    -- Below `ℓ / 4`, `G ≥ ℓ ≥ 4 r`; beyond, `G ≥ 8 r`.
    rcases le_or_gt r (ℓ / 4) with h4 | h4
    · linarith
    · linarith [hG8 h4.le]
  · -- Where the two pieces are within `η`, `r ≥ 7 δ / 2` and the slopes are at most `M` and `2`.
    have hdP : deriv (fun x ↦ struweLineShape δ x + t) r ≤ 2 := by
      rw [deriv_add_const]
      exact deriv_struweLineShape_le hδ (by linarith)
    have : η * (deriv G r + deriv (fun x ↦ struweLineShape δ x + t) r) ≤ η * (M + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hη₀.le
    linarith

/-- **The last bridge stage ends at `G`.** Let `δ > 0`, `ℓ ≥ 24 δ`, `0 < η ≤ 3 δ` and
`t ≤ 8 δ`, and let `G ≥ ℓ` on `(δ, ∞)` with `G r = √(64 r² + ℓ²)` for `r ≥ ℓ / 4`. Then at every
`r > δ` the bridge leaf of width `η` of `G` and the Struwe/line shape raised by `t` is `G r`. -/
theorem bridgeLeaf_eq_of_le (hδ : 0 < δ) {ℓ η t r : ℝ} {G : ℝ → ℝ} (hℓ : 24 * δ ≤ ℓ)
    (hη : η ∈ Ioc 0 (3 * δ)) (ht : t ≤ 8 * δ) (hGℓ : ∀ r, δ < r → ℓ ≤ G r)
    (hGs : ∀ r, ℓ / 4 ≤ r → G r = √(64 * r ^ 2 + ℓ ^ 2)) (hr : δ < r) :
    bridgeLeaf δ η G t r = G r := by
  -- The raised Struwe/line shape is at most `2 r + 8 δ + δ / 8`, while `G ≥ ℓ ≥ 4 r` below
  -- `ℓ / 4` and `G ≥ 8 r` beyond.
  have hP := struweLineShape_le_two_mul_add hδ hr.le
  refine bridgeLeaf_eq_left hη.1 ?_
  rcases le_or_gt r (ℓ / 4) with h4 | h4
  · linarith [hGℓ r hr, hη.2]
  · linarith [hη.2, (hGs r h4.le).symm ▸ eight_mul_le_sqrt_sixtyFour_mul_sq_add ℓ r]

/-- **A high enough raised shape hides where `G` differs from the standard leaf.** Let `δ, η > 0`,
let `G` be an `i`-convex shape at every `r > δ`, with
`G r = √(64 r² + ℓ²)` for `r ≥ ℓ / 4`, and let `3 ℓ + η ≤ S δ + t`, where
`S = struweShape δ 4 0`. Then at every `r > δ` the bridge leaves of width `η` of the standard
leaf `r ↦ √(64 r² + ℓ²)` and of `G`, with the Struwe/line shape raised by `t`, agree. -/
theorem bridgeLeaf_sqrt_eq (hδ : 0 < δ) {ℓ η t r : ℝ} {G : ℝ → ℝ} (hη : 0 < η)
    (hGc : ∀ r, δ < r → IsConvexShapeAt G r) (hGs : ∀ r, ℓ / 4 ≤ r → G r = √(64 * r ^ 2 + ℓ ^ 2))
    (ht : 3 * ℓ + η ≤ struweShape δ 4 0 δ + t) (hr : δ < r) :
    bridgeLeaf δ η (fun r ↦ √(64 * r ^ 2 + ℓ ^ 2)) t r = bridgeLeaf δ η G t r := by
  rcases le_or_gt (ℓ / 4) r with h4 | h4
  · rw [bridgeLeaf_def, bridgeLeaf_def, hGs r h4]
  -- Below `ℓ / 4`, both shapes are at most `√(64 (ℓ / 4)² + ℓ²) = √5 ℓ ≤ 3 ℓ`, as `G` is
  -- increasing, while the raised Struwe/line shape is at least `S δ + t`.
  have hℓ : 0 ≤ ℓ := by linarith
  have h5 : √(64 * (ℓ / 4) ^ 2 + ℓ ^ 2) ≤ 3 * ℓ :=
    (sqrt_le_left (by positivity)).2 (by nlinarith)
  -- `G` is differentiable, hence continuous, on `(δ, ∞)`, since its slope there is positive.
  have hG : ContinuousOn G (Ici r) := fun x hx ↦
    (differentiableAt_of_deriv_ne_zero (hGc x (hr.trans_le hx)).deriv_pos.ne').continuousAt
      |>.continuousWithinAt
  have hGr : G r ≤ 3 * ℓ := by
    have := (strictMonoOn_Ici_of_isConvexShapeAt hG fun x hx ↦ hGc x (hr.trans hx)).monotoneOn
      self_mem_Ici (mem_Ici.2 h4.le) h4.le
    rw [hGs _ le_rfl] at this
    linarith
  have hQr : √(64 * r ^ 2 + ℓ ^ 2) ≤ 3 * ℓ :=
    (sqrt_le_sqrt (by nlinarith [hδ.trans hr])).trans h5
  have hSr := (strictMonoOn_struweShape hδ (by norm_num : (1 : ℝ) ≤ 4) 0).monotoneOn
    self_mem_Ici (mem_Ici.2 hr.le) hr.le
  have hP := struweShape_le_struweLineShape hδ r
  rw [bridgeLeaf_eq_right hη (by linarith), bridgeLeaf_eq_right hη (by linarith)]

/-! ### The glued bridge family -/

/-- The height `t₁ = 3 (2 ℓ₀) + 8 (3 + L) δ - S δ`, with `S = struweShape δ 4 0`, to which the
first stage of `SymplecticGeometry.bridgeFamily` raises the Struwe/line shape. -/
def bridgeHeight (L δ ℓ₀ : ℝ) : ℝ :=
  3 * (2 * ℓ₀) + 8 * (3 + L) * δ - struweShape δ 4 0 δ

theorem bridgeHeight_def (L δ ℓ₀ : ℝ) :
    bridgeHeight L δ ℓ₀ = 3 * (2 * ℓ₀) + 8 * (3 + L) * δ - struweShape δ 4 0 δ :=
  (rfl)

/-- For `δ > 0`, the height `t₁ = bridgeHeight L δ ℓ₀` of the bridge family is at least
`6 ℓ₀ + 24 δ + 8 L δ`, since `S δ ≤ 0` for `S = struweShape δ 4 0`. -/
theorem add_le_bridgeHeight (L : ℝ) (hδ : 0 < δ) (ℓ₀ : ℝ) :
    6 * ℓ₀ + 24 * δ + 8 * L * δ ≤ bridgeHeight L δ ℓ₀ := by
  rw [bridgeHeight_def]
  linarith [(struweShape_four_zero_self_mem_Icc hδ).2]

/-- For `δ > 0`, the height `t₁ = bridgeHeight L δ ℓ₀` of the bridge family is at most
`6 ℓ₀ + (30 + 8 L) δ`, since `S δ ≥ -√30 δ ≥ -6 δ` for `S = struweShape δ 4 0`. -/
theorem bridgeHeight_le (L : ℝ) (hδ : 0 < δ) (ℓ₀ : ℝ) :
    bridgeHeight L δ ℓ₀ ≤ 6 * ℓ₀ + (30 + 8 * L) * δ := by
  have h30 : √30 ≤ 6 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have := (struweShape_four_zero_self_mem_Icc hδ).1
  rw [bridgeHeight_def]
  nlinarith

/-- For `L, δ, ℓ₀ ≥ 0`, the height `t₀ = 65 δ / 8 - S δ`, with `S = struweShape δ 4 0`, from
which the first stage of the bridge family starts is at most the height
`t₁ = bridgeHeight L δ ℓ₀` to which it rises. -/
theorem sub_struweShape_le_bridgeHeight {L ℓ₀ : ℝ} (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hℓ₀ : 0 ≤ ℓ₀) :
    65 * δ / 8 - struweShape δ 4 0 δ ≤ bridgeHeight L δ ℓ₀ := by
  rw [bridgeHeight_def]
  nlinarith [mul_nonneg hL hδ]

/-- The width `η₁ = min (δ / 200) (6 δ / (2 + M))` of the last stage of
`SymplecticGeometry.bridgeFamily`, for a slope bound `M` of its shapes. -/
def bridgeWidth (δ M : ℝ) : ℝ :=
  min (δ / 200) (6 * δ / (2 + M))

theorem bridgeWidth_def (δ M : ℝ) : bridgeWidth δ M = min (δ / 200) (6 * δ / (2 + M)) :=
  (rfl)

theorem bridgeWidth_le (δ M : ℝ) : bridgeWidth δ M ≤ δ / 200 :=
  min_le_left _ _

theorem bridgeWidth_le_six_mul_div (δ M : ℝ) : bridgeWidth δ M ≤ 6 * δ / (2 + M) :=
  min_le_right _ _

theorem bridgeWidth_pos (hδ : 0 < δ) {M : ℝ} (hM : 0 ≤ M) : 0 < bridgeWidth δ M :=
  lt_min (by positivity) (by positivity)

/-- **The glued bridge family** over the cylinder of radius `δ`, for `ℓ` from `7 δ` to
`ℓ₁ = 2 ℓ₀`, made of bridge leaves (`SymplecticGeometry.bridgeLeaf`). With
`S = struweShape δ 4 0`, `t₀ = 65 δ / 8 - S δ`, `t₁ = bridgeHeight L δ ℓ₀`,
`η₁ = bridgeWidth δ M` and `τ = Real.smoothTransition`, its leaf `ℓ` is
* for `ℓ ≤ 15 δ / 2`, the bridge leaf of width `δ / 200` of `sqrtAddLeaf L δ ℓ`, raised by
  `t₀ + (t₁ - t₀) τ ((ℓ - 7 δ) / (δ / 2))`;
* for `15 δ / 2 < ℓ ≤ ℓ₀`, the bridge leaf of the standard leaf `r ↦ √(64 r² + ℓ²)`, raised by
  `t₁`, of width `δ / 200 - (δ / 200 - η₁) τ ((ℓ - 15 δ / 2) / (ℓ₀ - 15 δ / 2))`;
* for `ℓ₀ < ℓ`, the bridge leaf of width `η₁` of `F ℓ`, raised by
  `t₁ - (t₁ - 8 δ) τ ((ℓ - ℓ₀) / ℓ₀)`. -/
def bridgeFamily (L δ ℓ₀ M : ℝ) (F : ℝ → ℝ → ℝ) (ℓ : ℝ) : ℝ → ℝ :=
  if ℓ ≤ 15 * δ / 2 then
    bridgeLeaf δ (δ / 200) (sqrtAddLeaf L δ ℓ)
      (65 * δ / 8 - struweShape δ 4 0 δ + (bridgeHeight L δ ℓ₀ -
        (65 * δ / 8 - struweShape δ 4 0 δ)) * smoothTransition ((ℓ - 7 * δ) / (δ / 2)))
  else if ℓ ≤ ℓ₀ then
    bridgeLeaf δ (δ / 200 - (δ / 200 - bridgeWidth δ M) *
        smoothTransition ((ℓ - 15 * δ / 2) / (ℓ₀ - 15 * δ / 2)))
      (fun r ↦ √(64 * r ^ 2 + ℓ ^ 2)) (bridgeHeight L δ ℓ₀)
  else
    bridgeLeaf δ (bridgeWidth δ M) (F ℓ)
      (bridgeHeight L δ ℓ₀ - (bridgeHeight L δ ℓ₀ - 8 * δ) *
        smoothTransition ((ℓ - ℓ₀) / ℓ₀))

theorem bridgeFamily_def (L δ ℓ₀ M : ℝ) (F : ℝ → ℝ → ℝ) (ℓ : ℝ) :
    bridgeFamily L δ ℓ₀ M F ℓ =
      if ℓ ≤ 15 * δ / 2 then
        bridgeLeaf δ (δ / 200) (sqrtAddLeaf L δ ℓ)
          (65 * δ / 8 - struweShape δ 4 0 δ + (bridgeHeight L δ ℓ₀ -
            (65 * δ / 8 - struweShape δ 4 0 δ)) * smoothTransition ((ℓ - 7 * δ) / (δ / 2)))
      else if ℓ ≤ ℓ₀ then
        bridgeLeaf δ (δ / 200 - (δ / 200 - bridgeWidth δ M) *
            smoothTransition ((ℓ - 15 * δ / 2) / (ℓ₀ - 15 * δ / 2)))
          (fun r ↦ √(64 * r ^ 2 + ℓ ^ 2)) (bridgeHeight L δ ℓ₀)
      else
        bridgeLeaf δ (bridgeWidth δ M) (F ℓ)
          (bridgeHeight L δ ℓ₀ - (bridgeHeight L δ ℓ₀ - 8 * δ) *
            smoothTransition ((ℓ - ℓ₀) / ℓ₀)) :=
  (rfl)

/-- The leaves `ℓ ≤ 15 δ / 2` of the bridge family: the first stage. -/
theorem bridgeFamily_of_le {L ℓ₀ M : ℝ} {F : ℝ → ℝ → ℝ} {ℓ : ℝ} (hℓ : ℓ ≤ 15 * δ / 2) :
    bridgeFamily L δ ℓ₀ M F ℓ = bridgeLeaf δ (δ / 200) (sqrtAddLeaf L δ ℓ)
      (65 * δ / 8 - struweShape δ 4 0 δ + (bridgeHeight L δ ℓ₀ -
        (65 * δ / 8 - struweShape δ 4 0 δ)) * smoothTransition ((ℓ - 7 * δ) / (δ / 2))) := by
  rw [bridgeFamily_def, ite_eq_left hℓ]

/-- The leaves `15 δ / 2 < ℓ ≤ ℓ₀` of the bridge family: the second stage. -/
theorem bridgeFamily_of_lt_of_le {L ℓ₀ M : ℝ} {F : ℝ → ℝ → ℝ} {ℓ : ℝ} (hℓ₁ : 15 * δ / 2 < ℓ)
    (hℓ₂ : ℓ ≤ ℓ₀) :
    bridgeFamily L δ ℓ₀ M F ℓ = bridgeLeaf δ (δ / 200 - (δ / 200 - bridgeWidth δ M) *
        smoothTransition ((ℓ - 15 * δ / 2) / (ℓ₀ - 15 * δ / 2)))
      (fun r ↦ √(64 * r ^ 2 + ℓ ^ 2)) (bridgeHeight L δ ℓ₀) := by
  rw [bridgeFamily_def, ite_eq_right hℓ₁.not_ge, ite_eq_left hℓ₂]

/-- The leaves `ℓ > ℓ₀` of the bridge family, for `15 δ / 2 < ℓ₀`: the last stage. -/
theorem bridgeFamily_of_lt {L ℓ₀ M : ℝ} {F : ℝ → ℝ → ℝ} {ℓ : ℝ} (hℓ₀ : 15 * δ / 2 < ℓ₀)
    (hℓ : ℓ₀ < ℓ) :
    bridgeFamily L δ ℓ₀ M F ℓ = bridgeLeaf δ (bridgeWidth δ M) (F ℓ)
      (bridgeHeight L δ ℓ₀ - (bridgeHeight L δ ℓ₀ - 8 * δ) *
        smoothTransition ((ℓ - ℓ₀) / ℓ₀)) := by
  rw [bridgeFamily_def, ite_eq_right (hℓ₀.trans hℓ).not_ge, ite_eq_right hℓ.not_ge]

/-- **The bridge family starts at the Struwe switch leaf.** For `δ > 0`, the leaf `7 δ` of the
bridge family is `struweSwitchLeaf L δ (7 δ)` on `(δ, ∞)`. -/
theorem bridgeFamily_seven_mul_eqOn (L : ℝ) (hδ : 0 < δ) (ℓ₀ M : ℝ) (F : ℝ → ℝ → ℝ) :
    EqOn (bridgeFamily L δ ℓ₀ M F (7 * δ)) (struweSwitchLeaf L δ (7 * δ)) (Ioi δ) := by
  rw [bridgeFamily_of_le (by linarith), sub_self, zero_div, smoothTransition.zero, mul_zero,
    add_zero]
  exact bridgeLeaf_sqrtAddLeaf_eqOn_struweSwitchLeaf L hδ

/-- The leaves `ℓ ∈ [15 δ / 2, ℓ₀]` of the bridge family, for `L, δ > 0`, are on `(δ, ∞)` the
bridge leaves of the second stage. At `ℓ = 15 δ / 2` this is the agreement of the first two
stages. -/
theorem bridgeFamily_eqOn_sqrt {L ℓ₀ ℓ : ℝ} (hL : 0 < L) (hδ : 0 < δ) (M : ℝ)
    (F : ℝ → ℝ → ℝ) (hℓ : ℓ ∈ Icc (15 * δ / 2) ℓ₀) :
    EqOn (bridgeFamily L δ ℓ₀ M F ℓ)
      (bridgeLeaf δ (δ / 200 - (δ / 200 - bridgeWidth δ M) *
          smoothTransition ((ℓ - 15 * δ / 2) / (ℓ₀ - 15 * δ / 2)))
        (fun r ↦ √(64 * r ^ 2 + ℓ ^ 2)) (bridgeHeight L δ ℓ₀)) (Ioi δ) := by
  obtain ⟨hℓ₁, hℓ₂⟩ := hℓ
  rcases hℓ₁.lt_or_eq with hℓ₁ | rfl
  · rw [bridgeFamily_of_lt_of_le hℓ₁ hℓ₂]
    exact eqOn_refl _ _
  · -- At `15 δ / 2` the first stage is raised to `t₁`, which hides the cutoff region.
    rw [bridgeFamily_of_le le_rfl, sub_self, zero_div, smoothTransition.zero, mul_zero, sub_zero,
      show (15 * δ / 2 - 7 * δ) / (δ / 2) = 1 by field_simp; ring, smoothTransition.one, mul_one,
      add_sub_cancel]
    refine bridgeLeaf_sqrtAddLeaf_eqOn_sqrt hL hδ (by positivity) ?_
    rw [bridgeHeight_def]
    linarith

/-- The leaves `ℓ ≥ ℓ₀` of the bridge family, for `L ≥ 0`, `δ > 0`, `15 δ / 2 < ℓ₀` and
`M ≥ 0`, are on `(δ, ∞)` the bridge leaves of the last stage, once `F ℓ₀` is an `i`-convex
shape at every `r > δ` and the standard leaf `r ↦ √(64 r² + ℓ₀²)` from `ℓ₀ / 4` on. At
`ℓ = ℓ₀` this is the agreement of the last two stages. -/
theorem bridgeFamily_eqOn_of_ge {L ℓ₀ M ℓ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ)
    (hℓ₀ : 15 * δ / 2 < ℓ₀) (hM : 0 ≤ M) {F : ℝ → ℝ → ℝ}
    (hFc : ∀ r, δ < r → IsConvexShapeAt (F ℓ₀) r)
    (hFs : ∀ r, ℓ₀ / 4 ≤ r → F ℓ₀ r = √(64 * r ^ 2 + ℓ₀ ^ 2)) (hℓ : ℓ₀ ≤ ℓ) :
    EqOn (bridgeFamily L δ ℓ₀ M F ℓ)
      (bridgeLeaf δ (bridgeWidth δ M) (F ℓ)
        (bridgeHeight L δ ℓ₀ - (bridgeHeight L δ ℓ₀ - 8 * δ) *
          smoothTransition ((ℓ - ℓ₀) / ℓ₀))) (Ioi δ) := by
  have h15 : ¬ℓ ≤ 15 * δ / 2 := by linarith
  rcases hℓ.lt_or_eq with hℓ | rfl
  · rw [bridgeFamily_of_lt hℓ₀ hℓ]
    exact eqOn_refl _ _
  · -- At `ℓ₀` the second stage has width `η₁`, and its raised shape at height `t₁` hides where
    -- `F ℓ₀` differs from the standard leaf.
    intro r hr
    rw [bridgeFamily_def, ite_eq_right h15, ite_eq_left le_rfl, sub_self, zero_div,
      smoothTransition.zero, mul_zero, sub_zero, div_self (by linarith),
      smoothTransition.one, mul_one, sub_sub_cancel]
    refine bridgeLeaf_sqrt_eq hδ (bridgeWidth_pos hδ hM) hFc hFs ?_ hr
    rw [bridgeHeight_def]
    nlinarith [bridgeWidth_le δ M, mul_nonneg hL hδ.le]

/-- **The bridge family ends at `F ℓ₁`.** For `δ > 0`, `24 δ ≤ ℓ₀` and `M ≥ 0`, the leaf
`ℓ₁ = 2 ℓ₀` of the bridge family is `F ℓ₁` on `(δ, ∞)`, once `F ℓ₁ ≥ ℓ₁` on `(δ, ∞)` and
`F ℓ₁` is the standard leaf `r ↦ √(64 r² + ℓ₁²)` from `ℓ₁ / 4` on. -/
theorem bridgeFamily_two_mul_eqOn (L : ℝ) (hδ : 0 < δ) {ℓ₀ M : ℝ} (hℓ₀ : 24 * δ ≤ ℓ₀)
    (hM : 0 ≤ M) {F : ℝ → ℝ → ℝ} (hFℓ : ∀ r, δ < r → 2 * ℓ₀ ≤ F (2 * ℓ₀) r)
    (hFs : ∀ r, 2 * ℓ₀ / 4 ≤ r → F (2 * ℓ₀) r = √(64 * r ^ 2 + (2 * ℓ₀) ^ 2)) :
    EqOn (bridgeFamily L δ ℓ₀ M F (2 * ℓ₀)) (F (2 * ℓ₀)) (Ioi δ) := by
  intro r hr
  have hℓ₀' : 0 < ℓ₀ := by linarith
  rw [bridgeFamily_def, ite_eq_right (by linarith), ite_eq_right (by linarith),
    show (2 * ℓ₀ - ℓ₀) / ℓ₀ = 1 by field_simp; ring, smoothTransition.one, mul_one,
    sub_sub_cancel]
  exact bridgeLeaf_eq_of_le hδ (by linarith) ⟨bridgeWidth_pos hδ hM,
    (bridgeWidth_le δ M).trans (by linarith)⟩ le_rfl hFℓ hFs hr

/-- **The leaves of the bridge family are `i`-convex shapes.** Let `δ > 0`, `24 δ ≤ ℓ₀`,
`ℓ₁ = 2 ℓ₀` and `M ≥ 8`, let `L` be a cutoff scale, and let every `F ℓ`,
`ℓ ∈ [ℓ₀, ℓ₁]`, be `C²` on `(δ, ∞)` and an `i`-convex shape at every `r > δ`, a constant plus
`struweShape δ 4 0` on `(δ, 9 δ / 2]`, at least `ℓ` on `(δ, ∞)`, the standard leaf
`r ↦ √(64 r² + ℓ²)` from `ℓ / 4` on, and of slope at most `M` in absolute value on
`[3 δ, ℓ / 4]`. Then for `ℓ ∈ [7 δ, ℓ₁]` the leaf `ℓ` of the bridge family is an `i`-convex
shape at every `r > δ`. -/
theorem isConvexShapeAt_bridgeFamily {L ℓ₀ M ℓ r : ℝ}
    (hL : IsCutoffScale L) (hδ : 0 < δ) (hℓ₀ : 24 * δ ≤ ℓ₀)
    (hM : 8 ≤ M) {F : ℝ → ℝ → ℝ}
    (hFc : ∀ ℓ ∈ Icc ℓ₀ (2 * ℓ₀), ∀ r, δ < r → IsConvexShapeAt (F ℓ) r)
    (hF2 : ∀ ℓ ∈ Icc ℓ₀ (2 * ℓ₀), ContDiffOn ℝ 2 (F ℓ) (Ioi δ))
    (hFS : ∀ ℓ ∈ Icc ℓ₀ (2 * ℓ₀), ∃ c, ∀ r ∈ Ioc δ (9 * δ / 2), F ℓ r = c + struweShape δ 4 0 r)
    (hFℓ : ∀ ℓ ∈ Icc ℓ₀ (2 * ℓ₀), ∀ r, δ < r → ℓ ≤ F ℓ r)
    (hFs : ∀ ℓ ∈ Icc ℓ₀ (2 * ℓ₀), ∀ r, ℓ / 4 ≤ r → F ℓ r = √(64 * r ^ 2 + ℓ ^ 2))
    (hFd : ∀ ℓ ∈ Icc ℓ₀ (2 * ℓ₀), ∀ r ∈ Icc (3 * δ) (ℓ / 4), |deriv (F ℓ) r| ≤ M)
    (hℓ : ℓ ∈ Icc (7 * δ) (2 * ℓ₀)) (hr : δ < r) :
    IsConvexShapeAt (bridgeFamily L δ ℓ₀ M F ℓ) r := by
  obtain ⟨hℓ₇, hℓ₁⟩ := hℓ
  have hL₁ := hL.one_le
  have hη₀ := bridgeWidth_pos hδ (by linarith : (0 : ℝ) ≤ M)
  have hη₁ := bridgeWidth_le δ M
  rcases le_or_gt ℓ (15 * δ / 2) with h15 | h15
  · -- The first stage, raised at least to `t₀`.
    rw [bridgeFamily_of_le h15]
    refine isConvexShapeAt_bridgeLeaf_sqrtAddLeaf hL hδ ⟨hℓ₇, h15⟩ ?_ hr
    have : 65 * δ / 8 - struweShape δ 4 0 δ ≤ bridgeHeight L δ ℓ₀ :=
      sub_struweShape_le_bridgeHeight (by linarith) hδ.le (by linarith)
    nlinarith [smoothTransition.nonneg ((ℓ - 7 * δ) / (δ / 2))]
  -- Beyond the first stage, the leaf is that of its stage on `(δ, ∞)`, a neighbourhood of `r`.
  have hev {f g : ℝ → ℝ} (h : EqOn f g (Ioi δ)) : f =ᶠ[𝓝 r] g :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hr) h
  rcases le_or_gt ℓ ℓ₀ with h0 | h0
  · -- The second stage, of width between `η₁` and `δ / 200`.
    refine IsConvexShapeAt.congr_of_eventuallyEq ?_
      (hev (bridgeFamily_eqOn_sqrt (by linarith) hδ M F ⟨h15.le, h0⟩))
    have hτ₀ := smoothTransition.nonneg ((ℓ - 15 * δ / 2) / (ℓ₀ - 15 * δ / 2))
    have hτ₁ := smoothTransition.le_one ((ℓ - 15 * δ / 2) / (ℓ₀ - 15 * δ / 2))
    refine isConvexShapeAt_bridgeLeaf_sqrt hδ (by linarith) ⟨?_, ?_⟩ ?_ hr
    · nlinarith
    · nlinarith
    · rw [bridgeHeight_def]
      nlinarith
  · -- The last stage, for the shape `F ℓ`.
    have hmem : ℓ ∈ Icc ℓ₀ (2 * ℓ₀) := ⟨h0.le, hℓ₁⟩
    have hmem₀ : ℓ₀ ∈ Icc ℓ₀ (2 * ℓ₀) := ⟨le_rfl, by linarith⟩
    refine IsConvexShapeAt.congr_of_eventuallyEq ?_
      (hev (bridgeFamily_eqOn_of_ge (by linarith) hδ (by linarith) (by linarith)
        (hFc ℓ₀ hmem₀) (hFs ℓ₀ hmem₀) h0.le))
    obtain ⟨c, hc⟩ := hFS ℓ hmem
    exact isConvexShapeAt_bridgeLeaf_of_eq_struweShape hδ (by linarith) hM (hFc ℓ hmem)
      (hF2 ℓ hmem) hc (hFℓ ℓ hmem) (hFs ℓ hmem) (hFd ℓ hmem)
      ⟨hη₀, bridgeWidth_le_six_mul_div δ M⟩ hr

/-! ### Regularity of the glued bridge family -/

/-- **Bridge leaves depend smoothly on their parameters.** Let `δ > 0`, and let the width `η`,
the height `t` and the shapes `G ℓ` depend on a parameter `ℓ`, with `η` and `t` smooth at `p.1`,
`η p.1 ≠ 0`, and `(ℓ, r) ↦ G ℓ r` smooth at `p`. If `δ < p.2`, then
`(ℓ, r) ↦ bridgeLeaf δ (η ℓ) (G ℓ) (t ℓ) r` is smooth at `p`. -/
theorem contDiffAt_bridgeLeaf (hδ : 0 < δ) {η t : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {p : ℝ × ℝ}
    (hη : ContDiffAt ℝ ∞ η p.1) (hη₀ : η p.1 ≠ 0) (hG : ContDiffAt ℝ ∞ (Function.uncurry G) p)
    (ht : ContDiffAt ℝ ∞ t p.1) (hp : δ < p.2) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ bridgeLeaf δ (η q.1) (G q.1) (t q.1) q.2) p := by
  have he : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ η q.1) p := hη.comp p contDiffAt_fst
  have hP : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ struweLineShape δ q.2 + t q.1) p :=
    (((contDiffOn_struweLineShape hδ).contDiffAt (Ioi_mem_nhds hp)).comp p contDiffAt_snd).add
      (ht.comp p contDiffAt_fst)
  simp only [bridgeLeaf_def]
  rw [Function.uncurry_def] at hG
  exact contDiffAt_smoothedMax he hη₀ hG hP

/-- The formula of the first stage of `SymplecticGeometry.bridgeFamily` is smooth in `(ℓ, r)` at
every point with `r > δ`, for `δ > 0`. -/
theorem contDiffAt_bridgeLeaf_sqrtAddLeaf (L : ℝ) (hδ : 0 < δ) (ℓ₀ : ℝ) {p : ℝ × ℝ}
    (hp : δ < p.2) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ bridgeLeaf δ (δ / 200) (sqrtAddLeaf L δ q.1)
      (65 * δ / 8 - struweShape δ 4 0 δ + (bridgeHeight L δ ℓ₀ -
        (65 * δ / 8 - struweShape δ 4 0 δ)) * smoothTransition ((q.1 - 7 * δ) / (δ / 2))) q.2)
      p :=
  contDiffAt_bridgeLeaf (η := fun _ ↦ δ / 200) (G := sqrtAddLeaf L δ)
    (t := fun ℓ ↦ 65 * δ / 8 - struweShape δ 4 0 δ + (bridgeHeight L δ ℓ₀ -
      (65 * δ / 8 - struweShape δ 4 0 δ)) * smoothTransition ((ℓ - 7 * δ) / (δ / 2)))
    hδ contDiffAt_const (by positivity)
    (contDiffAt_uncurry_sqrtAddLeaf L hδ.le hp)
    (contDiffAt_const.add (contDiffAt_const.mul (smoothTransition.contDiffAt.comp _
      ((contDiffAt_id.sub contDiffAt_const).div_const _)))) hp

/-- The formula of the second stage of `SymplecticGeometry.bridgeFamily` is smooth in `(ℓ, r)` at
every point with `r > δ`, for `δ > 0` and `M ≥ 0`: its width lies between
`bridgeWidth δ M > 0` and `δ / 200`. -/
theorem contDiffAt_bridgeLeaf_sqrt (L : ℝ) (hδ : 0 < δ) (ℓ₀ : ℝ) {M : ℝ} (hM : 0 ≤ M)
    {p : ℝ × ℝ} (hp : δ < p.2) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ bridgeLeaf δ (δ / 200 - (δ / 200 - bridgeWidth δ M) *
        smoothTransition ((q.1 - 15 * δ / 2) / (ℓ₀ - 15 * δ / 2)))
      (fun r ↦ √(64 * r ^ 2 + q.1 ^ 2)) (bridgeHeight L δ ℓ₀) q.2) p := by
  have hτ := smoothTransition.le_one ((p.1 - 15 * δ / 2) / (ℓ₀ - 15 * δ / 2))
  have hη₀ := bridgeWidth_pos hδ hM
  have hη₁ := bridgeWidth_le δ M
  have hp₀ : 0 < p.2 := hδ.trans hp
  refine contDiffAt_bridgeLeaf (η := fun ℓ ↦ δ / 200 - (δ / 200 - bridgeWidth δ M) *
      smoothTransition ((ℓ - 15 * δ / 2) / (ℓ₀ - 15 * δ / 2)))
    (G := fun ℓ r ↦ √(64 * r ^ 2 + ℓ ^ 2)) (t := fun _ ↦ bridgeHeight L δ ℓ₀) hδ
    (contDiffAt_const.sub (contDiffAt_const.mul (smoothTransition.contDiffAt.comp _
      ((contDiffAt_id.sub contDiffAt_const).div_const _)))) (by nlinarith) ?_
    contDiffAt_const hp
  exact ((contDiffAt_const.mul (contDiffAt_snd.pow 2)).add (contDiffAt_fst.pow 2)).sqrt
    (by positivity)

/-- The formula of the last stage of `SymplecticGeometry.bridgeFamily` is smooth in `(ℓ, r)` at
every point `p` with `r > δ` where `(ℓ, r) ↦ F ℓ r` is smooth, for `δ > 0` and `M ≥ 0`. -/
theorem contDiffAt_bridgeLeaf_bridgeWidth (L : ℝ) (hδ : 0 < δ) {ℓ₀ M : ℝ} (hM : 0 ≤ M)
    {F : ℝ → ℝ → ℝ} {p : ℝ × ℝ} (hF : ContDiffAt ℝ ∞ (Function.uncurry F) p) (hp : δ < p.2) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ bridgeLeaf δ (bridgeWidth δ M) (F q.1)
      (bridgeHeight L δ ℓ₀ - (bridgeHeight L δ ℓ₀ - 8 * δ) *
        smoothTransition ((q.1 - ℓ₀) / ℓ₀)) q.2) p :=
  contDiffAt_bridgeLeaf (η := fun _ ↦ bridgeWidth δ M)
    (t := fun ℓ ↦ bridgeHeight L δ ℓ₀ - (bridgeHeight L δ ℓ₀ - 8 * δ) *
      smoothTransition ((ℓ - ℓ₀) / ℓ₀))
    hδ contDiffAt_const (bridgeWidth_pos hδ hM).ne' hF
    (contDiffAt_const.sub (contDiffAt_const.mul (smoothTransition.contDiffAt.comp _
      ((contDiffAt_id.sub contDiffAt_const).div_const _)))) hp

/-- **A bridge leaf is Struwe's shape near the cylinder** where the raised Struwe/line shape
starts above `G`. Let `δ, η > 0`, let `G` be continuous at `δ` within `[δ, ∞)`, and let
`G δ + η < S δ + t`, where `S = struweShape δ 4 0`. Then for some `u > δ` the bridge leaf of
width `η` of `G` and the Struwe/line shape raised by `t` is `struweShape δ 4 t` on `[δ, u)`. -/
theorem exists_eqOn_bridgeLeaf_struweShape (hδ : 0 < δ) {η t : ℝ} {G : ℝ → ℝ} (hη : 0 < η)
    (hG : ContinuousWithinAt G (Ici δ) δ) (h : G δ + η < struweShape δ 4 0 δ + t) :
    ∃ u, δ < u ∧ EqOn (bridgeLeaf δ η G t) (struweShape δ 4 t) (Ico δ u) := by
  obtain ⟨u, hu, hS'⟩ := exists_eqOn_smoothedMax_right (g := fun r ↦ struweShape δ 4 0 r + t) hη
    hG ((continuousOn_struweShape hδ (by norm_num) 0 δ self_mem_Ici).add continuousWithinAt_const)
    h
  refine ⟨min u (7 * δ / 2), lt_min hu (by linarith), fun r hr ↦ ?_⟩
  have hS := struweLineShape_eq_struweShape hδ ⟨hr.1, (hr.2.trans_le (min_le_right _ _)).le⟩
  rw [bridgeLeaf_def, hS]
  refine (hS' ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩).trans ?_
  beta_reduce
  rw [add_comm, ← struweShape_add, add_zero]

/-- **Each leaf of the bridge family is a Struwe shape near the cylinder.** Let `L ≥ 0`, `δ > 0`,
`15 δ / 2 < ℓ₀` and `M ≥ 0`, and let every `F ℓ`, `ℓ ∈ [ℓ₀, 2 ℓ₀]`, be a constant plus
`struweShape δ 4 0` on `[δ, 9 δ / 2]`. Then for `ℓ ∈ [0, 2 ℓ₀]` the leaf `ℓ` of the bridge
family is a Struwe shape `struweShape δ 4 c` on `[δ, u)`, for some `c` and `u > δ`. In the first
two stages the raised Struwe/line shape starts more than the width above the other shape; in the
last one the leaf is `F ℓ` plus a constant there. -/
theorem exists_eqOn_bridgeFamily_struweShape {L ℓ₀ M ℓ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ)
    (hℓ₀ : 15 * δ / 2 < ℓ₀) (hM : 0 ≤ M) {F : ℝ → ℝ → ℝ}
    (hFS : ∀ ℓ ∈ Icc ℓ₀ (2 * ℓ₀), ∃ c, ∀ r ∈ Icc δ (9 * δ / 2), F ℓ r = c + struweShape δ 4 0 r)
    (hℓ : ℓ ∈ Icc 0 (2 * ℓ₀)) :
    ∃ c u, δ < u ∧ EqOn (bridgeFamily L δ ℓ₀ M F ℓ) (struweShape δ 4 c) (Ico δ u) := by
  obtain ⟨hℓ₁, hℓ₂⟩ := hℓ
  have hη₀ := bridgeWidth_pos hδ hM
  have hη₁ := bridgeWidth_le δ M
  rcases le_or_gt ℓ (15 * δ / 2) with h15 | h15
  · -- At `δ` the leaf `sqrtAddLeaf L δ ℓ` is `δ / 8 + ℓ`, below the raised shape `≥ 65 δ / 8`.
    rw [bridgeFamily_of_le h15]
    have hτ := smoothTransition.nonneg ((ℓ - 7 * δ) / (δ / 2))
    have ht : 65 * δ / 8 - struweShape δ 4 0 δ ≤ bridgeHeight L δ ℓ₀ :=
      sub_struweShape_le_bridgeHeight hL hδ.le (by linarith)
    have hA : sqrtAddLeaf L δ ℓ δ = δ / 8 + ℓ := by
      rw [sqrtAddLeaf_of_le hL hδ.le (by linarith)]
      simp
    exact ⟨_, exists_eqOn_bridgeLeaf_struweShape hδ (by positivity)
      (continuous_sqrtAddLeaf L δ ℓ).continuousWithinAt (by rw [hA]; nlinarith)⟩
  rcases le_or_gt ℓ ℓ₀ with h0 | h0
  · -- At `δ` the standard leaf is at most `8 δ + ℓ₀`, below the raised shape `≥ 6 ℓ₀ + 24 δ`.
    rw [bridgeFamily_of_lt_of_le h15 h0]
    have hτ₀ := smoothTransition.nonneg ((ℓ - 15 * δ / 2) / (ℓ₀ - 15 * δ / 2))
    have hτ₁ := smoothTransition.le_one ((ℓ - 15 * δ / 2) / (ℓ₀ - 15 * δ / 2))
    have hQ : √(64 * δ ^ 2 + ℓ ^ 2) ≤ 8 * δ + ℓ :=
      (sqrt_le_left (by positivity)).2 (by nlinarith)
    exact ⟨_, exists_eqOn_bridgeLeaf_struweShape hδ (by nlinarith)
      (by fun_prop : Continuous fun r : ℝ ↦ √(64 * r ^ 2 + ℓ ^ 2)).continuousWithinAt
      (by rw [bridgeHeight_def]; nlinarith)⟩
  · -- Up to `7 δ / 2` both pieces of the last stage are Struwe's shape plus constants.
    rw [bridgeFamily_of_lt (by linarith) h0]
    obtain ⟨c, hc⟩ := hFS ℓ ⟨h0.le, hℓ₂⟩
    refine ⟨smoothedMax (bridgeWidth δ M) c (bridgeHeight L δ ℓ₀ - (bridgeHeight L δ ℓ₀ - 8 * δ) *
      smoothTransition ((ℓ - ℓ₀) / ℓ₀)), 7 * δ / 2, by linarith, fun r hr ↦ ?_⟩
    rw [bridgeLeaf_def, struweLineShape_eq_struweShape hδ ⟨hr.1, hr.2.le⟩,
      hc r ⟨hr.1, by linarith [hr.2]⟩, add_comm (struweShape δ 4 0 r) _,
      smoothedMax_add_add_right, ← struweShape_add, add_zero]

/-- **The leaves of the bridge family meet the cylinder vertically.** Under the hypotheses of
`SymplecticGeometry.exists_eqOn_bridgeFamily_struweShape`, the slope of each leaf
`ℓ ∈ [0, 2 ℓ₀]` of the bridge family tends to `+∞` at `δ`. -/
theorem tendsto_deriv_bridgeFamily {L ℓ₀ M ℓ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ)
    (hℓ₀ : 15 * δ / 2 < ℓ₀) (hM : 0 ≤ M) {F : ℝ → ℝ → ℝ}
    (hFS : ∀ ℓ ∈ Icc ℓ₀ (2 * ℓ₀), ∃ c, ∀ r ∈ Icc δ (9 * δ / 2), F ℓ r = c + struweShape δ 4 0 r)
    (hℓ : ℓ ∈ Icc 0 (2 * ℓ₀)) :
    Tendsto (deriv (bridgeFamily L δ ℓ₀ M F ℓ)) (𝓝[>] δ) atTop := by
  obtain ⟨c, u, hu, h⟩ := exists_eqOn_bridgeFamily_struweShape hL hδ hℓ₀ hM hFS hℓ
  exact tendsto_deriv_of_eqOn_struweShape hδ (by norm_num) hu (h.mono Ioo_subset_Ico_self)

/-- **The leaves of the bridge family are smooth.** For `δ > 0`, if every `F ℓ`,
`ℓ ∈ [ℓ₀, 2 ℓ₀]`, is `Cⁿ` on `(δ, ∞)`, then so is each leaf `ℓ ≤ 2 ℓ₀` of the bridge family. -/
theorem contDiffOn_bridgeFamily {n : ℕ∞} {L ℓ₀ M ℓ : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ → ℝ}
    (hF : ∀ ℓ ∈ Icc ℓ₀ (2 * ℓ₀), ContDiffOn ℝ n (F ℓ) (Ioi δ)) (hℓ : ℓ ≤ 2 * ℓ₀) :
    ContDiffOn ℝ n (bridgeFamily L δ ℓ₀ M F ℓ) (Ioi δ) := by
  rw [bridgeFamily_def]
  split_ifs with h15 h0
  · exact contDiffOn_bridgeLeaf hδ _
      (contDiffOn_sqrtAddLeaf L hδ.le ℓ) _
  · refine contDiffOn_bridgeLeaf hδ _ (fun r hr ↦ ?_) _
    have hr : 0 < r := hδ.trans hr
    exact (ContDiffAt.sqrt (by fun_prop) (by positivity)).contDiffWithinAt
  · exact contDiffOn_bridgeLeaf hδ _ (hF ℓ ⟨(not_le.1 h0).le, hℓ⟩) _

/-- **The leaves of the bridge family are continuous up to the cylinder.** Under the hypotheses
of `SymplecticGeometry.exists_eqOn_bridgeFamily_struweShape`, if moreover every `F ℓ`,
`ℓ ∈ [ℓ₀, 2 ℓ₀]`, is continuous on `(δ, ∞)`, then each leaf `ℓ ∈ [0, 2 ℓ₀]` of the bridge
family is continuous on `[δ, ∞)`. -/
theorem continuousOn_bridgeFamily {L ℓ₀ M ℓ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ)
    (hℓ₀ : 15 * δ / 2 < ℓ₀) (hM : 0 ≤ M) {F : ℝ → ℝ → ℝ}
    (hFS : ∀ ℓ ∈ Icc ℓ₀ (2 * ℓ₀), ∃ c, ∀ r ∈ Icc δ (9 * δ / 2), F ℓ r = c + struweShape δ 4 0 r)
    (hFc : ∀ ℓ ∈ Icc ℓ₀ (2 * ℓ₀), ContinuousOn (F ℓ) (Ioi δ)) (hℓ : ℓ ∈ Icc 0 (2 * ℓ₀)) :
    ContinuousOn (bridgeFamily L δ ℓ₀ M F ℓ) (Ici δ) := by
  obtain ⟨c, u, hu, h⟩ := exists_eqOn_bridgeFamily_struweShape hL hδ hℓ₀ hM hFS hℓ
  exact continuousOn_Ici_of_eqOn_struweShape hδ (by norm_num)
    (contDiffOn_bridgeFamily (n := 0) hδ (fun ℓ h ↦ contDiffOn_zero.2 (hFc ℓ h)) hℓ.2).continuousOn
    hu h

/-! ### The far part and the upper bound of the glued bridge family -/

/-- **Far out a bridge leaf is the standard leaf.** Let `δ > 0`, `0 < η ≤ δ`, `r ≥ δ` and
`t + 2 δ ≤ 6 r`. If `G r = √(64 r² + ℓ²)`, then the bridge leaf of width `η` of `G` and the
Struwe/line shape raised by `t` is `√(64 r² + ℓ²)` at `r`: the raised shape, at most
`2 r + δ / 8 + t`, lies at least `η` below `8 r`. -/
theorem bridgeLeaf_eq_sqrt (hδ : 0 < δ) {ℓ η t r : ℝ} {G : ℝ → ℝ} (hη : η ∈ Ioc 0 δ)
    (hr : δ ≤ r) (ht : t + 2 * δ ≤ 6 * r) (hG : G r = √(64 * r ^ 2 + ℓ ^ 2)) :
    bridgeLeaf δ η G t r = √(64 * r ^ 2 + ℓ ^ 2) := by
  have hP := struweLineShape_le_two_mul_add hδ hr
  have h8 := eight_mul_le_sqrt_sixtyFour_mul_sq_add ℓ r
  rw [bridgeLeaf_eq_left hη.1 (by rw [hG]; linarith [hη.2]), hG]

/-- **The far part of the first two stages of the bridge family is standard.** Let `L, δ > 0`,
`15 δ / 2 < ℓ₀`, `M ≥ 0` and `t₁ = bridgeHeight L δ ℓ₀`. Then for `ℓ ≤ ℓ₀` and
`r ≥ (t₁ + 2 δ) / 6` the leaf `ℓ` of the bridge family is `√(64 r² + ℓ²)` at `r`. (The cutoff
region `r < (2 + L) δ` of the first stage ends below `(t₁ + 2 δ) / 6`.) -/
theorem bridgeFamily_eq_sqrt_of_le {L ℓ₀ M ℓ r : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hℓ₀ : 15 * δ / 2 < ℓ₀) (hM : 0 ≤ M) (F : ℝ → ℝ → ℝ) (hℓ : ℓ ≤ ℓ₀)
    (hr : (bridgeHeight L δ ℓ₀ + 2 * δ) / 6 ≤ r) :
    bridgeFamily L δ ℓ₀ M F ℓ r = √(64 * r ^ 2 + ℓ ^ 2) := by
  have h6 : bridgeHeight L δ ℓ₀ + 2 * δ ≤ 6 * r := by linarith
  have ht₁ := add_le_bridgeHeight L hδ ℓ₀
  have hLδ : 0 ≤ L * δ := by positivity
  have hrδ : δ ≤ r := by linarith
  have hη₀ := bridgeWidth_pos hδ hM
  have hη₁ := bridgeWidth_le δ M
  rcases le_or_gt ℓ (15 * δ / 2) with h15 | h15
  · -- The cutoff region of `sqrtAddLeaf` ends at `(2 + L) δ ≤ r`, and `t ≤ t₁`.
    rw [bridgeFamily_of_le h15]
    have hτ := smoothTransition.le_one ((ℓ - 7 * δ) / (δ / 2))
    have ht : 65 * δ / 8 - struweShape δ 4 0 δ ≤ bridgeHeight L δ ℓ₀ :=
      sub_struweShape_le_bridgeHeight hL.le hδ.le (by linarith)
    exact bridgeLeaf_eq_sqrt hδ ⟨by positivity, by linarith⟩ hrδ (by nlinarith)
      (sqrtAddLeaf_of_ge hL hδ (by nlinarith))
  · rw [bridgeFamily_of_lt_of_le h15 hℓ]
    have hτ₀ := smoothTransition.nonneg ((ℓ - 15 * δ / 2) / (ℓ₀ - 15 * δ / 2))
    have hτ₁ := smoothTransition.le_one ((ℓ - 15 * δ / 2) / (ℓ₀ - 15 * δ / 2))
    exact bridgeLeaf_eq_sqrt hδ ⟨by nlinarith, by nlinarith⟩ hrδ h6 rfl

/-- **The far part of the bridge family is standard.** Let `L, δ > 0`, `15 δ / 2 < ℓ₀`,
`M ≥ 0`, `t₁ = bridgeHeight L δ ℓ₀`, and let every `F ℓ`, `ℓ ∈ [ℓ₀, 2 ℓ₀]`, be the standard
leaf `r ↦ √(64 r² + ℓ²)` from `R` on. Then for `ℓ ≤ 2 ℓ₀` and `r ≥ max R ((t₁ + 2 δ) / 6)` the
leaf `ℓ` of the bridge family is `√(64 r² + ℓ²)` at `r`. -/
theorem bridgeFamily_eq_sqrt {L ℓ₀ M R ℓ r : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hℓ₀ : 15 * δ / 2 < ℓ₀) (hM : 0 ≤ M) {F : ℝ → ℝ → ℝ}
    (hFs : ∀ ℓ ∈ Icc ℓ₀ (2 * ℓ₀), ∀ r, R ≤ r → F ℓ r = √(64 * r ^ 2 + ℓ ^ 2)) (hℓ : ℓ ≤ 2 * ℓ₀)
    (hr : max R ((bridgeHeight L δ ℓ₀ + 2 * δ) / 6) ≤ r) :
    bridgeFamily L δ ℓ₀ M F ℓ r = √(64 * r ^ 2 + ℓ ^ 2) := by
  have hR := (le_max_left _ _).trans hr
  have h6 : bridgeHeight L δ ℓ₀ + 2 * δ ≤ 6 * r := by
    linarith [(le_max_right _ _).trans hr]
  have ht₁ := add_le_bridgeHeight L hδ ℓ₀
  have hLδ : 0 ≤ L * δ := by positivity
  have hrδ : δ ≤ r := by linarith
  have hη₀ := bridgeWidth_pos hδ hM
  have hη₁ := bridgeWidth_le δ M
  rcases le_or_gt ℓ ℓ₀ with h0 | h0
  · exact bridgeFamily_eq_sqrt_of_le hL hδ hℓ₀ hM F h0 ((le_max_right _ _).trans hr)
  · rw [bridgeFamily_of_lt (by linarith) h0]
    have hτ := smoothTransition.nonneg ((ℓ - ℓ₀) / ℓ₀)
    exact bridgeLeaf_eq_sqrt hδ ⟨hη₀, by linarith⟩ hrδ (by nlinarith)
      (hFs ℓ ⟨h0.le, hℓ⟩ r hR)

/-- **The near part of the bridge family is bounded.** Let `L ≥ 0`, `δ > 0`, `15 δ / 2 < ℓ₀`,
`M ≥ 0` and `t₁ = bridgeHeight L δ ℓ₀`. Then for `ℓ ∈ [0, 2 ℓ₀]` and `δ ≤ r < (t₁ + 2 δ) / 6`
the leaf `ℓ` of the bridge family is at most `2 t₁ + 9 (2 ℓ₀)` at `r`, or `ℓ₀ < ℓ` and the leaf
is `F ℓ r` there. -/
theorem bridgeFamily_le_or_eq {L ℓ₀ M ℓ r : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ)
    (hℓ₀ : 15 * δ / 2 < ℓ₀) (hM : 0 ≤ M) (F : ℝ → ℝ → ℝ) (hℓ : ℓ ∈ Icc 0 (2 * ℓ₀))
    (hr₀ : δ ≤ r) (hr : r < (bridgeHeight L δ ℓ₀ + 2 * δ) / 6) :
    bridgeFamily L δ ℓ₀ M F ℓ r ≤ 2 * bridgeHeight L δ ℓ₀ + 9 * (2 * ℓ₀) ∨
      ℓ₀ < ℓ ∧ bridgeFamily L δ ℓ₀ M F ℓ r = F ℓ r := by
  obtain ⟨hℓ₁, hℓ₂⟩ := hℓ
  have ht₁ := add_le_bridgeHeight L hδ ℓ₀
  have hLδ : 0 ≤ L * δ := by positivity
  have hP := struweLineShape_le_two_mul_add hδ hr₀
  have hη₀ := bridgeWidth_pos hδ hM
  have hη₁ := bridgeWidth_le δ M
  -- A bridge leaf of width `η ≤ δ / 200` of `G ≤ 8 r + 2 ℓ + δ / 8` raised by `t ≤ t₁` is below
  -- the bound.
  have key {η t : ℝ} {G : ℝ → ℝ} (hη : η ∈ Ioc 0 (δ / 200)) (ht : t ≤ bridgeHeight L δ ℓ₀)
      (hG : G r ≤ 8 * r + 2 * ℓ + δ / 8) :
      bridgeLeaf δ η G t r ≤ 2 * bridgeHeight L δ ℓ₀ + 9 * (2 * ℓ₀) := by
    rw [bridgeLeaf_def]
    linarith [smoothedMax_le_max_add hη.1 (G r) (struweLineShape δ r + t),
      max_le (a := G r) (b := struweLineShape δ r + t)
        (c := 2 * bridgeHeight L δ ℓ₀ + 9 * (2 * ℓ₀) - δ / 400) (by linarith)
        (by linarith), hη.2]
  have hr₀' : 0 ≤ r := by linarith
  rcases le_or_gt ℓ (15 * δ / 2) with h15 | h15
  · rw [bridgeFamily_of_le h15]
    have hτ := smoothTransition.le_one ((ℓ - 7 * δ) / (δ / 2))
    have ht : 65 * δ / 8 - struweShape δ 4 0 δ ≤ bridgeHeight L δ ℓ₀ :=
      sub_struweShape_le_bridgeHeight hL hδ.le (by linarith)
    exact Or.inl (key ⟨by positivity, le_rfl⟩ (by nlinarith)
      (by linarith [sqrtAddLeaf_le L hδ.le hℓ₁ hr₀']))
  rcases le_or_gt ℓ ℓ₀ with h0 | h0
  · rw [bridgeFamily_of_lt_of_le h15 h0]
    have hτ₀ := smoothTransition.nonneg ((ℓ - 15 * δ / 2) / (ℓ₀ - 15 * δ / 2))
    have hτ₁ := smoothTransition.le_one ((ℓ - 15 * δ / 2) / (ℓ₀ - 15 * δ / 2))
    have hQ : √(64 * r ^ 2 + ℓ ^ 2) ≤ 8 * r + ℓ :=
      (sqrt_le_left (by positivity)).2 (by nlinarith)
    exact Or.inl (key ⟨by nlinarith, by nlinarith⟩ le_rfl (by linarith))
  · -- In the last stage the leaf is `F ℓ` where `F ℓ` lies `η₁` above the raised shape, and
    -- otherwise within `3 η₁ / 2` of the raised shape.
    rw [bridgeFamily_of_lt (by linarith) h0]
    have hτ := smoothTransition.nonneg ((ℓ - ℓ₀) / ℓ₀)
    set t := bridgeHeight L δ ℓ₀ - (bridgeHeight L δ ℓ₀ - 8 * δ) *
      smoothTransition ((ℓ - ℓ₀) / ℓ₀)
    have ht : t ≤ bridgeHeight L δ ℓ₀ := by nlinarith
    refine (bridgeLeaf_le_add_or_eq hη₀ (F ℓ) t r).imp (fun h ↦ ?_) (⟨h0, ·⟩)
    linarith [struweLineShape_le_two_mul_add hδ hr₀]

/-- **The far part of the bridge family lies below the standard leaf.** Let `L, δ > 0`,
`15 δ / 2 < ℓ₀`, `M ≥ 0` and `t₁ = bridgeHeight L δ ℓ₀`. Then for every `ℓ` and
`r ≥ (t₁ + 2 δ) / 6` the leaf `ℓ` of the bridge family is at most `√(64 r² + ℓ²)` at `r`, or
`ℓ₀ < ℓ` and the leaf is `F ℓ r` there. In the first two stages the leaf is the standard leaf;
in the last one, unless `F ℓ` lies `η₁` above the raised shape, the leaf is at most
`3 η₁ / 2` above that shape, which lies below `8 r`. -/
theorem bridgeFamily_le_sqrt_or_eq {L ℓ₀ M ℓ r : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hℓ₀ : 15 * δ / 2 < ℓ₀) (hM : 0 ≤ M) (F : ℝ → ℝ → ℝ)
    (hr : (bridgeHeight L δ ℓ₀ + 2 * δ) / 6 ≤ r) :
    bridgeFamily L δ ℓ₀ M F ℓ r ≤ √(64 * r ^ 2 + ℓ ^ 2) ∨
      ℓ₀ < ℓ ∧ bridgeFamily L δ ℓ₀ M F ℓ r = F ℓ r := by
  have ht₁ := add_le_bridgeHeight L hδ ℓ₀
  have hLδ : 0 ≤ L * δ := by positivity
  have hrδ : δ ≤ r := by linarith
  have hη₀ := bridgeWidth_pos hδ hM
  have hη₁ := bridgeWidth_le δ M
  rcases le_or_gt ℓ ℓ₀ with h0 | h0
  · exact Or.inl (bridgeFamily_eq_sqrt_of_le hL hδ hℓ₀ hM F h0 hr).le
  · rw [bridgeFamily_of_lt (by linarith) h0]
    have hτ := smoothTransition.nonneg ((ℓ - ℓ₀) / ℓ₀)
    set t := bridgeHeight L δ ℓ₀ - (bridgeHeight L δ ℓ₀ - 8 * δ) *
      smoothTransition ((ℓ - ℓ₀) / ℓ₀)
    have ht : t ≤ bridgeHeight L δ ℓ₀ := by nlinarith
    refine (bridgeLeaf_le_add_or_eq hη₀ (F ℓ) t r).imp (fun h ↦ ?_) (⟨h0, ·⟩)
    linarith [struweLineShape_le_two_mul_add hδ hrδ, eight_mul_le_sqrt_sixtyFour_mul_sq_add ℓ r]

/-! ### Lower bounds on the slopes of the glued bridge family -/

/-- For `δ > 0` and `M ≥ 0`, the widths of the second stage of the bridge family lie in
`(0, δ / 200]`. -/
theorem sub_mul_smoothTransition_mem_Ioc (hδ : 0 < δ) {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    δ / 200 - (δ / 200 - bridgeWidth δ M) * smoothTransition x ∈ Ioc 0 (δ / 200) := by
  have := bridgeWidth_pos hδ hM
  have := bridgeWidth_le δ M
  have := smoothTransition.nonneg x
  have := smoothTransition.le_one x
  constructor <;> nlinarith

/-- For `δ > 0`, `ℓ ≥ 0`, `0 < η ≤ δ`, `ℓ + 35 δ ≤ t` and `r ∈ (δ, 7 δ / 2)`, the bridge leaf
of width `η` of the standard leaf has at `r` the Struwe slope `1 / √(log (r / δ))`: the standard
leaf, at most `8 r + ℓ`, lies more than `η` below the raised shape, at least `2 r - 8 δ + t`. -/
theorem deriv_bridgeLeaf_sqrt_of_lt (hδ : 0 < δ) {ℓ η t r : ℝ} (hℓ : 0 ≤ ℓ)
    (hη : η ∈ Ioc 0 δ) (ht : ℓ + 35 * δ ≤ t) (hr : δ < r) (hr₇ : r < 7 * δ / 2) :
    deriv (bridgeLeaf δ η (fun x ↦ √(64 * x ^ 2 + ℓ ^ 2)) t) r = 1 / √(log (r / δ)) := by
  have hs : √(64 * r ^ 2 + ℓ ^ 2) ≤ 8 * r + ℓ := (sqrt_le_left (by linarith)).2 (by nlinarith)
  rw [deriv_bridgeLeaf_of_lt hδ hη.1 hr (by fun_prop) ?_, deriv_struweLineShape_of_lt hδ hr hr₇]
  linarith [two_mul_sub_le_struweLineShape hδ r, hη.2]

/-- For `δ > 0`, `ℓ ≥ 0`, `0 < η ≤ δ` and `6 ℓ + 9 δ ≤ t`, the slope of the bridge leaf of width
`η` of the standard leaf is at least `2 / 3` at every `r > δ`: where the standard leaf is not `η`
below the raised shape, `6 r ≥ 5 ℓ` and its slope `64 r / √(64 r² + ℓ²)` is at least `2 / 3`. -/
theorem two_div_three_le_deriv_bridgeLeaf_sqrt (hδ : 0 < δ) {ℓ η t r : ℝ} (hℓ : 0 ≤ ℓ)
    (hη : η ∈ Ioc 0 δ) (ht : 6 * ℓ + 9 * δ ≤ t) (hr : δ < r) :
    2 / 3 ≤ deriv (bridgeLeaf δ η (fun x ↦ √(64 * x ^ 2 + ℓ ^ 2)) t) r := by
  have hP := two_div_three_le_deriv_struweLineShape hδ hr
  rcases lt_or_ge (√(64 * r ^ 2 + ℓ ^ 2) + η) (struweLineShape δ r + t) with h | h
  · rwa [deriv_bridgeLeaf_of_lt hδ hη.1 hr (by fun_prop) h]
  have hpos : 0 < 64 * r ^ 2 + ℓ ^ 2 := by nlinarith
  have hd := hasDerivAt_sqrt_sub (a := 64) (c := -ℓ ^ 2) (r := r)
    (by rw [sub_neg_eq_add]; exact hpos.ne')
  simp only [sub_neg_eq_add] at hd
  refine le_trans (le_min ?_ hP) (min_deriv_le_deriv_bridgeLeaf hδ η t hr hd.differentiableAt)
  have hs : √(64 * r ^ 2 + ℓ ^ 2) ≤ 8 * r + ℓ := (sqrt_le_left (by nlinarith)).2 (by nlinarith)
  rw [hd.deriv, le_div_iff₀ (sqrt_pos.2 hpos)]
  linarith [two_mul_sub_le_struweLineShape hδ r, hη.2]

/-- **The slope of the bridge family near the cylinder.** Let `L` be a cutoff scale, `δ > 0`,
`15 δ / 2 < ℓ₀` and `M ≥ 0`, and let every `F ℓ`, `ℓ ∈ [ℓ₀, 2 ℓ₀]`, be a constant plus
`struweShape δ 4 0` on `(δ, 9 δ / 2]`. Then for `ℓ ∈ [7 δ, 2 ℓ₀]` and `r ∈ (δ, 3 δ]` the slope
of the leaf `ℓ` of the bridge family at `r` is at least the Struwe slope `1 / √(log (r / δ))`. -/
theorem one_div_sqrt_log_le_deriv_bridgeFamily {L ℓ₀ M ℓ r : ℝ} (hL : IsCutoffScale L)
    (hδ : 0 < δ) (hℓ₀ : 15 * δ / 2 < ℓ₀) (hM : 0 ≤ M) {F : ℝ → ℝ → ℝ}
    (hFS : ∀ ℓ ∈ Icc ℓ₀ (2 * ℓ₀), ∃ c, ∀ r ∈ Ioc δ (9 * δ / 2), F ℓ r = c + struweShape δ 4 0 r)
    (hℓ : ℓ ∈ Icc (7 * δ) (2 * ℓ₀)) (hr : r ∈ Ioc δ (3 * δ)) :
    1 / √(log (r / δ)) ≤ deriv (bridgeFamily L δ ℓ₀ M F ℓ) r := by
  obtain ⟨⟨hℓ₇, hℓ₁⟩, hr₁, hr₃⟩ := And.intro hℓ hr
  have hP := deriv_struweLineShape_of_lt hδ hr₁ (by linarith)
  rcases le_or_gt ℓ (15 * δ / 2) with h15 | h15
  · -- The first stage: both pieces have at least the Struwe slope.
    rw [bridgeFamily_of_le h15]
    refine le_trans (le_min ?_ hP.ge) (min_deriv_le_deriv_bridgeLeaf hδ _ _ hr₁ ?_)
    · exact one_div_sqrt_log_le_deriv_sqrtAddLeaf hL hδ ⟨by linarith, h15⟩ hr₁
    · exact ((contDiffOn_sqrtAddLeaf (n := 1) L hδ.le ℓ).contDiffAt
        (Ioi_mem_nhds hr₁)).differentiableAt one_ne_zero
  rcases le_or_gt ℓ ℓ₀ with h0 | h0
  · -- The second stage: near `r` the leaf is the raised Struwe/line shape.
    rw [bridgeFamily_of_lt_of_le h15 h0]
    have hη := sub_mul_smoothTransition_mem_Ioc hδ hM ((ℓ - 15 * δ / 2) / (ℓ₀ - 15 * δ / 2))
    rw [deriv_bridgeLeaf_sqrt_of_lt hδ (by linarith) ⟨hη.1, by linarith [hη.2]⟩
      (by nlinarith [add_le_bridgeHeight L hδ ℓ₀, mul_nonneg (zero_le_one.trans hL.one_le) hδ.le])
      hr₁ (by linarith)]
  · -- The last stage: up to `9 δ / 2` both pieces are Struwe's shape plus constants.
    rw [bridgeFamily_of_lt (by linarith) h0]
    obtain ⟨c, hc⟩ := hFS ℓ ⟨h0.le, hℓ₁⟩
    have hF : F ℓ =ᶠ[𝓝 r] fun x ↦ c + struweShape δ 4 0 x := by
      filter_upwards [Ioo_mem_nhds hr₁ (by linarith : r < 9 * δ / 2)] with x hx
      exact hc x ⟨hx.1, hx.2.le⟩
    have hd := ((hasDerivAt_struweShape hδ (by norm_num : (1 : ℝ) ≤ 4) 0 hr₁).const_add
      c).congr_of_eventuallyEq hF
    exact le_trans (le_min hd.deriv.ge hP.ge)
      (min_deriv_le_deriv_bridgeLeaf hδ _ _ hr₁ hd.differentiableAt)

/-- **The slope of the first two stages of the bridge family.** Let `L` be a cutoff scale,
`δ > 0` and `M ≥ 0`. Then for `ℓ ∈ [7 δ, ℓ₀]` the slope of the leaf `ℓ` of the bridge family is
at least `2 / 3` at every `r > δ`. -/
theorem two_div_three_le_deriv_bridgeFamily {L ℓ₀ M ℓ r : ℝ} (hL : IsCutoffScale L)
    (hδ : 0 < δ) (hM : 0 ≤ M) (F : ℝ → ℝ → ℝ) (hℓ : ℓ ∈ Icc (7 * δ) ℓ₀) (hr : δ < r) :
    2 / 3 ≤ deriv (bridgeFamily L δ ℓ₀ M F ℓ) r := by
  obtain ⟨hℓ₇, h0⟩ := hℓ
  have hP := two_div_three_le_deriv_struweLineShape hδ hr
  rcases le_or_gt ℓ (15 * δ / 2) with h15 | h15
  · -- The first stage: the slopes of its pieces are at least `7` and `2 / 3`.
    rw [bridgeFamily_of_le h15]
    refine le_trans (le_min ?_ hP) (min_deriv_le_deriv_bridgeLeaf hδ _ _ hr ?_)
    · linarith [seven_le_deriv_sqrtAddLeaf hL hδ ⟨by linarith, h15⟩ hr]
    · exact ((contDiffOn_sqrtAddLeaf (n := 1) L hδ.le ℓ).contDiffAt
        (Ioi_mem_nhds hr)).differentiableAt one_ne_zero
  · -- The second stage, raised to `t₁ ≥ 6 ℓ₀ + 24 δ`.
    rw [bridgeFamily_of_lt_of_le h15 h0]
    have hη := sub_mul_smoothTransition_mem_Ioc hδ hM ((ℓ - 15 * δ / 2) / (ℓ₀ - 15 * δ / 2))
    exact two_div_three_le_deriv_bridgeLeaf_sqrt hδ (by linarith) ⟨hη.1, by linarith [hη.2]⟩
      (by nlinarith [add_le_bridgeHeight L hδ ℓ₀, mul_nonneg (zero_le_one.trans hL.one_le) hδ.le])
      hr

/-- **The corners of the last stage of the bridge family are high.** Let `δ > 0`,
`15 δ / 2 < ℓ₀` and `M ≥ 0`, and let every `F ℓ`, `ℓ ∈ [ℓ₀, 2 ℓ₀]`, be a constant plus
`struweShape δ 4 0` on `[δ, 9 δ / 2]` and at least `ℓ` on `(δ, ∞)`. Then for `ℓ ∈ [ℓ₀, 2 ℓ₀]`
the leaf `ℓ` of the bridge family is above `ℓ₀` at `δ`: the leaf `ℓ₀` is at least
`√(64 δ² + ℓ₀²)` there, and a later leaf at least `F ℓ δ ≥ ℓ`. -/
theorem lt_bridgeFamily_self {L ℓ₀ M ℓ : ℝ} (hδ : 0 < δ) (hℓ₀ : 15 * δ / 2 < ℓ₀) (hM : 0 ≤ M)
    {F : ℝ → ℝ → ℝ}
    (hFS : ∀ ℓ ∈ Icc ℓ₀ (2 * ℓ₀), ∃ c, ∀ r ∈ Icc δ (9 * δ / 2), F ℓ r = c + struweShape δ 4 0 r)
    (hFℓ : ∀ ℓ ∈ Icc ℓ₀ (2 * ℓ₀), ∀ r, δ < r → ℓ ≤ F ℓ r) (hℓ : ℓ ∈ Icc ℓ₀ (2 * ℓ₀)) :
    ℓ₀ < bridgeFamily L δ ℓ₀ M F ℓ δ := by
  rcases hℓ.1.lt_or_eq with h0 | rfl
  · rw [bridgeFamily_of_lt hℓ₀ h0]
    obtain ⟨c, hc⟩ := hFS ℓ ⟨h0.le, hℓ.2⟩
    -- `F ℓ` is continuous on `[δ, 9 δ / 2]`, so `F ℓ δ ≥ ℓ` too.
    have hF : ℓ ≤ F ℓ δ := by
      rw [hc δ ⟨le_rfl, by linarith⟩]
      refine ge_of_tendsto (((continuousOn_struweShape hδ (by norm_num) 0 δ self_mem_Ici).mono
        Ioi_subset_Ici_self).tendsto.const_add c) ?_
      filter_upwards [Ioo_mem_nhdsGT (by linarith : δ < 9 * δ / 2)] with x hx
      rw [← hc x ⟨hx.1.le, hx.2.le⟩]
      exact hFℓ ℓ ⟨h0.le, hℓ.2⟩ x hx.1
    exact h0.trans_le (hF.trans (le_bridgeLeaf_left (bridgeWidth_pos hδ hM) _ _ _))
  · rw [bridgeFamily_of_lt_of_le hℓ₀ le_rfl]
    exact (lt_sqrt_of_sq_lt (by nlinarith : ℓ₀ ^ 2 < 64 * δ ^ 2 + ℓ₀ ^ 2)).trans_le
      (le_bridgeLeaf_left (sub_mul_smoothTransition_mem_Ioc hδ hM _).1
        (fun r ↦ √(64 * r ^ 2 + ℓ₀ ^ 2)) _ δ)

end SymplecticGeometry

end
