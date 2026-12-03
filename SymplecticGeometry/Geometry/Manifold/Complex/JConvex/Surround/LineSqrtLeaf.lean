/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax.Basic
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.Margin
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.SpecialShape

import SymplecticGeometry.Analysis.Convex.Deriv
import SymplecticGeometry.Analysis.SpecialFunctions.Sqrt
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.JoinMargin
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.SpecialMargin

/-!
# The profile from a line to the standard leaf

For `γ ∈ (0, 1 / 100]`, `SymplecticGeometry.lineSqrtLeaf γ` is an explicit smooth convex profile
`ψ : ℝ → ℝ` that is the line `L r = 1 + D r` near `0` and the standard shape
`S r = √(1 + 64 r²)` from `γ / 2` on, through the quadratic shape `Q r = 1 + b r + c r² / 2`.
Here `b = 63 γ / 16` (`SymplecticGeometry.lineSqrtLeafQuadSlope`) and `c = 65 / 2` are the
constants of Cieliebak and Eliashberg's Remark 4.20 at `a = 64`. The slope
`D = b + 65 b³ / 16` (`SymplecticGeometry.lineSqrtLeafSlope`), which is larger than the
remark's `b`, and the point `x = b³ / 4` (`SymplecticGeometry.lineSqrtLeafCrossing`), where `L`
and `Q` cross, are those of the design, as are the joins: explicit smoothed maxima, of widths
`w₁ = c x² / 16` and `w₂ = γ b / 64`.

* The four descriptions: `ψ = L` on `(-∞, x / 2]`, `smoothedMax w₁ L Q` on `[x / 4, γ / 8]`,
  `smoothedMax w₂ Q S` on `[γ / 16, γ]` and `S` on `[γ / 2, ∞)`
  (`SymplecticGeometry.lineSqrtLeaf_eq_linear` and its neighbours), which agree on the overlaps.
  In fact `ψ = L` on `(-∞, 3 x / 4]` and `ψ = S` on `[3 γ / 8, ∞)`
  (`SymplecticGeometry.lineSqrtLeaf_eq_linear_of_le_three_quarters` and
  `SymplecticGeometry.lineSqrtLeaf_eq_sqrt_of_three_eighths_le`), neighbourhoods of `x / 2` and
  of `γ / 2`.
* The gaps between the pieces: `L - Q = c r (x - r) / 2` is at least `3 c x² / 32` on
  `[x / 4, 3 x / 4]`, and `Q - L` at least `c x²` from `2 x` on; `Q - S ≥ γ b / 48` on
  `[γ / 16, γ / 8]` and `S - Q ≥ γ b / 48` on `[3 γ / 8, γ]`, from the identity
  `Q² - S² = r f r` with a cubic `f`, `SymplecticGeometry.quadratic_sq_sub_eq_mul_cubic`
  (Lemma 4.18).
* `ψ` is smooth (`SymplecticGeometry.contDiff_lineSqrtLeaf`) and convex
  (`SymplecticGeometry.convexOn_lineSqrtLeaf`), with `D ≤ ψ' ≤ 8`.
* `ψ - r ψ'` is antitone on `[0, ∞)` (`SymplecticGeometry.antitoneOn_lineSqrtLeaf_sub_mul_deriv`,
  from the general `ConvexOn.antitoneOn_sub_mul_deriv`), equal to `1` on `(-∞, x / 2]` and to
  `1 / S r` from `γ / 2` on.
* The margin (`SymplecticGeometry.isShapeLevelMarginAt_lineSqrtLeaf`): at every `r > 0` the
  leaf `R = ψ r` has the margin `b² / 65` of `SymplecticGeometry.IsShapeLevelMarginAt`.
  This is the margin `min (c - 1) (b²) / (2 c)` of `Q`
  (`SymplecticGeometry.isShapeLevelMarginAt_quadratic`). The line has it on `(0, D³ / 2]`
  (`SymplecticGeometry.isShapeLevelMarginAt_linear` with `θ = 1 / 2`, as `b ≤ D ≤ 2 b`,
  `SymplecticGeometry.lineSqrtLeafSlope_mem_Icc`), which contains
  the radii `r < 2 x` where `Q ≤ L + w₁`, and `S` has `63 / 128`. The joins keep it by
  `SymplecticGeometry.isShapeLevelMarginAt_shapeGraph_smoothedMax_of_imp`, since there
  `w₁ ≤ x / 4`, `w₂ ≤ γ / 16` and all slopes are at most `1`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.7, Lemmas 4.17, 4.18, 4.19 and Remark 4.20; for the margin, Lemma 4.32 (a), (b),
  (e), measured as in Proposition 4.30.
-/

public section

noncomputable section

namespace SymplecticGeometry

open Real Set Filter Topology
open scoped ContDiff

variable {γ r : ℝ}

/-! ### The constants -/

/-- The slope `b = 63 γ / 16` at `0` of the quadratic piece of `lineSqrtLeaf γ`: Remark 4.20's
`γ (a - 1) / 16` at `a = 64`. -/
def lineSqrtLeafQuadSlope (γ : ℝ) : ℝ := 63 * γ / 16

theorem lineSqrtLeafQuadSlope_def (γ : ℝ) : lineSqrtLeafQuadSlope γ = 63 * γ / 16 := (rfl)

/-- The slope `D = b + 65 b³ / 16` of the linear piece of `lineSqrtLeaf γ`, with
`b = lineSqrtLeafQuadSlope γ`. -/
def lineSqrtLeafSlope (γ : ℝ) : ℝ :=
  lineSqrtLeafQuadSlope γ + 65 * lineSqrtLeafQuadSlope γ ^ 3 / 16

theorem lineSqrtLeafSlope_def (γ : ℝ) :
    lineSqrtLeafSlope γ = lineSqrtLeafQuadSlope γ + 65 * lineSqrtLeafQuadSlope γ ^ 3 / 16 :=
  (rfl)

/-- The point `x = b³ / 4`, with `b = lineSqrtLeafQuadSlope γ`, where the linear and the
quadratic pieces of `lineSqrtLeaf γ` cross. -/
def lineSqrtLeafCrossing (γ : ℝ) : ℝ := lineSqrtLeafQuadSlope γ ^ 3 / 4

theorem lineSqrtLeafCrossing_def (γ : ℝ) :
    lineSqrtLeafCrossing γ = lineSqrtLeafQuadSlope γ ^ 3 / 4 :=
  (rfl)

theorem lineSqrtLeafQuadSlope_pos (hγ : 0 < γ) : 0 < lineSqrtLeafQuadSlope γ := by
  rw [lineSqrtLeafQuadSlope_def]; positivity

theorem lineSqrtLeafQuadSlope_le (hγ : γ ≤ 1 / 100) : lineSqrtLeafQuadSlope γ ≤ 1 / 25 := by
  rw [lineSqrtLeafQuadSlope_def]; linarith

/-- `D = b + 65 x / 4`, with `b = lineSqrtLeafQuadSlope γ` and `x = lineSqrtLeafCrossing γ`. -/
theorem lineSqrtLeafSlope_eq (γ : ℝ) :
    lineSqrtLeafSlope γ = lineSqrtLeafQuadSlope γ + 65 / 4 * lineSqrtLeafCrossing γ := by
  rw [lineSqrtLeafSlope_def, lineSqrtLeafCrossing_def]; ring

theorem lineSqrtLeafCrossing_pos (hγ : 0 < γ) : 0 < lineSqrtLeafCrossing γ := by
  rw [lineSqrtLeafCrossing_def]; have := lineSqrtLeafQuadSlope_pos hγ; positivity

/-- For `γ ∈ [0, 1 / 100]`, `x ≤ b / 2500`, with `b = lineSqrtLeafQuadSlope γ` and
`x = lineSqrtLeafCrossing γ`. -/
theorem lineSqrtLeafCrossing_le (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1 / 100) :
    lineSqrtLeafCrossing γ ≤ lineSqrtLeafQuadSlope γ / 2500 := by
  have hb : 0 ≤ lineSqrtLeafQuadSlope γ := by rw [lineSqrtLeafQuadSlope_def]; positivity
  have hb₁ := lineSqrtLeafQuadSlope_le hγ₁
  rw [lineSqrtLeafCrossing_def]
  have : lineSqrtLeafQuadSlope γ ^ 2 ≤ 1 / 625 := by nlinarith
  nlinarith

/-- For `γ ∈ [0, 1 / 100]`, `b ≤ D ≤ 2 b`, with `b = lineSqrtLeafQuadSlope γ` and
`D = lineSqrtLeafSlope γ`. -/
theorem lineSqrtLeafSlope_mem_Icc (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1 / 100) :
    lineSqrtLeafSlope γ ∈ Icc (lineSqrtLeafQuadSlope γ) (2 * lineSqrtLeafQuadSlope γ) := by
  have hb : 0 ≤ lineSqrtLeafQuadSlope γ := by rw [lineSqrtLeafQuadSlope_def]; positivity
  have hb₁ := lineSqrtLeafQuadSlope_le hγ₁
  rw [lineSqrtLeafSlope_def]
  have h₂ : lineSqrtLeafQuadSlope γ ^ 2 ≤ 1 / 625 := by nlinarith
  constructor <;> nlinarith [pow_nonneg hb 3, h₂]

/-! ### The profile -/

/-- **The profile from the line `1 + D r` to the standard shape `√(1 + 64 r²)`.** With
`b = lineSqrtLeafQuadSlope γ`, `D = lineSqrtLeafSlope γ` and `x = lineSqrtLeafCrossing γ`, it is
the line `L r = 1 + D r` up to `x / 2`, then the smoothed maximum of width `c x² / 16` of `L` and
the quadratic shape `Q r = 1 + b r + c r² / 2`, `c = 65 / 2`, up to `γ / 16`, then the smoothed
maximum of width `γ b / 64` of `Q` and `S r = √(1 + 64 r²)` up to `γ / 2`, and `S` beyond. For
`γ ∈ (0, 1 / 100]` it is smooth and convex. -/
def lineSqrtLeaf (γ r : ℝ) : ℝ :=
  if r ≤ lineSqrtLeafCrossing γ / 2 then 1 + lineSqrtLeafSlope γ * r
  else if r ≤ γ / 16 then
    smoothedMax (65 / 2 * lineSqrtLeafCrossing γ ^ 2 / 16) (1 + lineSqrtLeafSlope γ * r)
      (1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2)
  else if r ≤ γ / 2 then
    smoothedMax (γ * lineSqrtLeafQuadSlope γ / 64)
      (1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2) √(1 + 64 * r ^ 2)
  else √(1 + 64 * r ^ 2)

theorem lineSqrtLeaf_def (γ r : ℝ) :
    lineSqrtLeaf γ r =
      if r ≤ lineSqrtLeafCrossing γ / 2 then 1 + lineSqrtLeafSlope γ * r
      else if r ≤ γ / 16 then
        smoothedMax (65 / 2 * lineSqrtLeafCrossing γ ^ 2 / 16) (1 + lineSqrtLeafSlope γ * r)
          (1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2)
      else if r ≤ γ / 2 then
        smoothedMax (γ * lineSqrtLeafQuadSlope γ / 64)
          (1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2) √(1 + 64 * r ^ 2)
      else √(1 + 64 * r ^ 2) :=
  (rfl)

/-! ### The gaps between the pieces -/

/-- The linear piece of `lineSqrtLeaf γ` exceeds the quadratic one by `c r (x - r) / 2`, with
`c = 65 / 2` and `x = lineSqrtLeafCrossing γ`. -/
theorem lineSqrtLeaf_linear_sub_quadratic (γ r : ℝ) :
    1 + lineSqrtLeafSlope γ * r - (1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2) =
      65 / 2 * r * (lineSqrtLeafCrossing γ - r) / 2 := by
  rw [lineSqrtLeafSlope_def, lineSqrtLeafCrossing_def]
  ring

/-- On `[x / 4, 3 x / 4]`, `x = lineSqrtLeafCrossing γ`, the linear piece of `lineSqrtLeaf γ`
exceeds the quadratic one by at least `3 c x² / 32`, `c = 65 / 2`. -/
theorem quadratic_add_le_linear_lineSqrtLeaf
    (hr : r ∈ Icc (lineSqrtLeafCrossing γ / 4) (3 * lineSqrtLeafCrossing γ / 4)) :
    1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2 +
        3 * (65 / 2) * lineSqrtLeafCrossing γ ^ 2 / 32 ≤ 1 + lineSqrtLeafSlope γ * r := by
  have e := lineSqrtLeaf_linear_sub_quadratic γ r
  nlinarith [mul_nonneg (sub_nonneg.2 hr.1) (sub_nonneg.2 hr.2)]

/-- For `γ > 0`, from `2 x` on, `x = lineSqrtLeafCrossing γ`, the quadratic piece of
`lineSqrtLeaf γ` exceeds the linear one by at least `c x²`, `c = 65 / 2`. -/
theorem linear_add_le_quadratic_lineSqrtLeaf (hγ : 0 < γ) (hr : 2 * lineSqrtLeafCrossing γ ≤ r) :
    1 + lineSqrtLeafSlope γ * r + 65 / 2 * lineSqrtLeafCrossing γ ^ 2 ≤
      1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2 := by
  have e := lineSqrtLeaf_linear_sub_quadratic γ r
  have hx := lineSqrtLeafCrossing_pos hγ
  nlinarith [mul_le_mul hr (by linarith : lineSqrtLeafCrossing γ ≤ r - lineSqrtLeafCrossing γ)
    hx.le (by linarith)]

/-- The square of the quadratic piece of `lineSqrtLeaf γ` minus `1 + 64 r²` is `r f r`, with the
cubic `f` of `quadratic_sq_sub_eq_mul_cubic` at `ℓ = 1`, `a = 64` and `c = 65 / 2`. -/
private theorem lineSqrtLeaf_quadratic_sq_sub (γ r : ℝ) :
    (1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2) ^ 2 - (1 + 64 * r ^ 2) =
      r * (2 * lineSqrtLeafQuadSlope γ + (lineSqrtLeafQuadSlope γ ^ 2 + 65 / 2 - 64) * r +
        lineSqrtLeafQuadSlope γ * (65 / 2) * r ^ 2 + (65 / 2) ^ 2 * r ^ 3 / 4) := by
  convert quadratic_sq_sub_eq_mul_cubic one_ne_zero 64 (lineSqrtLeafQuadSlope γ) (65 / 2) r
    using 1 <;> ring

/-- On `[γ / 16, γ / 8]`, for `γ ∈ (0, 1 / 100]`, the quadratic piece of `lineSqrtLeaf γ`
exceeds `√(1 + 64 r²)` by at least `γ b / 48`, `b = lineSqrtLeafQuadSlope γ`. -/
theorem sqrt_add_le_quadratic_lineSqrtLeaf (hγ : γ ∈ Ioc 0 (1 / 100))
    (hr : r ∈ Icc (γ / 16) (γ / 8)) :
    √(1 + 64 * r ^ 2) + γ * lineSqrtLeafQuadSlope γ / 48 ≤
      1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2 := by
  have hb := lineSqrtLeafQuadSlope_pos hγ.1
  have hb₁ := lineSqrtLeafQuadSlope_le hγ.2
  have hγb := lineSqrtLeafQuadSlope_def γ
  have e := lineSqrtLeaf_quadratic_sq_sub γ r
  set b := lineSqrtLeafQuadSlope γ
  have hr₀ : 0 < r := by linarith [hr.1, hγ.1]
  have hf : b ≤ 2 * b + (b ^ 2 + 65 / 2 - 64) * r + b * (65 / 2) * r ^ 2 +
      (65 / 2) ^ 2 * r ^ 3 / 4 := by
    nlinarith [hr.2, mul_pos hb hr₀, mul_pos (mul_pos hb hr₀) hr₀, pow_pos hr₀ 3,
      mul_pos (mul_pos hb hb) hr₀]
  have hβ : 0 ≤ γ * b / 48 := by have := hγ.1; positivity
  have hQ : 1 + b * r + 65 / 2 * r ^ 2 / 2 ≤ 11 / 10 := by nlinarith [hr.2, hγ.2]
  have h₁ : γ / 16 * b ≤ r * b := mul_le_mul_of_nonneg_right hr.1 hb.le
  rw [← le_sub_iff_add_le, sqrt_le_left (by nlinarith [mul_pos hb hr₀])]
  have hrf := mul_le_mul_of_nonneg_left hf hr₀.le
  nlinarith [mul_le_mul_of_nonneg_left hQ hβ, sq_nonneg (γ * b / 48)]

/-- On `[3 γ / 8, γ]`, for `γ ∈ (0, 1 / 100]`, `√(1 + 64 r²)` exceeds the quadratic piece of
`lineSqrtLeaf γ` by at least `γ b / 48`, `b = lineSqrtLeafQuadSlope γ`. -/
theorem quadratic_add_le_sqrt_lineSqrtLeaf (hγ : γ ∈ Ioc 0 (1 / 100))
    (hr : r ∈ Icc (3 * γ / 8) γ) :
    1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2 + γ * lineSqrtLeafQuadSlope γ / 48 ≤
      √(1 + 64 * r ^ 2) := by
  have hb := lineSqrtLeafQuadSlope_pos hγ.1
  have hb₁ := lineSqrtLeafQuadSlope_le hγ.2
  have hγb := lineSqrtLeafQuadSlope_def γ
  have e := lineSqrtLeaf_quadratic_sq_sub γ r
  set b := lineSqrtLeafQuadSlope γ
  have hr₀ : 0 < r := by linarith [hr.1, hγ.1]
  have hr₁ : r ≤ 1 / 100 := hr.2.trans hγ.2
  have hf : 2 * b + (b ^ 2 + 65 / 2 - 64) * r + b * (65 / 2) * r ^ 2 +
      (65 / 2) ^ 2 * r ^ 3 / 4 ≤ -(b / 2) := by
    have h₁ : b ^ 2 * r ≤ b / 100 := by nlinarith [mul_pos hb hr₀]
    have h₂ : b * r ^ 2 ≤ b / 10000 := by nlinarith [mul_pos hb hr₀]
    have h₃ : r ^ 3 ≤ b / 10000 := by nlinarith [mul_pos hr₀ hr₀, hr.2]
    nlinarith [hr.1]
  have hβ : 0 ≤ γ * b / 48 := by have := hγ.1; positivity
  have hβ₁ : γ * b / 48 ≤ 1 / 100 := by nlinarith [mul_le_mul hγ.2 hb₁ hb.le (by norm_num)]
  have hQ : 1 + b * r + 65 / 2 * r ^ 2 / 2 ≤ 11 / 10 := by nlinarith
  have h₁ : 3 * γ / 8 * b ≤ r * b := mul_le_mul_of_nonneg_right hr.1 hb.le
  have hrf := mul_le_mul_of_nonneg_left hf hr₀.le
  rw [le_sqrt (by nlinarith [mul_pos hb hr₀])]
  · nlinarith [mul_le_mul_of_nonneg_left hQ hβ, mul_le_mul_of_nonneg_left hβ₁ hβ]
  · positivity

/-! ### The descriptions and their agreement -/

/-- The width `c x² / 16` of the first join of `lineSqrtLeaf γ` is positive for `γ > 0`. -/
private theorem lineSqrtLeaf_width₁_pos (hγ : 0 < γ) :
    0 < 65 / 2 * lineSqrtLeafCrossing γ ^ 2 / 16 := by
  have := lineSqrtLeafCrossing_pos hγ; positivity

/-- The width `γ b / 64` of the second join of `lineSqrtLeaf γ` is positive for `γ > 0`. -/
private theorem lineSqrtLeaf_width₂_pos (hγ : 0 < γ) : 0 < γ * lineSqrtLeafQuadSlope γ / 64 := by
  have := lineSqrtLeafQuadSlope_pos hγ; positivity

/-- The first join of `lineSqrtLeaf γ` is the line on `[x / 4, 3 x / 4]`. -/
theorem smoothedMax_linear_quadratic_lineSqrtLeaf_eq_linear (hγ : 0 < γ)
    (hr : r ∈ Icc (lineSqrtLeafCrossing γ / 4) (3 * lineSqrtLeafCrossing γ / 4)) :
    smoothedMax (65 / 2 * lineSqrtLeafCrossing γ ^ 2 / 16) (1 + lineSqrtLeafSlope γ * r)
      (1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2) = 1 + lineSqrtLeafSlope γ * r := by
  refine smoothedMax_eq_left (lineSqrtLeaf_width₁_pos hγ) ?_
  have := quadratic_add_le_linear_lineSqrtLeaf hr
  nlinarith [sq_nonneg (lineSqrtLeafCrossing γ)]

/-- The first join of `lineSqrtLeaf γ` is the quadratic shape from `2 x` on. -/
theorem smoothedMax_linear_quadratic_lineSqrtLeaf_eq_quadratic (hγ : 0 < γ)
    (hr : 2 * lineSqrtLeafCrossing γ ≤ r) :
    smoothedMax (65 / 2 * lineSqrtLeafCrossing γ ^ 2 / 16) (1 + lineSqrtLeafSlope γ * r)
      (1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2) =
        1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2 := by
  refine smoothedMax_eq_right (lineSqrtLeaf_width₁_pos hγ) ?_
  have := linear_add_le_quadratic_lineSqrtLeaf hγ hr
  nlinarith [sq_nonneg (lineSqrtLeafCrossing γ)]

/-- The second join of `lineSqrtLeaf γ` is the quadratic shape on `[γ / 16, γ / 8]`. -/
theorem smoothedMax_quadratic_sqrt_lineSqrtLeaf_eq_quadratic (hγ : γ ∈ Ioc 0 (1 / 100))
    (hr : r ∈ Icc (γ / 16) (γ / 8)) :
    smoothedMax (γ * lineSqrtLeafQuadSlope γ / 64)
      (1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2) √(1 + 64 * r ^ 2) =
        1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2 := by
  refine smoothedMax_eq_left (lineSqrtLeaf_width₂_pos hγ.1) ?_
  have := sqrt_add_le_quadratic_lineSqrtLeaf hγ hr
  nlinarith [lineSqrtLeaf_width₂_pos hγ.1]

/-- The second join of `lineSqrtLeaf γ` is `√(1 + 64 r²)` on `[3 γ / 8, γ]`. -/
theorem smoothedMax_quadratic_sqrt_lineSqrtLeaf_eq_sqrt (hγ : γ ∈ Ioc 0 (1 / 100))
    (hr : r ∈ Icc (3 * γ / 8) γ) :
    smoothedMax (γ * lineSqrtLeafQuadSlope γ / 64)
      (1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2) √(1 + 64 * r ^ 2) =
        √(1 + 64 * r ^ 2) := by
  refine smoothedMax_eq_right (lineSqrtLeaf_width₂_pos hγ.1) ?_
  have := quadratic_add_le_sqrt_lineSqrtLeaf hγ hr
  nlinarith [lineSqrtLeaf_width₂_pos hγ.1]

/-- `lineSqrtLeaf γ` is the line `1 + D r` on `(-∞, x / 2]`. -/
theorem lineSqrtLeaf_eq_linear (hr : r ≤ lineSqrtLeafCrossing γ / 2) :
    lineSqrtLeaf γ r = 1 + lineSqrtLeafSlope γ * r := by
  simp [lineSqrtLeaf_def, hr]

/-- For `γ ∈ (0, 1 / 100]`, `lineSqrtLeaf γ` is the line `1 + D r` on `(-∞, 3 x / 4]`. -/
theorem lineSqrtLeaf_eq_linear_of_le_three_quarters (hγ : γ ∈ Ioc 0 (1 / 100))
    (hr : r ≤ 3 * lineSqrtLeafCrossing γ / 4) :
    lineSqrtLeaf γ r = 1 + lineSqrtLeafSlope γ * r := by
  have hγb := lineSqrtLeafQuadSlope_def γ
  have hxb := lineSqrtLeafCrossing_le hγ.1.le hγ.2
  rw [lineSqrtLeaf_def]
  split_ifs with h₁ h₂
  · rfl
  · exact smoothedMax_linear_quadratic_lineSqrtLeaf_eq_linear hγ.1 ⟨by linarith, hr⟩
  all_goals linarith

/-- For `γ ∈ (0, 1 / 100]`, `lineSqrtLeaf γ` is the smoothed maximum of width `c x² / 16` of the
line and the quadratic shape on `[x / 4, γ / 8]`. -/
theorem lineSqrtLeaf_eq_smoothedMax_linear_quadratic (hγ : γ ∈ Ioc 0 (1 / 100))
    (hr : r ∈ Icc (lineSqrtLeafCrossing γ / 4) (γ / 8)) :
    lineSqrtLeaf γ r =
      smoothedMax (65 / 2 * lineSqrtLeafCrossing γ ^ 2 / 16) (1 + lineSqrtLeafSlope γ * r)
        (1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2) := by
  have hγb := lineSqrtLeafQuadSlope_def γ
  have hx := lineSqrtLeafCrossing_pos hγ.1
  have hxb := lineSqrtLeafCrossing_le hγ.1.le hγ.2
  rw [lineSqrtLeaf_def]
  split_ifs with h₁ h₂ h₃
  · exact (smoothedMax_linear_quadratic_lineSqrtLeaf_eq_linear hγ.1
      ⟨hr.1, by linarith⟩).symm
  · rfl
  · rw [smoothedMax_quadratic_sqrt_lineSqrtLeaf_eq_quadratic hγ ⟨by linarith, hr.2⟩,
      smoothedMax_linear_quadratic_lineSqrtLeaf_eq_quadratic hγ.1 (by linarith)]
  · linarith [hr.2, hγ.1]

/-- For `γ ∈ (0, 1 / 100]`, `lineSqrtLeaf γ` is the smoothed maximum of width `γ b / 64` of the
quadratic shape and `√(1 + 64 r²)` on `[γ / 16, γ]`. -/
theorem lineSqrtLeaf_eq_smoothedMax_quadratic_sqrt (hγ : γ ∈ Ioc 0 (1 / 100))
    (hr : r ∈ Icc (γ / 16) γ) :
    lineSqrtLeaf γ r =
      smoothedMax (γ * lineSqrtLeafQuadSlope γ / 64)
        (1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2) √(1 + 64 * r ^ 2) := by
  have hγb := lineSqrtLeafQuadSlope_def γ
  have hx := lineSqrtLeafCrossing_pos hγ.1
  have hxb := lineSqrtLeafCrossing_le hγ.1.le hγ.2
  rw [lineSqrtLeaf_def]
  split_ifs with h₁ h₂ h₃
  · linarith [hr.1]
  · rw [smoothedMax_quadratic_sqrt_lineSqrtLeaf_eq_quadratic hγ ⟨hr.1, by linarith [hγ.1]⟩,
      smoothedMax_linear_quadratic_lineSqrtLeaf_eq_quadratic hγ.1 (by linarith [hr.1])]
  · rfl
  · rw [smoothedMax_quadratic_sqrt_lineSqrtLeaf_eq_sqrt hγ ⟨by linarith, hr.2⟩]

/-- For `γ ∈ (0, 1 / 100]`, `lineSqrtLeaf γ` is `√(1 + 64 r²)` on `[3 γ / 8, ∞)`. -/
theorem lineSqrtLeaf_eq_sqrt_of_three_eighths_le (hγ : γ ∈ Ioc 0 (1 / 100)) (hr : 3 * γ / 8 ≤ r) :
    lineSqrtLeaf γ r = √(1 + 64 * r ^ 2) := by
  have hγb := lineSqrtLeafQuadSlope_def γ
  have hx := lineSqrtLeafCrossing_pos hγ.1
  have hxb := lineSqrtLeafCrossing_le hγ.1.le hγ.2
  rw [lineSqrtLeaf_def]
  split_ifs with h₁ h₂ h₃
  · linarith
  · linarith
  · exact smoothedMax_quadratic_sqrt_lineSqrtLeaf_eq_sqrt hγ ⟨hr, by linarith⟩
  · rfl

/-- For `γ ∈ (0, 1 / 100]`, `lineSqrtLeaf γ` is the standard shape `√(1 + 64 r²)` on
`[γ / 2, ∞)`. -/
theorem lineSqrtLeaf_eq_sqrt (hγ : γ ∈ Ioc 0 (1 / 100)) (hr : γ / 2 ≤ r) :
    lineSqrtLeaf γ r = √(1 + 64 * r ^ 2) :=
  lineSqrtLeaf_eq_sqrt_of_three_eighths_le hγ (by linarith [hγ.1])

/-! ### Smoothness and convexity -/

private theorem contDiff_sqrt_one_add {n : WithTop ℕ∞} :
    ContDiff ℝ n fun r : ℝ ↦ √(1 + 64 * r ^ 2) :=
  ContDiff.sqrt (by fun_prop) fun r ↦ (by positivity : 0 < 1 + 64 * r ^ 2).ne'

/-- Near every point, `lineSqrtLeaf γ` is one of its four smooth descriptions. -/
private theorem lineSqrtLeaf_eventuallyEq (hγ : γ ∈ Ioc 0 (1 / 100)) (r : ℝ) :
    (r < 3 * lineSqrtLeafCrossing γ / 4 ∧
      lineSqrtLeaf γ =ᶠ[𝓝 r] fun r ↦ 1 + lineSqrtLeafSlope γ * r) ∨
    (r ∈ Ioo (lineSqrtLeafCrossing γ / 4) (γ / 8) ∧ lineSqrtLeaf γ =ᶠ[𝓝 r] fun r ↦
      smoothedMax (65 / 2 * lineSqrtLeafCrossing γ ^ 2 / 16) (1 + lineSqrtLeafSlope γ * r)
        (1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2)) ∨
    (r ∈ Ioo (γ / 16) γ ∧ lineSqrtLeaf γ =ᶠ[𝓝 r] fun r ↦
      smoothedMax (γ * lineSqrtLeafQuadSlope γ / 64)
        (1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2) √(1 + 64 * r ^ 2)) ∨
    (3 * γ / 8 < r ∧ lineSqrtLeaf γ =ᶠ[𝓝 r] fun r ↦ √(1 + 64 * r ^ 2)) := by
  have hγb := lineSqrtLeafQuadSlope_def γ
  have hx := lineSqrtLeafCrossing_pos hγ.1
  have hxb := lineSqrtLeafCrossing_le hγ.1.le hγ.2
  rcases lt_or_ge r (3 * lineSqrtLeafCrossing γ / 4) with h₁ | h₁
  · refine .inl ⟨h₁, ?_⟩
    filter_upwards [Iio_mem_nhds h₁] with s hs
    exact lineSqrtLeaf_eq_linear_of_le_three_quarters hγ (le_of_lt hs)
  rcases lt_or_ge r (γ / 8) with h₂ | h₂
  · refine .inr (.inl ⟨⟨by linarith, h₂⟩, ?_⟩)
    filter_upwards [Ioo_mem_nhds (by linarith : lineSqrtLeafCrossing γ / 4 < r) h₂] with s hs
    exact lineSqrtLeaf_eq_smoothedMax_linear_quadratic hγ ⟨hs.1.le, hs.2.le⟩
  rcases lt_or_ge r (γ / 2) with h₃ | h₃
  · refine .inr (.inr (.inl ⟨⟨by linarith, by linarith [hγ.1]⟩, ?_⟩))
    filter_upwards [Ioo_mem_nhds (by linarith : γ / 16 < r) (by linarith [hγ.1] : r < γ)]
      with s hs
    exact lineSqrtLeaf_eq_smoothedMax_quadratic_sqrt hγ ⟨hs.1.le, hs.2.le⟩
  · refine .inr (.inr (.inr ⟨by linarith [hγ.1], ?_⟩))
    filter_upwards [Ioi_mem_nhds (by linarith [hγ.1] : 3 * γ / 8 < r)] with s hs
    exact lineSqrtLeaf_eq_sqrt_of_three_eighths_le hγ (le_of_lt hs)

/-- For `γ ∈ (0, 1 / 100]`, `lineSqrtLeaf γ` is smooth. -/
theorem contDiff_lineSqrtLeaf (hγ : γ ∈ Ioc 0 (1 / 100)) : ContDiff ℝ ∞ (lineSqrtLeaf γ) := by
  refine contDiff_iff_contDiffAt.2 fun r ↦ ?_
  rcases lineSqrtLeaf_eventuallyEq hγ r with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
  · exact (by fun_prop : ContDiff ℝ ∞ fun r ↦ 1 + lineSqrtLeafSlope γ * r).contDiffAt
      |>.congr_of_eventuallyEq h
  · exact ((by fun_prop : ContDiff ℝ ∞ fun r ↦ 1 + lineSqrtLeafSlope γ * r).smoothedMax
      (by fun_prop) _).contDiffAt.congr_of_eventuallyEq h
  · exact ((by fun_prop : ContDiff ℝ ∞ fun r ↦
      1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2).smoothedMax
      contDiff_sqrt_one_add _).contDiffAt.congr_of_eventuallyEq h
  · exact contDiff_sqrt_one_add.contDiffAt.congr_of_eventuallyEq h

private theorem iteratedDeriv_two_quadratic_lineSqrtLeaf (γ r : ℝ) :
    iteratedDeriv 2 (fun r ↦ 1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2) r = 65 / 2 := by
  simpa using iteratedDeriv_two_quadratic 1 (lineSqrtLeafQuadSlope γ) (65 / 2) r

/-- For `γ ∈ (0, 1 / 100]`, the second derivative of `lineSqrtLeaf γ` is nonnegative. -/
theorem iteratedDeriv_two_lineSqrtLeaf_nonneg (hγ : γ ∈ Ioc 0 (1 / 100)) (r : ℝ) :
    0 ≤ iteratedDeriv 2 (lineSqrtLeaf γ) r := by
  have hL : ContDiff ℝ 2 fun r ↦ 1 + lineSqrtLeafSlope γ * r := by fun_prop
  have hQ : ContDiff ℝ 2 fun r ↦ 1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2 := by
    fun_prop
  have hS : ContDiff ℝ 2 fun r : ℝ ↦ √(1 + 64 * r ^ 2) := contDiff_sqrt_one_add
  have hS₂ : 0 ≤ iteratedDeriv 2 (fun r : ℝ ↦ √(1 + 64 * r ^ 2)) r := by
    simpa only [add_comm (1 : ℝ)] using
      iteratedDeriv_two_sqrt_mul_sq_add_nonneg (a := 64) (by norm_num) one_pos r
  have hQ₂ : 0 ≤ iteratedDeriv 2 (fun r ↦ 1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2)
      r := by
    rw [iteratedDeriv_two_quadratic_lineSqrtLeaf]; norm_num
  rcases lineSqrtLeaf_eventuallyEq hγ r with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;>
    rw [h.iteratedDeriv_eq]
  · exact (iteratedDeriv_two_linear 1 _ r).ge
  · exact iteratedDeriv_two_smoothedMax_nonneg hL.contDiffAt hQ.contDiffAt
      (lineSqrtLeaf_width₁_pos hγ.1).le (iteratedDeriv_two_linear 1 _ r).ge hQ₂
  · exact iteratedDeriv_two_smoothedMax_nonneg hQ.contDiffAt hS.contDiffAt
      (lineSqrtLeaf_width₂_pos hγ.1).le hQ₂ hS₂
  · exact hS₂

/-- For `γ ∈ (0, 1 / 100]`, `lineSqrtLeaf γ` is convex. -/
theorem convexOn_lineSqrtLeaf (hγ : γ ∈ Ioc 0 (1 / 100)) : ConvexOn ℝ univ (lineSqrtLeaf γ) := by
  have hs := contDiff_lineSqrtLeaf hγ
  exact convexOn_univ_of_deriv2_nonneg (hs.differentiable (by simp))
    (by simpa using hs.differentiable_iteratedDeriv 1 (by simp)) fun r ↦ by
      simpa [iteratedDeriv_eq_iterate] using iteratedDeriv_two_lineSqrtLeaf_nonneg hγ r

/-! ### The slope -/

/-- For `γ ∈ (0, 1 / 100]`, the slope of `lineSqrtLeaf γ` is `D` on `(-∞, x / 2]`. -/
theorem deriv_lineSqrtLeaf_of_le (hγ : γ ∈ Ioc 0 (1 / 100))
    (hr : r ≤ lineSqrtLeafCrossing γ / 2) : deriv (lineSqrtLeaf γ) r = lineSqrtLeafSlope γ := by
  have hx := lineSqrtLeafCrossing_pos hγ.1
  have h : lineSqrtLeaf γ =ᶠ[𝓝 r] fun r ↦ 1 + lineSqrtLeafSlope γ * r := by
    filter_upwards [Iio_mem_nhds (by linarith : r < 3 * lineSqrtLeafCrossing γ / 4)] with s hs
    exact lineSqrtLeaf_eq_linear_of_le_three_quarters hγ (le_of_lt hs)
  rw [h.deriv_eq]
  simp

/-- For `γ ∈ (0, 1 / 100]`, the slope of `lineSqrtLeaf γ` is `64 r / √(1 + 64 r²)` on
`[γ / 2, ∞)`. -/
theorem deriv_lineSqrtLeaf_of_ge (hγ : γ ∈ Ioc 0 (1 / 100)) (hr : γ / 2 ≤ r) :
    deriv (lineSqrtLeaf γ) r = 64 * r / √(1 + 64 * r ^ 2) := by
  have h : lineSqrtLeaf γ =ᶠ[𝓝 r] fun r ↦ √(64 * r ^ 2 + 1) := by
    filter_upwards [Ioi_mem_nhds (by linarith [hγ.1] : 3 * γ / 8 < r)] with s hs
    rw [lineSqrtLeaf_eq_sqrt_of_three_eighths_le hγ (le_of_lt hs), add_comm]
  rw [h.deriv_eq, deriv_sqrt_mul_sq_add, add_comm]

/-- For `γ ∈ (0, 1 / 100]`, the slope of `lineSqrtLeaf γ` is monotone. -/
theorem monotone_deriv_lineSqrtLeaf (hγ : γ ∈ Ioc 0 (1 / 100)) :
    Monotone (deriv (lineSqrtLeaf γ)) := by
  have hs := contDiff_lineSqrtLeaf hγ
  simpa using (convexOn_lineSqrtLeaf hγ).monotoneOn_deriv
    fun r _ ↦ hs.differentiable (by simp) r

/-- For `γ ∈ (0, 1 / 100]`, the slope of `lineSqrtLeaf γ` lies in `[D, 8]`. -/
theorem deriv_lineSqrtLeaf_mem_Icc (hγ : γ ∈ Ioc 0 (1 / 100)) (r : ℝ) :
    deriv (lineSqrtLeaf γ) r ∈ Icc (lineSqrtLeafSlope γ) 8 := by
  have hx := lineSqrtLeafCrossing_pos hγ.1
  have hm := monotone_deriv_lineSqrtLeaf hγ
  refine ⟨?_, ?_⟩
  · rw [← deriv_lineSqrtLeaf_of_le hγ
      (by linarith [min_le_right r 0] : min r 0 ≤ lineSqrtLeafCrossing γ / 2)]
    exact hm (min_le_left r 0)
  · refine (hm (le_max_left r (γ / 2))).trans ?_
    rw [deriv_lineSqrtLeaf_of_ge hγ (le_max_right r (γ / 2))]
    have h8 : √(64 : ℝ) = 8 := by
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num]; exact sqrt_sq (by norm_num)
    have h := deriv_sqrt_mul_sq_add_le (a := 64) (c := 1) (r := max r (γ / 2)) (by norm_num)
      zero_le_one
    rwa [deriv_sqrt_mul_sq_add, add_comm, h8] at h

/-! ### The value at `0` of the tangent lines -/

/-- For `γ ∈ (0, 1 / 100]`, `r ↦ ψ r - r ψ' r`, `ψ = lineSqrtLeaf γ`, is antitone on
`[0, ∞)`. -/
theorem antitoneOn_lineSqrtLeaf_sub_mul_deriv (hγ : γ ∈ Ioc 0 (1 / 100)) :
    AntitoneOn (fun r ↦ lineSqrtLeaf γ r - r * deriv (lineSqrtLeaf γ) r) (Ici 0) :=
  ((convexOn_lineSqrtLeaf hγ).subset (subset_univ _) (convex_Ici 0)).antitoneOn_sub_mul_deriv
    subset_rfl fun r _ ↦ (contDiff_lineSqrtLeaf hγ).differentiable (by simp) r

/-- For `γ ∈ (0, 1 / 100]`, `ψ r - r ψ' r = 1` on `(-∞, x / 2]`, `ψ = lineSqrtLeaf γ`. -/
theorem lineSqrtLeaf_sub_mul_deriv_of_le (hγ : γ ∈ Ioc 0 (1 / 100))
    (hr : r ≤ lineSqrtLeafCrossing γ / 2) :
    lineSqrtLeaf γ r - r * deriv (lineSqrtLeaf γ) r = 1 := by
  rw [lineSqrtLeaf_eq_linear hr, deriv_lineSqrtLeaf_of_le hγ hr]
  ring

/-- For `γ ∈ (0, 1 / 100]`, `ψ r - r ψ' r = 1 / √(1 + 64 r²)` on `[γ / 2, ∞)`,
`ψ = lineSqrtLeaf γ`. -/
theorem lineSqrtLeaf_sub_mul_deriv_of_ge (hγ : γ ∈ Ioc 0 (1 / 100)) (hr : γ / 2 ≤ r) :
    lineSqrtLeaf γ r - r * deriv (lineSqrtLeaf γ) r = 1 / √(1 + 64 * r ^ 2) := by
  rw [lineSqrtLeaf_eq_sqrt hγ hr, deriv_lineSqrtLeaf_of_ge hγ hr]
  have hsq := sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + 64 * r ^ 2)
  field_simp
  linarith

/-! ### The margin -/

private theorem deriv_quadratic_lineSqrtLeaf (γ r : ℝ) :
    deriv (fun r ↦ 1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2) r =
      lineSqrtLeafQuadSlope γ + 65 / 2 * r := by
  simpa using deriv_quadratic 1 (lineSqrtLeafQuadSlope γ) (65 / 2) r

private theorem deriv_sqrt_lineSqrtLeaf (r : ℝ) :
    deriv (fun r : ℝ ↦ √(1 + 64 * r ^ 2)) r = 64 * r / √(1 + 64 * r ^ 2) := by
  simpa only [add_comm (1 : ℝ)] using deriv_sqrt_mul_sq_add 64 1 r

/-- For `γ ∈ (0, 1 / 100]` and `0 < r ≤ D³ / 2`, the line `1 + D r` of `lineSqrtLeaf γ` has the
margin `b ² / 65`, `b = lineSqrtLeafQuadSlope γ`, `D = lineSqrtLeafSlope γ`. -/
private theorem isShapeLevelMarginAt_linear_lineSqrtLeaf (hγ : γ ∈ Ioc 0 (1 / 100))
    (hr : 0 < r) (hrD : r ≤ lineSqrtLeafSlope γ ^ 3 / 2) :
    IsShapeLevelMarginAt (lineSqrtLeafQuadSlope γ ^ 2 / 65)
      (shapeGraph fun r ↦ 1 + lineSqrtLeafSlope γ * r)
      ((1 + lineSqrtLeafSlope γ * r) ^ 2, r ^ 2) := by
  have hb := lineSqrtLeafQuadSlope_pos hγ.1
  have hb₁ := lineSqrtLeafQuadSlope_le hγ.2
  have hD := lineSqrtLeafSlope_mem_Icc hγ.1.le hγ.2
  have hD₀ : 0 < lineSqrtLeafSlope γ := hb.trans_le hD.1
  refine (isShapeLevelMarginAt_linear (θ := 1 / 2) one_pos hD₀ hr (by linarith)).mono ?_
  have hbD : lineSqrtLeafQuadSlope γ ^ 2 ≤ lineSqrtLeafSlope γ ^ 2 := pow_le_pow_left₀ hb.le hD.1 2
  have hb₂ : lineSqrtLeafQuadSlope γ ^ 2 ≤ 1 / 625 := by nlinarith
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hb₂ (sq_nonneg (lineSqrtLeafSlope γ))]

/-- For `γ ∈ (0, 1 / 100]` and `r > 0`, the quadratic piece of `lineSqrtLeaf γ` has the margin
`b ² / 65`, `b = lineSqrtLeafQuadSlope γ`: the `min (c - 1) (b²) / (2 c)` of
`isShapeLevelMarginAt_quadratic` at `c = 65 / 2`. -/
private theorem isShapeLevelMarginAt_quadratic_lineSqrtLeaf (hγ : γ ∈ Ioc 0 (1 / 100))
    (hr : 0 < r) :
    IsShapeLevelMarginAt (lineSqrtLeafQuadSlope γ ^ 2 / 65)
      (shapeGraph fun r ↦ 1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2)
      ((1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2) ^ 2, r ^ 2) := by
  have hb := lineSqrtLeafQuadSlope_pos hγ.1
  have hb₁ := lineSqrtLeafQuadSlope_le hγ.2
  simpa only [mul_one] using isShapeLevelMarginAt_quadratic (ℓ := 1) (c := 65 / 2) one_pos hb.le
    (by norm_num) hr (by nlinarith) (le_of_eq (by ring))

/-- For `γ ∈ (0, 1 / 100]` and `r > 0`, `√(1 + 64 r²)` has the margin `b ² / 65`,
`b = lineSqrtLeafQuadSlope γ`, below its own `63 / 128`. -/
private theorem isShapeLevelMarginAt_sqrt_lineSqrtLeaf (hγ : γ ∈ Ioc 0 (1 / 100)) (hr : 0 < r) :
    IsShapeLevelMarginAt (lineSqrtLeafQuadSlope γ ^ 2 / 65)
      (shapeGraph fun r : ℝ ↦ √(1 + 64 * r ^ 2)) (√(1 + 64 * r ^ 2) ^ 2, r ^ 2) := by
  have hb := lineSqrtLeafQuadSlope_pos hγ.1
  have hb₁ := lineSqrtLeafQuadSlope_le hγ.2
  rw [sq_sqrt (by positivity)]
  simpa only [one_pow] using (isShapeLevelMarginAt_sqrt (ℓ := 1) (a := 64) (by norm_num) hr).mono
    (by nlinarith : lineSqrtLeafQuadSlope γ ^ 2 / 65 ≤ (64 - 1) / (2 * 64))

/-- **The margin of `lineSqrtLeaf`.** For `γ ∈ (0, 1 / 100]` and every `r > 0`, the leaf
`R = lineSqrtLeaf γ r` has the margin `b ² / 65`, `b = lineSqrtLeafQuadSlope γ`, at the point
over `r`. This is the margin of its quadratic piece; the line `1 + D r` has it too where the first
join depends on it (`r < 2 x`), and `√(1 + 64 r²)` has a larger one. -/
theorem isShapeLevelMarginAt_lineSqrtLeaf (hγ : γ ∈ Ioc 0 (1 / 100)) (hr : 0 < r) :
    IsShapeLevelMarginAt (lineSqrtLeafQuadSlope γ ^ 2 / 65) (shapeGraph (lineSqrtLeaf γ))
      (lineSqrtLeaf γ r ^ 2, r ^ 2) := by
  have hγb := lineSqrtLeafQuadSlope_def γ
  have hb := lineSqrtLeafQuadSlope_pos hγ.1
  have hb₁ := lineSqrtLeafQuadSlope_le hγ.2
  have hx := lineSqrtLeafCrossing_pos hγ.1
  have hxb := lineSqrtLeafCrossing_le hγ.1.le hγ.2
  have hxd := lineSqrtLeafCrossing_def γ
  have hD := lineSqrtLeafSlope_mem_Icc hγ.1.le hγ.2
  have hD₀ : 0 < lineSqrtLeafSlope γ := hb.trans_le hD.1
  -- `b³ ≤ D³`, so the line has its margin up to `2 x = b³ / 2`.
  have hbD : lineSqrtLeafQuadSlope γ ^ 3 ≤ lineSqrtLeafSlope γ ^ 3 :=
    pow_le_pow_left₀ hb.le hD.1 3
  have hL : ContDiffAt ℝ 2 (fun r ↦ 1 + lineSqrtLeafSlope γ * r) r := by fun_prop
  have hQ : ContDiffAt ℝ 2 (fun r ↦ 1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2) r := by
    fun_prop
  have hQ₀ : 0 < 1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2 := by positivity
  have hQ' : 0 < deriv (fun r ↦ 1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2) r := by
    rw [deriv_quadratic_lineSqrtLeaf]; positivity
  have hS₀ : 1 ≤ √(1 + 64 * r ^ 2) := one_le_sqrt.2 (by nlinarith)
  rcases lineSqrtLeaf_eventuallyEq hγ r with ⟨h₁, h⟩ | ⟨h₁, h⟩ | ⟨h₁, h⟩ | ⟨-, h⟩ <;>
    rw [h.eq_of_nhds] <;>
    refine IsShapeLevelMarginAt.congr_of_eventuallyEq ?_ (h.shapeGraph hr.le _)
  · exact isShapeLevelMarginAt_linear_lineSqrtLeaf hγ hr (by linarith)
  · have hw := lineSqrtLeaf_width₁_pos hγ.1
    refine isShapeLevelMarginAt_shapeGraph_smoothedMax_of_imp hL hQ hr hw
      (by positivity) (fun hle ↦ ?_) (fun _ ↦ isShapeLevelMarginAt_quadratic_lineSqrtLeaf hγ hr)
      (fun _ ↦ ⟨by positivity, hQ₀, by simpa using hD₀, hQ', ?_⟩)
    · -- Where `Q ≤ L + w₁`, `r < 2 x`.
      have h2x : r < 2 * lineSqrtLeafCrossing γ := by
        by_contra hge
        have := linear_add_le_quadratic_lineSqrtLeaf hγ.1 (not_lt.1 hge)
        nlinarith [sq_nonneg (lineSqrtLeafCrossing γ)]
      exact isShapeLevelMarginAt_linear_lineSqrtLeaf hγ hr (by linarith)
    · -- `w₁ ≤ x / 4 < r` and both slopes are at most `1`.
      rw [deriv_quadratic_lineSqrtLeaf]
      have hw₁ : 65 / 2 * lineSqrtLeafCrossing γ ^ 2 / 16 ≤ lineSqrtLeafCrossing γ / 4 := by
        nlinarith
      have hL' : deriv (fun r ↦ 1 + lineSqrtLeafSlope γ * r) r = lineSqrtLeafSlope γ := by simp
      have hd : lineSqrtLeafSlope γ + (lineSqrtLeafQuadSlope γ + 65 / 2 * r) ≤ 2 := by
        linarith [h₁.2, hD.2, hγ.2]
      rw [hL']
      nlinarith [mul_le_mul hw₁ hd (by positivity) (by positivity), h₁.1]
  · have hw := lineSqrtLeaf_width₂_pos hγ.1
    refine isShapeLevelMarginAt_shapeGraph_smoothedMax_of_imp hQ contDiff_sqrt_one_add.contDiffAt
      hr hw (by positivity) (fun _ ↦ isShapeLevelMarginAt_quadratic_lineSqrtLeaf hγ hr)
      (fun _ ↦ isShapeLevelMarginAt_sqrt_lineSqrtLeaf hγ hr)
      (fun _ ↦ ⟨hQ₀, by positivity, hQ', by rw [deriv_sqrt_lineSqrtLeaf]; positivity, ?_⟩)
    -- `w₂ ≤ γ / 16 < r` and both slopes are at most `1`.
    rw [deriv_quadratic_lineSqrtLeaf, deriv_sqrt_lineSqrtLeaf]
    have hS' : 64 * r / √(1 + 64 * r ^ 2) ≤ 1 :=
      (div_le_one (by positivity)).2 (by nlinarith [h₁.2, hγ.2])
    have hw₂ : γ * lineSqrtLeafQuadSlope γ / 64 ≤ γ / 16 := by nlinarith [hγ.1]
    have hd : lineSqrtLeafQuadSlope γ + 65 / 2 * r + 64 * r / √(1 + 64 * r ^ 2) ≤ 2 := by
      nlinarith [h₁.2, hγ.2]
    nlinarith [mul_le_mul hw₂ hd (by positivity) (by linarith [hγ.1]), h₁.1]
  · exact isShapeLevelMarginAt_sqrt_lineSqrtLeaf hγ hr

end SymplecticGeometry

end
