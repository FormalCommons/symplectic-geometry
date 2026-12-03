/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax.Basic
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.Margin
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.SpecialShape

import Mathlib.Analysis.Calculus.Deriv.Prod
import SymplecticGeometry.Analysis.Calculus.Deriv.Inverse
import SymplecticGeometry.Analysis.Calculus.Deriv.OrderIso
import SymplecticGeometry.Analysis.Convex.Deriv
import SymplecticGeometry.Analysis.SpecialFunctions.Sqrt
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.GraphMargin
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.JoinMargin
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.SpecialMargin

/-!
# The profile from a line to the standard leaf, and its inverse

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
  from the general `ConvexOn.antitoneOn_sub_mul_deriv`), equal to `1` on `(-∞, 3 x / 4]` and to
  `1 / S r` from `3 γ / 8` on.
* The margin (`SymplecticGeometry.isShapeLevelMarginAt_lineSqrtLeaf`): at every `r > 0` the
  leaf `R = ψ r` has the margin `b² / 65` of `SymplecticGeometry.IsShapeLevelMarginAt`.
  This is the margin `min (c - 1) (b²) / (2 c)` of `Q`
  (`SymplecticGeometry.isShapeLevelMarginAt_quadratic`). The line has it on `(0, D³ / 2]`
  (`SymplecticGeometry.isShapeLevelMarginAt_linear` with `θ = 1 / 2`, as `b ≤ D ≤ 2 b`,
  `SymplecticGeometry.lineSqrtLeafSlope_mem_Icc`), which contains
  the radii `r < 2 x` where `Q ≤ L + w₁`, and `S` has `63 / 128`. The joins keep it by
  `SymplecticGeometry.isShapeLevelMarginAt_shapeGraph_smoothedMax_of_imp`, since there
  `w₁ ≤ x / 4`, `w₂ ≤ γ / 16` and all slopes are at most `1`.
* The profile over `R`: `SymplecticGeometry.lineSqrtLeafOverR γ`, written `Θ`, is the inverse
  of `ψ`, which is a strictly increasing bijection of `ℝ`
  (`SymplecticGeometry.strictMono_lineSqrtLeaf`, `SymplecticGeometry.surjective_lineSqrtLeaf`).
  It is smooth (`SymplecticGeometry.contDiff_lineSqrtLeafOverR`, by
  `ContDiff.exists_orderIso_eq_contDiff_symm`), `(R - 1) / D` for `R ≤ 1 + 3 D x / 4` and
  `√(R² - 1) / 8` from `√(1 + 9 γ²) = S (3 γ / 8)` on
  (`SymplecticGeometry.lineSqrtLeafOverR_eq_of_le`,
  `SymplecticGeometry.lineSqrtLeafOverR_eq_of_ge`).
  Dilated by `m > 0`, `m Θ (R / m)` is `(R - m) / D` for `R ≤ m (1 + 3 D x / 4)` and
  `√(R² - m²) / 8` for `R ≥ m √(1 + 9 γ²)`
  (`SymplecticGeometry.mul_lineSqrtLeafOverR_div_of_le`,
  `SymplecticGeometry.mul_lineSqrtLeafOverR_div_of_ge`).
  Its slope is `1 / ψ' (Θ R) ∈ [1 / 8, 1 / D]` and its second derivative
  `-ψ'' (Θ R) / ψ' (Θ R)³ ≤ 0` (`SymplecticGeometry.deriv_lineSqrtLeafOverR_mem_Icc`,
  `SymplecticGeometry.iteratedDeriv_two_lineSqrtLeafOverR`), by
  `ContDiffAt.hasStrictDerivAt_to_local_left_inverse` and
  `ContDiffAt.iteratedDeriv_two_to_local_left_inverse`.
* Its log-slope `e = R Θ' / Θ` over `R > 1`: `e - 1 = (ψ - r ψ') / (r ψ')` at `r = Θ R`
  (`SymplecticGeometry.mul_deriv_lineSqrtLeafOverR_div_sub_one`), so `e > 1`, `e` is antitone,
  and `e - 1 ≤ 1 / (D Θ R)`; it is `1 / (R - 1)` on the line and `1 / (R² - 1)` on the
  standard part.
* The margin over `R` (`SymplecticGeometry.isShapeLevelMarginAt_lineSqrtLeafOverR`): for `R > 1`
  the leaf `r = Θ R` has the margin `b² / 65` of `ψ` at `Θ R`, by
  `SymplecticGeometry.isShapeLevelMarginAt_iff_of_curve` on the curve `R' ↦ (R'², Θ R'²)`.
  Dilated by `m > 0`, `m Θ (R / m)` has the same margin at every `R > m`
  (`SymplecticGeometry.isShapeLevelMarginAt_mul_lineSqrtLeafOverR_div`), by
  `SymplecticGeometry.IsShapeLevelMarginAt.shapeGraphOverR_rescale`.
* The second derivatives, uniformly in `γ`: `ψ'' ≤ C` for an absolute `C`
  (`SymplecticGeometry.exists_iteratedDeriv_two_lineSqrtLeaf_le`), as `ψ''` is `0` on the
  line, `c` on `Q` and at most `64` on `S`, and on each join it exceeds the larger of these
  by at most a multiple of the squared slope gap over the width
  (`SymplecticGeometry.abs_iteratedDeriv_two_smoothedMax_sub_le`), which stays bounded: the gap
  is of order `x` against `w₁` of order `x²`, and of order `γ` against `w₂` of order `γ²`.
  Hence `Θ |Θ''| ≤ C / γ²`
  (`SymplecticGeometry.exists_lineSqrtLeafOverR_mul_abs_iteratedDeriv_two_le`): below the
  standard part `Θ ≤ γ / 2` and `|Θ''| = ψ'' / ψ'³ ≤ C / b³`, and on it
  `Θ |Θ''| = 1 / (4096 Θ²)`.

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

/-- For `γ > 0`, the slope `D = lineSqrtLeafSlope γ` is positive. -/
theorem lineSqrtLeafSlope_pos (hγ : 0 < γ) : 0 < lineSqrtLeafSlope γ := by
  have := lineSqrtLeafQuadSlope_pos hγ
  rw [lineSqrtLeafSlope_def]; positivity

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

/-- For `γ ∈ [0, 1 / 100]`, `D ≤ 11 b / 10`, with `b = lineSqrtLeafQuadSlope γ` and
`D = lineSqrtLeafSlope γ`. -/
theorem lineSqrtLeafSlope_le_mul_lineSqrtLeafQuadSlope (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1 / 100) :
    lineSqrtLeafSlope γ ≤ 11 * lineSqrtLeafQuadSlope γ / 10 := by
  have hb₀ : 0 ≤ lineSqrtLeafQuadSlope γ := by rw [lineSqrtLeafQuadSlope_def]; positivity
  have hb₁ := lineSqrtLeafQuadSlope_le hγ₁
  rw [lineSqrtLeafSlope_def]
  nlinarith [mul_nonneg hb₀ hb₀, mul_le_mul_of_nonneg_left hb₁ (mul_nonneg hb₀ hb₀)]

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

/-! ### Smoothness and convexity -/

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
  have hS : ContDiff ℝ ∞ fun r : ℝ ↦ √(1 + 64 * r ^ 2) := by
    simpa only [add_comm (1 : ℝ)] using contDiff_sqrt_mul_sq_add (a := 64) (by norm_num) one_pos
  refine contDiff_iff_contDiffAt.2 fun r ↦ ?_
  rcases lineSqrtLeaf_eventuallyEq hγ r with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
  · exact (by fun_prop : ContDiff ℝ ∞ fun r ↦ 1 + lineSqrtLeafSlope γ * r).contDiffAt
      |>.congr_of_eventuallyEq h
  · exact ((by fun_prop : ContDiff ℝ ∞ fun r ↦ 1 + lineSqrtLeafSlope γ * r).smoothedMax
      (by fun_prop) _).contDiffAt.congr_of_eventuallyEq h
  · exact ((by fun_prop : ContDiff ℝ ∞ fun r ↦
      1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2).smoothedMax
      hS _).contDiffAt.congr_of_eventuallyEq h
  · exact hS.contDiffAt.congr_of_eventuallyEq h

private theorem iteratedDeriv_two_quadratic_lineSqrtLeaf (γ r : ℝ) :
    iteratedDeriv 2 (fun r ↦ 1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2) r = 65 / 2 := by
  simpa using iteratedDeriv_two_quadratic 1 (lineSqrtLeafQuadSlope γ) (65 / 2) r

/-- For `γ ∈ (0, 1 / 100]`, the second derivative of `lineSqrtLeaf γ` is nonnegative. -/
theorem iteratedDeriv_two_lineSqrtLeaf_nonneg (hγ : γ ∈ Ioc 0 (1 / 100)) (r : ℝ) :
    0 ≤ iteratedDeriv 2 (lineSqrtLeaf γ) r := by
  have hL : ContDiff ℝ 2 fun r ↦ 1 + lineSqrtLeafSlope γ * r := by fun_prop
  have hQ : ContDiff ℝ 2 fun r ↦ 1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2 := by
    fun_prop
  have hS : ContDiff ℝ 2 fun r : ℝ ↦ √(1 + 64 * r ^ 2) := by
    simpa only [add_comm (1 : ℝ)] using contDiff_sqrt_mul_sq_add (a := 64) (by norm_num) one_pos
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

/-- For `γ ∈ (0, 1 / 100]`, the slope of `lineSqrtLeaf γ` is `D` on `(-∞, 3 x / 4]`. -/
theorem deriv_lineSqrtLeaf_of_le (hγ : γ ∈ Ioc 0 (1 / 100))
    (hr : r ≤ 3 * lineSqrtLeafCrossing γ / 4) : deriv (lineSqrtLeaf γ) r = lineSqrtLeafSlope γ := by
  -- Both functions are differentiable at `r` and agree on `(-∞, r]`, so their one-sided
  -- derivatives there, and hence their derivatives, agree; this covers `r = 3 x / 4`.
  have hs : EqOn (lineSqrtLeaf γ) (fun r ↦ 1 + lineSqrtLeafSlope γ * r) (Iic r) := fun s hs ↦
    lineSqrtLeaf_eq_linear_of_le_three_quarters hγ ((mem_Iic.1 hs).trans hr)
  rw [← ((contDiff_lineSqrtLeaf hγ).differentiable (by simp) r).derivWithin
      (uniqueDiffWithinAt_Iic r), derivWithin_congr hs (hs self_mem_Iic),
    ((by fun_prop : Differentiable ℝ fun r ↦ 1 + lineSqrtLeafSlope γ * r) r).derivWithin
      (uniqueDiffWithinAt_Iic r)]
  simp

/-- For `γ ∈ (0, 1 / 100]`, the slope of `lineSqrtLeaf γ` is `64 r / √(1 + 64 r²)` on
`[3 γ / 8, ∞)`. -/
theorem deriv_lineSqrtLeaf_of_ge (hγ : γ ∈ Ioc 0 (1 / 100)) (hr : 3 * γ / 8 ≤ r) :
    deriv (lineSqrtLeaf γ) r = 64 * r / √(1 + 64 * r ^ 2) := by
  -- Both functions are differentiable at `r` and agree on `[r, ∞)`, so their one-sided
  -- derivatives there, and hence their derivatives, agree; this covers `r = 3 γ / 8`.
  have hs : EqOn (lineSqrtLeaf γ) (fun r ↦ √(1 + 64 * r ^ 2)) (Ici r) := fun s hs ↦
    lineSqrtLeaf_eq_sqrt_of_three_eighths_le hγ (hr.trans hs)
  have hS : ContDiff ℝ 1 fun r : ℝ ↦ √(1 + 64 * r ^ 2) := by
    simpa only [add_comm (1 : ℝ)] using contDiff_sqrt_mul_sq_add (a := 64) (by norm_num) one_pos
  rw [← ((contDiff_lineSqrtLeaf hγ).differentiable (by simp) r).derivWithin
      (uniqueDiffWithinAt_Ici r), derivWithin_congr hs (hs self_mem_Ici),
    (hS.differentiable one_ne_zero r).derivWithin (uniqueDiffWithinAt_Ici r)]
  simpa only [add_comm (1 : ℝ)] using deriv_sqrt_mul_sq_add 64 1 r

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
      (by linarith [min_le_right r 0] : min r 0 ≤ 3 * lineSqrtLeafCrossing γ / 4)]
    exact hm (min_le_left r 0)
  · refine (hm (le_max_left r (3 * γ / 8))).trans ?_
    rw [deriv_lineSqrtLeaf_of_ge hγ (le_max_right r (3 * γ / 8))]
    have h8 : √(64 : ℝ) = 8 := by
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num]; exact sqrt_sq (by norm_num)
    have h := deriv_sqrt_mul_sq_add_le (a := 64) (c := 1) (r := max r (3 * γ / 8)) (by norm_num)
      zero_le_one
    rwa [deriv_sqrt_mul_sq_add, add_comm, h8] at h

/-- For `γ ∈ (0, 1 / 100]`, the slope of `lineSqrtLeaf γ` is positive. -/
theorem deriv_lineSqrtLeaf_pos (hγ : γ ∈ Ioc 0 (1 / 100)) (r : ℝ) :
    0 < deriv (lineSqrtLeaf γ) r :=
  (lineSqrtLeafSlope_pos hγ.1).trans_le (deriv_lineSqrtLeaf_mem_Icc hγ r).1

/-! ### The value at `0` of the tangent lines -/

/-- For `γ ∈ (0, 1 / 100]`, `r ↦ ψ r - r ψ' r`, `ψ = lineSqrtLeaf γ`, is antitone on
`[0, ∞)`. -/
theorem antitoneOn_lineSqrtLeaf_sub_mul_deriv (hγ : γ ∈ Ioc 0 (1 / 100)) :
    AntitoneOn (fun r ↦ lineSqrtLeaf γ r - r * deriv (lineSqrtLeaf γ) r) (Ici 0) :=
  ((convexOn_lineSqrtLeaf hγ).subset (subset_univ _) (convex_Ici 0)).antitoneOn_sub_mul_deriv
    subset_rfl fun r _ ↦ (contDiff_lineSqrtLeaf hγ).differentiable (by simp) r

/-- For `γ ∈ (0, 1 / 100]`, `ψ r - r ψ' r = 1` on `(-∞, 3 x / 4]`, `ψ = lineSqrtLeaf γ`. -/
theorem lineSqrtLeaf_sub_mul_deriv_of_le (hγ : γ ∈ Ioc 0 (1 / 100))
    (hr : r ≤ 3 * lineSqrtLeafCrossing γ / 4) :
    lineSqrtLeaf γ r - r * deriv (lineSqrtLeaf γ) r = 1 := by
  rw [lineSqrtLeaf_eq_linear_of_le_three_quarters hγ hr, deriv_lineSqrtLeaf_of_le hγ hr]
  ring

/-- For `γ ∈ (0, 1 / 100]`, `ψ r - r ψ' r = 1 / √(1 + 64 r²)` on `[3 γ / 8, ∞)`,
`ψ = lineSqrtLeaf γ`. -/
theorem lineSqrtLeaf_sub_mul_deriv_of_ge (hγ : γ ∈ Ioc 0 (1 / 100)) (hr : 3 * γ / 8 ≤ r) :
    lineSqrtLeaf γ r - r * deriv (lineSqrtLeaf γ) r = 1 / √(1 + 64 * r ^ 2) := by
  rw [lineSqrtLeaf_eq_sqrt_of_three_eighths_le hγ hr, deriv_lineSqrtLeaf_of_ge hγ hr]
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
    refine IsShapeLevelMarginAt.congr_of_eventuallyEq_shapeGraph ?_ h hr.le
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
    have hS : ContDiff ℝ 2 fun r : ℝ ↦ √(1 + 64 * r ^ 2) := by
      simpa only [add_comm (1 : ℝ)] using contDiff_sqrt_mul_sq_add (a := 64) (by norm_num) one_pos
    refine isShapeLevelMarginAt_shapeGraph_smoothedMax_of_imp hQ hS.contDiffAt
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

/-! ### The profile over `R` -/

/-- For `γ ∈ (0, 1 / 100]`, `lineSqrtLeaf γ` is strictly increasing, its slope being at least
`D > 0`. -/
theorem strictMono_lineSqrtLeaf (hγ : γ ∈ Ioc 0 (1 / 100)) : StrictMono (lineSqrtLeaf γ) :=
  strictMono_of_deriv_pos (deriv_lineSqrtLeaf_pos hγ)

/-- For `γ > 0`, `lineSqrtLeaf γ` tends to `-∞` at `-∞`, where it is the line. -/
theorem tendsto_lineSqrtLeaf_atBot (hγ : 0 < γ) :
    Tendsto (lineSqrtLeaf γ) atBot atBot := by
  have hD₀ := lineSqrtLeafSlope_pos hγ
  refine (tendsto_atBot_add_const_left _ 1 (tendsto_id.const_mul_atBot hD₀)).congr' ?_
  filter_upwards [eventually_le_atBot (lineSqrtLeafCrossing γ / 2)] with r hr
  exact (lineSqrtLeaf_eq_linear hr).symm

/-- For `γ ∈ (0, 1 / 100]`, `lineSqrtLeaf γ` tends to `∞` at `∞`, where it is
`√(1 + 64 r²)`. -/
theorem tendsto_lineSqrtLeaf_atTop (hγ : γ ∈ Ioc 0 (1 / 100)) :
    Tendsto (lineSqrtLeaf γ) atTop atTop :=
  Real.tendsto_atTop_of_eq_sqrt_mul_sq_add (a := 64) (c := 1) (by norm_num) fun _ hr ↦ by
    rw [lineSqrtLeaf_eq_sqrt_of_three_eighths_le hγ hr, add_comm]

/-- For `γ ∈ (0, 1 / 100]`, `lineSqrtLeaf γ` is onto `ℝ`. -/
theorem surjective_lineSqrtLeaf (hγ : γ ∈ Ioc 0 (1 / 100)) : Function.Surjective (lineSqrtLeaf γ) :=
  (contDiff_lineSqrtLeaf hγ).continuous.surjective (tendsto_lineSqrtLeaf_atTop hγ)
    (tendsto_lineSqrtLeaf_atBot hγ.1)

/-- The profile over `R` of `lineSqrtLeaf γ`: its inverse `Θ`, so that the leaf `R = ψ r`,
`ψ = lineSqrtLeaf γ`, is the graph `r = Θ R`. For `γ ∈ (0, 1 / 100]`, `ψ` is a bijection of `ℝ`
(`SymplecticGeometry.lineSqrtLeaf_lineSqrtLeafOverR`,
`SymplecticGeometry.lineSqrtLeafOverR_lineSqrtLeaf`). -/
def lineSqrtLeafOverR (γ : ℝ) : ℝ → ℝ := Function.invFun (lineSqrtLeaf γ)

theorem lineSqrtLeafOverR_def (γ : ℝ) :
    lineSqrtLeafOverR γ = Function.invFun (lineSqrtLeaf γ) := (rfl)

/-- For `γ ∈ (0, 1 / 100]`, `lineSqrtLeafOverR γ` is a right inverse of `lineSqrtLeaf γ`. -/
theorem lineSqrtLeaf_lineSqrtLeafOverR (hγ : γ ∈ Ioc 0 (1 / 100)) (R : ℝ) :
    lineSqrtLeaf γ (lineSqrtLeafOverR γ R) = R := by
  rw [lineSqrtLeafOverR_def]
  exact Function.rightInverse_invFun (surjective_lineSqrtLeaf hγ) R

/-- For `γ ∈ (0, 1 / 100]`, `lineSqrtLeafOverR γ` is a left inverse of `lineSqrtLeaf γ`. -/
theorem lineSqrtLeafOverR_lineSqrtLeaf (hγ : γ ∈ Ioc 0 (1 / 100)) (r : ℝ) :
    lineSqrtLeafOverR γ (lineSqrtLeaf γ r) = r := by
  rw [lineSqrtLeafOverR_def]
  exact Function.leftInverse_invFun (strictMono_lineSqrtLeaf hγ).injective r

/-- For `γ ∈ (0, 1 / 100]`, `lineSqrtLeafOverR γ` is strictly increasing. -/
theorem strictMono_lineSqrtLeafOverR (hγ : γ ∈ Ioc 0 (1 / 100)) :
    StrictMono (lineSqrtLeafOverR γ) := fun a b hab ↦ by
  rwa [← (strictMono_lineSqrtLeaf hγ).lt_iff_lt, lineSqrtLeaf_lineSqrtLeafOverR hγ,
    lineSqrtLeaf_lineSqrtLeafOverR hγ]

/-- For `γ ∈ (0, 1 / 100]`, `lineSqrtLeafOverR γ R = r` if and only if `lineSqrtLeaf γ r = R`. -/
theorem lineSqrtLeafOverR_eq_iff (hγ : γ ∈ Ioc 0 (1 / 100)) {R r : ℝ} :
    lineSqrtLeafOverR γ R = r ↔ lineSqrtLeaf γ r = R :=
  ⟨fun h ↦ h ▸ lineSqrtLeaf_lineSqrtLeafOverR hγ R,
    fun h ↦ h ▸ lineSqrtLeafOverR_lineSqrtLeaf hγ r⟩

/-- For `γ ∈ (0, 1 / 100]`, `lineSqrtLeafOverR γ R ≤ r` if and only if `R ≤ lineSqrtLeaf γ r`. -/
theorem lineSqrtLeafOverR_le_iff (hγ : γ ∈ Ioc 0 (1 / 100)) {R r : ℝ} :
    lineSqrtLeafOverR γ R ≤ r ↔ R ≤ lineSqrtLeaf γ r := by
  rw [← (strictMono_lineSqrtLeaf hγ).le_iff_le, lineSqrtLeaf_lineSqrtLeafOverR hγ]

/-- For `γ ∈ (0, 1 / 100]`, `r ≤ lineSqrtLeafOverR γ R` if and only if `lineSqrtLeaf γ r ≤ R`. -/
theorem le_lineSqrtLeafOverR_iff (hγ : γ ∈ Ioc 0 (1 / 100)) {R r : ℝ} :
    r ≤ lineSqrtLeafOverR γ R ↔ lineSqrtLeaf γ r ≤ R := by
  rw [← (strictMono_lineSqrtLeaf hγ).le_iff_le, lineSqrtLeaf_lineSqrtLeafOverR hγ]

/-- For `γ ∈ (0, 1 / 100]`, `lineSqrtLeafOverR γ` is smooth: it is the inverse of the order
isomorphism `lineSqrtLeaf γ`, whose slope is positive. -/
theorem contDiff_lineSqrtLeafOverR (hγ : γ ∈ Ioc 0 (1 / 100)) :
    ContDiff ℝ ∞ (lineSqrtLeafOverR γ) := by
  obtain ⟨e, he, hs⟩ := (contDiff_lineSqrtLeaf hγ).exists_orderIso_eq_contDiff_symm (by simp)
    (deriv_lineSqrtLeaf_pos hγ) (tendsto_lineSqrtLeaf_atBot hγ.1)
    (tendsto_lineSqrtLeaf_atTop hγ)
  convert hs using 1
  funext R
  apply (strictMono_lineSqrtLeaf hγ).injective
  rw [lineSqrtLeaf_lineSqrtLeafOverR hγ, ← he, e.apply_symm_apply]

/-- For `γ ∈ (0, 1 / 100]`, `lineSqrtLeafOverR γ 1 = 0`, as `lineSqrtLeaf γ 0 = 1`. -/
theorem lineSqrtLeafOverR_one (hγ : γ ∈ Ioc 0 (1 / 100)) : lineSqrtLeafOverR γ 1 = 0 := by
  have h : lineSqrtLeaf γ 0 = 1 := by
    rw [lineSqrtLeaf_eq_linear (by linarith [lineSqrtLeafCrossing_pos hγ.1])]; ring
  rw [← h, lineSqrtLeafOverR_lineSqrtLeaf hγ]

/-- For `γ ∈ (0, 1 / 100]` and `R > 1`, `lineSqrtLeafOverR γ R > 0`. -/
theorem lineSqrtLeafOverR_pos (hγ : γ ∈ Ioc 0 (1 / 100)) {R : ℝ} (hR : 1 < R) :
    0 < lineSqrtLeafOverR γ R :=
  lineSqrtLeafOverR_one hγ ▸ strictMono_lineSqrtLeafOverR hγ hR

/-- For `γ ∈ (0, 1 / 100]`, `lineSqrtLeafOverR γ R = (R - 1) / D` on the line, for
`R ≤ 1 + 3 D x / 4`, `D = lineSqrtLeafSlope γ`, `x = lineSqrtLeafCrossing γ`. -/
theorem lineSqrtLeafOverR_eq_of_le (hγ : γ ∈ Ioc 0 (1 / 100)) {R : ℝ}
    (hR : R ≤ 1 + 3 * lineSqrtLeafSlope γ * lineSqrtLeafCrossing γ / 4) :
    lineSqrtLeafOverR γ R = (R - 1) / lineSqrtLeafSlope γ := by
  have hD₀ := lineSqrtLeafSlope_pos hγ.1
  have hr : (R - 1) / lineSqrtLeafSlope γ ≤ 3 * lineSqrtLeafCrossing γ / 4 := by
    rw [div_le_iff₀ hD₀]; linarith
  have h : lineSqrtLeaf γ ((R - 1) / lineSqrtLeafSlope γ) = R := by
    rw [lineSqrtLeaf_eq_linear_of_le_three_quarters hγ hr]; field_simp; ring
  exact (lineSqrtLeafOverR_eq_iff hγ).2 h

/-- For `γ ∈ (0, 1 / 100]`, `ψ = lineSqrtLeaf γ` lies above its line near `0`:
`1 + D r ≤ ψ r` for every `r`, `D = lineSqrtLeafSlope γ`. -/
theorem one_add_mul_le_lineSqrtLeaf (hγ : γ ∈ Ioc 0 (1 / 100)) (r : ℝ) :
    1 + lineSqrtLeafSlope γ * r ≤ lineSqrtLeaf γ r := by
  have hx := lineSqrtLeafCrossing_pos hγ.1
  rcases le_total r 0 with hr | hr
  · rw [lineSqrtLeaf_eq_linear (by linarith)]
  -- `ψ r - D r` is monotone, as `ψ' ≥ D`, and is `1` at `0`.
  have hψ := (contDiff_lineSqrtLeaf hγ).differentiable (by simp)
  have hmono : Monotone fun r ↦ lineSqrtLeaf γ r - lineSqrtLeafSlope γ * r :=
    monotone_of_deriv_nonneg (hψ.sub (by fun_prop)) fun r ↦ by
      rw [((hψ r).hasDerivAt.fun_sub ((hasDerivAt_id' r).const_mul _)).deriv, mul_one,
        sub_nonneg]
      exact (deriv_lineSqrtLeaf_mem_Icc hγ r).1
  have h : lineSqrtLeaf γ 0 - lineSqrtLeafSlope γ * 0 ≤
      lineSqrtLeaf γ r - lineSqrtLeafSlope γ * r := hmono hr
  rw [lineSqrtLeaf_eq_linear (by linarith : (0 : ℝ) ≤ lineSqrtLeafCrossing γ / 2)] at h
  linarith

/-- For `γ ∈ (0, 1 / 100]`, `lineSqrtLeafOverR γ` lies below its line near `1`:
`lineSqrtLeafOverR γ R ≤ (R - 1) / D` for every `R`, `D = lineSqrtLeafSlope γ`. -/
theorem lineSqrtLeafOverR_le_sub_one_div (hγ : γ ∈ Ioc 0 (1 / 100)) (R : ℝ) :
    lineSqrtLeafOverR γ R ≤ (R - 1) / lineSqrtLeafSlope γ := by
  have hD₀ := lineSqrtLeafSlope_pos hγ.1
  refine (lineSqrtLeafOverR_le_iff hγ).2 ((one_add_mul_le_lineSqrtLeaf hγ _).trans' ?_)
  rw [mul_div_cancel₀ _ hD₀.ne']
  linarith

/-- For `γ ∈ (0, 1 / 100]`, `lineSqrtLeafOverR γ R = √(R² - 1) / 8` on the standard part, for
`R ≥ √(1 + 9 γ²)`, the value of `√(1 + 64 r²)` at `r = 3 γ / 8`. -/
theorem lineSqrtLeafOverR_eq_of_ge (hγ : γ ∈ Ioc 0 (1 / 100)) {R : ℝ}
    (hR : √(1 + 9 * γ ^ 2) ≤ R) : lineSqrtLeafOverR γ R = √(R ^ 2 - 1) / 8 := by
  have h1 : 1 ≤ √(1 + 9 * γ ^ 2) := one_le_sqrt.2 (by nlinarith)
  have hR2 : 1 + 9 * γ ^ 2 ≤ R ^ 2 := by
    nlinarith [sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + 9 * γ ^ 2)]
  have hs := sq_sqrt (by nlinarith : (0 : ℝ) ≤ R ^ 2 - 1)
  have hr : 3 * γ / 8 ≤ √(R ^ 2 - 1) / 8 := by
    rw [le_div_iff₀ (by norm_num)]
    exact Real.le_sqrt_of_sq_le (by nlinarith [hγ.1])
  have h : lineSqrtLeaf γ (√(R ^ 2 - 1) / 8) = R := by
    rw [lineSqrtLeaf_eq_sqrt_of_three_eighths_le hγ hr, div_pow, hs]
    rw [show 1 + 64 * ((R ^ 2 - 1) / 8 ^ 2) = R ^ 2 by ring, sqrt_sq (by linarith)]
  exact (lineSqrtLeafOverR_eq_iff hγ).2 h

/-- For `γ ∈ (0, 1 / 100]` and `m > 0`, the profile `lineSqrtLeafOverR γ` dilated by `m` is the
line `R = m + D r` for `R ≤ m (1 + 3 D x / 4)`, with `D = lineSqrtLeafSlope γ` and
`x = lineSqrtLeafCrossing γ`. -/
theorem mul_lineSqrtLeafOverR_div_of_le (hγ : γ ∈ Ioc 0 (1 / 100)) {m R : ℝ} (hm : 0 < m)
    (hR : R ≤ m * (1 + 3 * lineSqrtLeafSlope γ * lineSqrtLeafCrossing γ / 4)) :
    m * lineSqrtLeafOverR γ (R / m) = (R - m) / lineSqrtLeafSlope γ := by
  rw [lineSqrtLeafOverR_eq_of_le hγ (by rw [div_le_iff₀ hm]; linarith)]
  have := lineSqrtLeafSlope_pos hγ.1
  field_simp

/-- For `γ ∈ (0, 1 / 100]` and `m > 0`, the profile `lineSqrtLeafOverR γ` dilated by `m` is the
standard leaf `√(R² - m²) / 8` for `R ≥ m √(1 + 9 γ²)`. -/
theorem mul_lineSqrtLeafOverR_div_of_ge (hγ : γ ∈ Ioc 0 (1 / 100)) {m R : ℝ} (hm : 0 < m)
    (hR : m * √(1 + 9 * γ ^ 2) ≤ R) :
    m * lineSqrtLeafOverR γ (R / m) = √(R ^ 2 - m ^ 2) / 8 := by
  rw [lineSqrtLeafOverR_eq_of_ge hγ (by rw [le_div_iff₀ hm]; linarith),
    show (R / m) ^ 2 - 1 = (R ^ 2 - m ^ 2) / m ^ 2 by field_simp,
    sqrt_div' _ (sq_nonneg m), sqrt_sq hm.le]
  field_simp

/-- For `γ ∈ (0, 1 / 100]`, the slope of `Θ = lineSqrtLeafOverR γ` at `R` is `1 / ψ' (Θ R)`,
`ψ = lineSqrtLeaf γ`. -/
theorem hasDerivAt_lineSqrtLeafOverR (hγ : γ ∈ Ioc 0 (1 / 100)) (R : ℝ) :
    HasDerivAt (lineSqrtLeafOverR γ) (deriv (lineSqrtLeaf γ) (lineSqrtLeafOverR γ R))⁻¹ R := by
  have h := ((contDiff_lineSqrtLeaf hγ).contDiffAt (x := lineSqrtLeafOverR γ R)
    ).hasStrictDerivAt_to_local_left_inverse (by simp) (deriv_lineSqrtLeaf_pos hγ _).ne'
    (Eventually.of_forall (lineSqrtLeafOverR_lineSqrtLeaf hγ))
  rw [lineSqrtLeaf_lineSqrtLeafOverR hγ] at h
  exact h.hasDerivAt

/-- For `γ ∈ (0, 1 / 100]`, the slope of `Θ = lineSqrtLeafOverR γ` at `R` is `1 / ψ' (Θ R)`,
`ψ = lineSqrtLeaf γ`. -/
theorem deriv_lineSqrtLeafOverR (hγ : γ ∈ Ioc 0 (1 / 100)) (R : ℝ) :
    deriv (lineSqrtLeafOverR γ) R = (deriv (lineSqrtLeaf γ) (lineSqrtLeafOverR γ R))⁻¹ :=
  (hasDerivAt_lineSqrtLeafOverR hγ R).deriv

/-- For `γ ∈ (0, 1 / 100]`, the slope of `lineSqrtLeafOverR γ` lies in `[1 / 8, 1 / D]`,
`D = lineSqrtLeafSlope γ`. -/
theorem deriv_lineSqrtLeafOverR_mem_Icc (hγ : γ ∈ Ioc 0 (1 / 100)) (R : ℝ) :
    deriv (lineSqrtLeafOverR γ) R ∈ Icc (1 / 8) (1 / lineSqrtLeafSlope γ) := by
  have h := deriv_lineSqrtLeaf_mem_Icc hγ (lineSqrtLeafOverR γ R)
  rw [deriv_lineSqrtLeafOverR hγ, one_div, one_div]
  exact ⟨inv_anti₀ (deriv_lineSqrtLeaf_pos hγ _) h.2, inv_anti₀ (lineSqrtLeafSlope_pos hγ.1) h.1⟩

/-- For `γ ∈ (0, 1 / 100]`, the second derivative of `Θ = lineSqrtLeafOverR γ` at `R` is
`-ψ'' (Θ R) / ψ' (Θ R) ³`, `ψ = lineSqrtLeaf γ`. -/
theorem iteratedDeriv_two_lineSqrtLeafOverR (hγ : γ ∈ Ioc 0 (1 / 100)) (R : ℝ) :
    iteratedDeriv 2 (lineSqrtLeafOverR γ) R =
      -iteratedDeriv 2 (lineSqrtLeaf γ) (lineSqrtLeafOverR γ R) /
        deriv (lineSqrtLeaf γ) (lineSqrtLeafOverR γ R) ^ 3 := by
  have h := ((contDiff_infty.1 (contDiff_lineSqrtLeaf hγ) 2).contDiffAt (x := lineSqrtLeafOverR γ R)
    ).iteratedDeriv_two_to_local_left_inverse (deriv_lineSqrtLeaf_pos hγ _).ne'
    (Eventually.of_forall (lineSqrtLeafOverR_lineSqrtLeaf hγ))
  rwa [lineSqrtLeaf_lineSqrtLeafOverR hγ] at h

/-- For `γ ∈ (0, 1 / 100]`, the second derivative of `lineSqrtLeafOverR γ` is nonpositive. -/
theorem iteratedDeriv_two_lineSqrtLeafOverR_nonpos (hγ : γ ∈ Ioc 0 (1 / 100)) (R : ℝ) :
    iteratedDeriv 2 (lineSqrtLeafOverR γ) R ≤ 0 := by
  have h := deriv_lineSqrtLeaf_pos hγ (lineSqrtLeafOverR γ R)
  rw [iteratedDeriv_two_lineSqrtLeafOverR hγ, neg_div]
  exact neg_nonpos.2 (div_nonneg (iteratedDeriv_two_lineSqrtLeaf_nonneg hγ _) (by positivity))

/-- For `γ ∈ (0, 1 / 100]`, `lineSqrtLeafOverR γ` is concave. -/
theorem concaveOn_lineSqrtLeafOverR (hγ : γ ∈ Ioc 0 (1 / 100)) :
    ConcaveOn ℝ univ (lineSqrtLeafOverR γ) := by
  have hs := contDiff_lineSqrtLeafOverR hγ
  exact concaveOn_univ_of_deriv2_nonpos (hs.differentiable (by simp))
    (by simpa using hs.differentiable_iteratedDeriv 1 (by simp)) fun R ↦ by
      simpa [iteratedDeriv_eq_iterate] using iteratedDeriv_two_lineSqrtLeafOverR_nonpos hγ R

/-! ### The log-slope over `R` -/

/-- For `γ ∈ (0, 1 / 100]`, `ψ r - r ψ' r > 0`, `ψ = lineSqrtLeaf γ`: it is `1` for `r ≤ 0`, and
on `[0, ∞)` it is antitone and `1 / √(1 + 64 r²)` from `3 γ / 8` on. -/
theorem lineSqrtLeaf_sub_mul_deriv_pos (hγ : γ ∈ Ioc 0 (1 / 100)) (r : ℝ) :
    0 < lineSqrtLeaf γ r - r * deriv (lineSqrtLeaf γ) r := by
  rcases le_total r 0 with hr | hr
  · rw [lineSqrtLeaf_sub_mul_deriv_of_le hγ (by linarith [lineSqrtLeafCrossing_pos hγ.1])]
    exact one_pos
  have hm : 3 * γ / 8 ≤ max r (3 * γ / 8) := le_max_right _ _
  have h := antitoneOn_lineSqrtLeaf_sub_mul_deriv hγ (mem_Ici.2 hr)
    (mem_Ici.2 (hr.trans (le_max_left r (3 * γ / 8)))) (le_max_left r (3 * γ / 8))
  dsimp only at h
  rw [lineSqrtLeaf_sub_mul_deriv_of_ge hγ hm] at h
  exact (by positivity : (0 : ℝ) < 1 / √(1 + 64 * max r (3 * γ / 8) ^ 2)).trans_le h

/-- For `γ ∈ (0, 1 / 100]` and `R > 1`, the log-slope `e = R Θ' R / Θ R` of
`Θ = lineSqrtLeafOverR γ` satisfies `e - 1 = (ψ r - r ψ' r) / (r ψ' r)` at `r = Θ R`,
`ψ = lineSqrtLeaf γ`. -/
theorem mul_deriv_lineSqrtLeafOverR_div_sub_one (hγ : γ ∈ Ioc 0 (1 / 100)) {R : ℝ}
    (hR : 1 < R) :
    R * deriv (lineSqrtLeafOverR γ) R / lineSqrtLeafOverR γ R - 1 =
      (lineSqrtLeaf γ (lineSqrtLeafOverR γ R) -
          lineSqrtLeafOverR γ R * deriv (lineSqrtLeaf γ) (lineSqrtLeafOverR γ R)) /
        (lineSqrtLeafOverR γ R * deriv (lineSqrtLeaf γ) (lineSqrtLeafOverR γ R)) := by
  have hr := lineSqrtLeafOverR_pos hγ hR
  have hd := deriv_lineSqrtLeaf_pos hγ (lineSqrtLeafOverR γ R)
  rw [deriv_lineSqrtLeafOverR hγ, lineSqrtLeaf_lineSqrtLeafOverR hγ]
  field_simp

/-- For `γ ∈ (0, 1 / 100]` and `R > 1`, the log-slope `e = R Θ' R / Θ R` of
`Θ = lineSqrtLeafOverR γ` is larger than `1`. -/
theorem one_lt_mul_deriv_lineSqrtLeafOverR_div (hγ : γ ∈ Ioc 0 (1 / 100)) {R : ℝ}
    (hR : 1 < R) :
    1 < R * deriv (lineSqrtLeafOverR γ) R / lineSqrtLeafOverR γ R := by
  have hr := lineSqrtLeafOverR_pos hγ hR
  have hd := deriv_lineSqrtLeaf_pos hγ (lineSqrtLeafOverR γ R)
  have h := mul_deriv_lineSqrtLeafOverR_div_sub_one hγ hR
  have := lineSqrtLeaf_sub_mul_deriv_pos hγ (lineSqrtLeafOverR γ R)
  have : 0 < R * deriv (lineSqrtLeafOverR γ) R / lineSqrtLeafOverR γ R - 1 := by
    rw [h]; positivity
  linarith

/-- For `γ ∈ (0, 1 / 100]` and `R > 1`, the log-slope `e = R Θ' R / Θ R` of
`Θ = lineSqrtLeafOverR γ` satisfies `e - 1 ≤ 1 / (D Θ R)`, `D = lineSqrtLeafSlope γ`. -/
theorem mul_deriv_lineSqrtLeafOverR_div_sub_one_le (hγ : γ ∈ Ioc 0 (1 / 100)) {R : ℝ}
    (hR : 1 < R) :
    R * deriv (lineSqrtLeafOverR γ) R / lineSqrtLeafOverR γ R - 1 ≤
      1 / (lineSqrtLeafSlope γ * lineSqrtLeafOverR γ R) := by
  have hD := (deriv_lineSqrtLeaf_mem_Icc hγ (lineSqrtLeafOverR γ R)).1
  have hD₀ := lineSqrtLeafSlope_pos hγ.1
  have hr := lineSqrtLeafOverR_pos hγ hR
  -- `ψ r - r ψ' r ≤ 1`, its value at `0`.
  have h₁ := antitoneOn_lineSqrtLeaf_sub_mul_deriv hγ (mem_Ici.2 le_rfl) (mem_Ici.2 hr.le) hr.le
  dsimp only at h₁
  rw [lineSqrtLeaf_sub_mul_deriv_of_le (r := 0) hγ
    (by linarith [lineSqrtLeafCrossing_pos hγ.1])] at h₁
  rw [mul_deriv_lineSqrtLeafOverR_div_sub_one hγ hR]
  exact div_le_div₀ zero_le_one h₁ (by positivity) (by rw [mul_comm]; gcongr)

/-- For `γ ∈ (0, 1 / 100]`, the log-slope `R Θ' R / Θ R` of `Θ = lineSqrtLeafOverR γ` is
antitone on `(1, ∞)`. -/
theorem antitoneOn_mul_deriv_lineSqrtLeafOverR_div (hγ : γ ∈ Ioc 0 (1 / 100)) :
    AntitoneOn (fun R ↦ R * deriv (lineSqrtLeafOverR γ) R / lineSqrtLeafOverR γ R) (Ioi 1) := by
  intro a (ha : 1 < a) b (hb : 1 < b) hab
  have hra := lineSqrtLeafOverR_pos hγ ha
  have hrab : lineSqrtLeafOverR γ a ≤ lineSqrtLeafOverR γ b :=
    (le_lineSqrtLeafOverR_iff hγ).2 ((lineSqrtLeaf_lineSqrtLeafOverR hγ a).trans_le hab)
  have hrb := hra.trans_le hrab
  have hda := deriv_lineSqrtLeaf_pos hγ (lineSqrtLeafOverR γ a)
  have hab' := monotone_deriv_lineSqrtLeaf hγ hrab
  have h := antitoneOn_lineSqrtLeaf_sub_mul_deriv hγ (mem_Ici.2 hra.le)
    (mem_Ici.2 (hra.le.trans hrab)) hrab
  dsimp only at h
  have hb₀ := lineSqrtLeaf_sub_mul_deriv_pos hγ (lineSqrtLeafOverR γ b)
  have := mul_deriv_lineSqrtLeafOverR_div_sub_one hγ ha
  have := mul_deriv_lineSqrtLeafOverR_div_sub_one hγ hb
  have : (lineSqrtLeaf γ (lineSqrtLeafOverR γ b) -
          lineSqrtLeafOverR γ b * deriv (lineSqrtLeaf γ) (lineSqrtLeafOverR γ b)) /
        (lineSqrtLeafOverR γ b * deriv (lineSqrtLeaf γ) (lineSqrtLeafOverR γ b)) ≤
      (lineSqrtLeaf γ (lineSqrtLeafOverR γ a) -
          lineSqrtLeafOverR γ a * deriv (lineSqrtLeaf γ) (lineSqrtLeafOverR γ a)) /
        (lineSqrtLeafOverR γ a * deriv (lineSqrtLeaf γ) (lineSqrtLeafOverR γ a)) :=
    div_le_div₀ (by linarith) h (by positivity) (by gcongr)
  dsimp only
  linarith

/-- For `γ ∈ (0, 1 / 100]`, the log-slope `e = R Θ' R / Θ R` of `Θ = lineSqrtLeafOverR γ`
satisfies `e - 1 = 1 / (R - 1)` on the line, for `1 < R ≤ 1 + 3 D x / 4`. -/
theorem mul_deriv_lineSqrtLeafOverR_div_sub_one_of_le (hγ : γ ∈ Ioc 0 (1 / 100)) {R : ℝ}
    (hR : 1 < R) (hRx : R ≤ 1 + 3 * lineSqrtLeafSlope γ * lineSqrtLeafCrossing γ / 4) :
    R * deriv (lineSqrtLeafOverR γ) R / lineSqrtLeafOverR γ R - 1 = 1 / (R - 1) := by
  have hD₀ := lineSqrtLeafSlope_pos hγ.1
  have hr : lineSqrtLeafOverR γ R ≤ 3 * lineSqrtLeafCrossing γ / 4 := by
    rw [lineSqrtLeafOverR_eq_of_le hγ hRx, div_le_iff₀ hD₀]; linarith
  rw [deriv_lineSqrtLeafOverR hγ, deriv_lineSqrtLeaf_of_le hγ hr, lineSqrtLeafOverR_eq_of_le hγ hRx]
  have : R - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- For `γ ∈ (0, 1 / 100]`, the log-slope `e = R Θ' R / Θ R` of `Θ = lineSqrtLeafOverR γ`
satisfies `e - 1 = 1 / (R² - 1)` on the standard part, for `R ≥ √(1 + 9 γ²)`. -/
theorem mul_deriv_lineSqrtLeafOverR_div_sub_one_of_ge (hγ : γ ∈ Ioc 0 (1 / 100)) {R : ℝ}
    (hR : √(1 + 9 * γ ^ 2) ≤ R) :
    R * deriv (lineSqrtLeafOverR γ) R / lineSqrtLeafOverR γ R - 1 = 1 / (R ^ 2 - 1) := by
  have h1 : 1 < √(1 + 9 * γ ^ 2) := by rw [Real.lt_sqrt zero_le_one]; nlinarith [hγ.1]
  have hR1 : 1 < R := h1.trans_le hR
  have hsub := mul_deriv_lineSqrtLeafOverR_div_sub_one hγ hR1
  have hge : 3 * γ / 8 ≤ lineSqrtLeafOverR γ R := by
    rw [le_lineSqrtLeafOverR_iff hγ, lineSqrtLeaf_eq_sqrt_of_three_eighths_le hγ le_rfl]
    convert hR using 3; ring
  rw [hsub, lineSqrtLeaf_sub_mul_deriv_of_ge hγ hge, deriv_lineSqrtLeaf_of_ge hγ hge,
    lineSqrtLeafOverR_eq_of_ge hγ hR]
  have hs := sq_sqrt (by nlinarith : (0 : ℝ) ≤ R ^ 2 - 1)
  have hpos : 0 < R ^ 2 - 1 := by nlinarith
  have hq : 1 + 64 * (√(R ^ 2 - 1) / 8) ^ 2 = R ^ 2 := by rw [div_pow, hs]; ring
  rw [hq, sqrt_sq (by linarith)]
  have : 0 < √(R ^ 2 - 1) := sqrt_pos.2 hpos
  field_simp
  rw [hs]
  ring

/-! ### The margin over `R` -/

/-- **The margin of `lineSqrtLeafOverR`.** For `γ ∈ (0, 1 / 100]` and `R > 1`, the leaf
`r = lineSqrtLeafOverR γ R` has the margin `b ² / 65`, `b = lineSqrtLeafQuadSlope γ`, at the
point over `R`: the margin of `lineSqrtLeaf γ` at `lineSqrtLeafOverR γ R`, both leaves being the
curve `R' ↦ (R' ², Θ R' ²)`. -/
theorem isShapeLevelMarginAt_lineSqrtLeafOverR (hγ : γ ∈ Ioc 0 (1 / 100)) {R : ℝ}
    (hR : 1 < R) :
    IsShapeLevelMarginAt (lineSqrtLeafQuadSlope γ ^ 2 / 65)
      (shapeGraphOverR (lineSqrtLeafOverR γ)) (R ^ 2, lineSqrtLeafOverR γ R ^ 2) := by
  have hR₀ : 0 < R := one_pos.trans hR
  have hr := lineSqrtLeafOverR_pos hγ hR
  have hψ := contDiff_infty.1 (contDiff_lineSqrtLeaf hγ) 2
  have hΘ := contDiff_infty.1 (contDiff_lineSqrtLeafOverR hγ) 2
  have h := isShapeLevelMarginAt_lineSqrtLeaf hγ hr
  rw [lineSqrtLeaf_lineSqrtLeafOverR hγ] at h
  have hd : deriv (fun R' ↦ (R' ^ 2, lineSqrtLeafOverR γ R' ^ 2)) R =
      (↑2 * R ^ (2 - 1), ↑2 * lineSqrtLeafOverR γ R ^ (2 - 1) * deriv (lineSqrtLeafOverR γ) R) :=
    ((hasDerivAt_pow 2 R).prodMk ((hΘ.differentiable (by simp) R).hasDerivAt.pow 2)).deriv
  have hlev : ∀ᶠ R' in 𝓝[≥] R, 1 < R' :=
    nhdsWithin_le_nhds (Ioi_mem_nhds hR)
  refine (isShapeLevelMarginAt_iff_of_curve (H := shapeGraph (lineSqrtLeaf γ))
    (γ := fun R' ↦ (R' ^ 2, lineSqrtLeafOverR γ R' ^ 2)) (x := R)
    ((contDiffAt_id.pow 2).prodMk (hΘ.contDiffAt.pow 2)) ?_
    (contDiffAt_shapeGraph hψ.contDiffAt (by positivity) (by positivity))
    (contDiffAt_shapeGraphOverR hΘ.contDiffAt (by positivity) (by positivity)) ?_ ?_ ?_ ?_).1 h
  · rw [hd]
    intro h0
    have := congrArg Prod.fst h0
    norm_num at this
    linarith
  · rw [fderiv_shapeGraph_apply (hψ.differentiable (by simp) _) (by positivity) (by positivity),
      sqrt_sq hr.le]
    simp only [neg_zero, zero_div, zero_add, one_mul]
    exact div_pos (deriv_lineSqrtLeaf_pos hγ _) (by positivity)
  · rw [fderiv_shapeGraphOverR_apply (hΘ.differentiable (by simp) _) (by positivity)
      (by positivity)]
    simp only [neg_zero, zero_mul, zero_div, zero_add]
    positivity
  · filter_upwards [hlev] with R' hR'
    simp only [shapeGraph_def, sqrt_sq (lineSqrtLeafOverR_pos hγ hR').le, sqrt_sq hr.le,
      sqrt_sq (one_pos.trans hR').le, sqrt_sq hR₀.le, lineSqrtLeaf_lineSqrtLeafOverR hγ, sub_self]
  · filter_upwards [hlev] with R' hR'
    rw [shapeGraphOverR_sq_sq (one_pos.trans hR').le (lineSqrtLeafOverR_pos hγ hR').le,
      shapeGraphOverR_sq_sq hR₀.le hr.le]

/-- **The margin of the dilated profile.** For `γ ∈ (0, 1 / 100]`, `m > 0` and `R > m`, the leaf
`r = m Θ (R / m)` of the profile `Θ = lineSqrtLeafOverR γ` dilated by `m` has the margin
`b² / 65`, `b = lineSqrtLeafQuadSlope γ`, at the point over `R`. -/
theorem isShapeLevelMarginAt_mul_lineSqrtLeafOverR_div (hγ : γ ∈ Ioc 0 (1 / 100)) {m R : ℝ}
    (hm : 0 < m) (hR : m < R) :
    IsShapeLevelMarginAt (lineSqrtLeafQuadSlope γ ^ 2 / 65)
      (shapeGraphOverR fun R' ↦ m * lineSqrtLeafOverR γ (R' / m))
      (R ^ 2, (m * lineSqrtLeafOverR γ (R / m)) ^ 2) := by
  have hRm : 1 < R / m := by rwa [one_lt_div hm]
  have h := (isShapeLevelMarginAt_lineSqrtLeafOverR hγ hRm).shapeGraphOverR_rescale hm
    ((contDiff_lineSqrtLeafOverR hγ).contDiffAt.of_le (by simp)) (by positivity)
    (lineSqrtLeafOverR_pos hγ hRm)
  rwa [mul_div_cancel₀ R hm.ne'] at h

/-! ### Bounds on the second derivatives -/

/-- The second derivative of the standard piece `√(1 + 64 r²)` is `64 / √(1 + 64 r²)³`. -/
private theorem iteratedDeriv_two_sqrt_lineSqrtLeaf (r : ℝ) :
    iteratedDeriv 2 (fun r : ℝ ↦ √(1 + 64 * r ^ 2)) r = 64 / √(1 + 64 * r ^ 2) ^ 3 := by
  simpa only [add_comm (1 : ℝ), mul_one] using
    iteratedDeriv_two_sqrt_mul_sq_add (a := 64) (c := 1) (r := r) (by positivity)

/-- On `(x / 4, ∞)`, the second derivative of the first join of `lineSqrtLeaf γ` is at most
`c + 585 |C₀|`, `c = 65 / 2`, where `C₀ / δ` bounds the curvature of `smoothedAbs δ`. -/
private theorem iteratedDeriv_two_smoothedMax_linear_quadratic_le (hγ : 0 < γ) {C₀ : ℝ}
    (hC₀ : ∀ δ > 0, ∀ t, iteratedDeriv 2 (smoothedAbs δ) t ≤ C₀ / δ)
    (hr : lineSqrtLeafCrossing γ / 4 < r) :
    iteratedDeriv 2 (fun r ↦ smoothedMax (65 / 2 * lineSqrtLeafCrossing γ ^ 2 / 16)
      (1 + lineSqrtLeafSlope γ * r) (1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2)) r ≤
        65 / 2 + 585 * |C₀| := by
  have hx := lineSqrtLeafCrossing_pos hγ
  have hw := lineSqrtLeaf_width₁_pos hγ
  rcases lt_or_ge (2 * lineSqrtLeafCrossing γ) r with h₂ | h₂
  · have h : (fun r ↦ smoothedMax (65 / 2 * lineSqrtLeafCrossing γ ^ 2 / 16)
        (1 + lineSqrtLeafSlope γ * r) (1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2))
          =ᶠ[𝓝 r] fun r ↦ 1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2 := by
      filter_upwards [Ioi_mem_nhds h₂] with s hs
      exact smoothedMax_linear_quadratic_lineSqrtLeaf_eq_quadratic hγ (le_of_lt hs)
    rw [h.iteratedDeriv_eq, iteratedDeriv_two_quadratic_lineSqrtLeaf]
    linarith [abs_nonneg C₀]
  have hL : ContDiff ℝ 2 fun r ↦ 1 + lineSqrtLeafSlope γ * r := by fun_prop
  have hQ : ContDiff ℝ 2 fun r ↦ 1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2 := by
    fun_prop
  have h := abs_iteratedDeriv_two_smoothedMax_sub_le (x := r) hL.contDiffAt hQ.contDiffAt hw.le
    (hC₀ _ hw _) 0
  have hd : deriv (fun r ↦ 1 + lineSqrtLeafSlope γ * r) r =
      lineSqrtLeafQuadSlope γ + 65 / 4 * lineSqrtLeafCrossing γ := by
    simp [lineSqrtLeafSlope_eq]
  rw [iteratedDeriv_two_linear, iteratedDeriv_two_quadratic_lineSqrtLeaf,
    deriv_quadratic_lineSqrtLeaf, hd] at h
  have hq : (lineSqrtLeafQuadSlope γ + 65 / 4 * lineSqrtLeafCrossing γ -
      (lineSqrtLeafQuadSlope γ + 65 / 2 * r)) ^ 2 /
        (2 * (65 / 2 * lineSqrtLeafCrossing γ ^ 2 / 16)) ≤ 585 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * lineSqrtLeafCrossing γ - r)
      (by linarith : (0 : ℝ) ≤ r + lineSqrtLeafCrossing γ)]
  have hm := (mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity)).trans
    (mul_le_mul_of_nonneg_left hq (abs_nonneg C₀))
  rw [← mul_div_assoc] at hm
  have hmax : max |(0 : ℝ) - 0| |65 / 2 - 0| ≤ 65 / 2 := max_le (by norm_num) (by norm_num)
  linarith [le_abs_self (iteratedDeriv 2 (fun r ↦ smoothedMax
    (65 / 2 * lineSqrtLeafCrossing γ ^ 2 / 16) (1 + lineSqrtLeafSlope γ * r)
      (1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2)) r - 0)]

/-- On `(γ / 16, γ)`, for `γ ∈ (0, 1 / 100]`, the second derivative of the second join of
`lineSqrtLeaf γ` is at most `64 + 14000 |C₀|`, where `C₀ / δ` bounds the curvature of
`smoothedAbs δ`. -/
private theorem iteratedDeriv_two_smoothedMax_quadratic_sqrt_le (hγ : γ ∈ Ioc 0 (1 / 100))
    {C₀ : ℝ} (hC₀ : ∀ δ > 0, ∀ t, iteratedDeriv 2 (smoothedAbs δ) t ≤ C₀ / δ)
    (hr : r ∈ Ioo (γ / 16) γ) :
    iteratedDeriv 2 (fun r ↦ smoothedMax (γ * lineSqrtLeafQuadSlope γ / 64)
      (1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2) √(1 + 64 * r ^ 2)) r ≤
        64 + 14000 * |C₀| := by
  have hw := lineSqrtLeaf_width₂_pos hγ.1
  have hS₂ : iteratedDeriv 2 (fun r : ℝ ↦ √(1 + 64 * r ^ 2)) r ≤ 64 := by
    simpa only [add_comm (1 : ℝ), sqrt_one, div_one] using
      iteratedDeriv_two_sqrt_mul_sq_add_le (a := 64) (by norm_num) one_pos r
  rcases lt_or_ge (3 * γ / 8) r with h₂ | h₂
  · have h : (fun r ↦ smoothedMax (γ * lineSqrtLeafQuadSlope γ / 64)
        (1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2) √(1 + 64 * r ^ 2)) =ᶠ[𝓝 r]
          fun r ↦ √(1 + 64 * r ^ 2) := by
      filter_upwards [Ioo_mem_nhds h₂ hr.2] with s hs
      exact smoothedMax_quadratic_sqrt_lineSqrtLeaf_eq_sqrt hγ ⟨hs.1.le, hs.2.le⟩
    rw [h.iteratedDeriv_eq]
    linarith [hS₂, abs_nonneg C₀]
  have hr₀ : 0 < r := by linarith [hr.1, hγ.1]
  have hS₂₀ : 0 ≤ iteratedDeriv 2 (fun r : ℝ ↦ √(1 + 64 * r ^ 2)) r := by
    simpa only [add_comm (1 : ℝ)] using
      iteratedDeriv_two_sqrt_mul_sq_add_nonneg (a := 64) (by norm_num) one_pos r
  have hQ : ContDiff ℝ 2 fun r ↦ 1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2 := by
    fun_prop
  have hS : ContDiff ℝ 2 fun r : ℝ ↦ √(1 + 64 * r ^ 2) := by
    simpa only [add_comm (1 : ℝ)] using contDiff_sqrt_mul_sq_add (a := 64) (by norm_num) one_pos
  have h := abs_iteratedDeriv_two_smoothedMax_sub_le (x := r) hQ.contDiffAt hS.contDiffAt hw.le
    (hC₀ _ hw _) 0
  rw [iteratedDeriv_two_quadratic_lineSqrtLeaf, deriv_quadratic_lineSqrtLeaf,
    deriv_sqrt_lineSqrtLeaf] at h
  have hmax : max |(65 / 2 : ℝ) - 0|
      |iteratedDeriv 2 (fun r : ℝ ↦ √(1 + 64 * r ^ 2)) r - 0| ≤ 64 :=
    max_le (by norm_num) (by rw [sub_zero, abs_of_nonneg hS₂₀]; exact hS₂)
  have ht : 64 * r / √(1 + 64 * r ^ 2) ∈ Icc 0 (64 * r) :=
    ⟨by positivity, div_le_self (by positivity) (one_le_sqrt.2 (by nlinarith))⟩
  have hb := lineSqrtLeafQuadSlope_def γ
  have hq : (lineSqrtLeafQuadSlope γ + 65 / 2 * r - 64 * r / √(1 + 64 * r ^ 2)) ^ 2 /
      (2 * (γ * lineSqrtLeafQuadSlope γ / 64)) ≤ 14000 := by
    rw [div_le_iff₀ (by positivity)]
    have h₁ : lineSqrtLeafQuadSlope γ + 65 / 2 * r - 64 * r / √(1 + 64 * r ^ 2) ≤ 24 * γ := by
      linarith [ht.1]
    have h₂ : -(24 * γ) ≤ lineSqrtLeafQuadSlope γ + 65 / 2 * r - 64 * r / √(1 + 64 * r ^ 2) := by
      linarith [ht.2, hγ.1]
    rw [hb]
    nlinarith [mul_nonneg (sub_nonneg.2 h₁) (neg_le_iff_add_nonneg.1 h₂)]
  have hm := (mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity)).trans
    (mul_le_mul_of_nonneg_left hq (abs_nonneg C₀))
  rw [← mul_div_assoc] at hm
  linarith [le_abs_self (iteratedDeriv 2 (fun r ↦ smoothedMax (γ * lineSqrtLeafQuadSlope γ / 64)
    (1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2) √(1 + 64 * r ^ 2)) r - 0)]

/-- The second derivative of `lineSqrtLeaf γ` is bounded uniformly in `γ ∈ (0, 1 / 100]`: there
is an absolute `C` with `ψ'' ≤ C` for all such `γ` and every `r`, `ψ = lineSqrtLeaf γ`.
`iteratedDeriv_two_lineSqrtLeaf_nonneg` gives the lower bound `0`. -/
theorem exists_iteratedDeriv_two_lineSqrtLeaf_le :
    ∃ C, ∀ γ ∈ Ioc (0 : ℝ) (1 / 100), ∀ r, iteratedDeriv 2 (lineSqrtLeaf γ) r ≤ C := by
  obtain ⟨C₀, hC₀⟩ := exists_forall_iteratedDeriv_two_smoothedAbs_le
  refine ⟨64 + 14000 * |C₀|, fun γ hγ r ↦ ?_⟩
  have hC := abs_nonneg C₀
  rcases lineSqrtLeaf_eventuallyEq hγ r with ⟨-, h⟩ | ⟨hr, h⟩ | ⟨hr, h⟩ | ⟨-, h⟩ <;>
    rw [h.iteratedDeriv_eq]
  · rw [iteratedDeriv_two_linear]; positivity
  · linarith [iteratedDeriv_two_smoothedMax_linear_quadratic_le hγ.1 hC₀ hr.1]
  · exact iteratedDeriv_two_smoothedMax_quadratic_sqrt_le hγ hC₀ hr
  · have hS₂ : iteratedDeriv 2 (fun r : ℝ ↦ √(1 + 64 * r ^ 2)) r ≤ 64 := by
      simpa only [add_comm (1 : ℝ), sqrt_one, div_one] using
        iteratedDeriv_two_sqrt_mul_sq_add_le (a := 64) (by norm_num) one_pos r
    linarith

/-- For `γ ∈ (0, 1 / 100]` and `Θ = lineSqrtLeafOverR γ` on the standard part, where
`r = Θ R ≥ γ / 2`: `Θ |Θ''| = 1 / (4096 r²) ≤ 1 / (1024 γ²)`. -/
private theorem lineSqrtLeafOverR_mul_abs_iteratedDeriv_two_le_of_ge (hγ : γ ∈ Ioc 0 (1 / 100))
    {R : ℝ} (hr : γ / 2 ≤ lineSqrtLeafOverR γ R) :
    lineSqrtLeafOverR γ R * |iteratedDeriv 2 (lineSqrtLeafOverR γ) R| ≤ 1 / (1024 * γ ^ 2) := by
  set r := lineSqrtLeafOverR γ R with hr_def
  have hr₀ : 0 < r := by linarith [hγ.1]
  have h : lineSqrtLeaf γ =ᶠ[𝓝 r] fun r ↦ √(1 + 64 * r ^ 2) := by
    filter_upwards [Ioi_mem_nhds (by linarith [hγ.1] : 3 * γ / 8 < r)] with s hs
    exact lineSqrtLeaf_eq_sqrt_of_three_eighths_le hγ (le_of_lt hs)
  rw [iteratedDeriv_two_lineSqrtLeafOverR hγ, ← hr_def, h.iteratedDeriv_eq,
    iteratedDeriv_two_sqrt_lineSqrtLeaf, deriv_lineSqrtLeaf_of_ge hγ (by linarith [hγ.1]),
    neg_div, abs_neg,
    abs_of_nonneg (by positivity)]
  have e : r * (64 / √(1 + 64 * r ^ 2) ^ 3 / (64 * r / √(1 + 64 * r ^ 2)) ^ 3) =
      1 / (4096 * r ^ 2) := by
    field_simp
    ring
  rw [e]
  exact one_div_le_one_div_of_le (by have := hγ.1; positivity)
    (by nlinarith [mul_le_mul hr hr (by linarith [hγ.1]) hr₀.le])

/-- `lineSqrtLeafOverR γ R · |Θ''(R)|`, `Θ = lineSqrtLeafOverR γ`, is at most `C / γ²` for an
absolute `C`, for every `γ ∈ (0, 1 / 100]` and every `R`. -/
theorem exists_lineSqrtLeafOverR_mul_abs_iteratedDeriv_two_le :
    ∃ C, ∀ γ ∈ Ioc (0 : ℝ) (1 / 100), ∀ R,
      lineSqrtLeafOverR γ R * |iteratedDeriv 2 (lineSqrtLeafOverR γ) R| ≤ C / γ ^ 2 := by
  obtain ⟨C, hC⟩ := exists_iteratedDeriv_two_lineSqrtLeaf_le
  have hC₀ : 0 ≤ C := (iteratedDeriv_two_lineSqrtLeaf_nonneg ⟨by norm_num, le_rfl⟩ 0).trans
    (hC _ ⟨by norm_num, le_rfl⟩ 0)
  refine ⟨C + 1, fun γ hγ R ↦ ?_⟩
  have hγ₂ : 0 < γ ^ 2 := pow_pos hγ.1 2
  rcases le_total (γ / 2) (lineSqrtLeafOverR γ R) with hr | hr
  · refine (lineSqrtLeafOverR_mul_abs_iteratedDeriv_two_le_of_ge hγ hr).trans ?_
    rw [div_le_div_iff₀ (by positivity) hγ₂]
    nlinarith
  set r := lineSqrtLeafOverR γ R with hr_def
  have hb := lineSqrtLeafQuadSlope_pos hγ.1
  have hd : lineSqrtLeafQuadSlope γ ≤ deriv (lineSqrtLeaf γ) r :=
    (lineSqrtLeafSlope_mem_Icc hγ.1.le hγ.2).1.trans (deriv_lineSqrtLeaf_mem_Icc hγ r).1
  rw [iteratedDeriv_two_lineSqrtLeafOverR hγ, ← hr_def, neg_div, abs_neg,
    abs_of_nonneg (div_nonneg (iteratedDeriv_two_lineSqrtLeaf_nonneg hγ r)
      (pow_nonneg (hb.le.trans hd) 3))]
  calc r * (iteratedDeriv 2 (lineSqrtLeaf γ) r / deriv (lineSqrtLeaf γ) r ^ 3)
      ≤ γ / 2 * (C / lineSqrtLeafQuadSlope γ ^ 3) := by
        exact mul_le_mul hr (div_le_div₀ hC₀ (hC γ hγ r) (pow_pos hb 3)
          (pow_le_pow_left₀ hb.le hd 3)) (div_nonneg (iteratedDeriv_two_lineSqrtLeaf_nonneg hγ r)
            (pow_nonneg (hb.le.trans hd) 3)) (by linarith [hγ.1])
    _ = C * (2048 / 250047) / γ ^ 2 := by
        rw [lineSqrtLeafQuadSlope_def]
        field_simp
        ring
    _ ≤ (C + 1) / γ ^ 2 := by gcongr; linarith

end SymplecticGeometry

end
