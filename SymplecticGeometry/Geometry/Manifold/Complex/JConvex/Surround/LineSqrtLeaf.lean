/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax.Basic
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.SpecialShape

import SymplecticGeometry.Analysis.Convex.Deriv
import SymplecticGeometry.Analysis.SpecialFunctions.Sqrt

/-!
# The profile from a line to the standard leaf

For `γ ∈ (0, 1 / 100]`, `SymplecticGeometry.lineSqrtLeaf γ` is an explicit smooth convex profile
`ψ : ℝ → ℝ` that is the line `L r = 1 + D r` near `0` and the standard shape
`S r = √(1 + 64 r²)` from `γ / 2` on, through the quadratic shape `Q r = 1 + b r + c r² / 2`,
with the constants of Cieliebak and Eliashberg's Remark 4.20 at `a = 64`:
`b = 63 γ / 16` (`SymplecticGeometry.lineSqrtLeafQuadSlope`), `c = 65 / 2`,
`D = b + 65 b³ / 16` (`SymplecticGeometry.lineSqrtLeafSlope`) and `x = b³ / 4`
(`SymplecticGeometry.lineSqrtLeafCrossing`), where `L` and `Q` cross. The joins are explicit
smoothed maxima, of widths `w₁ = c x² / 16` and `w₂ = γ b / 64`.

* The four descriptions: `ψ = L` on `(-∞, x / 2]`, `smoothedMax w₁ L Q` on `[x / 4, γ / 8]`,
  `smoothedMax w₂ Q S` on `[γ / 16, γ]` and `S` on `[γ / 2, ∞)`
  (`SymplecticGeometry.lineSqrtLeaf_eq_linear` and its neighbours), which agree on the overlaps.
* The gaps between the pieces: `L - Q = c r (x - r) / 2` is at least `3 c x² / 32` on
  `[x / 4, 3 x / 4]`, and `Q - L` at least `c x²` from `2 x` on; `Q - S ≥ γ b / 48` on
  `[γ / 16, γ / 8]` and `S - Q ≥ γ b / 48` on `[3 γ / 8, γ]`, from
  `Q² - S² = r f r` with the cubic `f` of the proof of `exists_crossings_quadratic_sqrt`
  (Lemma 4.18).
* `ψ` is smooth (`SymplecticGeometry.contDiff_lineSqrtLeaf`) and convex
  (`SymplecticGeometry.convexOn_lineSqrtLeaf`), with `D ≤ ψ' ≤ 8`.
* `ψ - r ψ'` is antitone on `[0, ∞)`
  (`SymplecticGeometry.ConvexOn.antitoneOn_sub_mul_deriv`), equal to `1` on `(-∞, x / 2]` and to
  `1 / S r` from `γ / 2` on.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.7, Lemmas 4.17, 4.18, 4.19 and Remark 4.20.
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

/-- The facts about the constants that the proofs use, for `γ ∈ (0, 1 / 100]`. -/
private theorem lineSqrtLeaf_consts (hγ : γ ∈ Ioc 0 (1 / 100)) :
    0 < lineSqrtLeafQuadSlope γ ∧ lineSqrtLeafQuadSlope γ ≤ 1 / 25 ∧
      γ = 16 * lineSqrtLeafQuadSlope γ / 63 ∧
      lineSqrtLeafSlope γ = lineSqrtLeafQuadSlope γ + 65 / 4 * lineSqrtLeafCrossing γ ∧
      0 < lineSqrtLeafCrossing γ ∧ lineSqrtLeafCrossing γ ≤ lineSqrtLeafQuadSlope γ / 2500 := by
  obtain ⟨hγ₀, hγ₁⟩ := hγ
  have hb : 0 < lineSqrtLeafQuadSlope γ := by rw [lineSqrtLeafQuadSlope_def]; positivity
  have hb₁ : lineSqrtLeafQuadSlope γ ≤ 1 / 25 := by rw [lineSqrtLeafQuadSlope_def]; linarith
  refine ⟨hb, hb₁, by rw [lineSqrtLeafQuadSlope_def]; ring, by
    rw [lineSqrtLeafSlope_def, lineSqrtLeafCrossing_def]; ring, by
    rw [lineSqrtLeafCrossing_def]; positivity, ?_⟩
  rw [lineSqrtLeafCrossing_def]
  have : lineSqrtLeafQuadSlope γ ^ 2 ≤ 1 / 625 := by nlinarith
  nlinarith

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
  have hx : 0 < lineSqrtLeafCrossing γ := by
    rw [lineSqrtLeafCrossing_def, lineSqrtLeafQuadSlope_def]; positivity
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
  obtain ⟨hb, hb₁, hγb, -⟩ := lineSqrtLeaf_consts hγ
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
  obtain ⟨hb, hb₁, hγb, -⟩ := lineSqrtLeaf_consts hγ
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
  rw [lineSqrtLeafCrossing_def, lineSqrtLeafQuadSlope_def]; positivity

/-- The width `γ b / 64` of the second join of `lineSqrtLeaf γ` is positive for `γ > 0`. -/
private theorem lineSqrtLeaf_width₂_pos (hγ : 0 < γ) : 0 < γ * lineSqrtLeafQuadSlope γ / 64 := by
  rw [lineSqrtLeafQuadSlope_def]; positivity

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
private theorem lineSqrtLeaf_eq_linear' (hγ : γ ∈ Ioc 0 (1 / 100))
    (hr : r ≤ 3 * lineSqrtLeafCrossing γ / 4) :
    lineSqrtLeaf γ r = 1 + lineSqrtLeafSlope γ * r := by
  obtain ⟨-, -, hγb, -, -, hxb⟩ := lineSqrtLeaf_consts hγ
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
  obtain ⟨-, -, hγb, -, hx, hxb⟩ := lineSqrtLeaf_consts hγ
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
  obtain ⟨-, -, hγb, -, hx, hxb⟩ := lineSqrtLeaf_consts hγ
  rw [lineSqrtLeaf_def]
  split_ifs with h₁ h₂ h₃
  · linarith [hr.1]
  · rw [smoothedMax_quadratic_sqrt_lineSqrtLeaf_eq_quadratic hγ ⟨hr.1, by linarith [hγ.1]⟩,
      smoothedMax_linear_quadratic_lineSqrtLeaf_eq_quadratic hγ.1 (by linarith [hr.1])]
  · rfl
  · rw [smoothedMax_quadratic_sqrt_lineSqrtLeaf_eq_sqrt hγ ⟨by linarith, hr.2⟩]

/-- For `γ ∈ (0, 1 / 100]`, `lineSqrtLeaf γ` is `√(1 + 64 r²)` on `[3 γ / 8, ∞)`. -/
private theorem lineSqrtLeaf_eq_sqrt' (hγ : γ ∈ Ioc 0 (1 / 100)) (hr : 3 * γ / 8 ≤ r) :
    lineSqrtLeaf γ r = √(1 + 64 * r ^ 2) := by
  obtain ⟨-, -, hγb, -, hx, hxb⟩ := lineSqrtLeaf_consts hγ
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
  lineSqrtLeaf_eq_sqrt' hγ (by linarith [hγ.1])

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
  obtain ⟨-, -, hγb, -, hx, hxb⟩ := lineSqrtLeaf_consts hγ
  rcases lt_or_ge r (3 * lineSqrtLeafCrossing γ / 4) with h₁ | h₁
  · refine .inl ⟨h₁, ?_⟩
    filter_upwards [Iio_mem_nhds h₁] with s hs
    exact lineSqrtLeaf_eq_linear' hγ (le_of_lt hs)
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
    exact lineSqrtLeaf_eq_sqrt' hγ (le_of_lt hs)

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

private theorem iteratedDeriv_two_sqrt_one_add_nonneg (r : ℝ) :
    0 ≤ iteratedDeriv 2 (fun r : ℝ ↦ √(1 + 64 * r ^ 2)) r := by
  rw [show (fun r : ℝ ↦ √(1 + 64 * r ^ 2)) = fun r ↦ √(64 * r ^ 2 + 1) by
      simp only [add_comm (1 : ℝ)],
    iteratedDeriv_two_sqrt_mul_sq_add (by positivity)]
  positivity

/-- For `γ ∈ (0, 1 / 100]`, the second derivative of `lineSqrtLeaf γ` is nonnegative. -/
theorem iteratedDeriv_two_lineSqrtLeaf_nonneg (hγ : γ ∈ Ioc 0 (1 / 100)) (r : ℝ) :
    0 ≤ iteratedDeriv 2 (lineSqrtLeaf γ) r := by
  have hL : ContDiff ℝ 2 fun r ↦ 1 + lineSqrtLeafSlope γ * r := by fun_prop
  have hQ : ContDiff ℝ 2 fun r ↦ 1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2 := by
    fun_prop
  have hS : ContDiff ℝ 2 fun r : ℝ ↦ √(1 + 64 * r ^ 2) := contDiff_sqrt_one_add
  have hQ₂ : 0 ≤ iteratedDeriv 2 (fun r ↦ 1 + lineSqrtLeafQuadSlope γ * r + 65 / 2 * r ^ 2 / 2)
      r := by
    rw [iteratedDeriv_two_quadratic_lineSqrtLeaf]; norm_num
  rcases lineSqrtLeaf_eventuallyEq hγ r with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;>
    rw [h.iteratedDeriv_eq]
  · exact (iteratedDeriv_two_linear 1 _ r).ge
  · exact iteratedDeriv_two_smoothedMax_nonneg hL.contDiffAt hQ.contDiffAt
      (lineSqrtLeaf_width₁_pos hγ.1).le (iteratedDeriv_two_linear 1 _ r).ge hQ₂
  · exact iteratedDeriv_two_smoothedMax_nonneg hQ.contDiffAt hS.contDiffAt
      (lineSqrtLeaf_width₂_pos hγ.1).le hQ₂ (iteratedDeriv_two_sqrt_one_add_nonneg r)
  · exact iteratedDeriv_two_sqrt_one_add_nonneg r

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
  have hx := (lineSqrtLeaf_consts hγ).2.2.2.2.1
  have h : lineSqrtLeaf γ =ᶠ[𝓝 r] fun r ↦ 1 + lineSqrtLeafSlope γ * r := by
    filter_upwards [Iio_mem_nhds (by linarith : r < 3 * lineSqrtLeafCrossing γ / 4)] with s hs
    exact lineSqrtLeaf_eq_linear' hγ (le_of_lt hs)
  rw [h.deriv_eq]
  simp

/-- For `γ ∈ (0, 1 / 100]`, the slope of `lineSqrtLeaf γ` is `64 r / √(1 + 64 r²)` on
`[γ / 2, ∞)`. -/
theorem deriv_lineSqrtLeaf_of_ge (hγ : γ ∈ Ioc 0 (1 / 100)) (hr : γ / 2 ≤ r) :
    deriv (lineSqrtLeaf γ) r = 64 * r / √(1 + 64 * r ^ 2) := by
  have h : lineSqrtLeaf γ =ᶠ[𝓝 r] fun r ↦ √(64 * r ^ 2 + 1) := by
    filter_upwards [Ioi_mem_nhds (by linarith [hγ.1] : 3 * γ / 8 < r)] with s hs
    rw [lineSqrtLeaf_eq_sqrt' hγ (le_of_lt hs), add_comm]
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
  have hx := (lineSqrtLeaf_consts hγ).2.2.2.2.1
  have hm := monotone_deriv_lineSqrtLeaf hγ
  refine ⟨?_, ?_⟩
  · rw [← deriv_lineSqrtLeaf_of_le hγ
      (by linarith [min_le_right r 0] : min r 0 ≤ lineSqrtLeafCrossing γ / 2)]
    exact hm (min_le_left r 0)
  · refine (hm (le_max_left r (γ / 2))).trans ?_
    rw [deriv_lineSqrtLeaf_of_ge hγ (le_max_right r (γ / 2))]
    set t := max r (γ / 2)
    have ht : 0 < √(1 + 64 * t ^ 2) := sqrt_pos.2 (by positivity)
    rw [div_le_iff₀ ht]
    have : 8 * t ≤ √(1 + 64 * t ^ 2) := le_sqrt_of_sq_le (by nlinarith)
    linarith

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

end SymplecticGeometry

end
