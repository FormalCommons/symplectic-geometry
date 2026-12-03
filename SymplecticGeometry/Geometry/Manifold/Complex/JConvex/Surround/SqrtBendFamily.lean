/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax.SmoothedAbs
public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax.SmoothedMin
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.Margin
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.LineSqrtLeaf

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import SymplecticGeometry.Analysis.Calculus.Deriv.CompMul
import SymplecticGeometry.Analysis.Calculus.IteratedDeriv.Comp
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.GraphMargin
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.JoinMargin
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.SpecialMargin

/-!
# A line joined to the dilated profile from a line to the standard leaf

Write `b = lineSqrtLeafQuadSlope γ`, `D = lineSqrtLeafSlope γ`, `x = lineSqrtLeafCrossing γ` and
`Θ = lineSqrtLeafOverR γ` for the profile over `R` from the line `R = 1 + D r` to the standard
leaf `r = √(R² - 1) / 8`. This file joins a family of leaves `A u` over `R`, which is a line
`R = ℓ' u + d' u r` of slope close to `D / 2` near `R = ℓ`, to the dilated profile
`B u R = ℓ̂ u Θ (R / ℓ̂ u)`, whose leaves are the standard leaves `r = √(R² - ℓ̂ u²) / 8` far out.

* `SymplecticGeometry.sqrtJoinScale γ` is the relative scale `η = D b³ / 200` of the join.
* `SymplecticGeometry.sqrtBendLabel α γ ℓ u = ℓ (1 - η exp (-α γ² u))` is the label `ℓ̂ u` of
  the standard leaf, with values in `[99 ℓ / 100, ℓ]` for `α u ≥ 0`
  (`SymplecticGeometry.sqrtBendLabel_mem_Icc`).
* `SymplecticGeometry.sqrtJoinFamily A α γ ℓ u R` is `A u R` for `R ≤ ℓ + η ℓ / 2`, the smoothed
  minimum `smoothedMin w₀ (A u R) (B u R)`, `w₀ = η ℓ / (10 D)`, on `[ℓ + 3 η ℓ / 8, ℓ + 3 η ℓ]`
  (`SymplecticGeometry.sqrtJoinFamily_eq_smoothedMin`), and `B u R` for `R ≥ ℓ + 2 η ℓ`.

The hypotheses on the line are stated directly: `d' u ∈ [D / 2, 11 D / 20]`,
`ℓ' u ∈ [ℓ - η ℓ / 20, ℓ + η ℓ / 100]` and `ℓ' u - ℓ̂ u ∈ [9 η ℓ / 10, 101 η ℓ / 100]`, with
`A u R = (R - ℓ' u) / d' u` on the interval of the join. They ask nothing of `α`, so that `α = 0`
is allowed. Under them:

* On the interval of the join `B u` is the line `R = ℓ̂ u + D r`
  (`SymplecticGeometry.mul_lineSqrtLeafOverR_div_of_le_sqrtJoin`). The two lines cross at a height
  `R_c` with `R_c - ℓ ∈ [3 η ℓ / 4, 4 η ℓ / 3]` (`SymplecticGeometry.sqrtJoin_crossing`), and
  their radii differ by at least `η ℓ / (5 D)` outside `(ℓ + η ℓ / 2, ℓ + 2 η ℓ)`
  (`SymplecticGeometry.sqrtJoin_gap_of_le`, `SymplecticGeometry.sqrtJoin_gap_of_ge`), twice the
  width `w₀`. So the three descriptions agree on their overlaps.
* The family is smooth on `U × (0, ∞)` when `A` is and the line hypotheses hold on `U`
  (`SymplecticGeometry.contDiffOn_uncurry_sqrtJoinFamily`), and so is each of its leaves
  (`SymplecticGeometry.contDiffOn_sqrtJoinFamily`).
* It is the standard leaf `√(R² - ℓ̂ u²) / 8` from `ℓ̂ u √(1 + 16 γ²)` on
  (`SymplecticGeometry.sqrtJoinFamily_eq_sqrt`), in particular for `R ≥ 1 + γ` when
  `ℓ ≤ 1 + γ / 2` (`SymplecticGeometry.sqrtJoinFamily_eq_sqrt_of_one_add_le`).

Past the line, that is for `R > ℓ + 3 η ℓ / 8`, the leaves have explicit bounds, for every `α`:

* the margin `D² / 200` of `SymplecticGeometry.IsShapeLevelMarginAt`
  (`SymplecticGeometry.isShapeLevelMarginAt_sqrtJoinFamily`): the dilated profile has the
  margin `b² / 65` of `lineSqrtLeafOverR`
  (`SymplecticGeometry.IsShapeLevelMarginAt.shapeGraphOverR_rescale`),
  the line of `A` has a larger one on the interval of the join
  (`SymplecticGeometry.isShapeLevelMarginAt_shapeGraphOverR_linear`), and the smoothed minimum
  keeps `D² / 200` (`SymplecticGeometry.isShapeLevelMarginAt_shapeGraphOverR_smoothedMin_of_imp`,
  as both slopes are at most `2 / D` there).
  On the standard part the margin is `63 / 128`
  (`SymplecticGeometry.isShapeLevelMarginAt_sqrtJoinFamily_of_ge`);
* the slope, in `[1 / 8, 2 / D]` (`SymplecticGeometry.deriv_sqrtJoinFamily_mem_Icc`);
* the second derivative: on the join at most `C (2 / D)² / (2 w₀)` in absolute value, for `C`
  a bound on the curvature of `smoothedAbs`
  (`SymplecticGeometry.abs_iteratedDeriv_two_sqrtJoinFamily_le`), and beyond it
  `Θ'' (R / ℓ̂ u) / ℓ̂ u` (`SymplecticGeometry.iteratedDeriv_two_sqrtJoinFamily_of_gt`).

The family `sqrtBendFamily` of the design, at `A = axisBendFamily`, the derivative of the label,
the motion of the leaves in the label and their relative speeds are not part of this file.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.7, Lemma 4.19 and Remark 4.20 for the pieces; Propositions 4.33 and 4.34 for putting them
  together. The explicit join is that of the design.
-/

public section

noncomputable section

namespace SymplecticGeometry

open Real Set Filter Topology
open scoped ContDiff

variable {α γ ℓ u R m ℓ' d' : ℝ}

/-! ### The scale of the join and the label -/

/-- The relative scale `η = D b³ / 200` of the join of a line to the dilated profile
`lineSqrtLeafOverR γ`, with `b = lineSqrtLeafQuadSlope γ` and `D = lineSqrtLeafSlope γ`. -/
def sqrtJoinScale (γ : ℝ) : ℝ := lineSqrtLeafSlope γ * lineSqrtLeafQuadSlope γ ^ 3 / 200

theorem sqrtJoinScale_def (γ : ℝ) :
    sqrtJoinScale γ = lineSqrtLeafSlope γ * lineSqrtLeafQuadSlope γ ^ 3 / 200 :=
  (rfl)

theorem sqrtJoinScale_pos (hγ : 0 < γ) : 0 < sqrtJoinScale γ := by
  have := lineSqrtLeafQuadSlope_pos hγ
  have := lineSqrtLeafSlope_pos hγ
  rw [sqrtJoinScale_def]; positivity

/-- For `γ ∈ (0, 1 / 100]`, the scale `η = sqrtJoinScale γ` is at most `γ² / 1000`. -/
theorem sqrtJoinScale_le (hγ : γ ∈ Ioc 0 (1 / 100)) : sqrtJoinScale γ ≤ γ ^ 2 / 1000 := by
  obtain ⟨hγ₀, hγ₁⟩ := hγ
  obtain ⟨-, hD⟩ := lineSqrtLeafSlope_mem_Icc hγ₀.le hγ₁
  have hb := lineSqrtLeafQuadSlope_pos hγ₀
  rw [sqrtJoinScale_def]
  have h₁ : lineSqrtLeafSlope γ * lineSqrtLeafQuadSlope γ ^ 3 ≤
      2 * lineSqrtLeafQuadSlope γ ^ 4 := by nlinarith [pow_pos hb 3]
  have h₂ : γ ^ 2 ≤ 1 / 10000 := by nlinarith
  calc lineSqrtLeafSlope γ * lineSqrtLeafQuadSlope γ ^ 3 / 200
      ≤ 2 * lineSqrtLeafQuadSlope γ ^ 4 / 200 := by linarith
    _ = (63 / 16) ^ 4 / 100 * (γ ^ 2 * γ ^ 2) := by rw [lineSqrtLeafQuadSlope_def]; ring
    _ ≤ (63 / 16) ^ 4 / 100 * (γ ^ 2 * (1 / 10000)) := by gcongr
    _ ≤ γ ^ 2 / 1000 := by nlinarith [sq_nonneg γ]

/-- For `γ ∈ (0, 1 / 100]`, the scale `η = sqrtJoinScale γ` is less than `1`. -/
theorem sqrtJoinScale_lt_one (hγ : γ ∈ Ioc 0 (1 / 100)) : sqrtJoinScale γ < 1 := by
  have := sqrtJoinScale_le hγ
  have : γ ^ 2 ≤ 1 / 10000 := by nlinarith [hγ.1, hγ.2]
  linarith

/-- `D x / 2 = 25 η`, with `D = lineSqrtLeafSlope γ`, `x = lineSqrtLeafCrossing γ` and
`η = sqrtJoinScale γ`: the line of `lineSqrtLeafOverR γ` reaches the height `1 + 25 η`. -/
theorem lineSqrtLeafSlope_mul_crossing (γ : ℝ) :
    lineSqrtLeafSlope γ * lineSqrtLeafCrossing γ / 2 = 25 * sqrtJoinScale γ := by
  rw [lineSqrtLeafCrossing_def, sqrtJoinScale_def]; ring

/-- The label `ℓ̂ u = ℓ (1 - η exp (-α γ² u))` of the standard leaf that the join of
`sqrtJoinFamily` reaches, with `η = sqrtJoinScale γ`. -/
def sqrtBendLabel (α γ ℓ u : ℝ) : ℝ := ℓ * (1 - sqrtJoinScale γ * exp (-α * γ ^ 2 * u))

theorem sqrtBendLabel_def (α γ ℓ u : ℝ) :
    sqrtBendLabel α γ ℓ u = ℓ * (1 - sqrtJoinScale γ * exp (-α * γ ^ 2 * u)) :=
  (rfl)

/-- The label `ℓ̂ u` is at most `ℓ`, for `γ > 0` and `ℓ ≥ 0`. -/
theorem sqrtBendLabel_le (hγ : 0 < γ) (hℓ : 0 ≤ ℓ) (α u : ℝ) : sqrtBendLabel α γ ℓ u ≤ ℓ := by
  have := sqrtJoinScale_pos hγ
  rw [sqrtBendLabel_def]
  nlinarith [mul_nonneg hℓ (mul_pos this (exp_pos (-α * γ ^ 2 * u))).le]

/-- For `γ ∈ (0, 1 / 100]`, `ℓ ≥ 0` and `α u ≥ 0`, the label `ℓ̂ u` lies in `[99 ℓ / 100, ℓ]`. -/
theorem sqrtBendLabel_mem_Icc (hγ : γ ∈ Ioc 0 (1 / 100)) (hℓ : 0 ≤ ℓ) (hαu : 0 ≤ α * u) :
    sqrtBendLabel α γ ℓ u ∈ Icc (99 * ℓ / 100) ℓ := by
  refine ⟨?_, sqrtBendLabel_le hγ.1 hℓ α u⟩
  have hη := sqrtJoinScale_le hγ
  have hη₀ := sqrtJoinScale_pos hγ.1
  have he : exp (-α * γ ^ 2 * u) ≤ 1 :=
    exp_le_one_iff.2 (by nlinarith [mul_nonneg hαu (sq_nonneg γ)])
  have hγ₂ : γ ^ 2 ≤ 1 / 10000 := by nlinarith [hγ.1, hγ.2]
  have h : sqrtJoinScale γ * exp (-α * γ ^ 2 * u) ≤ 1 / 100 := by
    nlinarith [mul_le_mul_of_nonneg_left he hη₀.le]
  rw [sqrtBendLabel_def]
  nlinarith [mul_le_mul_of_nonneg_left h hℓ]

/-- The label `ℓ̂` is smooth in `u`. -/
theorem contDiff_sqrtBendLabel (α γ ℓ : ℝ) : ContDiff ℝ ∞ (sqrtBendLabel α γ ℓ) := by
  have : sqrtBendLabel α γ ℓ = fun u ↦ ℓ * (1 - sqrtJoinScale γ * exp (-α * γ ^ 2 * u)) := by
    funext u; exact sqrtBendLabel_def α γ ℓ u
  rw [this]
  fun_prop

/-! ### The two lines on the interval of the join -/

/-- The lower bound `ℓ - 106 η ℓ / 100` on the label `m` that the hypotheses on the line give,
`ℓ' ≥ ℓ - η ℓ / 20` and `ℓ' - m ≤ 101 η ℓ / 100`, with `η = sqrtJoinScale γ`. -/
theorem sqrtJoin_label_ge (hℓ' : ℓ - sqrtJoinScale γ * ℓ / 20 ≤ ℓ')
    (hm : ℓ' - m ≤ 101 * sqrtJoinScale γ * ℓ / 100) :
    ℓ - 106 * (sqrtJoinScale γ * ℓ) / 100 ≤ m := by
  linarith

/-- For `γ ∈ (0, 1 / 100]` and `ℓ > 0`, a label `m ≥ ℓ - 106 η ℓ / 100` is positive,
`η = sqrtJoinScale γ`. -/
theorem sqrtJoin_label_pos (hγ : γ ∈ Ioc 0 (1 / 100)) (hℓ : 0 < ℓ)
    (hm : ℓ - 106 * (sqrtJoinScale γ * ℓ) / 100 ≤ m) : 0 < m := by
  have hγ₂ : γ ^ 2 ≤ 1 / 10000 := by nlinarith [hγ.1, hγ.2]
  have hη : sqrtJoinScale γ ≤ 1 / 1000 := by linarith [sqrtJoinScale_le hγ]
  nlinarith [mul_le_mul_of_nonneg_right hη hℓ.le]

/-- **The crossing of the two lines of the join.** For `γ ∈ (0, 1 / 100]`, `ℓ > 0`,
`d' ∈ [D / 2, 11 D / 20]`, `ℓ' ∈ [ℓ - η ℓ / 20, ℓ + η ℓ / 100]` and
`ℓ' - m ∈ [9 η ℓ / 10, 101 η ℓ / 100]`, the lines `R = ℓ' + d' r` and `R = m + D r` cross at the
height `R_c = (D ℓ' - d' m) / (D - d')`, with `R_c - ℓ ∈ [3 η ℓ / 4, 4 η ℓ / 3]`. Here
`D = lineSqrtLeafSlope γ` and `η = sqrtJoinScale γ`. -/
theorem sqrtJoin_crossing (hγ : γ ∈ Ioc 0 (1 / 100)) (hℓ : 0 < ℓ)
    (hd : d' ∈ Icc (lineSqrtLeafSlope γ / 2) (11 * lineSqrtLeafSlope γ / 20))
    (hℓ' : ℓ' ∈ Icc (ℓ - sqrtJoinScale γ * ℓ / 20) (ℓ + sqrtJoinScale γ * ℓ / 100))
    (hm : ℓ' - m ∈ Icc (9 * sqrtJoinScale γ * ℓ / 10) (101 * sqrtJoinScale γ * ℓ / 100)) :
    (lineSqrtLeafSlope γ * ℓ' - d' * m) / (lineSqrtLeafSlope γ - d') - ℓ ∈
        Icc (3 * sqrtJoinScale γ * ℓ / 4) (4 * sqrtJoinScale γ * ℓ / 3) ∧
      ((lineSqrtLeafSlope γ * ℓ' - d' * m) / (lineSqrtLeafSlope γ - d') - ℓ') / d' =
        ((lineSqrtLeafSlope γ * ℓ' - d' * m) / (lineSqrtLeafSlope γ - d') - m) /
          lineSqrtLeafSlope γ := by
  have hD := lineSqrtLeafSlope_pos hγ.1
  set D := lineSqrtLeafSlope γ
  have hE : 0 < sqrtJoinScale γ * ℓ := mul_pos (sqrtJoinScale_pos hγ.1) hℓ
  set E := sqrtJoinScale γ * ℓ
  obtain ⟨hd₁, hd₂⟩ := hd
  obtain ⟨hℓ₁, hℓ₂⟩ := hℓ'
  obtain ⟨hm₁, hm₂⟩ := hm
  have h9 : 9 * sqrtJoinScale γ * ℓ / 10 = 9 * E / 10 := by ring
  have h101 : 101 * sqrtJoinScale γ * ℓ / 100 = 101 * E / 100 := by ring
  have h3 : 3 * sqrtJoinScale γ * ℓ / 4 = 3 * E / 4 := by ring
  have h4 : 4 * sqrtJoinScale γ * ℓ / 3 = 4 * E / 3 := by ring
  rw [h9, h101] at *
  rw [h3, h4]
  have hd₀ : 0 < d' := by linarith
  have hDd : 0 < D - d' := by linarith
  have key : (D * ℓ' - d' * m) / (D - d') - ℓ = (ℓ' - ℓ) + d' * (ℓ' - m) / (D - d') := by
    field_simp; ring
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [key]
    have : 9 * E / 10 ≤ d' * (ℓ' - m) / (D - d') := by
      rw [le_div_iff₀ hDd]; nlinarith [mul_le_mul_of_nonneg_left hm₁ hd₀.le]
    linarith
  · rw [key]
    have : d' * (ℓ' - m) / (D - d') ≤ 11 / 9 * (101 * E / 100) := by
      rw [div_le_iff₀ hDd]
      nlinarith [mul_le_mul_of_nonneg_left hm₂ hd₀.le, mul_le_mul_of_nonneg_left hd₂ hE.le]
    linarith
  · rw [div_eq_div_iff hd₀.ne' hD.ne']
    field_simp
    ring

/-- **The gap below the crossing.** For `γ ∈ (0, 1 / 100]`, `ℓ > 0`, `d' ∈ [D / 2, 11 D / 20]`,
`ℓ' ≥ ℓ - η ℓ / 20` and `ℓ' - m ≥ 9 η ℓ / 10`, for `R ≤ ℓ + η ℓ / 2` the radius of the line
`R = m + D r` exceeds that of `R = ℓ' + d' r` by at least `η ℓ / (5 D)`. Here
`D = lineSqrtLeafSlope γ` and `η = sqrtJoinScale γ`. -/
theorem sqrtJoin_gap_of_le (hγ : γ ∈ Ioc 0 (1 / 100)) (hℓ : 0 < ℓ)
    (hd : d' ∈ Icc (lineSqrtLeafSlope γ / 2) (11 * lineSqrtLeafSlope γ / 20))
    (hℓ' : ℓ - sqrtJoinScale γ * ℓ / 20 ≤ ℓ') (hm : 9 * sqrtJoinScale γ * ℓ / 10 ≤ ℓ' - m)
    (hR : R ≤ ℓ + sqrtJoinScale γ * ℓ / 2) :
    (R - ℓ') / d' + sqrtJoinScale γ * ℓ / (5 * lineSqrtLeafSlope γ) ≤
      (R - m) / lineSqrtLeafSlope γ := by
  have hD := lineSqrtLeafSlope_pos hγ.1
  set D := lineSqrtLeafSlope γ
  have hE : 0 < sqrtJoinScale γ * ℓ := mul_pos (sqrtJoinScale_pos hγ.1) hℓ
  set E := sqrtJoinScale γ * ℓ
  obtain ⟨hd₁, hd₂⟩ := hd
  have h9 : 9 * sqrtJoinScale γ * ℓ / 10 = 9 * E / 10 := by ring
  rw [h9] at hm
  have hd₀ : 0 < d' := by linarith
  have key : (R - m) / D - ((R - ℓ') / d' + E / (5 * D)) =
      (5 * d' * (R - m) - 5 * D * (R - ℓ') - E * d') / (5 * D * d') := by
    field_simp; ring
  have hN : 0 ≤ 5 * d' * (R - m) - 5 * D * (R - ℓ') - E * d' := by
    nlinarith [mul_le_mul_of_nonneg_left hR (by linarith : (0 : ℝ) ≤ D - d'),
      mul_nonneg (by linarith : (0 : ℝ) ≤ D - d') (by linarith : 0 ≤ ℓ' - (ℓ - E / 20)),
      mul_nonneg hd₀.le (by linarith : 0 ≤ ℓ' - m - 9 * E / 10),
      mul_nonneg hE.le (by linarith : 0 ≤ d' - D / 2)]
  have := div_nonneg hN (by positivity : (0 : ℝ) ≤ 5 * D * d')
  linarith

/-- **The gap above the crossing.** For `γ ∈ (0, 1 / 100]`, `ℓ > 0`, `d' ∈ [D / 2, 11 D / 20]`,
`ℓ' ≤ ℓ + η ℓ / 100` and `ℓ' - m ≤ 101 η ℓ / 100`, for `R ≥ ℓ + 2 η ℓ` the radius of the line
`R = ℓ' + d' r` exceeds that of `R = m + D r` by at least `η ℓ / (5 D)`. Here
`D = lineSqrtLeafSlope γ` and `η = sqrtJoinScale γ`. -/
theorem sqrtJoin_gap_of_ge (hγ : γ ∈ Ioc 0 (1 / 100)) (hℓ : 0 < ℓ)
    (hd : d' ∈ Icc (lineSqrtLeafSlope γ / 2) (11 * lineSqrtLeafSlope γ / 20))
    (hℓ' : ℓ' ≤ ℓ + sqrtJoinScale γ * ℓ / 100) (hm : ℓ' - m ≤ 101 * sqrtJoinScale γ * ℓ / 100)
    (hR : ℓ + 2 * sqrtJoinScale γ * ℓ ≤ R) :
    (R - m) / lineSqrtLeafSlope γ + sqrtJoinScale γ * ℓ / (5 * lineSqrtLeafSlope γ) ≤
      (R - ℓ') / d' := by
  have hD := lineSqrtLeafSlope_pos hγ.1
  set D := lineSqrtLeafSlope γ
  have hE : 0 < sqrtJoinScale γ * ℓ := mul_pos (sqrtJoinScale_pos hγ.1) hℓ
  set E := sqrtJoinScale γ * ℓ
  obtain ⟨hd₁, hd₂⟩ := hd
  have h101 : 101 * sqrtJoinScale γ * ℓ / 100 = 101 * E / 100 := by ring
  have h2 : 2 * sqrtJoinScale γ * ℓ = 2 * E := by ring
  rw [h101] at hm
  rw [h2] at hR
  have hd₀ : 0 < d' := by linarith
  have key : (R - ℓ') / d' - ((R - m) / D + E / (5 * D)) =
      (5 * D * (R - ℓ') - 5 * d' * (R - m) - E * d') / (5 * D * d') := by
    field_simp; ring
  have hN : 0 ≤ 5 * D * (R - ℓ') - 5 * d' * (R - m) - E * d' := by
    nlinarith [mul_le_mul_of_nonneg_left hR (by linarith : (0 : ℝ) ≤ D - d'),
      mul_nonneg (by linarith : (0 : ℝ) ≤ D - d') (by linarith : 0 ≤ ℓ + E / 100 - ℓ'),
      mul_nonneg hd₀.le (by linarith : 0 ≤ 101 * E / 100 - (ℓ' - m)),
      mul_nonneg hE.le (by linarith : 0 ≤ 11 * D / 20 - d')]
  have := div_nonneg hN (by positivity : (0 : ℝ) ≤ 5 * D * d')
  linarith

/-- For `γ ∈ (0, 1 / 100]`, `ℓ > 0` and a label `m ≥ ℓ - 106 η ℓ / 100`, the dilated profile
`m Θ (R / m)` is the line `R = m + D r` up to the end `ℓ + 3 η ℓ` of the join. Here
`Θ = lineSqrtLeafOverR γ`, `D = lineSqrtLeafSlope γ` and `η = sqrtJoinScale γ`. -/
theorem mul_lineSqrtLeafOverR_div_of_le_sqrtJoin (hγ : γ ∈ Ioc 0 (1 / 100)) (hℓ : 0 < ℓ)
    (hm : ℓ - 106 * (sqrtJoinScale γ * ℓ) / 100 ≤ m) (hR : R ≤ ℓ + 3 * sqrtJoinScale γ * ℓ) :
    m * lineSqrtLeafOverR γ (R / m) = (R - m) / lineSqrtLeafSlope γ := by
  have hη := sqrtJoinScale_le hγ
  have hη₀ := sqrtJoinScale_pos hγ.1
  have hγ₂ : γ ^ 2 ≤ 1 / 10000 := by nlinarith [hγ.1, hγ.2]
  have hm₀ : 0 < m := sqrtJoin_label_pos hγ hℓ hm
  refine mul_lineSqrtLeafOverR_div_of_le hγ hm₀ ?_
  rw [lineSqrtLeafSlope_mul_crossing]
  nlinarith [mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ 25 * sqrtJoinScale γ),
    mul_pos hη₀ hℓ]

/-! ### The family -/

/-- **A family of leaves over `R` joined to the dilated profile.** With `η = sqrtJoinScale γ`,
`D = lineSqrtLeafSlope γ`, `ℓ̂ = sqrtBendLabel α γ ℓ` and `B u R = ℓ̂ u Θ (R / ℓ̂ u)`,
`Θ = lineSqrtLeafOverR γ`, the leaf `u` is `A u R` for `R ≤ ℓ + η ℓ / 2`, the smoothed minimum
of width `η ℓ / (10 D)` of `A u R` and `B u R` for `R < ℓ + 2 η ℓ`, and `B u R` beyond. -/
def sqrtJoinFamily (A : ℝ → ℝ → ℝ) (α γ ℓ u R : ℝ) : ℝ :=
  if R ≤ ℓ + sqrtJoinScale γ * ℓ / 2 then A u R
  else if R < ℓ + 2 * sqrtJoinScale γ * ℓ then
    smoothedMin (sqrtJoinScale γ * ℓ / (10 * lineSqrtLeafSlope γ)) (A u R)
      (sqrtBendLabel α γ ℓ u * lineSqrtLeafOverR γ (R / sqrtBendLabel α γ ℓ u))
  else sqrtBendLabel α γ ℓ u * lineSqrtLeafOverR γ (R / sqrtBendLabel α γ ℓ u)

theorem sqrtJoinFamily_def (A : ℝ → ℝ → ℝ) (α γ ℓ u R : ℝ) :
    sqrtJoinFamily A α γ ℓ u R =
      if R ≤ ℓ + sqrtJoinScale γ * ℓ / 2 then A u R
      else if R < ℓ + 2 * sqrtJoinScale γ * ℓ then
        smoothedMin (sqrtJoinScale γ * ℓ / (10 * lineSqrtLeafSlope γ)) (A u R)
          (sqrtBendLabel α γ ℓ u * lineSqrtLeafOverR γ (R / sqrtBendLabel α γ ℓ u))
      else sqrtBendLabel α γ ℓ u * lineSqrtLeafOverR γ (R / sqrtBendLabel α γ ℓ u) :=
  (rfl)

/-- **The agreement with `A`.** The family `sqrtJoinFamily A α γ ℓ` is `A` for
`R ≤ ℓ + η ℓ / 2`, `η = sqrtJoinScale γ`. -/
theorem sqrtJoinFamily_of_le (A : ℝ → ℝ → ℝ) (hR : R ≤ ℓ + sqrtJoinScale γ * ℓ / 2) :
    sqrtJoinFamily A α γ ℓ u R = A u R := by
  rw [sqrtJoinFamily_def]
  split_ifs
  rfl

/-- The family `sqrtJoinFamily A α γ ℓ` is the dilated profile `ℓ̂ u Θ (R / ℓ̂ u)` for
`R ≥ ℓ + 2 η ℓ`, `η = sqrtJoinScale γ`, when `γ > 0` and `ℓ > 0`. -/
theorem sqrtJoinFamily_of_ge (A : ℝ → ℝ → ℝ) (hγ : 0 < γ) (hℓ : 0 < ℓ)
    (hR : ℓ + 2 * sqrtJoinScale γ * ℓ ≤ R) :
    sqrtJoinFamily A α γ ℓ u R =
      sqrtBendLabel α γ ℓ u * lineSqrtLeafOverR γ (R / sqrtBendLabel α γ ℓ u) := by
  have := mul_pos (sqrtJoinScale_pos hγ) hℓ
  rw [sqrtJoinFamily_def]
  split_ifs <;> first | rfl | linarith

/-- **The join.** Let `γ ∈ (0, 1 / 100]`, `ℓ > 0`, and let the leaf `A u` be the line
`R = ℓ' + d' r` on `[ℓ + 3 η ℓ / 8, ℓ + 3 η ℓ]`, with `d' ∈ [D / 2, 11 D / 20]`,
`ℓ' ∈ [ℓ - η ℓ / 20, ℓ + η ℓ / 100]` and `ℓ' - ℓ̂ u ∈ [9 η ℓ / 10, 101 η ℓ / 100]`. Then on that
interval the leaf `u` of `sqrtJoinFamily A α γ ℓ` is the smoothed minimum of width
`η ℓ / (10 D)` of `A u R` and `ℓ̂ u Θ (R / ℓ̂ u)`. Here `η = sqrtJoinScale γ`,
`D = lineSqrtLeafSlope γ` and `ℓ̂ = sqrtBendLabel α γ ℓ`. -/
theorem sqrtJoinFamily_eq_smoothedMin {A : ℝ → ℝ → ℝ} (hγ : γ ∈ Ioc 0 (1 / 100)) (hℓ : 0 < ℓ)
    (hd : d' ∈ Icc (lineSqrtLeafSlope γ / 2) (11 * lineSqrtLeafSlope γ / 20))
    (hℓ' : ℓ' ∈ Icc (ℓ - sqrtJoinScale γ * ℓ / 20) (ℓ + sqrtJoinScale γ * ℓ / 100))
    (hm : ℓ' - sqrtBendLabel α γ ℓ u ∈
      Icc (9 * sqrtJoinScale γ * ℓ / 10) (101 * sqrtJoinScale γ * ℓ / 100))
    (hA : ∀ R ∈ Icc (ℓ + 3 * sqrtJoinScale γ * ℓ / 8) (ℓ + 3 * sqrtJoinScale γ * ℓ),
      A u R = (R - ℓ') / d')
    (hR : R ∈ Icc (ℓ + 3 * sqrtJoinScale γ * ℓ / 8) (ℓ + 3 * sqrtJoinScale γ * ℓ)) :
    sqrtJoinFamily A α γ ℓ u R =
      smoothedMin (sqrtJoinScale γ * ℓ / (10 * lineSqrtLeafSlope γ)) (A u R)
        (sqrtBendLabel α γ ℓ u * lineSqrtLeafOverR γ (R / sqrtBendLabel α γ ℓ u)) := by
  have hD := lineSqrtLeafSlope_pos hγ.1
  have hE := mul_pos (sqrtJoinScale_pos hγ.1) hℓ
  have hw : 0 < sqrtJoinScale γ * ℓ / (10 * lineSqrtLeafSlope γ) := by positivity
  have hw₂ : sqrtJoinScale γ * ℓ / (10 * lineSqrtLeafSlope γ) ≤
      sqrtJoinScale γ * ℓ / (5 * lineSqrtLeafSlope γ) :=
    div_le_div_of_nonneg_left hE.le (by positivity) (by linarith)
  have hB := mul_lineSqrtLeafOverR_div_of_le_sqrtJoin hγ hℓ (sqrtJoin_label_ge hℓ'.1 hm.2) hR.2
  rw [hB, hA R hR]
  by_cases h₁ : R ≤ ℓ + sqrtJoinScale γ * ℓ / 2
  · rw [sqrtJoinFamily_of_le A h₁, hA R hR, smoothedMin_eq_left hw]
    linarith [sqrtJoin_gap_of_le hγ hℓ hd hℓ'.1 hm.1 h₁]
  by_cases h₂ : R < ℓ + 2 * sqrtJoinScale γ * ℓ
  · rw [sqrtJoinFamily_def]
    split_ifs
    rw [hA R hR, hB]
  · rw [not_lt] at h₂
    rw [sqrtJoinFamily_of_ge A hγ.1 hℓ h₂, hB, smoothedMin_eq_right hw]
    linarith [sqrtJoin_gap_of_ge hγ hℓ hd hℓ'.2 hm.2 h₂]

/-- **The agreement with the standard leaves.** For `γ ∈ (0, 1 / 100]`, `ℓ > 0` and a label
`ℓ̂ u ≥ ℓ - 106 η ℓ / 100`, the leaf `u` of `sqrtJoinFamily A α γ ℓ`, for any `A`, is the
standard leaf `√(R² - ℓ̂ u²) / 8` for `R ≥ ℓ̂ u √(1 + 16 γ²)`. Here `η = sqrtJoinScale γ` and
`ℓ̂ = sqrtBendLabel α γ ℓ`; the hypotheses on the line of `sqrtJoinFamily_eq_smoothedMin` give
the bound on the label by `sqrtJoin_label_ge`. -/
theorem sqrtJoinFamily_eq_sqrt (A : ℝ → ℝ → ℝ) (hγ : γ ∈ Ioc 0 (1 / 100)) (hℓ : 0 < ℓ)
    (hm : ℓ - 106 * (sqrtJoinScale γ * ℓ) / 100 ≤ sqrtBendLabel α γ ℓ u)
    (hR : sqrtBendLabel α γ ℓ u * √(1 + 16 * γ ^ 2) ≤ R) :
    sqrtJoinFamily A α γ ℓ u R = √(R ^ 2 - sqrtBendLabel α γ ℓ u ^ 2) / 8 := by
  set m := sqrtBendLabel α γ ℓ u
  have hη := sqrtJoinScale_le hγ
  have hη₀ := sqrtJoinScale_pos hγ.1
  have hγ₂ : γ ^ 2 ≤ 1 / 10000 := by nlinarith [hγ.1, hγ.2]
  have hm₀ : 0 < m := sqrtJoin_label_pos hγ hℓ hm
  have hs : 1 + 7 * γ ^ 2 ≤ √(1 + 16 * γ ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg γ, mul_le_mul_of_nonneg_left hγ₂ (sq_nonneg γ)])
  have hR' : ℓ + 2 * sqrtJoinScale γ * ℓ ≤ R := by
    have h₁ : m * (1 + 7 * γ ^ 2) ≤ R := (mul_le_mul_of_nonneg_left hs hm₀.le).trans hR
    have h₂ : (ℓ - 106 * (sqrtJoinScale γ * ℓ) / 100) * (1 + 7 * γ ^ 2) ≤ m * (1 + 7 * γ ^ 2) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    nlinarith [mul_pos hη₀ hℓ, mul_le_mul_of_nonneg_left hη (mul_pos hη₀ hℓ).le,
      mul_le_mul_of_nonneg_left hη hℓ.le]
  rw [sqrtJoinFamily_of_ge A hγ.1 hℓ hR', mul_lineSqrtLeafOverR_div_of_ge hγ hm₀ hR]

/-- Under the hypotheses of `sqrtJoinFamily_eq_sqrt` and `ℓ ≤ 1 + γ / 2`, the leaf `u` of
`sqrtJoinFamily A α γ ℓ` is the standard leaf `√(R² - ℓ̂ u²) / 8` for `R ≥ 1 + γ`. -/
theorem sqrtJoinFamily_eq_sqrt_of_one_add_le (A : ℝ → ℝ → ℝ) (hγ : γ ∈ Ioc 0 (1 / 100))
    (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1 + γ / 2)
    (hm : ℓ - 106 * (sqrtJoinScale γ * ℓ) / 100 ≤ sqrtBendLabel α γ ℓ u) (hR : 1 + γ ≤ R) :
    sqrtJoinFamily A α γ ℓ u R = √(R ^ 2 - sqrtBendLabel α γ ℓ u ^ 2) / 8 := by
  refine sqrtJoinFamily_eq_sqrt A hγ hℓ hm ?_
  obtain ⟨hγ₀, hγ₁⟩ := hγ
  have hm₁ := sqrtBendLabel_le hγ₀ hℓ.le α u
  have hs : √(1 + 16 * γ ^ 2) ≤ 1 + 8 * γ ^ 2 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg γ, pow_nonneg hγ₀.le 4]⟩
  calc sqrtBendLabel α γ ℓ u * √(1 + 16 * γ ^ 2) ≤ ℓ * (1 + 8 * γ ^ 2) :=
        mul_le_mul hm₁ hs (sqrt_nonneg _) hℓ.le
    _ ≤ (1 + γ / 2) * (1 + 8 * γ ^ 2) := by gcongr
    _ ≤ R := by nlinarith

/-! ### Smoothness -/

/-- **Smoothness.** Let `γ ∈ (0, 1 / 100]`, `ℓ > 0`, and `U` a set of labels on which the family
`A` is smooth over `U × (0, ∞)` and each leaf `A u` is the line `R = ℓ' u + d' u r` on
`[ℓ + 3 η ℓ / 8, ℓ + 3 η ℓ]`, with `d' u ∈ [D / 2, 11 D / 20]`,
`ℓ' u ∈ [ℓ - η ℓ / 20, ℓ + η ℓ / 100]` and `ℓ' u - ℓ̂ u ∈ [9 η ℓ / 10, 101 η ℓ / 100]`. Then
`sqrtJoinFamily A α γ ℓ` is smooth over `U × (0, ∞)`. Here `η = sqrtJoinScale γ`,
`D = lineSqrtLeafSlope γ` and `ℓ̂ = sqrtBendLabel α γ ℓ`. -/
theorem contDiffOn_uncurry_sqrtJoinFamily {A : ℝ → ℝ → ℝ} {U : Set ℝ} {ℓ' d' : ℝ → ℝ}
    (hγ : γ ∈ Ioc 0 (1 / 100)) (hℓ : 0 < ℓ)
    (hA : ContDiffOn ℝ ∞ (Function.uncurry A) (U ×ˢ Ioi 0))
    (hd : ∀ u ∈ U, d' u ∈ Icc (lineSqrtLeafSlope γ / 2) (11 * lineSqrtLeafSlope γ / 20))
    (hℓ' : ∀ u ∈ U,
      ℓ' u ∈ Icc (ℓ - sqrtJoinScale γ * ℓ / 20) (ℓ + sqrtJoinScale γ * ℓ / 100))
    (hm : ∀ u ∈ U, ℓ' u - sqrtBendLabel α γ ℓ u ∈
      Icc (9 * sqrtJoinScale γ * ℓ / 10) (101 * sqrtJoinScale γ * ℓ / 100))
    (hline : ∀ u ∈ U, ∀ R ∈ Icc (ℓ + 3 * sqrtJoinScale γ * ℓ / 8) (ℓ + 3 * sqrtJoinScale γ * ℓ),
      A u R = (R - ℓ' u) / d' u) :
    ContDiffOn ℝ ∞ (Function.uncurry (sqrtJoinFamily A α γ ℓ)) (U ×ˢ Ioi 0) := by
  rintro ⟨u, R⟩ hx
  have hu : u ∈ U := hx.1
  set S := U ×ˢ Ioi (0 : ℝ)
  set w := sqrtJoinScale γ * ℓ / (10 * lineSqrtLeafSlope γ)
  set B : ℝ × ℝ → ℝ := fun p ↦
    sqrtBendLabel α γ ℓ p.1 * lineSqrtLeafOverR γ (p.2 / sqrtBendLabel α γ ℓ p.1)
  have hE := mul_pos (sqrtJoinScale_pos hγ.1) hℓ
  have hm₀ : 0 < sqrtBendLabel α γ ℓ u := sqrtJoin_label_pos hγ hℓ
    (sqrtJoin_label_ge (hℓ' u hu).1 (hm u hu).2)
  have hlabel : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ sqrtBendLabel α γ ℓ p.1) (u, R) :=
    ((contDiff_sqrtBendLabel α γ ℓ).comp contDiff_fst).contDiffAt
  have hB : ContDiffAt ℝ ∞ B (u, R) :=
    hlabel.mul ((contDiff_lineSqrtLeafOverR hγ).contDiffAt.comp _
      (contDiffAt_snd.div hlabel hm₀.ne'))
  have hS : (u, R) ∈ S := hx
  have hnhds : ∀ {s : Set ℝ}, IsOpen s → R ∈ s → ∀ᶠ p in 𝓝[S] (u, R), p ∈ S ∧ p.2 ∈ s :=
    fun hs hRs ↦ eventually_mem_nhdsWithin.and
      (nhdsWithin_le_nhds ((hs.preimage continuous_snd).mem_nhds hRs))
  rcases lt_or_ge R (ℓ + sqrtJoinScale γ * ℓ / 2) with h₁ | h₁
  · refine (hA _ hx).congr_of_eventuallyEq_of_mem ?_ hS
    filter_upwards [hnhds isOpen_Iio h₁] with p hp
    exact sqrtJoinFamily_of_le A (le_of_lt hp.2)
  rcases lt_or_ge R (ℓ + 3 * sqrtJoinScale γ * ℓ) with h₂ | h₂
  · have hmem : R ∈ Ioo (ℓ + 3 * sqrtJoinScale γ * ℓ / 8) (ℓ + 3 * sqrtJoinScale γ * ℓ) :=
      ⟨by linarith, h₂⟩
    refine ((hA _ hx).smoothedMin hB.contDiffWithinAt w).congr_of_eventuallyEq_of_mem ?_ hS
    filter_upwards [hnhds isOpen_Ioo hmem] with p hp
    obtain ⟨⟨hpU, -⟩, hp⟩ := hp
    exact sqrtJoinFamily_eq_smoothedMin hγ hℓ (hd _ hpU) (hℓ' _ hpU) (hm _ hpU)
      (hline _ hpU) (Ioo_subset_Icc_self hp)
  · refine hB.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ hS
    have h₃ : R ∈ Ioi (ℓ + 2 * sqrtJoinScale γ * ℓ) := by
      rw [mem_Ioi]; nlinarith
    filter_upwards [hnhds isOpen_Ioi h₃] with p hp
    exact sqrtJoinFamily_of_ge A hγ.1 hℓ (le_of_lt hp.2)

/-- **Smoothness of each leaf.** Under the hypotheses of `sqrtJoinFamily_eq_smoothedMin`, if the
leaf `A u` is smooth on `(0, ∞)`, so is the leaf `u` of `sqrtJoinFamily A α γ ℓ`. -/
theorem contDiffOn_sqrtJoinFamily {A : ℝ → ℝ → ℝ} (hγ : γ ∈ Ioc 0 (1 / 100)) (hℓ : 0 < ℓ)
    (hAu : ContDiffOn ℝ ∞ (A u) (Ioi 0))
    (hd : d' ∈ Icc (lineSqrtLeafSlope γ / 2) (11 * lineSqrtLeafSlope γ / 20))
    (hℓ' : ℓ' ∈ Icc (ℓ - sqrtJoinScale γ * ℓ / 20) (ℓ + sqrtJoinScale γ * ℓ / 100))
    (hm : ℓ' - sqrtBendLabel α γ ℓ u ∈
      Icc (9 * sqrtJoinScale γ * ℓ / 10) (101 * sqrtJoinScale γ * ℓ / 100))
    (hA : ∀ R ∈ Icc (ℓ + 3 * sqrtJoinScale γ * ℓ / 8) (ℓ + 3 * sqrtJoinScale γ * ℓ),
      A u R = (R - ℓ') / d') :
    ContDiffOn ℝ ∞ (sqrtJoinFamily A α γ ℓ u) (Ioi 0) := by
  have hA' : ContDiffOn ℝ ∞ (Function.uncurry A) ({u} ×ˢ Ioi 0) :=
    (hAu.comp (s := {u} ×ˢ Ioi 0) contDiff_snd.contDiffOn fun p hp ↦ hp.2).congr fun p hp ↦ by
      obtain ⟨p₁, p₂⟩ := p
      obtain ⟨rfl, -⟩ := hp
      rw [Function.comp_apply, Function.uncurry_apply_pair]
  have h := contDiffOn_uncurry_sqrtJoinFamily (U := {u}) (ℓ' := fun _ ↦ ℓ') (d' := fun _ ↦ d')
    (α := α) hγ hℓ hA' (by rintro _ rfl; exact hd)
    (by rintro _ rfl; exact hℓ') (by rintro _ rfl; exact hm)
    (by rintro _ rfl; exact hA)
  simpa [Function.comp_def] using
    h.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun R hR ↦ ⟨rfl, hR⟩

/-! ### Margins, slopes and second derivatives past the line -/

/-- For `γ ∈ (0, 1 / 100]`, `η ≤ D⁴ / 200`, with `η = sqrtJoinScale γ` and
`D = lineSqrtLeafSlope γ`, as `b ≤ D`. -/
theorem sqrtJoinScale_le_lineSqrtLeafSlope_pow_four (hγ : γ ∈ Ioc 0 (1 / 100)) :
    sqrtJoinScale γ ≤ lineSqrtLeafSlope γ ^ 4 / 200 := by
  obtain ⟨hb, -⟩ := lineSqrtLeafSlope_mem_Icc hγ.1.le hγ.2
  have hb₀ := lineSqrtLeafQuadSlope_pos hγ.1
  have hD := lineSqrtLeafSlope_pos hγ.1
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb₀.le hb 3) hD.le
  rw [sqrtJoinScale_def]
  linarith [show lineSqrtLeafSlope γ * lineSqrtLeafSlope γ ^ 3 = lineSqrtLeafSlope γ ^ 4 by ring]

/-- Under the hypotheses of `sqrtJoinFamily_eq_smoothedMin`, near a point `R` of the open
interval `(ℓ + 3 η ℓ / 8, ℓ + 3 η ℓ)` the leaf `u` of `sqrtJoinFamily A α γ ℓ` is the smoothed
minimum of width `η ℓ / (10 D)` of the two lines `r = (R - ℓ') / d'` and `r = (R - ℓ̂ u) / D`.
Here `η = sqrtJoinScale γ`, `D = lineSqrtLeafSlope γ` and `ℓ̂ = sqrtBendLabel α γ ℓ`. -/
theorem sqrtJoinFamily_eventuallyEq_smoothedMin {A : ℝ → ℝ → ℝ} (hγ : γ ∈ Ioc 0 (1 / 100))
    (hℓ : 0 < ℓ)
    (hd : d' ∈ Icc (lineSqrtLeafSlope γ / 2) (11 * lineSqrtLeafSlope γ / 20))
    (hℓ' : ℓ' ∈ Icc (ℓ - sqrtJoinScale γ * ℓ / 20) (ℓ + sqrtJoinScale γ * ℓ / 100))
    (hm : ℓ' - sqrtBendLabel α γ ℓ u ∈
      Icc (9 * sqrtJoinScale γ * ℓ / 10) (101 * sqrtJoinScale γ * ℓ / 100))
    (hA : ∀ R ∈ Icc (ℓ + 3 * sqrtJoinScale γ * ℓ / 8) (ℓ + 3 * sqrtJoinScale γ * ℓ),
      A u R = (R - ℓ') / d')
    (hR : R ∈ Ioo (ℓ + 3 * sqrtJoinScale γ * ℓ / 8) (ℓ + 3 * sqrtJoinScale γ * ℓ)) :
    sqrtJoinFamily A α γ ℓ u =ᶠ[𝓝 R] fun R ↦
      smoothedMin (sqrtJoinScale γ * ℓ / (10 * lineSqrtLeafSlope γ)) ((R - ℓ') / d')
        ((R - sqrtBendLabel α γ ℓ u) / lineSqrtLeafSlope γ) := by
  filter_upwards [isOpen_Ioo.mem_nhds hR] with R' hR'
  have hR'' := Ioo_subset_Icc_self hR'
  rw [sqrtJoinFamily_eq_smoothedMin hγ hℓ hd hℓ' hm hA hR'', hA R' hR'',
    mul_lineSqrtLeafOverR_div_of_le_sqrtJoin hγ hℓ (sqrtJoin_label_ge hℓ'.1 hm.2) hR''.2]

/-- For `γ > 0`, `ℓ > 0` and `R > ℓ + 2 η ℓ`, `η = sqrtJoinScale γ`, near `R` the leaf `u` of
`sqrtJoinFamily A α γ ℓ` is the dilated profile `ℓ̂ u Θ (R / ℓ̂ u)`, with
`ℓ̂ = sqrtBendLabel α γ ℓ` and `Θ = lineSqrtLeafOverR γ`. -/
theorem sqrtJoinFamily_eventuallyEq_of_gt (A : ℝ → ℝ → ℝ) (hγ : 0 < γ) (hℓ : 0 < ℓ)
    (hR : ℓ + 2 * sqrtJoinScale γ * ℓ < R) :
    sqrtJoinFamily A α γ ℓ u =ᶠ[𝓝 R] fun R ↦
      sqrtBendLabel α γ ℓ u * lineSqrtLeafOverR γ (R / sqrtBendLabel α γ ℓ u) := by
  filter_upwards [isOpen_Ioi.mem_nhds hR] with R' hR'
  exact sqrtJoinFamily_of_ge A hγ hℓ hR'.le

/-- **The margin past the line.** Under the hypotheses of `sqrtJoinFamily_eq_smoothedMin`, for
every `R > ℓ + 3 η ℓ / 8` the leaf `r = ρ R` of `ρ = sqrtJoinFamily A α γ ℓ u` has the margin
`D² / 200` at the point over `R`, whatever `α`, in particular for `α = 0`. Here
`η = sqrtJoinScale γ` and `D = lineSqrtLeafSlope γ`. The dilated profile has the margin
`b² / 65 ≥ D² / 200` of `lineSqrtLeafOverR γ`, `b = lineSqrtLeafQuadSlope γ`, and on the
interval of the join the line of `A` has a margin of about `D² / 16`; the smoothed minimum keeps
`D² / 200`, as both slopes are at most `2 / D` there. -/
theorem isShapeLevelMarginAt_sqrtJoinFamily {A : ℝ → ℝ → ℝ} (hγ : γ ∈ Ioc 0 (1 / 100))
    (hℓ : 0 < ℓ)
    (hd : d' ∈ Icc (lineSqrtLeafSlope γ / 2) (11 * lineSqrtLeafSlope γ / 20))
    (hℓ' : ℓ' ∈ Icc (ℓ - sqrtJoinScale γ * ℓ / 20) (ℓ + sqrtJoinScale γ * ℓ / 100))
    (hm : ℓ' - sqrtBendLabel α γ ℓ u ∈
      Icc (9 * sqrtJoinScale γ * ℓ / 10) (101 * sqrtJoinScale γ * ℓ / 100))
    (hA : ∀ R ∈ Icc (ℓ + 3 * sqrtJoinScale γ * ℓ / 8) (ℓ + 3 * sqrtJoinScale γ * ℓ),
      A u R = (R - ℓ') / d')
    (hR : ℓ + 3 * sqrtJoinScale γ * ℓ / 8 < R) :
    IsShapeLevelMarginAt (lineSqrtLeafSlope γ ^ 2 / 200)
      (shapeGraphOverR (sqrtJoinFamily A α γ ℓ u)) (R ^ 2, sqrtJoinFamily A α γ ℓ u R ^ 2) := by
  have hD := lineSqrtLeafSlope_pos hγ.1
  have hη := sqrtJoinScale_pos hγ.1
  have hη₄ := sqrtJoinScale_le_lineSqrtLeafSlope_pow_four hγ
  have hD₁ : lineSqrtLeafSlope γ ≤ 2 / 25 := by
    linarith [(lineSqrtLeafSlope_mem_Icc hγ.1.le hγ.2).2, lineSqrtLeafQuadSlope_le hγ.2]
  set D := lineSqrtLeafSlope γ
  set η := sqrtJoinScale γ
  set m := sqrtBendLabel α γ ℓ u
  have hmℓ : m ≤ ℓ := sqrtBendLabel_le hγ.1 hℓ.le α u
  have hm₁ := sqrtJoin_label_ge hℓ'.1 hm.2
  have hm₀ : 0 < m := sqrtJoin_label_pos hγ hℓ hm₁
  have hEη : η ≤ 1 / 1000 := by
    have := sqrtJoinScale_le hγ; nlinarith [hγ.1, hγ.2]
  have hE := mul_pos hη hℓ
  have hR₀ : 0 < R := by nlinarith
  have hD2 : D ^ 2 ≤ 1 := by nlinarith
  -- The dilated profile `B` has the margin `b² / 65 ≥ D² / 200` of `lineSqrtLeafOverR γ`.
  set B : ℝ → ℝ := fun R ↦ m * lineSqrtLeafOverR γ (R / m) with hBdef
  have hBs : ContDiff ℝ 2 B :=
    contDiff_const.mul (((contDiff_lineSqrtLeafOverR hγ).of_le (by simp)).comp
      (contDiff_id.div_const m))
  have hBm : IsShapeLevelMarginAt (D ^ 2 / 200) (shapeGraphOverR B) (R ^ 2, B R ^ 2) := by
    have hRm : 1 < R / m := by rw [one_lt_div hm₀]; nlinarith
    have h := (isShapeLevelMarginAt_lineSqrtLeafOverR hγ hRm).shapeGraphOverR_rescale hm₀
      ((contDiff_lineSqrtLeafOverR hγ).contDiffAt.of_le (by simp)) (by positivity)
      (lineSqrtLeafOverR_pos hγ hRm)
    rw [mul_div_cancel₀ R hm₀.ne'] at h
    refine h.mono ?_
    have := pow_le_pow_left₀ hD.le (lineSqrtLeafSlope_le_mul_lineSqrtLeafQuadSlope hγ) 2
    nlinarith
  obtain ⟨hd₁, hd₂⟩ := hd
  have hd₀ : 0 < d' := by linarith
  rcases lt_or_ge R (ℓ + 3 * η * ℓ) with h₃ | h₃
  · have heq : sqrtJoinFamily A α γ ℓ u =ᶠ[𝓝 R] fun R ↦
        smoothedMin (η * ℓ / (10 * D)) ((R - ℓ') / d') (B R) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hR, h₃⟩] with R' hR'
      have hR'' := Ioo_subset_Icc_self hR'
      rw [sqrtJoinFamily_eq_smoothedMin hγ hℓ ⟨hd₁, hd₂⟩ hℓ' hm hA hR'', hA R' hR'']
    rw [heq.eq_of_nhds]
    refine IsShapeLevelMarginAt.congr_of_eventuallyEq ?_ (heq.shapeGraphOverR hR₀.le _)
    have hw : 0 < η * ℓ / (10 * D) := by positivity
    have hBR : B R = (R - m) / D := mul_lineSqrtLeafOverR_div_of_le_sqrtJoin hγ hℓ hm₁ h₃.le
    have e₁ : deriv (fun R ↦ (R - ℓ') / d') R = 1 / d' := by simp
    have hB' : deriv B R ∈ Icc (1 / 8) (1 / D) := by
      rw [hBdef, deriv_const_mul_comp_div_const hm₀.ne']
      exact deriv_lineSqrtLeafOverR_mem_Icc hγ _
    have hinv : 1 / d' ≤ 2 / D := by
      rw [div_le_div_iff₀ hd₀ hD]; linarith
    have hD4 : D ^ 4 / 16 ≤ d' ^ 4 := by
      linarith [pow_le_pow_left₀ (by positivity) hd₁ 4, show (D / 2) ^ 4 = D ^ 4 / 16 by ring]
    have hℓ'₀ : 0 < ℓ' := by nlinarith [hℓ'.1]
    refine isShapeLevelMarginAt_shapeGraphOverR_smoothedMin_of_imp (by fun_prop)
      hBs.contDiffAt hR₀ hw (by positivity) (fun _ ↦ ?_) (fun _ ↦ hBm)
      (fun _ ↦ ⟨?_, ?_, ?_, ?_, ?_⟩)
    · -- The line of `A`, with `θ = 1 / 2`.
      refine (isShapeLevelMarginAt_shapeGraphOverR_linear (θ := 1 / 2) hℓ'₀ hd₀
        (by nlinarith [hℓ'.2]) ?_).mono ?_
      · nlinarith [hℓ'.1, mul_le_mul_of_nonneg_right hη₄ hℓ.le,
          mul_le_mul_of_nonneg_left hD4 hℓ'₀.le]
      · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have h1 : (D / 2) ^ 2 ≤ d' ^ 2 := pow_le_pow_left₀ (by positivity) hd₁ 2
        have h2 : d' ^ 2 ≤ 1 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg D)]
    · rw [div_le_div_iff₀ (by positivity) hd₀]
      nlinarith [hℓ'.2, mul_le_mul_of_nonneg_left hd₂ hE.le]
    · rw [hBR, div_le_div_iff₀ (by positivity) hD]
      nlinarith
    · rw [e₁]
      have h1 : (1 / d') ^ 2 ≤ (2 / D) ^ 2 := pow_le_pow_left₀ (by positivity) hinv 2
      have h2 : D ^ 2 * (2 / D) ^ 2 = 4 := by field_simp; ring
      nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg D)]
    · have h1 : deriv B R ^ 2 ≤ (1 / D) ^ 2 :=
        pow_le_pow_left₀ (by linarith [hB'.1]) hB'.2 2
      have h2 : D ^ 2 * (1 / D) ^ 2 = 1 := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg D)]
    · rw [e₁, abs_of_pos (by positivity), abs_of_pos (by linarith [hB'.1])]
      have h1 : η * ℓ / (10 * D) * (1 / d' + deriv B R) ≤ η * ℓ / (10 * D) * (3 / D) := by
        gcongr; linarith [hB'.2, show 2 / D + 1 / D = 3 / D by ring]
      have h2 : η * ℓ / (10 * D) * (3 / D) = 3 * (η * ℓ) / (10 * D ^ 2) := by field_simp
      have h3 : 3 * (η * ℓ) / (10 * D ^ 2) ≤ ℓ := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right hη₄ hℓ.le, pow_pos hD 2]
      nlinarith
  · have heq := sqrtJoinFamily_eventuallyEq_of_gt A (α := α) (u := u) (R := R) hγ.1 hℓ
      (by nlinarith)
    rw [heq.eq_of_nhds]
    exact hBm.congr_of_eventuallyEq (heq.shapeGraphOverR hR₀.le _)

/-- For `γ ∈ (0, 1 / 100]`, `ℓ > 0` and a label `ℓ̂ u ≥ ℓ - 106 η ℓ / 100`, the leaf `u` of
`sqrtJoinFamily A α γ ℓ` is the standard leaf `√(R² - ℓ̂ u²) / 8` for `R > ℓ̂ u √(1 + 9 γ²)`,
an open set that contains the range of `sqrtJoinFamily_eq_sqrt`. -/
private theorem sqrtJoinFamily_eq_sqrt_of_gt (A : ℝ → ℝ → ℝ) (hγ : γ ∈ Ioc 0 (1 / 100))
    (hℓ : 0 < ℓ) (hm : ℓ - 106 * (sqrtJoinScale γ * ℓ) / 100 ≤ sqrtBendLabel α γ ℓ u)
    (hR : sqrtBendLabel α γ ℓ u * √(1 + 9 * γ ^ 2) < R) :
    sqrtJoinFamily A α γ ℓ u R = √(R ^ 2 - sqrtBendLabel α γ ℓ u ^ 2) / 8 := by
  set m := sqrtBendLabel α γ ℓ u with hmdef
  have hη := sqrtJoinScale_le hγ
  have hη₀ := sqrtJoinScale_pos hγ.1
  have hγ₂ : γ ^ 2 ≤ 1 / 10000 := by nlinarith [hγ.1, hγ.2]
  have hm₀ : 0 < m := sqrtJoin_label_pos hγ hℓ hm
  have hs : 1 + 4 * γ ^ 2 ≤ √(1 + 9 * γ ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg γ, mul_le_mul_of_nonneg_left hγ₂ (sq_nonneg γ)])
  have hR' : ℓ + 2 * sqrtJoinScale γ * ℓ ≤ R := by
    have h₁ : m * (1 + 4 * γ ^ 2) ≤ R := (mul_le_mul_of_nonneg_left hs hm₀.le).trans hR.le
    have h₂ : (ℓ - 106 * (sqrtJoinScale γ * ℓ) / 100) * (1 + 4 * γ ^ 2) ≤ m * (1 + 4 * γ ^ 2) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    nlinarith [mul_pos hη₀ hℓ, mul_le_mul_of_nonneg_left hη (mul_pos hη₀ hℓ).le,
      mul_le_mul_of_nonneg_left hη hℓ.le]
  rw [sqrtJoinFamily_of_ge A hγ.1 hℓ hR', ← hmdef]
  have hRm : √(1 + 9 * γ ^ 2) < R / m := by rwa [lt_div_iff₀ hm₀, mul_comm]
  have h1 : 1 ≤ √(1 + 9 * γ ^ 2) := one_le_sqrt.2 (by nlinarith)
  have hR2 : 1 + 9 * γ ^ 2 ≤ (R / m) ^ 2 := by
    nlinarith [h1, sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + 9 * γ ^ 2)]
  have hsq := sq_sqrt (by nlinarith : (0 : ℝ) ≤ (R / m) ^ 2 - 1)
  have hr : 3 * γ / 8 ≤ √((R / m) ^ 2 - 1) / 8 := by
    rw [le_div_iff₀ (by norm_num)]
    exact Real.le_sqrt_of_sq_le (by nlinarith [hγ.1])
  have hΘ : lineSqrtLeafOverR γ (R / m) = √((R / m) ^ 2 - 1) / 8 := by
    refine (lineSqrtLeafOverR_eq_iff hγ).2 ?_
    rw [lineSqrtLeaf_eq_sqrt_of_three_eighths_le hγ hr, div_pow, hsq,
      show 1 + 64 * (((R / m) ^ 2 - 1) / 8 ^ 2) = (R / m) ^ 2 by ring, sqrt_sq (by linarith)]
  rw [hΘ, show (R / m) ^ 2 - 1 = (R ^ 2 - m ^ 2) / m ^ 2 by field_simp,
    sqrt_div' _ (sq_nonneg m), sqrt_sq hm₀.le]
  field_simp

/-- **The margin of the standard part.** For `γ ∈ (0, 1 / 100]`, `ℓ > 0` and a label
`ℓ̂ u ≥ ℓ - 106 η ℓ / 100`, `η = sqrtJoinScale γ`, the leaf `r = ρ R` of
`ρ = sqrtJoinFamily A α γ ℓ u`, for any `A`, has the margin `63 / 128` at the point over every
`R ≥ ℓ̂ u √(1 + 16 γ²)`, where it is the standard leaf (`sqrtJoinFamily_eq_sqrt`). -/
theorem isShapeLevelMarginAt_sqrtJoinFamily_of_ge (A : ℝ → ℝ → ℝ) (hγ : γ ∈ Ioc 0 (1 / 100))
    (hℓ : 0 < ℓ) (hm : ℓ - 106 * (sqrtJoinScale γ * ℓ) / 100 ≤ sqrtBendLabel α γ ℓ u)
    (hR : sqrtBendLabel α γ ℓ u * √(1 + 16 * γ ^ 2) ≤ R) :
    IsShapeLevelMarginAt (63 / 128) (shapeGraphOverR (sqrtJoinFamily A α γ ℓ u))
      (R ^ 2, sqrtJoinFamily A α γ ℓ u R ^ 2) := by
  set m := sqrtBendLabel α γ ℓ u
  have hm₀ : 0 < m := sqrtJoin_label_pos hγ hℓ hm
  have hs : √(1 + 9 * γ ^ 2) < √(1 + 16 * γ ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith [pow_pos hγ.1 2])
  have h₁ : m * √(1 + 9 * γ ^ 2) < R := (mul_lt_mul_of_pos_left hs hm₀).trans_le hR
  have h₂ : m < R := by
    have : 1 ≤ √(1 + 9 * γ ^ 2) := one_le_sqrt.2 (by nlinarith)
    nlinarith
  have heq : sqrtJoinFamily A α γ ℓ u =ᶠ[𝓝 R] fun R ↦ √(R ^ 2 - m ^ 2) / 8 := by
    filter_upwards [isOpen_Ioi.mem_nhds h₁] with R' hR'
    exact sqrtJoinFamily_eq_sqrt_of_gt A hγ hℓ hm hR'
  rw [heq.eq_of_nhds]
  exact (isShapeLevelMarginAt_shapeGraphOverR_sqrt_sq_sub (by linarith) (by nlinarith)
    ).congr_of_eventuallyEq (heq.shapeGraphOverR (by linarith) _)

/-- **The slopes past the line.** Under the hypotheses of `sqrtJoinFamily_eq_smoothedMin`, for
every `R > ℓ + 3 η ℓ / 8` the slope of the leaf `u` of `sqrtJoinFamily A α γ ℓ` at `R` lies in
`[1 / 8, 2 / D]`: on the join it lies between the slopes `1 / d'` and `1 / D` of the two lines,
and beyond it is that of `lineSqrtLeafOverR γ`. Here `η = sqrtJoinScale γ` and
`D = lineSqrtLeafSlope γ`. -/
theorem deriv_sqrtJoinFamily_mem_Icc {A : ℝ → ℝ → ℝ} (hγ : γ ∈ Ioc 0 (1 / 100)) (hℓ : 0 < ℓ)
    (hd : d' ∈ Icc (lineSqrtLeafSlope γ / 2) (11 * lineSqrtLeafSlope γ / 20))
    (hℓ' : ℓ' ∈ Icc (ℓ - sqrtJoinScale γ * ℓ / 20) (ℓ + sqrtJoinScale γ * ℓ / 100))
    (hm : ℓ' - sqrtBendLabel α γ ℓ u ∈
      Icc (9 * sqrtJoinScale γ * ℓ / 10) (101 * sqrtJoinScale γ * ℓ / 100))
    (hA : ∀ R ∈ Icc (ℓ + 3 * sqrtJoinScale γ * ℓ / 8) (ℓ + 3 * sqrtJoinScale γ * ℓ),
      A u R = (R - ℓ') / d')
    (hR : ℓ + 3 * sqrtJoinScale γ * ℓ / 8 < R) :
    deriv (sqrtJoinFamily A α γ ℓ u) R ∈ Icc (1 / 8) (2 / lineSqrtLeafSlope γ) := by
  have hD := lineSqrtLeafSlope_pos hγ.1
  have hD₁ : lineSqrtLeafSlope γ ≤ 2 / 25 := by
    linarith [(lineSqrtLeafSlope_mem_Icc hγ.1.le hγ.2).2, lineSqrtLeafQuadSlope_le hγ.2]
  have hm₀ := sqrtJoin_label_pos hγ hℓ (sqrtJoin_label_ge hℓ'.1 hm.2)
  have hE := mul_pos (sqrtJoinScale_pos hγ.1) hℓ
  have hD₃ : 1 / lineSqrtLeafSlope γ ≤ 2 / lineSqrtLeafSlope γ :=
    div_le_div_of_nonneg_right (by norm_num) hD.le
  rcases lt_or_ge R (ℓ + 3 * sqrtJoinScale γ * ℓ) with h₃ | h₃
  · have hd₀ : 0 < d' := by linarith [hd.1]
    have h₁ : DifferentiableAt ℝ (fun R ↦ (R - ℓ') / d') R := by fun_prop
    have h₂ : DifferentiableAt ℝ (fun R ↦ (R - sqrtBendLabel α γ ℓ u) / lineSqrtLeafSlope γ) R :=
      by fun_prop
    have e₁ : deriv (fun R ↦ (R - ℓ') / d') R = 1 / d' := by simp
    have e₂ : deriv (fun R ↦ (R - sqrtBendLabel α γ ℓ u) / lineSqrtLeafSlope γ) R =
        1 / lineSqrtLeafSlope γ := by simp
    have hlo := min_deriv_le_deriv_smoothedMin
      (δ := sqrtJoinScale γ * ℓ / (10 * lineSqrtLeafSlope γ)) h₁ h₂
    have hhi := deriv_smoothedMin_le_max
      (δ := sqrtJoinScale γ * ℓ / (10 * lineSqrtLeafSlope γ)) h₁ h₂
    rw [e₁, e₂] at hlo hhi
    have hd₁ : 1 / 8 ≤ 1 / d' := one_div_le_one_div_of_le hd₀ (by linarith [hd.2])
    have hd₂ : 1 / d' ≤ 2 / lineSqrtLeafSlope γ := by
      rw [div_le_div_iff₀ hd₀ hD]; linarith [hd.1]
    have hD₂ : 1 / 8 ≤ 1 / lineSqrtLeafSlope γ := one_div_le_one_div_of_le hD (by linarith)
    rw [(sqrtJoinFamily_eventuallyEq_smoothedMin hγ hℓ hd hℓ' hm hA ⟨hR, h₃⟩).deriv_eq]
    exact ⟨(le_min hd₁ hD₂).trans hlo, hhi.trans (max_le hd₂ hD₃)⟩
  · rw [(sqrtJoinFamily_eventuallyEq_of_gt A (R := R) hγ.1 hℓ (by nlinarith)).deriv_eq,
      deriv_const_mul_comp_div_const hm₀.ne']
    obtain ⟨h₁, h₂⟩ := deriv_lineSqrtLeafOverR_mem_Icc hγ (R / sqrtBendLabel α γ ℓ u)
    exact ⟨h₁, h₂.trans hD₃⟩

/-- **The second derivative on the join.** Under the hypotheses of
`sqrtJoinFamily_eq_smoothedMin`, let `w₀ = η ℓ / (10 D)` be the width of the join and `C` a
bound `(smoothedAbs w₀)'' ≤ C / w₀` (`exists_forall_iteratedDeriv_two_smoothedAbs_le`). Then on
the open interval `(ℓ + 3 η ℓ / 8, ℓ + 3 η ℓ)` the second derivative of the leaf `u` of
`sqrtJoinFamily A α γ ℓ` is at most `C (2 / D)² / (2 w₀)` in absolute value: both pieces are
lines there, whose slopes differ by at most `2 / D`. Here `η = sqrtJoinScale γ` and
`D = lineSqrtLeafSlope γ`. -/
theorem abs_iteratedDeriv_two_sqrtJoinFamily_le {A : ℝ → ℝ → ℝ} {C : ℝ}
    (hγ : γ ∈ Ioc 0 (1 / 100)) (hℓ : 0 < ℓ)
    (hd : d' ∈ Icc (lineSqrtLeafSlope γ / 2) (11 * lineSqrtLeafSlope γ / 20))
    (hℓ' : ℓ' ∈ Icc (ℓ - sqrtJoinScale γ * ℓ / 20) (ℓ + sqrtJoinScale γ * ℓ / 100))
    (hm : ℓ' - sqrtBendLabel α γ ℓ u ∈
      Icc (9 * sqrtJoinScale γ * ℓ / 10) (101 * sqrtJoinScale γ * ℓ / 100))
    (hA : ∀ R ∈ Icc (ℓ + 3 * sqrtJoinScale γ * ℓ / 8) (ℓ + 3 * sqrtJoinScale γ * ℓ),
      A u R = (R - ℓ') / d')
    (hC : ∀ t, iteratedDeriv 2
      (smoothedAbs (sqrtJoinScale γ * ℓ / (10 * lineSqrtLeafSlope γ))) t ≤
        C / (sqrtJoinScale γ * ℓ / (10 * lineSqrtLeafSlope γ)))
    (hR : R ∈ Ioo (ℓ + 3 * sqrtJoinScale γ * ℓ / 8) (ℓ + 3 * sqrtJoinScale γ * ℓ)) :
    |iteratedDeriv 2 (sqrtJoinFamily A α γ ℓ u) R| ≤
      C * (2 / lineSqrtLeafSlope γ) ^ 2 /
        (2 * (sqrtJoinScale γ * ℓ / (10 * lineSqrtLeafSlope γ))) := by
  have hD := lineSqrtLeafSlope_pos hγ.1
  have hE := mul_pos (sqrtJoinScale_pos hγ.1) hℓ
  set D := lineSqrtLeafSlope γ
  set w := sqrtJoinScale γ * ℓ / (10 * D)
  have hw : 0 < w := by positivity
  have hd₀ : 0 < d' := by linarith [hd.1]
  have hline : ∀ c e : ℝ, iteratedDeriv 2 (fun R ↦ (R - c) / e) R = 0 := fun c e ↦ by
    rw [show (fun R ↦ (R - c) / e) = fun R ↦ -c / e + e⁻¹ * R by funext R; field_simp; ring,
      iteratedDeriv_two_linear]
  rw [(sqrtJoinFamily_eventuallyEq_smoothedMin hγ hℓ hd hℓ' hm hA hR).iteratedDeriv_eq 2,
    iteratedDeriv_two_smoothedMin_weighted (by fun_prop) (by fun_prop), hline, hline]
  have e₁ : deriv (fun R ↦ (R - ℓ') / d') R = 1 / d' := by simp
  have e₂ : deriv (fun R ↦ (R - sqrtBendLabel α γ ℓ u) / D) R = 1 / D := by simp
  rw [e₁, e₂]
  set s := iteratedDeriv 2 (smoothedAbs w) ((R - sqrtBendLabel α γ ℓ u) / D - (R - ℓ') / d')
  have hs₀ : 0 ≤ s := iteratedDeriv_two_smoothedAbs_nonneg hw.le _
  have hlo : 1 / D ≤ 1 / d' := one_div_le_one_div_of_le hd₀ (by linarith [hd.2])
  have hhi : 1 / d' ≤ 2 / D := by rw [div_le_div_iff₀ hd₀ hD]; linarith [hd.1]
  have hsq : (1 / d' - 1 / D) ^ 2 ≤ (2 / D) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith [one_div_pos.2 hD]) 2
  have hs₁ : s ≤ C / w := hC _
  have h := mul_le_mul hs₁ hsq (sq_nonneg _) (hs₀.trans hs₁)
  rw [show C * (2 / D) ^ 2 / (2 * w) = C / w * (2 / D) ^ 2 / 2 by field_simp, abs_le]
  constructor <;> nlinarith [mul_nonneg hs₀ (sq_nonneg (1 / d' - 1 / D))]

/-- **The slope beyond the join.** For `γ > 0`, `ℓ > 0`, `ℓ̂ u ≠ 0` and
`R > ℓ + 2 η ℓ`, the slope of the leaf `u` of `sqrtJoinFamily A α γ ℓ` at `R` is
`Θ' (R / ℓ̂ u)`. Here `η = sqrtJoinScale γ`, `ℓ̂ = sqrtBendLabel α γ ℓ` and
`Θ = lineSqrtLeafOverR γ`. -/
theorem deriv_sqrtJoinFamily_of_gt (A : ℝ → ℝ → ℝ) (hγ : 0 < γ) (hℓ : 0 < ℓ)
    (hm : sqrtBendLabel α γ ℓ u ≠ 0) (hR : ℓ + 2 * sqrtJoinScale γ * ℓ < R) :
    deriv (sqrtJoinFamily A α γ ℓ u) R =
      deriv (lineSqrtLeafOverR γ) (R / sqrtBendLabel α γ ℓ u) := by
  rw [(sqrtJoinFamily_eventuallyEq_of_gt A hγ hℓ hR).deriv_eq, deriv_const_mul_comp_div_const hm]

/-- **The second derivative beyond the join.** For `γ > 0`, `ℓ > 0` and
`R > ℓ + 2 η ℓ`, the second derivative of the leaf `u` of `sqrtJoinFamily A α γ ℓ` at `R` is
`Θ'' (R / ℓ̂ u) / ℓ̂ u`, which is nonpositive for `ℓ̂ u > 0`
(`iteratedDeriv_two_lineSqrtLeafOverR_nonpos`). Here `η = sqrtJoinScale γ`,
`ℓ̂ = sqrtBendLabel α γ ℓ` and `Θ = lineSqrtLeafOverR γ`. -/
theorem iteratedDeriv_two_sqrtJoinFamily_of_gt (A : ℝ → ℝ → ℝ) (hγ : 0 < γ) (hℓ : 0 < ℓ)
    (hR : ℓ + 2 * sqrtJoinScale γ * ℓ < R) :
    iteratedDeriv 2 (sqrtJoinFamily A α γ ℓ u) R =
      iteratedDeriv 2 (lineSqrtLeafOverR γ) (R / sqrtBendLabel α γ ℓ u) /
        sqrtBendLabel α γ ℓ u := by
  rw [(sqrtJoinFamily_eventuallyEq_of_gt A hγ hℓ hR).iteratedDeriv_eq 2,
    iteratedDeriv_const_mul_field, iteratedDeriv_comp_div_const]
  simp only [smul_eq_mul]
  rcases eq_or_ne (sqrtBendLabel α γ ℓ u) 0 with h | h
  · simp [h]
  · field_simp

end SymplecticGeometry

end
