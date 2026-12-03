/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.SqrtBendFamily

import SymplecticGeometry.Analysis.Calculus.IteratedDeriv.Lemmas
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.SpecialMargin

/-!
# A line of slope `d'` joined to the standard leaf

For `γ' ∈ (0, 1 / 100]` write `b' = lineSqrtLeafQuadSlope γ'`, `D' = lineSqrtLeafSlope γ'`,
`η' = sqrtJoinScale γ'` and `Θ_{γ'} = lineSqrtLeafOverR γ'` for the profile over `y` from the
line `y = 1 + D' r` to the standard leaf `r = √(y² - 1) / 8`. This file joins the line
`y = ℓ' + d' r` of slope `d' = D' / 2` to `Θ_{γ'}`, for `ℓ'` near
`ℓ₁ = 1 / (1 - η')`, through the family `sqrtJoinFamily` at `α = 0`, whose label is then
`ℓ₁ (1 - η') = 1`.

* `SymplecticGeometry.lineSqrtJoinSlope γ'` is the slope `d' = D' / 2` and
  `SymplecticGeometry.lineSqrtJoinCenter γ'` the height `ℓ₁ = 1 / (1 - η')` around which the join
  takes place.
* `SymplecticGeometry.lineSqrtJoin γ' ℓ' y` is
  `sqrtJoinFamily (fun ℓ'' R ↦ (R - ℓ'') / d') 0 γ' ℓ₁ ℓ' y`.
* For `γ' ∈ (0, 1 / 100]`, `ℓ₁` lies in the range of the labels `ℓ'` below
  (`SymplecticGeometry.lineSqrtJoinCenter_mem_Icc`), and `1 < ℓ₁ (1 + η' / 2) ≤ √(1 + 16 γ'²)`
  (`SymplecticGeometry.one_lt_lineSqrtJoinCenter_mul`,
  `SymplecticGeometry.lineSqrtJoinCenter_mul_le_sqrt`).

For `γ' ∈ (0, 1 / 100]` and `ℓ' ∈ [ℓ₁ (1 - η' / 20), ℓ₁ (1 + η' / 100)]`:

* it is the line `(y - ℓ') / d'` for `y ≤ ℓ₁ (1 + η' / 2)`, for every real `y`
  (`SymplecticGeometry.lineSqrtJoin_of_le`), the smoothed minimum of width `η' ℓ₁ / (10 D')` of
  the line and `Θ_{γ'}` on `[ℓ₁ (1 + 3 η' / 8), ℓ₁ (1 + 3 η')]`
  (`SymplecticGeometry.lineSqrtJoin_eq_smoothedMin`), and `Θ_{γ'}` for `y ≥ ℓ₁ (1 + 2 η')`
  (`SymplecticGeometry.lineSqrtJoin_of_ge`);
* `ℓ' + d' ⁴ / 30 < ℓ₁ (1 + η' / 2)`
  (`SymplecticGeometry.add_lineSqrtJoinSlope_pow_four_div_lt`), so it is the line on
  `(ℓ', ℓ' + d' ⁴ / 30]`, where its leaf has the margin `2 d' ² / 5`
  (`SymplecticGeometry.isShapeLevelMarginAt_lineSqrtJoin_of_mem_Ioc`, from
  `SymplecticGeometry.isShapeLevelMarginAt_linear` with `θ = 1 / 30`);
* it is the standard leaf `√(y² - 1) / 8` for `y ≥ √(1 + 9 γ'²)`
  (`SymplecticGeometry.lineSqrtJoin_eq_sqrt`);
* it is smooth in `y` on `(0, ∞)` (`SymplecticGeometry.contDiffOn_lineSqrtJoin`).

Write `ρ = lineSqrtJoin γ' ℓ'`. For the same `γ'` and `ℓ'`, the first-order bounds are:

* `ρ ≤ Θ_{γ'}` everywhere (`SymplecticGeometry.lineSqrtJoin_le_lineSqrtLeafOverR`), so
  `ρ y ≤ (y - 1) / D'` (`SymplecticGeometry.lineSqrtJoin_le_sub_one_div`, from
  `SymplecticGeometry.lineSqrtLeafOverR_le_sub_one_div`), and `ρ ≤ γ' / 2` up to
  `√(1 + 16 γ'²)` (`SymplecticGeometry.lineSqrtJoin_le_div_two`);
* the slope lies in `[1 / 8, 1 / γ']` (`SymplecticGeometry.deriv_lineSqrtJoin_mem_Icc`), and
  `ρ y > 0` for `y > ℓ'` (`SymplecticGeometry.lineSqrtJoin_pos`);
* for `y > ℓ'`, the leaf over `y` has the margin `γ'² / 13`
  (`SymplecticGeometry.isShapeLevelMarginAt_lineSqrtJoin`), `63 / 128` from `√(1 + 16 γ'²)` on
  (`SymplecticGeometry.isShapeLevelMarginAt_lineSqrtJoin_of_ge`), and
  `ρ ρ' ≤ y / γ'²` (`SymplecticGeometry.lineSqrtJoin_mul_deriv_le`);
* the log-slope `y ρ' / ρ` is at least `12` on `(ℓ', √(1 + 16 γ'²)]`
  (`SymplecticGeometry.twelve_le_mul_deriv_lineSqrtJoin_div`).

For an absolute `C`, `ρ y |ρ''(y)| ≤ C / γ'²` for every `y`
(`SymplecticGeometry.exists_lineSqrtJoin_mul_abs_iteratedDeriv_two_le`): `ρ''` vanishes on the
line (`SymplecticGeometry.iteratedDeriv_two_lineSqrtJoin_of_lt`), is bounded on the join by
`abs_iteratedDeriv_two_sqrtJoinFamily_le`, and beyond the join `ρ'' = Θ_{γ'}''`
(`SymplecticGeometry.iteratedDeriv_two_lineSqrtJoin_of_gt`), with `ρ = Θ_{γ'}` there, whose bound
is `exists_lineSqrtLeafOverR_mul_abs_iteratedDeriv_two_le`.
`SymplecticGeometry.exists_lineSqrtJoin_bounds` collects, for one such `C`, all the bounds above
at every `y > ℓ'`.

Smoothness in the parameters `(γ', ℓ')` and the agreement with `bendSqrtFamily` at one point of
the parameters are not part of this file.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.7, Lemma 4.19 and Remark 4.20 for the pieces; Propositions 4.33 and 4.34 for putting them
  together; Proposition 4.30 for the margins. The explicit join is that of the design.
-/

public section

noncomputable section

namespace SymplecticGeometry

open Real Set Filter Topology
open scoped ContDiff

variable {γ' ℓ' y : ℝ}

/-! ### The constants -/

/-- The slope `d' = D' / 2` of the line of `lineSqrtJoin γ'`, with `D' = lineSqrtLeafSlope γ'`. -/
def lineSqrtJoinSlope (γ' : ℝ) : ℝ := lineSqrtLeafSlope γ' / 2

theorem lineSqrtJoinSlope_def (γ' : ℝ) : lineSqrtJoinSlope γ' = lineSqrtLeafSlope γ' / 2 :=
  (rfl)

/-- The height `ℓ₁ = 1 / (1 - η')`, `η' = sqrtJoinScale γ'`, around which `lineSqrtJoin γ'` joins
its line to `lineSqrtLeafOverR γ'`: the label `ℓ₁ (1 - η')` of `sqrtJoinFamily` at `α = 0` is
then `1`. -/
def lineSqrtJoinCenter (γ' : ℝ) : ℝ := 1 / (1 - sqrtJoinScale γ')

theorem lineSqrtJoinCenter_def (γ' : ℝ) : lineSqrtJoinCenter γ' = 1 / (1 - sqrtJoinScale γ') :=
  (rfl)

theorem lineSqrtJoinSlope_pos (hγ : 0 < γ') : 0 < lineSqrtJoinSlope γ' := by
  rw [lineSqrtJoinSlope_def]; linarith [lineSqrtLeafSlope_pos hγ]

/-- The slope `d' = D' / 2` lies in the range `[D' / 2, 11 D' / 20]` of slopes of the line in
`sqrtJoinFamily_eq_smoothedMin`, for `γ' > 0`. -/
theorem lineSqrtJoinSlope_mem_Icc (hγ : 0 < γ') :
    lineSqrtJoinSlope γ' ∈ Icc (lineSqrtLeafSlope γ' / 2) (11 * lineSqrtLeafSlope γ' / 20) := by
  rw [lineSqrtJoinSlope_def]
  have := lineSqrtLeafSlope_pos hγ
  constructor <;> linarith

/-- For `γ' ∈ (0, 1 / 100]`, the slope `d'` is at most `1 / 25`. -/
theorem lineSqrtJoinSlope_le (hγ : γ' ∈ Ioc 0 (1 / 100)) : lineSqrtJoinSlope γ' ≤ 1 / 25 := by
  have hD := (lineSqrtLeafSlope_mem_Icc hγ.1.le hγ.2).2
  have hb := lineSqrtLeafQuadSlope_le hγ.2
  rw [lineSqrtJoinSlope_def]; linarith

/-- For `γ' ∈ (0, 1 / 100]`, the slope `d'` is at least `63 γ' / 32`, half of
`lineSqrtLeafQuadSlope γ' = 63 γ' / 16`. -/
theorem mul_le_lineSqrtJoinSlope (hγ : γ' ∈ Ioc 0 (1 / 100)) :
    63 * γ' / 32 ≤ lineSqrtJoinSlope γ' := by
  obtain ⟨hb, -⟩ := lineSqrtLeafSlope_mem_Icc hγ.1.le hγ.2
  rw [lineSqrtLeafQuadSlope_def] at hb
  rw [lineSqrtJoinSlope_def]
  linarith

/-- `ℓ₁ (1 - η') = 1`, with `ℓ₁ = lineSqrtJoinCenter γ'` and `η' = sqrtJoinScale γ'`. -/
theorem lineSqrtJoinCenter_mul (hγ : γ' ∈ Ioc 0 (1 / 100)) :
    lineSqrtJoinCenter γ' * (1 - sqrtJoinScale γ') = 1 := by
  rw [lineSqrtJoinCenter_def, one_div, inv_mul_cancel₀]
  linarith [sqrtJoinScale_lt_one hγ]

theorem one_le_lineSqrtJoinCenter (hγ : γ' ∈ Ioc 0 (1 / 100)) : 1 ≤ lineSqrtJoinCenter γ' := by
  have h₁ := sqrtJoinScale_lt_one hγ
  rw [lineSqrtJoinCenter_def, le_div_iff₀ (by linarith)]
  linarith [sqrtJoinScale_pos hγ.1]

/-- For `γ' ∈ (0, 1 / 100]` and `ℓ' ≥ ℓ₁ (1 - η' / 20)`, `ℓ' ≥ ℓ₁ (1 - η') = 1`. Here
`ℓ₁ = lineSqrtJoinCenter γ'` and `η' = sqrtJoinScale γ'`. -/
theorem one_le_of_lineSqrtJoinCenter_mul_le (hγ : γ' ∈ Ioc 0 (1 / 100))
    (hℓ' : lineSqrtJoinCenter γ' * (1 - sqrtJoinScale γ' / 20) ≤ ℓ') : 1 ≤ ℓ' := by
  have := lineSqrtJoinCenter_mul hγ
  have := mul_pos (sqrtJoinScale_pos hγ.1) (one_pos.trans_le (one_le_lineSqrtJoinCenter hγ))
  linarith

/-- For `γ' ∈ (0, 1 / 100]`, the center `ℓ₁ = lineSqrtJoinCenter γ'` lies in the range
`[ℓ₁ (1 - η' / 20), ℓ₁ (1 + η' / 100)]` of the labels `ℓ'` of this file, with
`η' = sqrtJoinScale γ'`. -/
theorem lineSqrtJoinCenter_mem_Icc (hγ : γ' ∈ Ioc 0 (1 / 100)) :
    lineSqrtJoinCenter γ' ∈ Icc (lineSqrtJoinCenter γ' * (1 - sqrtJoinScale γ' / 20))
      (lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 100)) := by
  have hℓ := one_le_lineSqrtJoinCenter hγ
  have hη := sqrtJoinScale_pos hγ.1
  constructor <;> nlinarith

/-- For `γ' ∈ (0, 1 / 100]`, `1 < ℓ₁ (1 + η' / 2)`, as `1 ≤ ℓ₁` and `0 < η'`. Here
`ℓ₁ = lineSqrtJoinCenter γ'` and `η' = sqrtJoinScale γ'`. -/
theorem one_lt_lineSqrtJoinCenter_mul (hγ : γ' ∈ Ioc 0 (1 / 100)) :
    1 < lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 2) := by
  have hℓ := one_le_lineSqrtJoinCenter hγ
  have hη := sqrtJoinScale_pos hγ.1
  nlinarith

/-- For `γ' ∈ (0, 1 / 100]`, `ℓ₁ (1 + η' / 2) ≤ √(1 + 16 γ'²)`: `ℓ₁ (1 + η' / 2)` is
`1 + 3 η' ℓ₁ / 2 ≤ 1 + 3 η'`, and `η' ≤ γ'² / 1000`. Here `ℓ₁ = lineSqrtJoinCenter γ'` and
`η' = sqrtJoinScale γ'`. -/
theorem lineSqrtJoinCenter_mul_le_sqrt (hγ : γ' ∈ Ioc 0 (1 / 100)) :
    lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 2) ≤ √(1 + 16 * γ' ^ 2) := by
  have hℓ := one_le_lineSqrtJoinCenter hγ
  have hℓη := lineSqrtJoinCenter_mul hγ
  have hη := sqrtJoinScale_pos hγ.1
  have hη₁ := sqrtJoinScale_le hγ
  have hη₂ := sqrtJoinScale_le_one_div_thousand hγ
  have hx : lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 2) ≤ 1 + 3 * sqrtJoinScale γ' := by
    nlinarith
  refine le_sqrt_of_sq_le (le_trans (pow_le_pow_left₀ (by nlinarith) hx 2) ?_)
  nlinarith

/-- At `α = 0` and `ℓ = ℓ₁ = lineSqrtJoinCenter γ'`, the label of `sqrtJoinFamily` is `1`. -/
theorem sqrtBendLabel_zero_lineSqrtJoinCenter (hγ : γ' ∈ Ioc 0 (1 / 100)) (u : ℝ) :
    sqrtBendLabel 0 γ' (lineSqrtJoinCenter γ') u = 1 := by
  rw [sqrtBendLabel_def, neg_zero, zero_mul, zero_mul, exp_zero, mul_one,
    lineSqrtJoinCenter_mul hγ]

/-- For `γ' ∈ (0, 1 / 100]`, the label `1` of `sqrtJoinFamily` at `α = 0` and `ℓ = ℓ₁` is at least
`ℓ₁ - 106 η' ℓ₁ / 100`. Here `ℓ₁ = lineSqrtJoinCenter γ'` and `η' = sqrtJoinScale γ'`. -/
theorem sub_le_sqrtBendLabel_zero_lineSqrtJoinCenter (hγ : γ' ∈ Ioc 0 (1 / 100)) (u : ℝ) :
    lineSqrtJoinCenter γ' - 106 * (sqrtJoinScale γ' * lineSqrtJoinCenter γ') / 100 ≤
      sqrtBendLabel 0 γ' (lineSqrtJoinCenter γ') u := by
  have := lineSqrtJoinCenter_mul hγ
  have := mul_pos (sqrtJoinScale_pos hγ.1) (one_pos.trans_le (one_le_lineSqrtJoinCenter hγ))
  rw [sqrtBendLabel_zero_lineSqrtJoinCenter hγ]; linarith

/-- For `γ' ∈ (0, 1 / 100]` and `ℓ' ∈ [ℓ₁ (1 - η' / 20), ℓ₁ (1 + η' / 100)]`, the line
`R = ℓ' + d' r` satisfies the hypotheses of `sqrtJoinFamily_eq_smoothedMin` at `ℓ = ℓ₁` and `α = 0`:
`ℓ' ∈ [ℓ₁ - η' ℓ₁ / 20, ℓ₁ + η' ℓ₁ / 100]`, and `ℓ'` minus the label lies in
`[9 η' ℓ₁ / 10, 101 η' ℓ₁ / 100]`. Here `ℓ₁ = lineSqrtJoinCenter γ'` and `η' = sqrtJoinScale γ'`. -/
theorem lineSqrtJoin_line_mem_Icc (hγ : γ' ∈ Ioc 0 (1 / 100))
    (hℓ' : ℓ' ∈ Icc (lineSqrtJoinCenter γ' * (1 - sqrtJoinScale γ' / 20))
      (lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 100))) :
    ℓ' ∈ Icc (lineSqrtJoinCenter γ' - sqrtJoinScale γ' * lineSqrtJoinCenter γ' / 20)
        (lineSqrtJoinCenter γ' + sqrtJoinScale γ' * lineSqrtJoinCenter γ' / 100) ∧
      ℓ' - sqrtBendLabel 0 γ' (lineSqrtJoinCenter γ') ℓ' ∈
        Icc (9 * sqrtJoinScale γ' * lineSqrtJoinCenter γ' / 10)
          (101 * sqrtJoinScale γ' * lineSqrtJoinCenter γ' / 100) := by
  have h₁ := lineSqrtJoinCenter_mul hγ
  have hE := mul_pos (sqrtJoinScale_pos hγ.1)
    (one_pos.trans_le (one_le_lineSqrtJoinCenter hγ))
  rw [sqrtBendLabel_zero_lineSqrtJoinCenter hγ]
  obtain ⟨h₂, h₃⟩ := hℓ'
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-! ### The profile -/

/-- **A line of slope `d'` joined to the standard leaf.** With `d' = lineSqrtJoinSlope γ'` and
`ℓ₁ = lineSqrtJoinCenter γ'`, the family `sqrtJoinFamily` at `α = 0`, `γ = γ'` and `ℓ = ℓ₁` of the
lines `R = ℓ'' + d' r`, at the label `ℓ'`: the line `y = ℓ' + d' r` up to `ℓ₁ (1 + η' / 2)`,
joined to `lineSqrtLeafOverR γ'` (`η' = sqrtJoinScale γ'`). -/
def lineSqrtJoin (γ' ℓ' y : ℝ) : ℝ :=
  sqrtJoinFamily (fun ℓ'' R ↦ (R - ℓ'') / lineSqrtJoinSlope γ') 0 γ' (lineSqrtJoinCenter γ') ℓ' y

theorem lineSqrtJoin_def (γ' ℓ' y : ℝ) :
    lineSqrtJoin γ' ℓ' y =
      sqrtJoinFamily (fun ℓ'' R ↦ (R - ℓ'') / lineSqrtJoinSlope γ') 0 γ'
        (lineSqrtJoinCenter γ') ℓ' y :=
  (rfl)

/-- **The line.** For every real `y ≤ ℓ₁ (1 + η' / 2)`, `lineSqrtJoin γ' ℓ' y` is
`(y - ℓ') / d'`. Here `d' = lineSqrtJoinSlope γ'`, `ℓ₁ = lineSqrtJoinCenter γ'` and
`η' = sqrtJoinScale γ'`. -/
theorem lineSqrtJoin_of_le (γ' ℓ' : ℝ)
    (hy : y ≤ lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 2)) :
    lineSqrtJoin γ' ℓ' y = (y - ℓ') / lineSqrtJoinSlope γ' := by
  rw [lineSqrtJoin_def]
  exact sqrtJoinFamily_of_le _ (by linarith)

/-- **The line, near a point.** For `y < ℓ₁ (1 + η' / 2)`, `lineSqrtJoin γ' ℓ'` agrees with the
line `z ↦ (z - ℓ') / d'` on a neighbourhood of `y`. Here `d' = lineSqrtJoinSlope γ'`,
`ℓ₁ = lineSqrtJoinCenter γ'` and `η' = sqrtJoinScale γ'`. -/
theorem lineSqrtJoin_eventuallyEq_of_lt
    (hy : y < lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 2)) :
    lineSqrtJoin γ' ℓ' =ᶠ[𝓝 y] fun z ↦ (z - ℓ') / lineSqrtJoinSlope γ' := by
  filter_upwards [Iio_mem_nhds hy] with z hz
  exact lineSqrtJoin_of_le γ' ℓ' hz.le

/-- **The slope of the line.** For `y < ℓ₁ (1 + η' / 2)`, the slope of `lineSqrtJoin γ' ℓ'` at `y`
is `1 / d'`. Here `d' = lineSqrtJoinSlope γ'`, `ℓ₁ = lineSqrtJoinCenter γ'` and
`η' = sqrtJoinScale γ'`. -/
theorem deriv_lineSqrtJoin_of_lt
    (hy : y < lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 2)) :
    deriv (lineSqrtJoin γ' ℓ') y = 1 / lineSqrtJoinSlope γ' := by
  rw [(lineSqrtJoin_eventuallyEq_of_lt hy).deriv_eq]
  simp [div_eq_mul_inv]

/-- **The second derivative on the line.** For `y < ℓ₁ (1 + η' / 2)`, the second derivative of
`lineSqrtJoin γ' ℓ'` at `y` vanishes. Here `ℓ₁ = lineSqrtJoinCenter γ'` and
`η' = sqrtJoinScale γ'`. -/
theorem iteratedDeriv_two_lineSqrtJoin_of_lt
    (hy : y < lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 2)) :
    iteratedDeriv 2 (lineSqrtJoin γ' ℓ') y = 0 := by
  rw [(lineSqrtJoin_eventuallyEq_of_lt hy).iteratedDeriv_eq 2]
  exact iteratedDeriv_two_sub_const_div_const _ _ y

/-- **The join.** For `γ' ∈ (0, 1 / 100]`, `ℓ' ∈ [ℓ₁ (1 - η' / 20), ℓ₁ (1 + η' / 100)]` and
`y ∈ [ℓ₁ (1 + 3 η' / 8), ℓ₁ (1 + 3 η')]`, `lineSqrtJoin γ' ℓ' y` is the smoothed minimum of width
`η' ℓ₁ / (10 D')` of the line `(y - ℓ') / d'` and `lineSqrtLeafOverR γ' y`. Here
`d' = lineSqrtJoinSlope γ'`, `ℓ₁ = lineSqrtJoinCenter γ'`, `η' = sqrtJoinScale γ'` and
`D' = lineSqrtLeafSlope γ'`. -/
theorem lineSqrtJoin_eq_smoothedMin (hγ : γ' ∈ Ioc 0 (1 / 100))
    (hℓ' : ℓ' ∈ Icc (lineSqrtJoinCenter γ' * (1 - sqrtJoinScale γ' / 20))
      (lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 100)))
    (hy : y ∈ Icc (lineSqrtJoinCenter γ' * (1 + 3 * sqrtJoinScale γ' / 8))
      (lineSqrtJoinCenter γ' * (1 + 3 * sqrtJoinScale γ'))) :
    lineSqrtJoin γ' ℓ' y =
      smoothedMin (sqrtJoinScale γ' * lineSqrtJoinCenter γ' / (10 * lineSqrtLeafSlope γ'))
        ((y - ℓ') / lineSqrtJoinSlope γ') (lineSqrtLeafOverR γ' y) := by
  obtain ⟨hℓ'', hm⟩ := lineSqrtJoin_line_mem_Icc hγ hℓ'
  have hℓ₁ := one_pos.trans_le (one_le_lineSqrtJoinCenter hγ)
  have hy' : y ∈ Icc (lineSqrtJoinCenter γ' + 3 * sqrtJoinScale γ' * lineSqrtJoinCenter γ' / 8)
      (lineSqrtJoinCenter γ' + 3 * sqrtJoinScale γ' * lineSqrtJoinCenter γ') :=
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  rw [lineSqrtJoin_def, sqrtJoinFamily_eq_smoothedMin hγ hℓ₁ (lineSqrtJoinSlope_mem_Icc hγ.1)
    hℓ'' hm (fun _ _ ↦ rfl) hy', sqrtBendLabel_zero_lineSqrtJoinCenter hγ, one_mul, div_one]

/-- **The profile beyond the join.** For `γ' ∈ (0, 1 / 100]` and `y ≥ ℓ₁ (1 + 2 η')`,
`lineSqrtJoin γ' ℓ' y` is `lineSqrtLeafOverR γ' y`. Here `ℓ₁ = lineSqrtJoinCenter γ'` and
`η' = sqrtJoinScale γ'`. -/
theorem lineSqrtJoin_of_ge (hγ : γ' ∈ Ioc 0 (1 / 100)) (ℓ' : ℝ)
    (hy : lineSqrtJoinCenter γ' * (1 + 2 * sqrtJoinScale γ') ≤ y) :
    lineSqrtJoin γ' ℓ' y = lineSqrtLeafOverR γ' y := by
  have hℓ₁ := one_pos.trans_le (one_le_lineSqrtJoinCenter hγ)
  rw [lineSqrtJoin_def, sqrtJoinFamily_of_ge _ hγ.1 hℓ₁ (by linarith),
    sqrtBendLabel_zero_lineSqrtJoinCenter hγ, one_mul, div_one]

/-- **The second derivative beyond the join.** For `γ' ∈ (0, 1 / 100]` and `y > ℓ₁ (1 + 2 η')`,
the second derivative of `lineSqrtJoin γ' ℓ'` at `y` is that of `lineSqrtLeafOverR γ'`. Here
`ℓ₁ = lineSqrtJoinCenter γ'` and `η' = sqrtJoinScale γ'`. -/
theorem iteratedDeriv_two_lineSqrtJoin_of_gt (hγ : γ' ∈ Ioc 0 (1 / 100)) (ℓ' : ℝ)
    (hy : lineSqrtJoinCenter γ' * (1 + 2 * sqrtJoinScale γ') < y) :
    iteratedDeriv 2 (lineSqrtJoin γ' ℓ') y = iteratedDeriv 2 (lineSqrtLeafOverR γ') y := by
  have hℓ₁ := one_pos.trans_le (one_le_lineSqrtJoinCenter hγ)
  rw [funext (lineSqrtJoin_def γ' ℓ'), iteratedDeriv_two_sqrtJoinFamily_of_gt _ hγ.1 hℓ₁
    (by linarith), sqrtBendLabel_zero_lineSqrtJoinCenter hγ, div_one, div_one]

/-- **The standard part.** For `γ' ∈ (0, 1 / 100]` and `y ≥ √(1 + 9 γ'²)`,
`lineSqrtJoin γ' ℓ' y` is the standard leaf `√(y² - 1) / 8`. -/
theorem lineSqrtJoin_eq_sqrt (hγ : γ' ∈ Ioc 0 (1 / 100)) (ℓ' : ℝ)
    (hy : √(1 + 9 * γ' ^ 2) ≤ y) :
    lineSqrtJoin γ' ℓ' y = √(y ^ 2 - 1) / 8 := by
  have hℓ₁ := one_pos.trans_le (one_le_lineSqrtJoinCenter hγ)
  have hm := sub_le_sqrtBendLabel_zero_lineSqrtJoinCenter hγ ℓ'
  rw [lineSqrtJoin_def, sqrtJoinFamily_eq_sqrt _ hγ hℓ₁ hm
    (by rwa [sqrtBendLabel_zero_lineSqrtJoinCenter hγ, one_mul]),
    sqrtBendLabel_zero_lineSqrtJoinCenter hγ, one_pow]

/-! ### The line and its margin -/

/-- For `γ' ∈ (0, 1 / 100]`, the upper end `ℓ₁ (1 + η' / 100)` of the range of `ℓ'` lies below
the end `ℓ₁ (1 + η' / 2)` of the line of `lineSqrtJoin γ' ℓ'`. Here `ℓ₁ = lineSqrtJoinCenter γ'`
and `η' = sqrtJoinScale γ'`. -/
theorem lineSqrtJoinCenter_mul_lt_mul (hγ : γ' ∈ Ioc 0 (1 / 100)) :
    lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 100) <
      lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 2) :=
  mul_lt_mul_of_pos_left (by linarith [sqrtJoinScale_pos hγ.1])
    (by linarith [one_le_lineSqrtJoinCenter hγ])

/-- For `γ' ∈ (0, 1 / 100]` and `ℓ' ≤ ℓ₁ (1 + η' / 100)`, the line of `lineSqrtJoin γ' ℓ'` runs
past `ℓ' + d' ⁴ / 30`: `ℓ' + d' ⁴ / 30 < ℓ₁ (1 + η' / 2)`. Here `d' = lineSqrtJoinSlope γ'`,
`ℓ₁ = lineSqrtJoinCenter γ'` and `η' = sqrtJoinScale γ'`. -/
theorem add_lineSqrtJoinSlope_pow_four_div_lt (hγ : γ' ∈ Ioc 0 (1 / 100))
    (hℓ' : ℓ' ≤ lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 100)) :
    ℓ' + lineSqrtJoinSlope γ' ^ 4 / 30 < lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 2) := by
  have hℓ₁ := one_le_lineSqrtJoinCenter hγ
  have hb := lineSqrtLeafQuadSlope_pos hγ.1
  have hb₁ := lineSqrtLeafQuadSlope_le hγ.2
  set b := lineSqrtLeafQuadSlope γ'
  -- `D' ≤ 21 b' / 20`, so `d' ⁴ / 30 = D' ⁴ / 480` is less than `49 η' / 100 = 49 D' b' ³ / 20000`.
  have hD : lineSqrtLeafSlope γ' ≤ 21 * b / 20 := by
    rw [lineSqrtLeafSlope_def]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le hb₁ 2) hb.le]
  have hD₀ := lineSqrtLeafSlope_pos hγ.1
  set D := lineSqrtLeafSlope γ'
  have hD₃ : D ^ 3 ≤ (21 * b / 20) ^ 3 := pow_le_pow_left₀ hD₀.le hD 3
  have key : lineSqrtJoinSlope γ' ^ 4 / 30 < 49 * sqrtJoinScale γ' / 100 := by
    rw [lineSqrtJoinSlope_def, sqrtJoinScale_def]
    have h₃ : 0 < D * b ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hD₃ hD₀.le]
  have hη := sqrtJoinScale_pos hγ.1
  nlinarith [mul_le_mul_of_nonneg_left hℓ₁ hη.le]

/-- **The margin of the line.** For `γ' ∈ (0, 1 / 100]`,
`ℓ' ∈ [ℓ₁ (1 - η' / 20), ℓ₁ (1 + η' / 100)]` and `y ∈ (ℓ', ℓ' + d' ⁴ / 30]`, the leaf over `y` of
`lineSqrtJoin γ' ℓ'`, which is the line `y = ℓ' + d' r` there, has the margin `2 d' ² / 5` at the
point over `y`. Here `d' = lineSqrtJoinSlope γ'`, `ℓ₁ = lineSqrtJoinCenter γ'` and
`η' = sqrtJoinScale γ'`. -/
theorem isShapeLevelMarginAt_lineSqrtJoin_of_mem_Ioc (hγ : γ' ∈ Ioc 0 (1 / 100))
    (hℓ' : ℓ' ∈ Icc (lineSqrtJoinCenter γ' * (1 - sqrtJoinScale γ' / 20))
      (lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 100)))
    (hy : y ∈ Ioc ℓ' (ℓ' + lineSqrtJoinSlope γ' ^ 4 / 30)) :
    IsShapeLevelMarginAt (2 * lineSqrtJoinSlope γ' ^ 2 / 5)
      (shapeGraphOverR (lineSqrtJoin γ' ℓ')) (y ^ 2, lineSqrtJoin γ' ℓ' y ^ 2) := by
  have hd := lineSqrtJoinSlope_pos hγ.1
  have hd₁ := lineSqrtJoinSlope_le hγ
  have hlt := add_lineSqrtJoinSlope_pow_four_div_lt hγ hℓ'.2
  have hℓ'₁ := one_le_of_lineSqrtJoinCenter_mul_le hγ hℓ'.1
  set d := lineSqrtJoinSlope γ'
  obtain ⟨r, hr_def⟩ : ∃ r, r = (y - ℓ') / d := ⟨_, rfl⟩
  have hr : 0 < r := by rw [hr_def]; exact div_pos (by linarith [hy.1]) hd
  have hχr : ℓ' + d * r = y := by rw [hr_def]; field_simp; ring
  have hρ : lineSqrtJoin γ' ℓ' y = r := by
    rw [lineSqrtJoin_of_le γ' ℓ' (by linarith [hy.2]), hr_def]
  -- `r ≤ d³ / 30 ≤ ℓ' d³ / 30`.
  have hrθ : r ≤ 1 / 30 * ℓ' * d ^ 3 := by
    have h₁ : d * r ≤ d * (d ^ 3 / 30) := by rw [mul_comm d r]; nlinarith [hy.2]
    have h₂ : r ≤ d ^ 3 / 30 := le_of_mul_le_mul_left h₁ hd
    nlinarith [pow_pos hd 3]
  have hlin := isShapeLevelMarginAt_linear (θ := 1 / 30) (by linarith) hd hr hrθ
  have hρχ : ∀ᶠ r' in 𝓝 r, lineSqrtJoin γ' ℓ' (ℓ' + d * r') = r' := by
    have hc : ContinuousAt (fun r' ↦ ℓ' + d * r') r := by fun_prop
    have h₁ : ∀ᶠ r' in 𝓝 r,
        ℓ' + d * r' < lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 2) :=
      hc.eventually (eventually_lt_nhds (by simp only [hχr]; linarith [hy.2]))
    filter_upwards [h₁] with r' hr'
    rw [lineSqrtJoin_of_le γ' ℓ' hr'.le, add_sub_cancel_left]
    exact mul_div_cancel_left₀ r' hd.ne'
  have hderiv : deriv (fun r' ↦ ℓ' + d * r') r = d := by simp
  have key := (isShapeLevelMarginAt_shapeGraphOverR_iff_shapeGraph (χ := fun r' ↦ ℓ' + d * r')
    (by fun_prop) hr (by rw [hχr]; linarith [hy.1]) (by rwa [hderiv]) hρχ).2 hlin
  rw [hχr] at key
  rw [hρ]
  refine key.mono ?_
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [pow_pos hd 2, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hd₁ 2)
    (pow_pos hd 2).le]

/-! ### Smoothness -/

/-- **Smoothness in `y`.** For `γ' ∈ (0, 1 / 100]` and
`ℓ' ∈ [ℓ₁ (1 - η' / 20), ℓ₁ (1 + η' / 100)]`, `lineSqrtJoin γ' ℓ'` is smooth on `(0, ∞)`. Here
`ℓ₁ = lineSqrtJoinCenter γ'` and `η' = sqrtJoinScale γ'`. -/
theorem contDiffOn_lineSqrtJoin (hγ : γ' ∈ Ioc 0 (1 / 100))
    (hℓ' : ℓ' ∈ Icc (lineSqrtJoinCenter γ' * (1 - sqrtJoinScale γ' / 20))
      (lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 100))) :
    ContDiffOn ℝ ∞ (lineSqrtJoin γ' ℓ') (Ioi 0) := by
  obtain ⟨hℓ'', hm⟩ := lineSqrtJoin_line_mem_Icc hγ hℓ'
  have hℓ₁ := one_pos.trans_le (one_le_lineSqrtJoinCenter hγ)
  have hAu : ContDiffOn ℝ ∞ (fun R ↦ (R - ℓ') / lineSqrtJoinSlope γ') (Ioi 0) :=
    (by fun_prop : ContDiff ℝ ∞ fun R ↦ (R - ℓ') / lineSqrtJoinSlope γ').contDiffOn
  have h := contDiffOn_sqrtJoinFamily (A := fun ℓ'' R ↦ (R - ℓ'') / lineSqrtJoinSlope γ') hγ hℓ₁
    hAu (lineSqrtJoinSlope_mem_Icc hγ.1) hℓ'' hm (fun _ _ ↦ rfl)
  exact h.congr fun y _ ↦ lineSqrtJoin_def γ' ℓ' y

/-! ### Bounds past `ℓ'` -/

/-- **Below the profile.** For `γ' ∈ (0, 1 / 100]` and
`ℓ' ∈ [ℓ₁ (1 - η' / 20), ℓ₁ (1 + η' / 100)]`, `lineSqrtJoin γ' ℓ' y ≤ lineSqrtLeafOverR γ' y` for
every real `y`: on the line by `sqrtJoin_gap_of_le`, and on the join as a smoothed minimum. Here
`ℓ₁ = lineSqrtJoinCenter γ'` and `η' = sqrtJoinScale γ'`. -/
theorem lineSqrtJoin_le_lineSqrtLeafOverR (hγ : γ' ∈ Ioc 0 (1 / 100))
    (hℓ' : ℓ' ∈ Icc (lineSqrtJoinCenter γ' * (1 - sqrtJoinScale γ' / 20))
      (lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 100))) (y : ℝ) :
    lineSqrtJoin γ' ℓ' y ≤ lineSqrtLeafOverR γ' y := by
  obtain ⟨hℓ'', hm⟩ := lineSqrtJoin_line_mem_Icc hγ hℓ'
  have hℓ₁ := one_pos.trans_le (one_le_lineSqrtJoinCenter hγ)
  have hE := mul_pos (sqrtJoinScale_pos hγ.1) hℓ₁
  have hD := lineSqrtLeafSlope_pos hγ.1
  rcases le_or_gt y (lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 2)) with h₁ | h₁
  · have hΘ := mul_lineSqrtLeafOverR_div_of_le_sqrtJoin hγ hℓ₁ (sqrtJoin_label_ge hℓ''.1 hm.2)
      (R := y) (by linarith)
    have hgap := sqrtJoin_gap_of_le hγ hℓ₁ (lineSqrtJoinSlope_mem_Icc hγ.1) hℓ''.1 hm.1
      (R := y) (by linarith)
    rw [sqrtBendLabel_zero_lineSqrtJoinCenter hγ, one_mul, div_one] at hΘ
    rw [sqrtBendLabel_zero_lineSqrtJoinCenter hγ] at hgap
    rw [lineSqrtJoin_of_le γ' ℓ' h₁, hΘ]
    have : 0 < sqrtJoinScale γ' * lineSqrtJoinCenter γ' / (5 * lineSqrtLeafSlope γ') := by
      positivity
    linarith
  rcases le_or_gt y (lineSqrtJoinCenter γ' * (1 + 3 * sqrtJoinScale γ')) with h₂ | h₂
  · rw [lineSqrtJoin_eq_smoothedMin hγ hℓ' ⟨by linarith, h₂⟩]
    exact smoothedMin_le_right (by positivity) _ _
  · rw [lineSqrtJoin_of_ge hγ ℓ' (by linarith)]

/-- **Below the line of the profile.** For `γ' ∈ (0, 1 / 100]` and
`ℓ' ∈ [ℓ₁ (1 - η' / 20), ℓ₁ (1 + η' / 100)]`, `lineSqrtJoin γ' ℓ' y ≤ (y - 1) / D'` for every
real `y`. Here `D' = lineSqrtLeafSlope γ'`, `ℓ₁ = lineSqrtJoinCenter γ'` and
`η' = sqrtJoinScale γ'`. -/
theorem lineSqrtJoin_le_sub_one_div (hγ : γ' ∈ Ioc 0 (1 / 100))
    (hℓ' : ℓ' ∈ Icc (lineSqrtJoinCenter γ' * (1 - sqrtJoinScale γ' / 20))
      (lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 100))) (y : ℝ) :
    lineSqrtJoin γ' ℓ' y ≤ (y - 1) / lineSqrtLeafSlope γ' :=
  (lineSqrtJoin_le_lineSqrtLeafOverR hγ hℓ' y).trans (lineSqrtLeafOverR_le_sub_one_div hγ y)

/-- **Below the standard part.** For `γ' ∈ (0, 1 / 100]`,
`ℓ' ∈ [ℓ₁ (1 - η' / 20), ℓ₁ (1 + η' / 100)]` and `y ≤ √(1 + 16 γ'²)`,
`lineSqrtJoin γ' ℓ' y ≤ γ' / 2`, the value of `lineSqrtLeafOverR γ'` at `√(1 + 16 γ'²)`. Here
`ℓ₁ = lineSqrtJoinCenter γ'` and `η' = sqrtJoinScale γ'`. -/
theorem lineSqrtJoin_le_div_two (hγ : γ' ∈ Ioc 0 (1 / 100))
    (hℓ' : ℓ' ∈ Icc (lineSqrtJoinCenter γ' * (1 - sqrtJoinScale γ' / 20))
      (lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 100)))
    (hy : y ≤ √(1 + 16 * γ' ^ 2)) : lineSqrtJoin γ' ℓ' y ≤ γ' / 2 := by
  refine (lineSqrtJoin_le_lineSqrtLeafOverR hγ hℓ' y).trans
    (((strictMono_lineSqrtLeafOverR hγ).monotone hy).trans_eq ?_)
  have h₁ : √(1 + 16 * γ' ^ 2) ^ 2 - 1 = (4 * γ') ^ 2 := by
    rw [sq_sqrt (by positivity)]; ring
  rw [lineSqrtLeafOverR_eq_of_ge hγ (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg γ'])), h₁,
    Real.sqrt_sq (by linarith [hγ.1])]
  ring

/-- **The slope.** For `γ' ∈ (0, 1 / 100]` and `ℓ' ∈ [ℓ₁ (1 - η' / 20), ℓ₁ (1 + η' / 100)]`, the
slope of `lineSqrtJoin γ' ℓ'` lies in `[1 / 8, 1 / γ']` at every real `y`: it is `1 / d'` on the
line and lies in `[1 / 8, 2 / D']` past it (`deriv_sqrtJoinFamily_mem_Icc`), and
`2 / D' ≤ 1 / γ'`. Here `d' = lineSqrtJoinSlope γ'`, `D' = lineSqrtLeafSlope γ'`,
`ℓ₁ = lineSqrtJoinCenter γ'` and `η' = sqrtJoinScale γ'`. -/
theorem deriv_lineSqrtJoin_mem_Icc (hγ : γ' ∈ Ioc 0 (1 / 100))
    (hℓ' : ℓ' ∈ Icc (lineSqrtJoinCenter γ' * (1 - sqrtJoinScale γ' / 20))
      (lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 100))) (y : ℝ) :
    deriv (lineSqrtJoin γ' ℓ') y ∈ Icc (1 / 8) (1 / γ') := by
  obtain ⟨hℓ'', hm⟩ := lineSqrtJoin_line_mem_Icc hγ hℓ'
  have hℓ₁ := one_pos.trans_le (one_le_lineSqrtJoinCenter hγ)
  have hE := mul_pos (sqrtJoinScale_pos hγ.1) hℓ₁
  have hD := lineSqrtLeafSlope_pos hγ.1
  obtain ⟨hb, hb₂⟩ := lineSqrtLeafSlope_mem_Icc hγ.1.le hγ.2
  have hb₁ := lineSqrtLeafQuadSlope_le hγ.2
  rw [lineSqrtLeafQuadSlope_def] at hb
  have h2D : 2 / lineSqrtLeafSlope γ' ≤ 1 / γ' := by
    rw [div_le_div_iff₀ hD hγ.1]; linarith
  rcases le_or_gt y (lineSqrtJoinCenter γ' * (1 + 3 * sqrtJoinScale γ' / 8)) with h₁ | h₁
  · have e : 1 / lineSqrtJoinSlope γ' = 2 / lineSqrtLeafSlope γ' := by
      rw [lineSqrtJoinSlope_def, one_div_div]
    rw [deriv_lineSqrtJoin_of_lt (by linarith), e]
    refine ⟨?_, h2D⟩
    rw [le_div_iff₀ hD]; linarith
  · have h := deriv_sqrtJoinFamily_mem_Icc (A := fun ℓ'' R ↦ (R - ℓ'') / lineSqrtJoinSlope γ')
      (α := 0) (u := ℓ') hγ hℓ₁ (lineSqrtJoinSlope_mem_Icc hγ.1) hℓ'' hm (fun _ _ ↦ rfl)
      (R := y) (by linarith)
    rw [funext (lineSqrtJoin_def γ' ℓ')]
    exact ⟨h.1, h.2.trans h2D⟩

/-- **Positivity.** For `γ' ∈ (0, 1 / 100]`, `ℓ' ∈ [ℓ₁ (1 - η' / 20), ℓ₁ (1 + η' / 100)]` and
`y > ℓ'`, `lineSqrtJoin γ' ℓ' y > 0`: it vanishes at `ℓ'` and is strictly increasing on
`[ℓ', ∞)`. Here `ℓ₁ = lineSqrtJoinCenter γ'` and `η' = sqrtJoinScale γ'`. -/
theorem lineSqrtJoin_pos (hγ : γ' ∈ Ioc 0 (1 / 100))
    (hℓ' : ℓ' ∈ Icc (lineSqrtJoinCenter γ' * (1 - sqrtJoinScale γ' / 20))
      (lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 100))) (hy : ℓ' < y) :
    0 < lineSqrtJoin γ' ℓ' y := by
  have hℓ'₁ := one_le_of_lineSqrtJoinCenter_mul_le hγ hℓ'.1
  have hE := mul_pos (sqrtJoinScale_pos hγ.1) (one_pos.trans_le (one_le_lineSqrtJoinCenter hγ))
  have hmono : StrictMonoOn (lineSqrtJoin γ' ℓ') (Ici ℓ') :=
    strictMonoOn_of_deriv_pos (convex_Ici ℓ')
      ((contDiffOn_lineSqrtJoin hγ hℓ').continuousOn.mono fun z (hz : ℓ' ≤ z) ↦
        show 0 < z by linarith)
      fun z _ ↦ by linarith [(deriv_lineSqrtJoin_mem_Icc hγ hℓ' z).1]
  have h := hmono self_mem_Ici (le_of_lt hy) hy
  rwa [lineSqrtJoin_of_le γ' ℓ' (by linarith [hℓ'.2]), sub_self, zero_div] at h

/-- **The margin.** For `γ' ∈ (0, 1 / 100]`, `ℓ' ∈ [ℓ₁ (1 - η' / 20), ℓ₁ (1 + η' / 100)]` and
`y > ℓ'`, the leaf over `y` of `lineSqrtJoin γ' ℓ'` has the margin `γ'² / 13` at the point over
`y`: at least `d'² / 5` on the line, by `isShapeLevelMarginAt_shapeGraphOverR_linear` with
`θ = 1 / 2`, and `D'² / 200` past it (`isShapeLevelMarginAt_sqrtJoinFamily`). Here
`d' = lineSqrtJoinSlope γ'`, `D' = lineSqrtLeafSlope γ'`, `ℓ₁ = lineSqrtJoinCenter γ'` and
`η' = sqrtJoinScale γ'`. -/
theorem isShapeLevelMarginAt_lineSqrtJoin (hγ : γ' ∈ Ioc 0 (1 / 100))
    (hℓ' : ℓ' ∈ Icc (lineSqrtJoinCenter γ' * (1 - sqrtJoinScale γ' / 20))
      (lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 100))) (hy : ℓ' < y) :
    IsShapeLevelMarginAt (γ' ^ 2 / 13) (shapeGraphOverR (lineSqrtJoin γ' ℓ'))
      (y ^ 2, lineSqrtJoin γ' ℓ' y ^ 2) := by
  obtain ⟨hℓ'', hm⟩ := lineSqrtJoin_line_mem_Icc hγ hℓ'
  have hℓ₁ := one_pos.trans_le (one_le_lineSqrtJoinCenter hγ)
  have hη := sqrtJoinScale_pos hγ.1
  have hE := mul_pos hη hℓ₁
  have hη₁ := sqrtJoinScale_le_one_div_thousand hγ
  have hℓ'₁ := one_le_of_lineSqrtJoinCenter_mul_le hγ hℓ'.1
  obtain ⟨hb, -⟩ := lineSqrtLeafSlope_mem_Icc hγ.1.le hγ.2
  rw [lineSqrtLeafQuadSlope_def] at hb
  rcases le_or_gt y (lineSqrtJoinCenter γ' * (1 + 3 * sqrtJoinScale γ' / 8)) with h₁ | h₁
  · have hd := lineSqrtJoinSlope_pos hγ.1
    have hd₁ := lineSqrtJoinSlope_le hγ
    have hη₄ := sqrtJoinScale_le_lineSqrtLeafSlope_pow_four hγ
    have hdD : lineSqrtLeafSlope γ' = 2 * lineSqrtJoinSlope γ' := by
      rw [lineSqrtJoinSlope_def]; ring
    rw [hdD] at hη₄ hb
    set d := lineSqrtJoinSlope γ'
    refine IsShapeLevelMarginAt.congr_of_eventuallyEq_shapeGraphOverR ?_
      (lineSqrtJoin_eventuallyEq_of_lt (by linarith)) (by linarith)
    -- `y - ℓ' ≤ 17 η' ℓ₁ / 40` and `η' ≤ 2 d' ⁴ / 25`.
    have hθ : y - ℓ' ≤ 1 / 2 * ℓ' * d ^ 4 := by
      have h₂ : sqrtJoinScale γ' * lineSqrtJoinCenter γ' ≤
          (2 * d) ^ 4 / 200 * lineSqrtJoinCenter γ' :=
        mul_le_mul_of_nonneg_right hη₄ hℓ₁.le
      have h₃ : d ^ 4 * (lineSqrtJoinCenter γ' / 2) ≤ d ^ 4 * ℓ' :=
        mul_le_mul_of_nonneg_left (by nlinarith [hℓ'.1]) (by positivity)
      nlinarith [hℓ'.1]
    refine (isShapeLevelMarginAt_shapeGraphOverR_linear (θ := 1 / 2) (by linarith) hd hy
      hθ).mono ?_
    have hγd : γ' ≤ d := by linarith [hγ.1]
    have h₂ : γ' ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hγ.1.le hγd 2
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (show d ^ 2 ≤ 1 by nlinarith) (sq_nonneg γ')]
  · have h := isShapeLevelMarginAt_sqrtJoinFamily
      (A := fun ℓ'' R ↦ (R - ℓ'') / lineSqrtJoinSlope γ') (α := 0) (u := ℓ') hγ hℓ₁
      (lineSqrtJoinSlope_mem_Icc hγ.1) hℓ'' hm (fun _ _ ↦ rfl) (R := y) (by linarith)
    rw [funext (lineSqrtJoin_def γ' ℓ')]
    refine h.mono ?_
    have h₂ : (63 * γ' / 16) ^ 2 ≤ lineSqrtLeafSlope γ' ^ 2 :=
      pow_le_pow_left₀ (by linarith [hγ.1]) hb 2
    nlinarith

/-- **The margin of the standard part.** For `γ' ∈ (0, 1 / 100]` and `y ≥ √(1 + 16 γ'²)`, the
leaf over `y` of `lineSqrtJoin γ' ℓ'`, which is the standard leaf there, has the margin
`63 / 128` at the point over `y`. -/
theorem isShapeLevelMarginAt_lineSqrtJoin_of_ge (hγ : γ' ∈ Ioc 0 (1 / 100)) (ℓ' : ℝ)
    (hy : √(1 + 16 * γ' ^ 2) ≤ y) :
    IsShapeLevelMarginAt (63 / 128) (shapeGraphOverR (lineSqrtJoin γ' ℓ'))
      (y ^ 2, lineSqrtJoin γ' ℓ' y ^ 2) := by
  have hℓ₁ := one_pos.trans_le (one_le_lineSqrtJoinCenter hγ)
  have hm := sub_le_sqrtBendLabel_zero_lineSqrtJoinCenter hγ ℓ'
  rw [funext (lineSqrtJoin_def γ' ℓ')]
  refine isShapeLevelMarginAt_sqrtJoinFamily_of_gt _ hγ hℓ₁ hm ?_
  rw [sqrtBendLabel_zero_lineSqrtJoinCenter hγ, one_mul]
  exact (Real.sqrt_lt_sqrt (by positivity) (by nlinarith [hγ.1])).trans_le hy

/-- **The product of the profile and its slope.** For `γ' ∈ (0, 1 / 100]`,
`ℓ' ∈ [ℓ₁ (1 - η' / 20), ℓ₁ (1 + η' / 100)]` and `y > ℓ'`,
`ρ y ρ'(y) ≤ y / γ'²`, `ρ = lineSqrtJoin γ' ℓ'`. Here `ℓ₁ = lineSqrtJoinCenter γ'` and
`η' = sqrtJoinScale γ'`. -/
theorem lineSqrtJoin_mul_deriv_le (hγ : γ' ∈ Ioc 0 (1 / 100))
    (hℓ' : ℓ' ∈ Icc (lineSqrtJoinCenter γ' * (1 - sqrtJoinScale γ' / 20))
      (lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 100))) (hy : ℓ' < y) :
    lineSqrtJoin γ' ℓ' y * deriv (lineSqrtJoin γ' ℓ') y ≤ y / γ' ^ 2 := by
  have hρ := lineSqrtJoin_pos hγ hℓ' hy
  have hρ' := deriv_lineSqrtJoin_mem_Icc hγ hℓ' y
  have hℓ'₁ := one_le_of_lineSqrtJoinCenter_mul_le hγ hℓ'.1
  obtain ⟨hb, -⟩ := lineSqrtLeafSlope_mem_Icc hγ.1.le hγ.2
  rw [lineSqrtLeafQuadSlope_def] at hb
  have hγ₀ := hγ.1
  calc lineSqrtJoin γ' ℓ' y * deriv (lineSqrtJoin γ' ℓ') y
      ≤ lineSqrtJoin γ' ℓ' y * (1 / γ') := mul_le_mul_of_nonneg_left hρ'.2 hρ.le
    _ ≤ y / γ' * (1 / γ') := by
      refine mul_le_mul_of_nonneg_right ((lineSqrtJoin_le_sub_one_div hγ hℓ' y).trans ?_)
        (by positivity)
      exact div_le_div₀ (by linarith) (by linarith) hγ₀ (by linarith)
    _ = y / γ' ^ 2 := by ring

/-- **The log-slope below the standard part.** For `γ' ∈ (0, 1 / 100]`,
`ℓ' ∈ [ℓ₁ (1 - η' / 20), ℓ₁ (1 + η' / 100)]` and `ℓ' < y ≤ √(1 + 16 γ'²)`,
`y ρ'(y) / ρ y ≥ 12`, `ρ = lineSqrtJoin γ' ℓ'`: there `ρ ≤ γ' / 2`, `ρ' ≥ 1 / 8` and `y > 1`.
Here `ℓ₁ = lineSqrtJoinCenter γ'` and `η' = sqrtJoinScale γ'`. -/
theorem twelve_le_mul_deriv_lineSqrtJoin_div (hγ : γ' ∈ Ioc 0 (1 / 100))
    (hℓ' : ℓ' ∈ Icc (lineSqrtJoinCenter γ' * (1 - sqrtJoinScale γ' / 20))
      (lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 100))) (hy : ℓ' < y)
    (hy' : y ≤ √(1 + 16 * γ' ^ 2)) :
    12 ≤ y * deriv (lineSqrtJoin γ' ℓ') y / lineSqrtJoin γ' ℓ' y := by
  have hρ := lineSqrtJoin_pos hγ hℓ' hy
  have hρ' := (deriv_lineSqrtJoin_mem_Icc hγ hℓ' y).1
  have hℓ'₁ := one_le_of_lineSqrtJoinCenter_mul_le hγ hℓ'.1
  have hργ := lineSqrtJoin_le_div_two hγ hℓ' hy'
  have h : 1 * (1 / 8) ≤ y * deriv (lineSqrtJoin γ' ℓ') y :=
    mul_le_mul (by linarith) hρ' (by norm_num) (by linarith)
  rw [le_div_iff₀ hρ]
  linarith [hγ.2]

/-! ### The second derivative and the collected bounds -/

/-- **The second derivative.** There is an absolute `C` such that for `γ' ∈ (0, 1 / 100]`,
`ℓ' ∈ [ℓ₁ (1 - η' / 20), ℓ₁ (1 + η' / 100)]` and every real `y`, `ρ y |ρ''(y)| ≤ C / γ'²`, where
`ρ = lineSqrtJoin γ' ℓ'`. Below `ℓ₁ (1 + η' / 2)`, `ρ''` vanishes
(`iteratedDeriv_two_lineSqrtJoin_of_lt`). On `[ℓ₁ (1 + η' / 2), ℓ₁ (1 + 3 η'))`, `|ρ''|` is
bounded by `abs_iteratedDeriv_two_sqrtJoinFamily_le`, with the constant of
`exists_forall_iteratedDeriv_two_smoothedAbs_le`, and `ρ y ≤ (y - 1) / D'`. From `ℓ₁ (1 + 3 η')`
on, `ρ` and `ρ''` are those of `lineSqrtLeafOverR γ'`, bounded by
`exists_lineSqrtLeafOverR_mul_abs_iteratedDeriv_two_le`. Here `ℓ₁ = lineSqrtJoinCenter γ'`,
`η' = sqrtJoinScale γ'` and `D' = lineSqrtLeafSlope γ'`. -/
theorem exists_lineSqrtJoin_mul_abs_iteratedDeriv_two_le :
    ∃ C, ∀ γ' ∈ Ioc (0 : ℝ) (1 / 100),
      ∀ ℓ' ∈ Icc (lineSqrtJoinCenter γ' * (1 - sqrtJoinScale γ' / 20))
        (lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 100)), ∀ y,
        lineSqrtJoin γ' ℓ' y * |iteratedDeriv 2 (lineSqrtJoin γ' ℓ') y| ≤ C / γ' ^ 2 := by
  obtain ⟨C₀, hC₀⟩ := exists_forall_iteratedDeriv_two_smoothedAbs_le
  obtain ⟨C₁, hC₁⟩ := exists_lineSqrtLeafOverR_mul_abs_iteratedDeriv_two_le
  have hC₀₀ : 0 ≤ C₀ := nonneg_of_iteratedDeriv_two_smoothedAbs_le one_pos (hC₀ 1 one_pos 0)
  refine ⟨max (80 * C₀) C₁, fun γ' hγ ℓ' hℓ' y ↦ ?_⟩
  have hγ₂ : 0 < γ' ^ 2 := pow_pos hγ.1 2
  have hℓ₁ := one_pos.trans_le (one_le_lineSqrtJoinCenter hγ)
  have hη := sqrtJoinScale_pos hγ.1
  have hE := mul_pos hη hℓ₁
  have hc := lineSqrtJoinCenter_mul hγ
  have hD := lineSqrtLeafSlope_pos hγ.1
  rcases lt_or_ge y (lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 2)) with h₁ | h₁
  · -- On the line, `ρ'' = 0`.
    rw [iteratedDeriv_two_lineSqrtJoin_of_lt h₁, abs_zero, mul_zero]
    exact div_nonneg ((mul_nonneg (by norm_num) hC₀₀).trans (le_max_left _ _)) hγ₂.le
  rcases lt_or_ge y (lineSqrtJoinCenter γ' * (1 + 3 * sqrtJoinScale γ')) with h₂ | h₂
  · -- On the join.
    obtain ⟨hℓ'', hm⟩ := lineSqrtJoin_line_mem_Icc hγ hℓ'
    set D := lineSqrtLeafSlope γ'
    set E := sqrtJoinScale γ' * lineSqrtJoinCenter γ'
    have hw : 0 < E / (10 * D) := by positivity
    have h := abs_iteratedDeriv_two_sqrtJoinFamily_le
      (A := fun ℓ'' R ↦ (R - ℓ'') / lineSqrtJoinSlope γ') (α := 0) (u := ℓ') (C := C₀) hγ hℓ₁
      (lineSqrtJoinSlope_mem_Icc hγ.1) hℓ'' hm (fun _ _ ↦ rfl) (hC₀ _ hw)
      (R := y) ⟨by linarith, by linarith⟩
    rw [← funext (lineSqrtJoin_def γ' ℓ')] at h
    have hρ₁ : lineSqrtJoin γ' ℓ' y ≤ 4 * E / D :=
      (lineSqrtJoin_le_sub_one_div hγ hℓ' y).trans
        (div_le_div_of_nonneg_right (by linarith) hD.le)
    have e : 4 * E / D * (C₀ * (2 / D) ^ 2 / (2 * (E / (10 * D)))) = 80 * C₀ / D ^ 2 := by
      field_simp; ring
    obtain ⟨hb, -⟩ := lineSqrtLeafSlope_mem_Icc hγ.1.le hγ.2
    rw [lineSqrtLeafQuadSlope_def] at hb
    have hDγ : γ' ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hγ.1.le (by linarith [hγ.1]) 2
    calc lineSqrtJoin γ' ℓ' y * |iteratedDeriv 2 (lineSqrtJoin γ' ℓ') y|
        ≤ 4 * E / D * (C₀ * (2 / D) ^ 2 / (2 * (E / (10 * D)))) :=
          mul_le_mul hρ₁ h (abs_nonneg _) (by positivity)
      _ = 80 * C₀ / D ^ 2 := e
      _ ≤ 80 * C₀ / γ' ^ 2 := div_le_div_of_nonneg_left (by positivity) hγ₂ hDγ
      _ ≤ max (80 * C₀) C₁ / γ' ^ 2 := div_le_div_of_nonneg_right (le_max_left _ _) hγ₂.le
  · -- Beyond the join, `ρ = Θ_{γ'}`.
    rw [lineSqrtJoin_of_ge hγ ℓ' (by linarith),
      iteratedDeriv_two_lineSqrtJoin_of_gt hγ ℓ' (by linarith)]
    exact (hC₁ γ' hγ y).trans (div_le_div_of_nonneg_right (le_max_right _ _) hγ₂.le)

/-- **The bounds on each leaf.** There is an absolute `C` such that for `γ' ∈ (0, 1 / 100]`,
`ℓ' ∈ [ℓ₁ (1 - η' / 20), ℓ₁ (1 + η' / 100)]` and `y > ℓ'`, with `ρ = lineSqrtJoin γ' ℓ'`:
`ρ y > 0`; the leaf over `y` has the margin `γ'² / 13` at the point over `y`, and `63 / 128` if
`y ≥ √(1 + 16 γ'²)`; `ρ'(y) ∈ [1 / 8, 1 / γ']`; `ρ y ρ'(y) ≤ y / γ'²`;
`ρ y |ρ''(y)| ≤ C / γ'²`; and the log-slope `y ρ'(y) / ρ y` is at least `12` if
`y ≤ √(1 + 16 γ'²)`. Here `ℓ₁ = lineSqrtJoinCenter γ'` and `η' = sqrtJoinScale γ'`. -/
theorem exists_lineSqrtJoin_bounds :
    ∃ C, ∀ γ' ∈ Ioc (0 : ℝ) (1 / 100),
      ∀ ℓ' ∈ Icc (lineSqrtJoinCenter γ' * (1 - sqrtJoinScale γ' / 20))
        (lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 100)), ∀ y > ℓ',
        0 < lineSqrtJoin γ' ℓ' y ∧
        IsShapeLevelMarginAt (γ' ^ 2 / 13) (shapeGraphOverR (lineSqrtJoin γ' ℓ'))
          (y ^ 2, lineSqrtJoin γ' ℓ' y ^ 2) ∧
        (√(1 + 16 * γ' ^ 2) ≤ y → IsShapeLevelMarginAt (63 / 128)
          (shapeGraphOverR (lineSqrtJoin γ' ℓ')) (y ^ 2, lineSqrtJoin γ' ℓ' y ^ 2)) ∧
        deriv (lineSqrtJoin γ' ℓ') y ∈ Icc (1 / 8) (1 / γ') ∧
        lineSqrtJoin γ' ℓ' y * deriv (lineSqrtJoin γ' ℓ') y ≤ y / γ' ^ 2 ∧
        lineSqrtJoin γ' ℓ' y * |iteratedDeriv 2 (lineSqrtJoin γ' ℓ') y| ≤ C / γ' ^ 2 ∧
        (y ≤ √(1 + 16 * γ' ^ 2) →
          12 ≤ y * deriv (lineSqrtJoin γ' ℓ') y / lineSqrtJoin γ' ℓ' y) := by
  obtain ⟨C, hC⟩ := exists_lineSqrtJoin_mul_abs_iteratedDeriv_two_le
  exact ⟨C, fun γ' hγ ℓ' hℓ' y hy ↦ ⟨lineSqrtJoin_pos hγ hℓ' hy,
    isShapeLevelMarginAt_lineSqrtJoin hγ hℓ' hy, isShapeLevelMarginAt_lineSqrtJoin_of_ge hγ ℓ',
    deriv_lineSqrtJoin_mem_Icc hγ hℓ' y, lineSqrtJoin_mul_deriv_le hγ hℓ' hy,
    hC γ' hγ ℓ' hℓ' y, twelve_le_mul_deriv_lineSqrtJoin_div hγ hℓ' hy⟩⟩

end SymplecticGeometry

end
