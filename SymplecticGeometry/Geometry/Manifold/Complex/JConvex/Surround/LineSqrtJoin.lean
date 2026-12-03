/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.SqrtBendFamily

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
* it is the standard leaf `√(y² - 1) / 8` for `y ≥ √(1 + 16 γ'²)`
  (`SymplecticGeometry.lineSqrtJoin_eq_sqrt`);
* it is smooth in `y` on `(0, ∞)` (`SymplecticGeometry.contDiffOn_lineSqrtJoin`).

Smoothness in the parameters `(γ', ℓ')` and the agreement with `bendSqrtFamily` at one point of
the parameters are not part of this file.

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

/-- `ℓ₁ (1 - η') = 1`, with `ℓ₁ = lineSqrtJoinCenter γ'` and `η' = sqrtJoinScale γ'`. -/
theorem lineSqrtJoinCenter_mul (hγ : γ' ∈ Ioc 0 (1 / 100)) :
    lineSqrtJoinCenter γ' * (1 - sqrtJoinScale γ') = 1 := by
  rw [lineSqrtJoinCenter_def, one_div, inv_mul_cancel₀]
  linarith [sqrtJoinScale_lt_one hγ]

theorem one_le_lineSqrtJoinCenter (hγ : γ' ∈ Ioc 0 (1 / 100)) : 1 ≤ lineSqrtJoinCenter γ' := by
  have h₁ := sqrtJoinScale_lt_one hγ
  rw [lineSqrtJoinCenter_def, le_div_iff₀ (by linarith)]
  linarith [sqrtJoinScale_pos hγ.1]

/-- At `α = 0` and `ℓ = ℓ₁ = lineSqrtJoinCenter γ'`, the label of `sqrtJoinFamily` is `1`. -/
theorem sqrtBendLabel_zero_lineSqrtJoinCenter (hγ : γ' ∈ Ioc 0 (1 / 100)) (u : ℝ) :
    sqrtBendLabel 0 γ' (lineSqrtJoinCenter γ') u = 1 := by
  rw [sqrtBendLabel_def, neg_zero, zero_mul, zero_mul, exp_zero, mul_one,
    lineSqrtJoinCenter_mul hγ]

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

/-- **The standard part.** For `γ' ∈ (0, 1 / 100]` and `y ≥ √(1 + 16 γ'²)`,
`lineSqrtJoin γ' ℓ' y` is the standard leaf `√(y² - 1) / 8`. -/
theorem lineSqrtJoin_eq_sqrt (hγ : γ' ∈ Ioc 0 (1 / 100)) (ℓ' : ℝ)
    (hy : √(1 + 16 * γ' ^ 2) ≤ y) :
    lineSqrtJoin γ' ℓ' y = √(y ^ 2 - 1) / 8 := by
  have hℓ₁ := one_pos.trans_le (one_le_lineSqrtJoinCenter hγ)
  have h₁ := lineSqrtJoinCenter_mul hγ
  have hE := mul_pos (sqrtJoinScale_pos hγ.1) hℓ₁
  have hm : lineSqrtJoinCenter γ' - 106 * (sqrtJoinScale γ' * lineSqrtJoinCenter γ') / 100 ≤
      sqrtBendLabel 0 γ' (lineSqrtJoinCenter γ') ℓ' := by
    rw [sqrtBendLabel_zero_lineSqrtJoinCenter hγ]; linarith
  rw [lineSqrtJoin_def, sqrtJoinFamily_eq_sqrt _ hγ hℓ₁ hm
    (by
      rw [sqrtBendLabel_zero_lineSqrtJoinCenter hγ, one_mul]
      exact (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg γ'])).trans hy),
    sqrtBendLabel_zero_lineSqrtJoinCenter hγ, one_pow]

/-! ### The line and its margin -/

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
  -- `ℓ' ≥ ℓ₁ (1 - η') = 1`.
  have hℓ'₁ : 1 ≤ ℓ' := by
    have := lineSqrtJoinCenter_mul hγ
    have := mul_pos (sqrtJoinScale_pos hγ.1) (one_pos.trans_le (one_le_lineSqrtJoinCenter hγ))
    linarith [hℓ'.1]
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

end SymplecticGeometry

end
