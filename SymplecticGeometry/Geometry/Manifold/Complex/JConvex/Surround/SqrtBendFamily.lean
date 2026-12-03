/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax.SmoothedMin
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.LineSqrtLeaf

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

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

The family `sqrtBendFamily` of the design, at `A = axisBendFamily`, the derivative of the label
and the motion of the leaves in the label are not part of this file.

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

/-! ### The dilated profile -/

/-- For `γ ∈ (0, 1 / 100]` and `m > 0`, the profile `lineSqrtLeafOverR γ` dilated by `m` is the
line `R = m + D r` for `R ≤ m (1 + D x / 2)`, with `D = lineSqrtLeafSlope γ` and
`x = lineSqrtLeafCrossing γ`. -/
theorem mul_lineSqrtLeafOverR_div_of_le (hγ : γ ∈ Ioc 0 (1 / 100)) (hm : 0 < m)
    (hR : R ≤ m * (1 + lineSqrtLeafSlope γ * lineSqrtLeafCrossing γ / 2)) :
    m * lineSqrtLeafOverR γ (R / m) = (R - m) / lineSqrtLeafSlope γ := by
  rw [lineSqrtLeafOverR_eq_of_le hγ (by rw [div_le_iff₀ hm]; linarith)]
  have := lineSqrtLeafSlope_pos hγ.1
  field_simp

/-- For `γ ∈ (0, 1 / 100]` and `m > 0`, the profile `lineSqrtLeafOverR γ` dilated by `m` is the
standard leaf `√(R² - m²) / 8` for `R ≥ m √(1 + 16 γ²)`. -/
theorem mul_lineSqrtLeafOverR_div_of_ge (hγ : γ ∈ Ioc 0 (1 / 100)) (hm : 0 < m)
    (hR : m * √(1 + 16 * γ ^ 2) ≤ R) :
    m * lineSqrtLeafOverR γ (R / m) = √(R ^ 2 - m ^ 2) / 8 := by
  rw [lineSqrtLeafOverR_eq_of_ge hγ (by rw [le_div_iff₀ hm]; linarith),
    show (R / m) ^ 2 - 1 = (R ^ 2 - m ^ 2) / m ^ 2 by field_simp,
    sqrt_div' _ (sq_nonneg m), sqrt_sq hm.le]
  field_simp

/-! ### The two lines on the interval of the join -/

/-- The lower bound `ℓ - 106 η ℓ / 100` on the label `m` that the hypotheses on the line give,
`ℓ' ≥ ℓ - η ℓ / 20` and `ℓ' - m ≤ 101 η ℓ / 100`, with `η = sqrtJoinScale γ`. -/
theorem sqrtJoin_label_ge (hℓ' : ℓ' ∈ Icc (ℓ - sqrtJoinScale γ * ℓ / 20)
      (ℓ + sqrtJoinScale γ * ℓ / 100))
    (hm : ℓ' - m ∈ Icc (9 * sqrtJoinScale γ * ℓ / 10) (101 * sqrtJoinScale γ * ℓ / 100)) :
    ℓ - 106 * (sqrtJoinScale γ * ℓ) / 100 ≤ m := by
  obtain ⟨h₁, -⟩ := hℓ'
  obtain ⟨-, h₂⟩ := hm
  linarith

/-- For `γ ∈ (0, 1 / 100]` and `ℓ > 0`, the label `m` is positive when
`ℓ' ∈ [ℓ - η ℓ / 20, ℓ + η ℓ / 100]` and `ℓ' - m ∈ [9 η ℓ / 10, 101 η ℓ / 100]`,
`η = sqrtJoinScale γ`. -/
theorem sqrtJoin_label_pos (hγ : γ ∈ Ioc 0 (1 / 100)) (hℓ : 0 < ℓ)
    (hℓ' : ℓ' ∈ Icc (ℓ - sqrtJoinScale γ * ℓ / 20) (ℓ + sqrtJoinScale γ * ℓ / 100))
    (hm : ℓ' - m ∈ Icc (9 * sqrtJoinScale γ * ℓ / 10) (101 * sqrtJoinScale γ * ℓ / 100)) :
    0 < m := by
  have hm' := sqrtJoin_label_ge hℓ' hm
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

/-- **The gap below the crossing.** Under the hypotheses of `sqrtJoin_crossing`, for
`R ≤ ℓ + η ℓ / 2` the radius of the line `R = m + D r` exceeds that of `R = ℓ' + d' r` by at least
`η ℓ / (5 D)`. -/
theorem sqrtJoin_gap_of_le (hγ : γ ∈ Ioc 0 (1 / 100)) (hℓ : 0 < ℓ)
    (hd : d' ∈ Icc (lineSqrtLeafSlope γ / 2) (11 * lineSqrtLeafSlope γ / 20))
    (hℓ' : ℓ' ∈ Icc (ℓ - sqrtJoinScale γ * ℓ / 20) (ℓ + sqrtJoinScale γ * ℓ / 100))
    (hm : ℓ' - m ∈ Icc (9 * sqrtJoinScale γ * ℓ / 10) (101 * sqrtJoinScale γ * ℓ / 100))
    (hR : R ≤ ℓ + sqrtJoinScale γ * ℓ / 2) :
    (R - ℓ') / d' + sqrtJoinScale γ * ℓ / (5 * lineSqrtLeafSlope γ) ≤
      (R - m) / lineSqrtLeafSlope γ := by
  have hD := lineSqrtLeafSlope_pos hγ.1
  set D := lineSqrtLeafSlope γ
  have hE : 0 < sqrtJoinScale γ * ℓ := mul_pos (sqrtJoinScale_pos hγ.1) hℓ
  set E := sqrtJoinScale γ * ℓ
  obtain ⟨hd₁, hd₂⟩ := hd
  obtain ⟨hℓ₁, -⟩ := hℓ'
  obtain ⟨hm₁, hm₂⟩ := hm
  have h9 : 9 * sqrtJoinScale γ * ℓ / 10 = 9 * E / 10 := by ring
  rw [h9] at hm₁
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

/-- **The gap above the crossing.** Under the hypotheses of `sqrtJoin_crossing`, for
`R ≥ ℓ + 2 η ℓ` the radius of the line `R = ℓ' + d' r` exceeds that of `R = m + D r` by at least
`η ℓ / (5 D)`. -/
theorem sqrtJoin_gap_of_ge (hγ : γ ∈ Ioc 0 (1 / 100)) (hℓ : 0 < ℓ)
    (hd : d' ∈ Icc (lineSqrtLeafSlope γ / 2) (11 * lineSqrtLeafSlope γ / 20))
    (hℓ' : ℓ' ∈ Icc (ℓ - sqrtJoinScale γ * ℓ / 20) (ℓ + sqrtJoinScale γ * ℓ / 100))
    (hm : ℓ' - m ∈ Icc (9 * sqrtJoinScale γ * ℓ / 10) (101 * sqrtJoinScale γ * ℓ / 100))
    (hR : ℓ + 2 * sqrtJoinScale γ * ℓ ≤ R) :
    (R - m) / lineSqrtLeafSlope γ + sqrtJoinScale γ * ℓ / (5 * lineSqrtLeafSlope γ) ≤
      (R - ℓ') / d' := by
  have hD := lineSqrtLeafSlope_pos hγ.1
  set D := lineSqrtLeafSlope γ
  have hE : 0 < sqrtJoinScale γ * ℓ := mul_pos (sqrtJoinScale_pos hγ.1) hℓ
  set E := sqrtJoinScale γ * ℓ
  obtain ⟨hd₁, hd₂⟩ := hd
  obtain ⟨hℓ₁, hℓ₂⟩ := hℓ'
  obtain ⟨hm₁, hm₂⟩ := hm
  have h101 : 101 * sqrtJoinScale γ * ℓ / 100 = 101 * E / 100 := by ring
  have h2 : 2 * sqrtJoinScale γ * ℓ = 2 * E := by ring
  rw [h101] at hm₂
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

/-- Under the hypotheses of `sqrtJoin_crossing`, the label `m` is positive and the dilated profile
`m Θ (R / m)` is the line `R = m + D r` up to the end `ℓ + 3 η ℓ` of the join. -/
theorem mul_lineSqrtLeafOverR_div_of_le_sqrtJoin (hγ : γ ∈ Ioc 0 (1 / 100)) (hℓ : 0 < ℓ)
    (hℓ' : ℓ' ∈ Icc (ℓ - sqrtJoinScale γ * ℓ / 20) (ℓ + sqrtJoinScale γ * ℓ / 100))
    (hm : ℓ' - m ∈ Icc (9 * sqrtJoinScale γ * ℓ / 10) (101 * sqrtJoinScale γ * ℓ / 100))
    (hR : R ≤ ℓ + 3 * sqrtJoinScale γ * ℓ) :
    0 < m ∧ m * lineSqrtLeafOverR γ (R / m) = (R - m) / lineSqrtLeafSlope γ := by
  have hm' := sqrtJoin_label_ge hℓ' hm
  have hη := sqrtJoinScale_le hγ
  have hη₀ := sqrtJoinScale_pos hγ.1
  have hγ₂ : γ ^ 2 ≤ 1 / 10000 := by nlinarith [hγ.1, hγ.2]
  have hm₀ : 0 < m := sqrtJoin_label_pos hγ hℓ hℓ' hm
  refine ⟨hm₀, mul_lineSqrtLeafOverR_div_of_le hγ hm₀ ?_⟩
  rw [lineSqrtLeafSlope_mul_crossing]
  nlinarith [mul_le_mul_of_nonneg_left hm' (by positivity : (0 : ℝ) ≤ 25 * sqrtJoinScale γ),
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
  obtain ⟨-, hB⟩ := mul_lineSqrtLeafOverR_div_of_le_sqrtJoin hγ hℓ hℓ' hm hR.2
  rw [hB, hA R hR]
  by_cases h₁ : R ≤ ℓ + sqrtJoinScale γ * ℓ / 2
  · rw [sqrtJoinFamily_of_le A h₁, hA R hR, smoothedMin_eq_left hw]
    linarith [sqrtJoin_gap_of_le hγ hℓ hd hℓ' hm h₁]
  by_cases h₂ : R < ℓ + 2 * sqrtJoinScale γ * ℓ
  · rw [sqrtJoinFamily_def]
    split_ifs
    rw [hA R hR, hB]
  · rw [not_lt] at h₂
    rw [sqrtJoinFamily_of_ge A hγ.1 hℓ h₂, hB, smoothedMin_eq_right hw]
    linarith [sqrtJoin_gap_of_ge hγ hℓ hd hℓ' hm h₂]

/-- **The agreement with the standard leaves.** Under the hypotheses of
`sqrtJoinFamily_eq_smoothedMin` on the label (`A` may be arbitrary), the leaf `u` of
`sqrtJoinFamily A α γ ℓ` is the standard leaf `√(R² - ℓ̂ u²) / 8` for `R ≥ ℓ̂ u √(1 + 16 γ²)`,
`ℓ̂ = sqrtBendLabel α γ ℓ`. -/
theorem sqrtJoinFamily_eq_sqrt (A : ℝ → ℝ → ℝ) (hγ : γ ∈ Ioc 0 (1 / 100)) (hℓ : 0 < ℓ)
    (hℓ' : ℓ' ∈ Icc (ℓ - sqrtJoinScale γ * ℓ / 20) (ℓ + sqrtJoinScale γ * ℓ / 100))
    (hm : ℓ' - sqrtBendLabel α γ ℓ u ∈
      Icc (9 * sqrtJoinScale γ * ℓ / 10) (101 * sqrtJoinScale γ * ℓ / 100))
    (hR : sqrtBendLabel α γ ℓ u * √(1 + 16 * γ ^ 2) ≤ R) :
    sqrtJoinFamily A α γ ℓ u R = √(R ^ 2 - sqrtBendLabel α γ ℓ u ^ 2) / 8 := by
  set m := sqrtBendLabel α γ ℓ u
  have hm' := sqrtJoin_label_ge hℓ' hm
  have hη := sqrtJoinScale_le hγ
  have hη₀ := sqrtJoinScale_pos hγ.1
  have hγ₂ : γ ^ 2 ≤ 1 / 10000 := by nlinarith [hγ.1, hγ.2]
  have hm₀ : 0 < m := sqrtJoin_label_pos hγ hℓ hℓ' hm
  have hs : 1 + 7 * γ ^ 2 ≤ √(1 + 16 * γ ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg γ, mul_le_mul_of_nonneg_left hγ₂ (sq_nonneg γ)])
  have hR' : ℓ + 2 * sqrtJoinScale γ * ℓ ≤ R := by
    have h₁ : m * (1 + 7 * γ ^ 2) ≤ R := (mul_le_mul_of_nonneg_left hs hm₀.le).trans hR
    have h₂ : (ℓ - 106 * (sqrtJoinScale γ * ℓ) / 100) * (1 + 7 * γ ^ 2) ≤ m * (1 + 7 * γ ^ 2) :=
      mul_le_mul_of_nonneg_right hm' (by positivity)
    nlinarith [mul_pos hη₀ hℓ, mul_le_mul_of_nonneg_left hη (mul_pos hη₀ hℓ).le,
      mul_le_mul_of_nonneg_left hη hℓ.le]
  rw [sqrtJoinFamily_of_ge A hγ.1 hℓ hR', mul_lineSqrtLeafOverR_div_of_ge hγ hm₀ hR]

/-- Under the hypotheses of `sqrtJoinFamily_eq_sqrt` and `ℓ ≤ 1 + γ / 2`, the leaf `u` of
`sqrtJoinFamily A α γ ℓ` is the standard leaf `√(R² - ℓ̂ u²) / 8` for `R ≥ 1 + γ`. -/
theorem sqrtJoinFamily_eq_sqrt_of_one_add_le (A : ℝ → ℝ → ℝ) (hγ : γ ∈ Ioc 0 (1 / 100))
    (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1 + γ / 2)
    (hℓ' : ℓ' ∈ Icc (ℓ - sqrtJoinScale γ * ℓ / 20) (ℓ + sqrtJoinScale γ * ℓ / 100))
    (hm : ℓ' - sqrtBendLabel α γ ℓ u ∈
      Icc (9 * sqrtJoinScale γ * ℓ / 10) (101 * sqrtJoinScale γ * ℓ / 100))
    (hR : 1 + γ ≤ R) :
    sqrtJoinFamily A α γ ℓ u R = √(R ^ 2 - sqrtBendLabel α γ ℓ u ^ 2) / 8 := by
  refine sqrtJoinFamily_eq_sqrt A hγ hℓ hℓ' hm ?_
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
  have hm₀ : 0 < sqrtBendLabel α γ ℓ u := sqrtJoin_label_pos hγ hℓ (hℓ' u hu) (hm u hu)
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

end SymplecticGeometry

end
