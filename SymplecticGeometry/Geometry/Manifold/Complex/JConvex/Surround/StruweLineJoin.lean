/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.BendLeaf
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.LineSqrtJoin

/-!
# The Struwe piece of `bendLeaf` glued to `lineSqrtJoin`

For `γ' ∈ (0, 1 / 100]` write `d' = lineSqrtJoinSlope γ'`, `K' = exp (4 / d'²)`,
`ℓ₁ = lineSqrtJoinCenter γ'` and `η' = sqrtJoinScale γ'`. Both the bent leaf
`bendLeaf δ' ℓ' d'` and the profile `lineSqrtJoin γ' ℓ'` contain the line `y = ℓ' + d' r`,
read over the height `y` as `(y - ℓ') / d'`: the first from the height `ℓ' + 2 d' K' δ'` on
(`SymplecticGeometry.bendLeaf_eqOn_Ici`), the second up to `ℓ₁ (1 + η' / 2)`
(`SymplecticGeometry.lineSqrtJoin_of_le`). This file glues them along that line, at fixed
parameters `(δ', γ', ℓ')`.

* `SymplecticGeometry.struweLineJoin δ' γ' ℓ' y` is
  `bendLeaf δ' ℓ' d' y + (lineSqrtJoin γ' ℓ' y - (y - ℓ') / d')`.
* It is `bendLeaf δ' ℓ' d'` for `y ≤ ℓ₁ (1 + η' / 2)`, for any parameters
  (`SymplecticGeometry.struweLineJoin_of_le`), and `lineSqrtJoin γ' ℓ'` for
  `y ≥ ℓ' + 2 d' K' δ'`, for `0 < δ'` and `0 < γ'` (`SymplecticGeometry.struweLineJoin_of_ge`).
* In the ranges of the parameters, `γ' ∈ (0, 1 / 100]`,
  `ℓ' ∈ [ℓ₁ (1 - η' / 20), ℓ₁ (1 + η' / 100)]`, `0 < δ'` and `82 K' δ' ≤ ℓ' d'³` (the hypothesis
  of `SymplecticGeometry.isShapeLevelMarginAt_bendLeaf`), the two sets overlap:
  `2 d' K' δ' ≤ d'⁴ / 40` (`SymplecticGeometry.two_mul_lineSqrtJoinSlope_mul_exp_mul_le`), which
  is less than the length `ℓ₁ (1 + η' / 2) - ℓ'` of the line of `lineSqrtJoin`
  (`SymplecticGeometry.add_two_mul_lineSqrtJoinSlope_mul_exp_mul_lt`).
* `SymplecticGeometry.struweLineJoinThirdHeight δ' γ' ℓ'`, the height
  `ℓ' + δ' (struweLineOffset d' + I (exp (1 / 9)))` with `I = struweShape 1 1 0`, is the point
  of the Struwe piece of slope `1 / 3`. In the ranges of the parameters the radius `exp (1 / 9) δ'`
  lies on the Struwe piece of the bent leaf (`SymplecticGeometry.exp_one_div_nine_mul_mem_Ico`),
  and the height lies below `ℓ₁ (1 + η' / 2)`
  (`SymplecticGeometry.struweLineJoinThirdHeight_lt`), so there the profile is `exp (1 / 9) δ'`
  (`SymplecticGeometry.struweLineJoin_struweLineJoinThirdHeight`) and its slope `1 / 3`
  (`SymplecticGeometry.deriv_struweLineJoin_struweLineJoinThirdHeight`). As `I ≥ 2 √(log x)`,
  `I (exp (1 / 9)) ≥ 2 / 3`
  (`SymplecticGeometry.two_div_three_le_struweShape_one_one_zero_exp_one_div_nine`).
* In the ranges of `γ'` and `ℓ'` and for `0 < δ'`, it is smooth in `y` on `(0, ∞)`
  (`SymplecticGeometry.contDiffOn_struweLineJoin`), as the sum of the smooth bent leaf and of
  `lineSqrtJoin γ' ℓ'` minus its line.

The definition is the sum above rather than `sqrtJoinFamily` applied to the bent leaves: in the
ranges both are the bent leaf up to `ℓ₁ (1 + η' / 2)` and `lineSqrtJoin γ' ℓ'` from the line of the
bent leaf on, so they agree, and the sum gives its two descriptions and its smoothness directly
from those of its two terms.

The derivatives of `struweLineJoinThirdHeight` and the smoothness in the parameters, the bounds
on each leaf and the agreement with `bendSqrtFamily` at one point of the parameters are not part
of this file.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.7, Lemma 4.31 for the Struwe piece and Propositions 4.33 and 4.34 for putting the pieces
  together.
-/

public section

noncomputable section

namespace SymplecticGeometry

open Real Set Filter Topology
open scoped ContDiff

variable {δ' γ' ℓ' y : ℝ}

/-! ### The profile and its two descriptions -/

/-- **The Struwe piece of the bent leaf glued to `lineSqrtJoin`.** With
`d' = lineSqrtJoinSlope γ'`, the bent leaf `bendLeaf δ' ℓ' d'` plus the difference of
`lineSqrtJoin γ' ℓ'` and the line `(y - ℓ') / d'` that both contain. -/
def struweLineJoin (δ' γ' ℓ' y : ℝ) : ℝ :=
  bendLeaf δ' ℓ' (lineSqrtJoinSlope γ') y +
    (lineSqrtJoin γ' ℓ' y - (y - ℓ') / lineSqrtJoinSlope γ')

theorem struweLineJoin_def (δ' γ' ℓ' y : ℝ) :
    struweLineJoin δ' γ' ℓ' y =
      bendLeaf δ' ℓ' (lineSqrtJoinSlope γ') y +
        (lineSqrtJoin γ' ℓ' y - (y - ℓ') / lineSqrtJoinSlope γ') :=
  (rfl)

/-- **The bent leaf.** For every real `y ≤ ℓ₁ (1 + η' / 2)`, `struweLineJoin δ' γ' ℓ' y` is
`bendLeaf δ' ℓ' d' y`. Here `d' = lineSqrtJoinSlope γ'`, `ℓ₁ = lineSqrtJoinCenter γ'` and
`η' = sqrtJoinScale γ'`. -/
theorem struweLineJoin_of_le (δ' γ' ℓ' : ℝ)
    (hy : y ≤ lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 2)) :
    struweLineJoin δ' γ' ℓ' y = bendLeaf δ' ℓ' (lineSqrtJoinSlope γ') y := by
  rw [struweLineJoin_def, lineSqrtJoin_of_le γ' ℓ' hy, sub_self, add_zero]

/-- **The bent leaf, near a point.** For `y < ℓ₁ (1 + η' / 2)`, `struweLineJoin δ' γ' ℓ'` agrees
with `bendLeaf δ' ℓ' d'` on a neighbourhood of `y`. Here `d' = lineSqrtJoinSlope γ'`,
`ℓ₁ = lineSqrtJoinCenter γ'` and `η' = sqrtJoinScale γ'`. -/
theorem struweLineJoin_eventuallyEq_of_lt
    (hy : y < lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 2)) :
    struweLineJoin δ' γ' ℓ' =ᶠ[𝓝 y] bendLeaf δ' ℓ' (lineSqrtJoinSlope γ') := by
  filter_upwards [Iio_mem_nhds hy] with z hz
  exact struweLineJoin_of_le δ' γ' ℓ' hz.le

/-- **`lineSqrtJoin`.** For `0 < δ'`, `0 < γ'` and `y ≥ ℓ' + 2 d' K' δ'`,
`struweLineJoin δ' γ' ℓ' y` is `lineSqrtJoin γ' ℓ' y`, as the bent leaf is its line there. Here
`d' = lineSqrtJoinSlope γ'` and `K' = exp (4 / d'²)`. -/
theorem struweLineJoin_of_ge (hδ : 0 < δ') (hγ : 0 < γ')
    (hy : ℓ' + 2 * lineSqrtJoinSlope γ' * exp (4 / lineSqrtJoinSlope γ' ^ 2) * δ' ≤ y) :
    struweLineJoin δ' γ' ℓ' y = lineSqrtJoin γ' ℓ' y := by
  rw [struweLineJoin_def, bendLeaf_eqOn_Ici hδ (lineSqrtJoinSlope_pos hγ) ℓ' hy]
  ring

/-- **The Struwe piece is narrow.** For `γ' ∈ (0, 1 / 100]`, `ℓ' ≤ ℓ₁ (1 + η' / 100)` and
`82 K' δ' ≤ ℓ' d'³`, the bent leaf reaches its line within `d'⁴ / 40` of `ℓ'`:
`2 d' K' δ' ≤ d'⁴ / 40`. Here `d' = lineSqrtJoinSlope γ'`, `K' = exp (4 / d'²)`,
`ℓ₁ = lineSqrtJoinCenter γ'` and `η' = sqrtJoinScale γ'`. -/
theorem two_mul_lineSqrtJoinSlope_mul_exp_mul_le (hγ : γ' ∈ Ioc 0 (1 / 100))
    (hℓ' : ℓ' ≤ lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 100))
    (hδ' : 82 * exp (4 / lineSqrtJoinSlope γ' ^ 2) * δ' ≤ ℓ' * lineSqrtJoinSlope γ' ^ 3) :
    2 * lineSqrtJoinSlope γ' * exp (4 / lineSqrtJoinSlope γ' ^ 2) * δ' ≤
      lineSqrtJoinSlope γ' ^ 4 / 40 := by
  have hd := lineSqrtJoinSlope_pos hγ.1
  have hη := sqrtJoinScale_le_one_div_thousand hγ
  have hη₀ := sqrtJoinScale_pos hγ.1
  have hc := lineSqrtJoinCenter_mul hγ
  have hℓ₁ := one_le_lineSqrtJoinCenter hγ
  -- `ℓ' ≤ ℓ₁ (1 + η' / 100) ≤ 41 / 40`, as `ℓ₁ = 1 / (1 - η')` with `η' ≤ 1 / 1000`.
  have hℓ'' : ℓ' ≤ 41 / 40 := by nlinarith
  set d := lineSqrtJoinSlope γ'
  set K := exp (4 / d ^ 2)
  have hd3 : 0 ≤ d ^ 3 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hδ' (by positivity : (0 : ℝ) ≤ 2 * d / 82),
    mul_le_mul_of_nonneg_right hℓ'' hd3, mul_nonneg hd.le hd3]

/-- **The two descriptions overlap.** In the ranges of the parameters, the bent leaf reaches its
line before `lineSqrtJoin γ' ℓ'` leaves it: `ℓ' + 2 d' K' δ' < ℓ₁ (1 + η' / 2)`. Here
`d' = lineSqrtJoinSlope γ'`, `K' = exp (4 / d'²)`, `ℓ₁ = lineSqrtJoinCenter γ'` and
`η' = sqrtJoinScale γ'`. -/
theorem add_two_mul_lineSqrtJoinSlope_mul_exp_mul_lt (hγ : γ' ∈ Ioc 0 (1 / 100))
    (hℓ' : ℓ' ≤ lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 100))
    (hδ' : 82 * exp (4 / lineSqrtJoinSlope γ' ^ 2) * δ' ≤ ℓ' * lineSqrtJoinSlope γ' ^ 3) :
    ℓ' + 2 * lineSqrtJoinSlope γ' * exp (4 / lineSqrtJoinSlope γ' ^ 2) * δ' <
      lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 2) := by
  have h := two_mul_lineSqrtJoinSlope_mul_exp_mul_le hγ hℓ' hδ'
  have h' := add_lineSqrtJoinSlope_pow_four_div_lt hγ hℓ'
  have := pow_pos (lineSqrtJoinSlope_pos hγ.1) 4
  linarith

/-! ### The point of slope `1 / 3` -/

/-- **The point of slope `1 / 3`** of the Struwe piece of `struweLineJoin δ' γ' ℓ'`: the height
`ℓ' + δ' (struweLineOffset d' + I (exp (1 / 9)))`, with `d' = lineSqrtJoinSlope γ'` and
`I = struweShape 1 1 0`, at which the Struwe piece has the radius `exp (1 / 9) δ'`
(`SymplecticGeometry.struweLineJoin_struweLineJoinThirdHeight`) and the slope `1 / 3`
(`SymplecticGeometry.deriv_struweLineJoin_struweLineJoinThirdHeight`). -/
def struweLineJoinThirdHeight (δ' γ' ℓ' : ℝ) : ℝ :=
  ℓ' + δ' * (struweLineOffset (lineSqrtJoinSlope γ') + struweShape 1 1 0 (exp (1 / 9)))

theorem struweLineJoinThirdHeight_def (δ' γ' ℓ' : ℝ) :
    struweLineJoinThirdHeight δ' γ' ℓ' =
      ℓ' + δ' * (struweLineOffset (lineSqrtJoinSlope γ') + struweShape 1 1 0 (exp (1 / 9))) :=
  (rfl)

/-- `I (exp (1 / 9)) ≥ 2 / 3` for `I = struweShape 1 1 0`, as `I x ≥ 2 √(log x)`
(`SymplecticGeometry.two_mul_sqrt_log_le_struweShape`). -/
theorem two_div_three_le_struweShape_one_one_zero_exp_one_div_nine :
    2 / 3 ≤ struweShape 1 1 0 (exp (1 / 9)) := by
  have h := two_mul_sqrt_log_le_struweShape (one_le_exp (by norm_num : (0 : ℝ) ≤ 1 / 9))
  rw [log_exp, (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num : (0 : ℝ) < 1 / 3)).2 (by norm_num)]
    at h
  linarith

/-- For `γ' ∈ (0, 1 / 100]` the radius `exp (1 / 9) δ'` lies on the Struwe piece of
`SymplecticGeometry.bendLeaf_add_mul_struweShape` at the slope `d' = lineSqrtJoinSlope γ'`:
`exp (1 / 9) δ' ∈ [exp (1 / 9) δ' - δ' / 12, K' δ' / 2)`, `K' = exp (4 / d'²)`. -/
theorem exp_one_div_nine_mul_mem_Ico (hγ : γ' ∈ Ioc 0 (1 / 100)) (hδ : 0 < δ') :
    exp (1 / 9) * δ' ∈
      Ico (exp (1 / 9) * δ' - δ' / 12) (exp (4 / lineSqrtJoinSlope γ' ^ 2) * δ' / 2) := by
  have hd := lineSqrtJoinSlope_pos hγ.1
  have hd₁ := lineSqrtJoinSlope_le hγ
  -- `2 exp (1 / 9) ≤ exp 1 * exp (1 / 9) = exp (10 / 9) < K'`, as `d' ≤ 1 / 25`.
  have h₂ : 2 ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have hK : exp 1 * exp (1 / 9) < exp (4 / lineSqrtJoinSlope γ' ^ 2) := by
    rw [← exp_add, exp_lt_exp, lt_div_iff₀ (by positivity)]
    nlinarith
  have he := exp_pos (1 / 9 : ℝ)
  constructor
  · linarith
  · nlinarith [mul_le_mul_of_nonneg_right h₂ he.le]

/-- **The point of slope `1 / 3` is on the bent leaf.** In the ranges of the parameters,
`struweLineJoinThirdHeight δ' γ' ℓ' < ℓ₁ (1 + η' / 2)`, so that `struweLineJoin δ' γ' ℓ'` is the
bent leaf near it: the height is at most `ℓ' + d' K' δ'`, as `I (exp (1 / 9)) ≤ I K'`. Here
`d' = lineSqrtJoinSlope γ'`, `K' = exp (4 / d'²)`, `I = struweShape 1 1 0`,
`ℓ₁ = lineSqrtJoinCenter γ'` and `η' = sqrtJoinScale γ'`. -/
theorem struweLineJoinThirdHeight_lt (hγ : γ' ∈ Ioc 0 (1 / 100))
    (hℓ' : ℓ' ≤ lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 100)) (hδ : 0 < δ')
    (hδ' : 82 * exp (4 / lineSqrtJoinSlope γ' ^ 2) * δ' ≤ ℓ' * lineSqrtJoinSlope γ' ^ 3) :
    struweLineJoinThirdHeight δ' γ' ℓ' < lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 2) := by
  have hd := lineSqrtJoinSlope_pos hγ.1
  have hlt := add_two_mul_lineSqrtJoinSlope_mul_exp_mul_lt hγ hℓ' hδ'
  set d := lineSqrtJoinSlope γ'
  set K := exp (4 / d ^ 2)
  -- `I (exp (1 / 9)) ≤ I K'`, so the offset plus `I (exp (1 / 9))` is at most `d' K'`.
  have hmono : struweShape 1 1 0 (exp (1 / 9)) ≤ struweShape 1 1 0 K :=
    (strictMonoOn_struweShape one_pos le_rfl 0).monotoneOn
      (mem_Ici.2 (one_le_exp (by norm_num))) (mem_Ici.2 (one_le_exp (by positivity)))
      (exp_le_exp.2 (by
        have h₁ : d ^ 2 ≤ 1 / 625 := by nlinarith [lineSqrtJoinSlope_le hγ]
        rw [le_div_iff₀ (by positivity)]
        nlinarith))
  have hsum : struweLineOffset d + struweShape 1 1 0 (exp (1 / 9)) ≤ d * K := by
    rw [struweLineOffset_def]
    linarith
  rw [struweLineJoinThirdHeight_def]
  nlinarith [mul_le_mul_of_nonneg_left hsum hδ.le, mul_pos (mul_pos hd (exp_pos (4 / d ^ 2))) hδ]

/-- **The radius at the point of slope `1 / 3`.** In the ranges of the parameters,
`struweLineJoin δ' γ' ℓ'` takes the value `exp (1 / 9) δ'` at
`struweLineJoinThirdHeight δ' γ' ℓ'`. -/
theorem struweLineJoin_struweLineJoinThirdHeight (hγ : γ' ∈ Ioc 0 (1 / 100))
    (hℓ' : ℓ' ≤ lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 100)) (hδ : 0 < δ')
    (hδ' : 82 * exp (4 / lineSqrtJoinSlope γ' ^ 2) * δ' ≤ ℓ' * lineSqrtJoinSlope γ' ^ 3) :
    struweLineJoin δ' γ' ℓ' (struweLineJoinThirdHeight δ' γ' ℓ') = exp (1 / 9) * δ' := by
  have h := bendLeaf_add_mul_struweShape hδ (lineSqrtJoinSlope_pos hγ.1)
    ((lineSqrtJoinSlope_le hγ).trans (by norm_num)) ℓ'
    (Ico_subset_Icc_self (exp_one_div_nine_mul_mem_Ico hγ hδ))
  rw [mul_div_cancel_right₀ _ hδ.ne', ← struweLineJoinThirdHeight_def] at h
  rw [struweLineJoin_of_le δ' γ' ℓ' (struweLineJoinThirdHeight_lt hγ hℓ' hδ hδ').le, h]

/-- **The slope `1 / 3`.** In the ranges of the parameters, the slope of
`struweLineJoin δ' γ' ℓ'` at `struweLineJoinThirdHeight δ' γ' ℓ'` is `1 / 3`. -/
theorem deriv_struweLineJoin_struweLineJoinThirdHeight (hγ : γ' ∈ Ioc 0 (1 / 100))
    (hℓ' : ℓ' ≤ lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 100)) (hδ : 0 < δ')
    (hδ' : 82 * exp (4 / lineSqrtJoinSlope γ' ^ 2) * δ' ≤ ℓ' * lineSqrtJoinSlope γ' ^ 3) :
    deriv (struweLineJoin δ' γ' ℓ') (struweLineJoinThirdHeight δ' γ' ℓ') = 1 / 3 := by
  have h := deriv_bendLeaf_add_mul_struweShape hδ (lineSqrtJoinSlope_pos hγ.1)
    ((lineSqrtJoinSlope_le hγ).trans (by norm_num)) ℓ' (exp_one_div_nine_mul_mem_Ico hγ hδ)
  rw [mul_div_cancel_right₀ _ hδ.ne', ← struweLineJoinThirdHeight_def, log_exp,
    (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num : (0 : ℝ) < 1 / 3)).2 (by norm_num)] at h
  rw [(struweLineJoin_eventuallyEq_of_lt (struweLineJoinThirdHeight_lt hγ hℓ' hδ hδ')).deriv_eq,
    h]

/-! ### Smoothness -/

/-- **Smoothness in `y`.** For `γ' ∈ (0, 1 / 100]`, `ℓ' ∈ [ℓ₁ (1 - η' / 20), ℓ₁ (1 + η' / 100)]`
and `0 < δ'`, `struweLineJoin δ' γ' ℓ'` is smooth on `(0, ∞)`. Here `ℓ₁ = lineSqrtJoinCenter γ'`
and `η' = sqrtJoinScale γ'`. -/
theorem contDiffOn_struweLineJoin (hγ : γ' ∈ Ioc 0 (1 / 100))
    (hℓ' : ℓ' ∈ Icc (lineSqrtJoinCenter γ' * (1 - sqrtJoinScale γ' / 20))
      (lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 100))) (hδ : 0 < δ') :
    ContDiffOn ℝ ∞ (struweLineJoin δ' γ' ℓ') (Ioi 0) := by
  have h₁ := (contDiff_bendLeaf hδ (lineSqrtJoinSlope_pos hγ.1)
    ((lineSqrtJoinSlope_le hγ).trans (by norm_num)) ℓ').contDiffOn (s := Ioi 0)
  have h₂ : ContDiffOn ℝ ∞ (fun z ↦ (z - ℓ') / lineSqrtJoinSlope γ') (Ioi 0) :=
    (by fun_prop : ContDiff ℝ ∞ fun z ↦ (z - ℓ') / lineSqrtJoinSlope γ').contDiffOn
  exact (h₁.add ((contDiffOn_lineSqrtJoin hγ hℓ').sub h₂)).congr fun z _ ↦
    struweLineJoin_def δ' γ' ℓ' z

end SymplecticGeometry

end
