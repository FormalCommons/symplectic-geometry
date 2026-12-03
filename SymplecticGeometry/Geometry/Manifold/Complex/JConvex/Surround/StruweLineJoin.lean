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

The profile `struweLineJoin` is a radius over the height `y`, glued from `bendLeaf` and
`lineSqrtJoin`. It is not `SymplecticGeometry.struweLineShape`, the smoothed maximum of a Struwe
shape and a line of slope `2` read over the radius, which the bridge leaves use.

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
  lies on the Struwe piece of the bent leaf (`SymplecticGeometry.exp_one_div_nine_mul_mem_Ico`,
  in `BendLeaf.lean`, at `d = d'`), and the height lies below `ℓ₁ (1 + η' / 2)`
  (`SymplecticGeometry.struweLineJoinThirdHeight_lt`), so there the profile is `exp (1 / 9) δ'`
  (`SymplecticGeometry.struweLineJoin_struweLineJoinThirdHeight`) and its slope `1 / 3`
  (`SymplecticGeometry.deriv_struweLineJoin_struweLineJoinThirdHeight`).
* In the ranges of `γ'` and `ℓ'` and for `0 < δ'`, it is smooth in `y` on `(0, ∞)`
  (`SymplecticGeometry.contDiffOn_struweLineJoin`), as the sum of the smooth bent leaf and of
  `lineSqrtJoin γ' ℓ'` minus its line.

The definition is the sum above rather than `sqrtJoinFamily` applied to the bent leaves: in the
ranges both are the bent leaf up to `ℓ₁ (1 + η' / 2)` and `lineSqrtJoin γ' ℓ'` from the line of the
bent leaf on, so they agree, and the sum gives its two descriptions and its smoothness directly
from those of its two terms.

For the bounds on each leaf, write `ρ = struweLineJoin δ' γ' ℓ'` and
`y_s = struweLineJoinThirdHeight δ' γ' ℓ' - δ' / 4`, in the ranges of the parameters.

* `ℓ' < y_s` (`SymplecticGeometry.lt_struweLineJoinThirdHeight_sub`), and the radius at `y_s` lies
  in `[exp (1 / 9) δ' - δ' / 12, exp (1 / 9) δ']`, on the Struwe piece
  (`SymplecticGeometry.struweLineJoin_mem_Icc_struweLineJoinThirdHeight_sub`), as Struwe's shape
  rises by at least `1 / 4` over the radii `[exp (1 / 9) - 1 / 12, exp (1 / 9)]`.
* From `ℓ₁ (1 + η' / 2)` on, `ρ` is `lineSqrtJoin γ' ℓ'` near each point
  (`SymplecticGeometry.struweLineJoin_eventuallyEq_lineSqrtJoin`), whose bounds are those of
  `SymplecticGeometry.exists_lineSqrtJoin_bounds`; below it, `ρ` is the bent leaf, of radius at
  most `ℓ' d'³ / 2` (`SymplecticGeometry.struweLineJoin_le_of_le`).
* At every real `y`, `ρ y > 0` (`SymplecticGeometry.struweLineJoin_pos`): below
  `ℓ₁ (1 + η' / 2)` the bent leaf is positive, and from there on `y > ℓ'`.
* At every `y > 0`, the margin `γ'² / 13`
  (`SymplecticGeometry.isShapeLevelMarginAt_struweLineJoin`): below `ℓ₁ (1 + η' / 2)`, from the
  margin `d'² / 50` of the bent leaf and `d' ≥ 63 γ' / 32`
  (`SymplecticGeometry.mul_le_lineSqrtJoinSlope`); from there on, from that of
  `lineSqrtJoin γ' ℓ'` (`SymplecticGeometry.isShapeLevelMarginAt_lineSqrtJoin`).
* At every `y ≥ y_s`: the slope in
  `[1 / 8, 2 / γ']` (`SymplecticGeometry.deriv_struweLineJoin_mem_Icc`, from
  `SymplecticGeometry.min_sqrt_log_struweOverR_le_deriv_bendLeaf`);
  `ρ ρ' ≤ (2 / γ')² y` (`SymplecticGeometry.struweLineJoin_mul_deriv_le`);
  `ρ |ρ''| ≤ C / γ'²` for an absolute `C`
  (`SymplecticGeometry.exists_struweLineJoin_mul_abs_iteratedDeriv_two_le`, from
  `SymplecticGeometry.exists_bendLeaf_mul_abs_iteratedDeriv_two_le`); and the log-slope
  `y ρ' / ρ ≥ 12` up to `√(1 + 16 γ'²)`
  (`SymplecticGeometry.twelve_le_mul_deriv_struweLineJoin_div`).
  `SymplecticGeometry.exists_struweLineJoin_bounds` collects them for one such `C`.

The derivatives of `struweLineJoinThirdHeight` and the smoothness in the parameters, the motion
of the leaves in the parameters and the agreement with `bendSqrtFamily` at one point of the
parameters are not part of this file.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.7, Lemma 4.31 for the Struwe piece, Propositions 4.33 and 4.34 for putting the pieces
  together, and Proposition 4.30 for the margins.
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
`lineSqrtJoin γ' ℓ'` and the line `(y - ℓ') / d'` that both contain. It is a radius over the
height `y`, glued from `bendLeaf` and `lineSqrtJoin`, and is not
`SymplecticGeometry.struweLineShape`, which is read over the radius. -/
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
  have hd := lineSqrtJoinSlope_pos hγ.1
  have hd₂ : lineSqrtJoinSlope γ' ≤ 1 / 2 := (lineSqrtJoinSlope_le hγ).trans (by norm_num)
  have h := bendLeaf_add_mul_struweShape hδ hd hd₂ ℓ'
    (Ico_subset_Icc_self (exp_one_div_nine_mul_mem_Ico hδ hd hd₂))
  rw [mul_div_cancel_right₀ _ hδ.ne', ← struweLineJoinThirdHeight_def] at h
  rw [struweLineJoin_of_le δ' γ' ℓ' (struweLineJoinThirdHeight_lt hγ hℓ' hδ hδ').le, h]

/-- **The slope `1 / 3`.** In the ranges of the parameters, the slope of
`struweLineJoin δ' γ' ℓ'` at `struweLineJoinThirdHeight δ' γ' ℓ'` is `1 / 3`. -/
theorem deriv_struweLineJoin_struweLineJoinThirdHeight (hγ : γ' ∈ Ioc 0 (1 / 100))
    (hℓ' : ℓ' ≤ lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 100)) (hδ : 0 < δ')
    (hδ' : 82 * exp (4 / lineSqrtJoinSlope γ' ^ 2) * δ' ≤ ℓ' * lineSqrtJoinSlope γ' ^ 3) :
    deriv (struweLineJoin δ' γ' ℓ') (struweLineJoinThirdHeight δ' γ' ℓ') = 1 / 3 := by
  have hd := lineSqrtJoinSlope_pos hγ.1
  have hd₂ : lineSqrtJoinSlope γ' ≤ 1 / 2 := (lineSqrtJoinSlope_le hγ).trans (by norm_num)
  have h := deriv_bendLeaf_add_mul_struweShape hδ hd hd₂ ℓ'
    (exp_one_div_nine_mul_mem_Ico hδ hd hd₂)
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

/-! ### The bounds on each leaf -/

/-- **The start of the bounds lies above `ℓ'`.** For `γ' ∈ (0, 1 / 100]` and `0 < δ'`,
`ℓ' < struweLineJoinThirdHeight δ' γ' ℓ' - δ' / 4`, as `struweLineOffset d' ≥ 0` and
`struweShape 1 1 0 (exp (1 / 9)) ≥ 2 / 3`. -/
theorem lt_struweLineJoinThirdHeight_sub (hγ : γ' ∈ Ioc 0 (1 / 100)) (hδ : 0 < δ') :
    ℓ' < struweLineJoinThirdHeight δ' γ' ℓ' - δ' / 4 := by
  have h₁ := struweLineOffset_nonneg (lineSqrtJoinSlope_pos hγ.1)
    ((lineSqrtJoinSlope_le hγ).trans (by norm_num))
  have h₂ := two_div_three_le_struweShape_one_one_zero_exp_one_div_nine
  rw [struweLineJoinThirdHeight_def]
  nlinarith

/-- **`lineSqrtJoin`, near a point.** In the ranges of the parameters and for
`y ≥ ℓ₁ (1 + η' / 2)`, `struweLineJoin δ' γ' ℓ'` agrees with `lineSqrtJoin γ' ℓ'` on a
neighbourhood of `y`, as `y` lies past `ℓ' + 2 d' K' δ'`
(`SymplecticGeometry.add_two_mul_lineSqrtJoinSlope_mul_exp_mul_lt`). Here
`d' = lineSqrtJoinSlope γ'`, `K' = exp (4 / d'²)`, `ℓ₁ = lineSqrtJoinCenter γ'` and
`η' = sqrtJoinScale γ'`. -/
theorem struweLineJoin_eventuallyEq_lineSqrtJoin (hγ : γ' ∈ Ioc 0 (1 / 100))
    (hℓ' : ℓ' ≤ lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 100)) (hδ : 0 < δ')
    (hδ' : 82 * exp (4 / lineSqrtJoinSlope γ' ^ 2) * δ' ≤ ℓ' * lineSqrtJoinSlope γ' ^ 3)
    (hy : lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 2) ≤ y) :
    struweLineJoin δ' γ' ℓ' =ᶠ[𝓝 y] lineSqrtJoin γ' ℓ' := by
  filter_upwards [Ioi_mem_nhds
    ((add_two_mul_lineSqrtJoinSlope_mul_exp_mul_lt hγ hℓ' hδ').trans_le hy)] with z hz
  exact struweLineJoin_of_ge hδ hγ.1 (le_of_lt hz)

/-- **The radius on the bent leaf.** In the ranges of the parameters, for `y ≤ ℓ₁ (1 + η' / 2)`,
`struweLineJoin δ' γ' ℓ' y ≤ ℓ' d'³ / 2`: the bent leaf is monotone and is its line
`(y - ℓ') / d'` at `ℓ₁ (1 + η' / 2)`, where `ℓ₁ (1 + η' / 2) - ℓ' ≤ 11 η' ℓ₁ / 20` and
`η' ≤ 2 d'⁴ / 25`. Here `d' = lineSqrtJoinSlope γ'`, `ℓ₁ = lineSqrtJoinCenter γ'` and
`η' = sqrtJoinScale γ'`. -/
theorem struweLineJoin_le_of_le (hγ : γ' ∈ Ioc 0 (1 / 100))
    (hℓ' : ℓ' ∈ Icc (lineSqrtJoinCenter γ' * (1 - sqrtJoinScale γ' / 20))
      (lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 100))) (hδ : 0 < δ')
    (hδ' : 82 * exp (4 / lineSqrtJoinSlope γ' ^ 2) * δ' ≤ ℓ' * lineSqrtJoinSlope γ' ^ 3)
    (hy : y ≤ lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 2)) :
    struweLineJoin δ' γ' ℓ' y ≤ ℓ' * lineSqrtJoinSlope γ' ^ 3 / 2 := by
  have hd := lineSqrtJoinSlope_pos hγ.1
  have hd₂ : lineSqrtJoinSlope γ' ≤ 1 / 2 := (lineSqrtJoinSlope_le hγ).trans (by norm_num)
  have hη₄ := sqrtJoinScale_le_lineSqrtLeafSlope_pow_four hγ
  have hη := sqrtJoinScale_le_one_div_thousand hγ
  have hη₀ := sqrtJoinScale_pos hγ.1
  have hℓ₁ := one_le_lineSqrtJoinCenter hγ
  have hdD : lineSqrtLeafSlope γ' = 2 * lineSqrtJoinSlope γ' := by
    rw [lineSqrtJoinSlope_def]; ring
  rw [hdD] at hη₄
  have hlt := add_two_mul_lineSqrtJoinSlope_mul_exp_mul_lt hγ hℓ'.2 hδ'
  set d := lineSqrtJoinSlope γ'
  rw [struweLineJoin_of_le δ' γ' ℓ' hy]
  refine (monotone_bendLeaf hδ hd hd₂ ℓ' hy).trans ?_
  rw [bendLeaf_eqOn_Ici hδ hd ℓ' (mem_Ici.2 hlt.le), div_le_iff₀ hd]
  -- `B - ℓ' ≤ 11 η' ℓ₁ / 20`, `η' ≤ 2 d'⁴ / 25` and `ℓ₁ ≤ 2 ℓ'`.
  have h₂ : sqrtJoinScale γ' * lineSqrtJoinCenter γ' ≤ (2 * d) ^ 4 / 200 * lineSqrtJoinCenter γ' :=
    mul_le_mul_of_nonneg_right hη₄ (by linarith)
  have h₃ : d ^ 4 * lineSqrtJoinCenter γ' ≤ d ^ 4 * (2 * ℓ') :=
    mul_le_mul_of_nonneg_left (by nlinarith [hℓ'.1]) (by positivity)
  nlinarith [hℓ'.1]

/-- **The start of the bounds is on the Struwe piece.** In the ranges of the parameters, at
`y_s = struweLineJoinThirdHeight δ' γ' ℓ' - δ' / 4` the radius of `struweLineJoin δ' γ' ℓ'` lies in
`[exp (1 / 9) δ' - δ' / 12, exp (1 / 9) δ']`, the radii of the Struwe piece from just below its
point of slope `1 / 3` up to it (`SymplecticGeometry.bendLeaf_add_mul_struweShape`). -/
theorem struweLineJoin_mem_Icc_struweLineJoinThirdHeight_sub (hγ : γ' ∈ Ioc 0 (1 / 100))
    (hℓ' : ℓ' ≤ lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 100)) (hδ : 0 < δ')
    (hδ' : 82 * exp (4 / lineSqrtJoinSlope γ' ^ 2) * δ' ≤ ℓ' * lineSqrtJoinSlope γ' ^ 3) :
    struweLineJoin δ' γ' ℓ' (struweLineJoinThirdHeight δ' γ' ℓ' - δ' / 4) ∈
      Icc (exp (1 / 9) * δ' - δ' / 12) (exp (1 / 9) * δ') := by
  have hd := lineSqrtJoinSlope_pos hγ.1
  have hd₂ : lineSqrtJoinSlope γ' ≤ 1 / 2 := (lineSqrtJoinSlope_le hγ).trans (by norm_num)
  set d := lineSqrtJoinSlope γ'
  have hlt := struweLineJoinThirdHeight_lt hγ hℓ' hδ hδ'
  have e : (struweLineJoinThirdHeight δ' γ' ℓ' - δ' / 4 - ℓ') / δ' - struweLineOffset d =
      struweShape 1 1 0 (exp (1 / 9)) - 1 / 4 := by
    rw [struweLineJoinThirdHeight_def]
    field_simp
    ring
  obtain ⟨h₁, h₂⟩ := one_div_ten_lt_and_le_struweOverR_of_le (d := d) hδ
    (ℓ := ℓ') (R := struweLineJoinThirdHeight δ' γ' ℓ' - δ' / 4)
    (le_of_eq (by rw [struweLineJoinThirdHeight_def]))
  rw [e] at h₁ h₂
  have hup : struweOverR (struweShape 1 1 0 (exp (1 / 9)) - 1 / 4) ≤ exp (1 / 9) :=
    (struweOverR_le_iff_le_struweShape (by linarith) (one_le_exp (by norm_num))).2 (by linarith)
  have hK := (exp_one_div_nine_mul_mem_Ico hδ hd hd₂).2
  rw [struweLineJoin_of_le δ' γ' ℓ' (by linarith),
    bendLeaf_eq_mul_struweOverR hδ hd hd₂ (by rw [e]; exact h₁.le) (by
      rw [e]; nlinarith [mul_le_mul_of_nonneg_left hup hδ.le]), e]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hup hδ.le,
    mul_le_mul_of_nonneg_left h₂ hδ.le]

/-- **The slope.** In the ranges of the parameters, the slope of `struweLineJoin δ' γ' ℓ'` lies in
`[1 / 8, 2 / γ']` at every `y ≥ struweLineJoinThirdHeight δ' γ' ℓ' - δ' / 4`. On the bent leaf
it is at least the smaller of `1 / d'` and `√(log x)` with `x ≥ exp (1 / 9) - 1 / 12`
(`SymplecticGeometry.min_sqrt_log_struweOverR_le_deriv_bendLeaf`), and at most
`3 / d' ≤ 2 / γ'`; beyond, it is that of `lineSqrtJoin γ' ℓ'`. -/
theorem deriv_struweLineJoin_mem_Icc (hγ : γ' ∈ Ioc 0 (1 / 100))
    (hℓ' : ℓ' ∈ Icc (lineSqrtJoinCenter γ' * (1 - sqrtJoinScale γ' / 20))
      (lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 100))) (hδ : 0 < δ')
    (hδ' : 82 * exp (4 / lineSqrtJoinSlope γ' ^ 2) * δ' ≤ ℓ' * lineSqrtJoinSlope γ' ^ 3)
    (hy : struweLineJoinThirdHeight δ' γ' ℓ' - δ' / 4 ≤ y) :
    deriv (struweLineJoin δ' γ' ℓ') y ∈ Icc (1 / 8) (2 / γ') := by
  have hd := lineSqrtJoinSlope_pos hγ.1
  have hd₂ : lineSqrtJoinSlope γ' ≤ 1 / 2 := (lineSqrtJoinSlope_le hγ).trans (by norm_num)
  have hd₁ := lineSqrtJoinSlope_le hγ
  have hdγ := mul_le_lineSqrtJoinSlope hγ
  rcases lt_or_ge y (lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 2)) with hB | hB
  · rw [(struweLineJoin_eventuallyEq_of_lt hB).deriv_eq]
    set d := lineSqrtJoinSlope γ'
    obtain ⟨hv, hS⟩ := one_div_ten_lt_and_le_struweOverR_of_le (d := d) hδ (ℓ := ℓ') (R := y)
      (by rw [struweLineJoinThirdHeight_def] at hy; exact hy)
    refine ⟨le_trans (le_min ?_ ?_) (min_sqrt_log_struweOverR_le_deriv_bendLeaf hδ hd hd₂ hv),
      (deriv_bendLeaf_mem_Icc hδ hd hd₂ ℓ' y).2.trans ?_⟩
    · -- `log x ≥ 1 - 1 / x ≥ 1 / 64` for `x ≥ exp (1 / 9) - 1 / 12 ≥ 1 + 1 / 36`.
      have hx₁ : 1 + 1 / 36 ≤ struweOverR ((y - ℓ') / δ' - struweLineOffset d) := by
        linarith [add_one_le_exp (1 / 9 : ℝ)]
      have hlog : 1 / 64 ≤ log (struweOverR ((y - ℓ') / δ' - struweLineOffset d)) := by
        refine le_trans ?_ (one_sub_inv_le_log_of_pos (by linarith))
        rw [le_sub_comm, inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
      rw [le_sqrt (by norm_num) (by linarith)]
      linarith
    · rw [le_div_iff₀ hd]; linarith
    · rw [div_le_div_iff₀ hd hγ.1]; linarith
  · have he := struweLineJoin_eventuallyEq_lineSqrtJoin hγ hℓ'.2 hδ hδ' hB
    rw [he.deriv_eq]
    have h := deriv_lineSqrtJoin_mem_Icc hγ hℓ' y
    exact ⟨h.1, h.2.trans (div_le_div_of_nonneg_right (by norm_num) hγ.1.le)⟩

/-- **Positivity.** In the ranges of the parameters, `struweLineJoin δ' γ' ℓ' y > 0` for every
real `y`: below `ℓ₁ (1 + η' / 2)` the profile is the bent leaf, which is positive, and from there
on `y > ℓ'`, where `lineSqrtJoin γ' ℓ'` is positive. Here `ℓ₁ = lineSqrtJoinCenter γ'` and
`η' = sqrtJoinScale γ'`. -/
theorem struweLineJoin_pos (hγ : γ' ∈ Ioc 0 (1 / 100))
    (hℓ' : ℓ' ∈ Icc (lineSqrtJoinCenter γ' * (1 - sqrtJoinScale γ' / 20))
      (lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 100))) (hδ : 0 < δ')
    (hδ' : 82 * exp (4 / lineSqrtJoinSlope γ' ^ 2) * δ' ≤ ℓ' * lineSqrtJoinSlope γ' ^ 3)
    (y : ℝ) : 0 < struweLineJoin δ' γ' ℓ' y := by
  have hd := lineSqrtJoinSlope_pos hγ.1
  have hd₂ : lineSqrtJoinSlope γ' ≤ 1 / 2 := (lineSqrtJoinSlope_le hγ).trans (by norm_num)
  rcases le_or_gt y (lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 2)) with hB | hB
  · rw [struweLineJoin_of_le δ' γ' ℓ' hB]
    exact bendLeaf_pos hδ hd hd₂ ℓ' y
  · rw [(struweLineJoin_eventuallyEq_lineSqrtJoin hγ hℓ'.2 hδ hδ' hB.le).eq_of_nhds]
    exact lineSqrtJoin_pos hγ hℓ' (hℓ'.2.trans_lt ((lineSqrtJoinCenter_mul_lt_mul hγ).trans hB))

/-- **The margin.** In the ranges of the parameters and for `y > 0`, the leaf over `y` of
`struweLineJoin δ' γ' ℓ'` has the margin `γ'² / 13` at the point over `y`. Below
`ℓ₁ (1 + η' / 2)` the bent leaf has `d'² / 50 ≥ γ'² / 13`
(`SymplecticGeometry.isShapeLevelMarginAt_bendLeaf`, with `d' ≥ 63 γ' / 32`); from there on
`y > ℓ'`, and `lineSqrtJoin γ' ℓ'` has `γ'² / 13`
(`SymplecticGeometry.isShapeLevelMarginAt_lineSqrtJoin`). Here `ℓ₁ = lineSqrtJoinCenter γ'` and
`η' = sqrtJoinScale γ'`. -/
theorem isShapeLevelMarginAt_struweLineJoin (hγ : γ' ∈ Ioc 0 (1 / 100))
    (hℓ' : ℓ' ∈ Icc (lineSqrtJoinCenter γ' * (1 - sqrtJoinScale γ' / 20))
      (lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 100))) (hδ : 0 < δ')
    (hδ' : 82 * exp (4 / lineSqrtJoinSlope γ' ^ 2) * δ' ≤ ℓ' * lineSqrtJoinSlope γ' ^ 3)
    (hy : 0 < y) :
    IsShapeLevelMarginAt (γ' ^ 2 / 13) (shapeGraphOverR (struweLineJoin δ' γ' ℓ'))
      (y ^ 2, struweLineJoin δ' γ' ℓ' y ^ 2) := by
  have hd := lineSqrtJoinSlope_pos hγ.1
  have hd₂ : lineSqrtJoinSlope γ' ≤ 1 / 2 := (lineSqrtJoinSlope_le hγ).trans (by norm_num)
  have hdγ := mul_le_lineSqrtJoinSlope hγ
  rcases lt_or_ge y (lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 2)) with hB | hB
  · refine IsShapeLevelMarginAt.congr_of_eventuallyEq_shapeGraphOverR ?_
      (struweLineJoin_eventuallyEq_of_lt hB) hy.le
    have hρ := struweLineJoin_le_of_le hγ hℓ' hδ hδ' hB.le
    rw [struweLineJoin_of_le δ' γ' ℓ' hB.le] at hρ
    refine (isShapeLevelMarginAt_bendLeaf hδ hd hd₂ hδ' hy hρ).mono ?_
    have h₂ : (63 * γ' / 32) ^ 2 ≤ lineSqrtJoinSlope γ' ^ 2 :=
      pow_le_pow_left₀ (by linarith [hγ.1]) hdγ 2
    nlinarith
  · have hℓy : ℓ' < y := hℓ'.2.trans_lt ((lineSqrtJoinCenter_mul_lt_mul hγ).trans_le hB)
    exact IsShapeLevelMarginAt.congr_of_eventuallyEq_shapeGraphOverR
      (isShapeLevelMarginAt_lineSqrtJoin hγ hℓ' hℓy)
      (struweLineJoin_eventuallyEq_lineSqrtJoin hγ hℓ'.2 hδ hδ' hB) (by linarith)

/-- **The product of the profile and its slope.** In the ranges of the parameters and for
`y ≥ struweLineJoinThirdHeight δ' γ' ℓ' - δ' / 4`, `ρ y ρ'(y) ≤ (2 / γ')² y`,
`ρ = struweLineJoin δ' γ' ℓ'`: on the bent leaf `ρ ρ' ≤ (ℓ' d'³ / 2) (3 / d') ≤ ℓ' ≤ y`. -/
theorem struweLineJoin_mul_deriv_le (hγ : γ' ∈ Ioc 0 (1 / 100))
    (hℓ' : ℓ' ∈ Icc (lineSqrtJoinCenter γ' * (1 - sqrtJoinScale γ' / 20))
      (lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 100))) (hδ : 0 < δ')
    (hδ' : 82 * exp (4 / lineSqrtJoinSlope γ' ^ 2) * δ' ≤ ℓ' * lineSqrtJoinSlope γ' ^ 3)
    (hy : struweLineJoinThirdHeight δ' γ' ℓ' - δ' / 4 ≤ y) :
    struweLineJoin δ' γ' ℓ' y * deriv (struweLineJoin δ' γ' ℓ') y ≤ (2 / γ') ^ 2 * y := by
  have hd := lineSqrtJoinSlope_pos hγ.1
  have hd₂ : lineSqrtJoinSlope γ' ≤ 1 / 2 := (lineSqrtJoinSlope_le hγ).trans (by norm_num)
  have hd₁ := lineSqrtJoinSlope_le hγ
  have hℓy := (lt_struweLineJoinThirdHeight_sub hγ hδ).trans_le hy
  have hℓ'₁ := one_le_of_lineSqrtJoinCenter_mul_le hγ hℓ'.1
  have hγ₂ : 0 < γ' ^ 2 := pow_pos hγ.1 2
  have hγ₁ : γ' ^ 2 ≤ 1 := by nlinarith [hγ.1, hγ.2]
  have h4 : y ≤ (2 / γ') ^ 2 * y := by
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hγ₂]; nlinarith
  rcases lt_or_ge y (lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 2)) with hB | hB
  · have hρ := struweLineJoin_le_of_le hγ hℓ' hδ hδ' hB.le
    have hρ₀ := (struweLineJoin_pos hγ hℓ' hδ hδ' y).le
    rw [(struweLineJoin_eventuallyEq_of_lt hB).deriv_eq]
    have h' := (deriv_bendLeaf_mem_Icc hδ hd hd₂ ℓ' y).2
    set d := lineSqrtJoinSlope γ'
    calc struweLineJoin δ' γ' ℓ' y * deriv (bendLeaf δ' ℓ' d) y ≤ ℓ' * d ^ 3 / 2 * (3 / d) :=
          mul_le_mul hρ h' (by linarith [(deriv_bendLeaf_mem_Icc hδ hd hd₂ ℓ' y).1])
            (by positivity)
      _ = 3 * ℓ' * d ^ 2 / 2 := by field_simp
      _ ≤ y := by nlinarith
      _ ≤ (2 / γ') ^ 2 * y := h4
  · have he := struweLineJoin_eventuallyEq_lineSqrtJoin hγ hℓ'.2 hδ hδ' hB
    rw [he.deriv_eq, he.eq_of_nhds]
    refine (lineSqrtJoin_mul_deriv_le hγ hℓ' hℓy).trans ?_
    rw [div_pow, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith) hγ₂.le

/-- **The log-slope below the standard part.** In the ranges of the parameters and for
`struweLineJoinThirdHeight δ' γ' ℓ' - δ' / 4 ≤ y ≤ √(1 + 16 γ'²)`, `y ρ'(y) / ρ y ≥ 12`,
`ρ = struweLineJoin δ' γ' ℓ'`: on the bent leaf `ρ ≤ 1 / 96`, `ρ' ≥ 1 / 8` and `y ≥ 1`. -/
theorem twelve_le_mul_deriv_struweLineJoin_div (hγ : γ' ∈ Ioc 0 (1 / 100))
    (hℓ' : ℓ' ∈ Icc (lineSqrtJoinCenter γ' * (1 - sqrtJoinScale γ' / 20))
      (lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 100))) (hδ : 0 < δ')
    (hδ' : 82 * exp (4 / lineSqrtJoinSlope γ' ^ 2) * δ' ≤ ℓ' * lineSqrtJoinSlope γ' ^ 3)
    (hy : struweLineJoinThirdHeight δ' γ' ℓ' - δ' / 4 ≤ y) (hy' : y ≤ √(1 + 16 * γ' ^ 2)) :
    12 ≤ y * deriv (struweLineJoin δ' γ' ℓ') y / struweLineJoin δ' γ' ℓ' y := by
  have hd := lineSqrtJoinSlope_pos hγ.1
  have hd₁ := lineSqrtJoinSlope_le hγ
  have hℓy := (lt_struweLineJoinThirdHeight_sub hγ hδ).trans_le hy
  have hℓ'₁ := one_le_of_lineSqrtJoinCenter_mul_le hγ hℓ'.1
  rcases lt_or_ge y (lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 2)) with hB | hB
  · have hρ := struweLineJoin_le_of_le hγ hℓ' hδ hδ' hB.le
    have hρ₀ := struweLineJoin_pos hγ hℓ' hδ hδ' y
    have hρ' := (deriv_struweLineJoin_mem_Icc hγ hℓ' hδ hδ' hy).1
    have hη := sqrtJoinScale_le_one_div_thousand hγ
    have hℓ₁ := lineSqrtJoinCenter_mul hγ
    -- `ℓ' ≤ 41 / 40` and `d' ≤ 1 / 25`, so `ρ ≤ ℓ' d'³ / 2 ≤ 1 / 96`.
    have hℓ'' : ℓ' ≤ 41 / 40 := by nlinarith [hℓ'.2, sqrtJoinScale_pos hγ.1]
    have hd3 : lineSqrtJoinSlope γ' ^ 3 ≤ (1 / 25) ^ 3 := pow_le_pow_left₀ hd.le hd₁ 3
    have hρ96 : struweLineJoin δ' γ' ℓ' y ≤ 1 / 96 := by nlinarith
    have h : 1 * (1 / 8) ≤ y * deriv (struweLineJoin δ' γ' ℓ') y :=
      mul_le_mul (by linarith) hρ' (by norm_num) (by linarith)
    rw [le_div_iff₀ hρ₀]
    linarith
  · have he := struweLineJoin_eventuallyEq_lineSqrtJoin hγ hℓ'.2 hδ hδ' hB
    rw [he.deriv_eq, he.eq_of_nhds]
    exact twelve_le_mul_deriv_lineSqrtJoin_div hγ hℓ' hℓy hy'

/-- **The second derivative.** There is an absolute `C` such that in the ranges of the parameters
and for `y ≥ struweLineJoinThirdHeight δ' γ' ℓ' - δ' / 4`, `ρ y |ρ''(y)| ≤ C / γ'²`,
`ρ = struweLineJoin δ' γ' ℓ'`: on the bent leaf by
`SymplecticGeometry.exists_bendLeaf_mul_abs_iteratedDeriv_two_le` and `d' ≥ γ'`, beyond by
`SymplecticGeometry.exists_lineSqrtJoin_mul_abs_iteratedDeriv_two_le`. -/
theorem exists_struweLineJoin_mul_abs_iteratedDeriv_two_le :
    ∃ C, ∀ γ' ∈ Ioc (0 : ℝ) (1 / 100),
      ∀ ℓ' ∈ Icc (lineSqrtJoinCenter γ' * (1 - sqrtJoinScale γ' / 20))
        (lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 100)), ∀ δ' > 0,
        82 * exp (4 / lineSqrtJoinSlope γ' ^ 2) * δ' ≤ ℓ' * lineSqrtJoinSlope γ' ^ 3 →
        ∀ y ≥ struweLineJoinThirdHeight δ' γ' ℓ' - δ' / 4,
          struweLineJoin δ' γ' ℓ' y * |iteratedDeriv 2 (struweLineJoin δ' γ' ℓ') y| ≤
            C / γ' ^ 2 := by
  obtain ⟨C₁, hC₁⟩ := exists_bendLeaf_mul_abs_iteratedDeriv_two_le
  obtain ⟨C₂, hC₂⟩ := exists_lineSqrtJoin_mul_abs_iteratedDeriv_two_le
  refine ⟨max (max C₁ C₂) 0, fun γ' hγ ℓ' hℓ' δ' hδ hδ' y hy ↦ ?_⟩
  have hγ₂ : 0 < γ' ^ 2 := pow_pos hγ.1 2
  have hd := lineSqrtJoinSlope_pos hγ.1
  have hd₂ : lineSqrtJoinSlope γ' ≤ 1 / 2 := (lineSqrtJoinSlope_le hγ).trans (by norm_num)
  have hdγ := mul_le_lineSqrtJoinSlope hγ
  rcases lt_or_ge y (lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 2)) with hB | hB
  · have he := struweLineJoin_eventuallyEq_of_lt (δ' := δ') (ℓ' := ℓ') hB
    rw [he.iteratedDeriv_eq, he.eq_of_nhds]
    obtain ⟨hv, -⟩ := one_div_ten_lt_and_le_struweOverR_of_le (d := lineSqrtJoinSlope γ') hδ
      (ℓ := ℓ') (R := y) (by rw [struweLineJoinThirdHeight_def] at hy; exact hy)
    refine (hC₁ δ' hδ _ ⟨hd, hd₂⟩ ℓ' y hv).trans ?_
    have hγd : γ' ^ 2 ≤ lineSqrtJoinSlope γ' ^ 2 :=
      pow_le_pow_left₀ hγ.1.le (by linarith [hγ.1]) 2
    calc C₁ / lineSqrtJoinSlope γ' ^ 2 ≤ max (max C₁ C₂) 0 / lineSqrtJoinSlope γ' ^ 2 :=
          div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (by positivity)
      _ ≤ max (max C₁ C₂) 0 / γ' ^ 2 :=
          div_le_div_of_nonneg_left (le_max_right _ _) hγ₂ hγd
  · have he := struweLineJoin_eventuallyEq_lineSqrtJoin hγ hℓ'.2 hδ hδ' hB
    rw [he.iteratedDeriv_eq, he.eq_of_nhds]
    exact (hC₂ γ' hγ ℓ' hℓ' y).trans (div_le_div_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) hγ₂.le)

/-- **The bounds on each leaf.** There is an absolute `C` such that for `γ' ∈ (0, 1 / 100]`,
`ℓ' ∈ [ℓ₁ (1 - η' / 20), ℓ₁ (1 + η' / 100)]`, `0 < δ'` and `82 K' δ' ≤ ℓ' d'³`, with
`ρ = struweLineJoin δ' γ' ℓ'` and `y_s = struweLineJoinThirdHeight δ' γ' ℓ' - δ' / 4`:
`ℓ' < y_s`; `ρ y_s ∈ [exp (1 / 9) δ' - δ' / 12, exp (1 / 9) δ']`, so that `y_s` lies on the
Struwe piece; and at every `y ≥ y_s`, `ρ y > 0`, the leaf over `y` has the margin `γ'² / 13` at
the point over `y`, `ρ'(y) ∈ [1 / 8, 2 / γ']`, `ρ y ρ'(y) ≤ (2 / γ')² y`,
`ρ y |ρ''(y)| ≤ C / γ'²`, and the log-slope `y ρ'(y) / ρ y` is at least `12` if
`y ≤ √(1 + 16 γ'²)`. Here `d' = lineSqrtJoinSlope γ'`, `K' = exp (4 / d'²)`,
`ℓ₁ = lineSqrtJoinCenter γ'` and `η' = sqrtJoinScale γ'`. -/
theorem exists_struweLineJoin_bounds :
    ∃ C, ∀ γ' ∈ Ioc (0 : ℝ) (1 / 100),
      ∀ ℓ' ∈ Icc (lineSqrtJoinCenter γ' * (1 - sqrtJoinScale γ' / 20))
        (lineSqrtJoinCenter γ' * (1 + sqrtJoinScale γ' / 100)), ∀ δ' > 0,
        82 * exp (4 / lineSqrtJoinSlope γ' ^ 2) * δ' ≤ ℓ' * lineSqrtJoinSlope γ' ^ 3 →
        ℓ' < struweLineJoinThirdHeight δ' γ' ℓ' - δ' / 4 ∧
        struweLineJoin δ' γ' ℓ' (struweLineJoinThirdHeight δ' γ' ℓ' - δ' / 4) ∈
          Icc (exp (1 / 9) * δ' - δ' / 12) (exp (1 / 9) * δ') ∧
        ∀ y ≥ struweLineJoinThirdHeight δ' γ' ℓ' - δ' / 4,
          0 < struweLineJoin δ' γ' ℓ' y ∧
          IsShapeLevelMarginAt (γ' ^ 2 / 13) (shapeGraphOverR (struweLineJoin δ' γ' ℓ'))
            (y ^ 2, struweLineJoin δ' γ' ℓ' y ^ 2) ∧
          deriv (struweLineJoin δ' γ' ℓ') y ∈ Icc (1 / 8) (2 / γ') ∧
          struweLineJoin δ' γ' ℓ' y * deriv (struweLineJoin δ' γ' ℓ') y ≤ (2 / γ') ^ 2 * y ∧
          struweLineJoin δ' γ' ℓ' y * |iteratedDeriv 2 (struweLineJoin δ' γ' ℓ') y| ≤
            C / γ' ^ 2 ∧
          (y ≤ √(1 + 16 * γ' ^ 2) →
            12 ≤ y * deriv (struweLineJoin δ' γ' ℓ') y / struweLineJoin δ' γ' ℓ' y) := by
  obtain ⟨C, hC⟩ := exists_struweLineJoin_mul_abs_iteratedDeriv_two_le
  exact ⟨C, fun γ' hγ ℓ' hℓ' δ' hδ hδ' ↦ ⟨lt_struweLineJoinThirdHeight_sub hγ hδ,
    struweLineJoin_mem_Icc_struweLineJoinThirdHeight_sub hγ hℓ'.2 hδ hδ', fun y hy ↦
    ⟨struweLineJoin_pos hγ hℓ' hδ hδ' y, isShapeLevelMarginAt_struweLineJoin hγ hℓ' hδ hδ'
      ((one_pos.trans_le (one_le_of_lineSqrtJoinCenter_mul_le hγ hℓ'.1)).trans
        ((lt_struweLineJoinThirdHeight_sub hγ hδ).trans_le hy)),
      deriv_struweLineJoin_mem_Icc hγ hℓ' hδ hδ' hy, struweLineJoin_mul_deriv_le hγ hℓ' hδ hδ' hy,
      hC γ' hγ ℓ' hℓ' δ' hδ hδ' y hy, twelve_le_mul_deriv_struweLineJoin_div hγ hℓ' hδ hδ' hy⟩⟩⟩

end SymplecticGeometry

end
