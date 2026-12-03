/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.StruweLineJoin

import SymplecticGeometry.Analysis.SpecialFunctions.Sqrt

/-!
# The bent leaf of the model handle

For `γ ∈ (0, 1 / 100]` write `b = lineSqrtLeafQuadSlope γ = 63 γ / 16`,
`D = lineSqrtLeafSlope γ = b + 65 b³ / 16`, `η = sqrtJoinScale γ = D b³ / 200`,
`d = lineSqrtJoinSlope γ = D / 2`, `K = exp (4 / d²)` and `ℓ₁ = lineSqrtJoinCenter γ = 1 / (1 - η)`.
This file fixes one point of the parameters of `SymplecticGeometry.struweLineJoin`: the label
`ℓ₁`, and the width `δ = SymplecticGeometry.bentHandleScale γ = η ℓ₁ / (1000 K)`. The leaf

* `SymplecticGeometry.bentHandleLeaf γ = struweLineJoin δ γ ℓ₁`, a radius over the height `R`,

is the cylinder `r = κ₀ δ` (`κ₀ = SymplecticGeometry.axisTurnRadius`) around the core, then the
turn, the Struwe piece and the line of `SymplecticGeometry.bendLeaf δ ℓ₁ d`, then
`SymplecticGeometry.lineSqrtJoin γ ℓ₁`, which ends on the standard leaf `√(R² - 1) / 8`, the level
`64 t - s = -1` of the model handle, as `ℓ₁ (1 - η) = 1`.

At this point the hypothesis `82 K δ ≤ ℓ₁ d³` of `SymplecticGeometry.exists_struweLineJoin_bounds`
holds (`SymplecticGeometry.mul_exp_mul_bentHandleScale_le`), as `82 η / 1000 ≤ d³`, and `ℓ₁` lies
in the range of labels of that statement. Its API, for `γ ∈ (0, 1 / 100]`:

* `SymplecticGeometry.contDiff_bentHandleLeaf`: it is smooth on all of `ℝ`, by
  `SymplecticGeometry.contDiffOn_struweLineJoin` on `(0, ∞)` and as the smooth bent leaf below
  `1` (`SymplecticGeometry.struweLineJoin_eventuallyEq_of_lt`,
  `SymplecticGeometry.contDiff_bendLeaf`);
* `SymplecticGeometry.bentHandleLeaf_of_le_one`: it is the cylinder `κ₀ δ` for `R ≤ 1`, since
  `1 ≤ H - 2 δ / 9` for the height `H = ℓ₁ + δ * struweLineOffset d` at which the Struwe piece of
  the bent leaf starts
  (`SymplecticGeometry.one_le_lineSqrtJoinCenter_add_bentHandleScale_mul_struweLineOffset_sub`,
  `SymplecticGeometry.bendLeaf_eqOn_Iic`);
* `SymplecticGeometry.bentHandleLeaf_eq_sqrt`: it is `√(R² - 1) / 8` for `R ≥ √(1 + 16 γ²)`, by
  `SymplecticGeometry.lineSqrtJoin_eq_sqrt`;
* `SymplecticGeometry.deriv_bentHandleLeaf_mem_Icc`: its slope lies in `[0, 2 / γ]`: in `[0, 3 / d]`
  on the bent leaf (`SymplecticGeometry.deriv_bendLeaf_mem_Icc`), with `3 / d ≤ 2 / γ`, and beyond
  in `[1 / 8, 2 / γ]` (`SymplecticGeometry.deriv_struweLineJoin_mem_Icc`). So it is monotone
  (`SymplecticGeometry.monotone_bentHandleLeaf`) and at least `κ₀ δ`
  (`SymplecticGeometry.axisTurnRadius_mul_le_bentHandleLeaf`), so positive
  (`SymplecticGeometry.bentHandleLeaf_pos`);
* `SymplecticGeometry.bentHandleLeaf_le_of_le_sqrt`: it is at most `γ / 2` up to `√(1 + 16 γ²)`,
  so the radius `κ₀ δ` of its cylinder is at most `γ / 2`
  (`SymplecticGeometry.axisTurnRadius_mul_bentHandleScale_le`);
* `SymplecticGeometry.exists_abs_bentHandleLeaf_mul_iteratedDeriv_two_le`: an absolute `C₀` with
  `|σ R σ''(R)| ≤ C₀ / γ²`, `σ = bentHandleLeaf γ`. Beyond the bent leaf this is
  `SymplecticGeometry.exists_struweLineJoin_mul_abs_iteratedDeriv_two_le`, and on the bent leaf
  it is `SymplecticGeometry.exists_abs_bendLeaf_mul_iteratedDeriv_two_le` with `d ≥ γ`.

The margin of the leaf:

* `SymplecticGeometry.isShapeLevelMarginAt_bentHandleLeaf`: for `R > 0` the leaf has the margin
  `γ² / 13` at its point over `R`. From the height
  `y_s = struweLineJoinThirdHeight δ γ ℓ₁ - δ / 4` on, this is
  `SymplecticGeometry.isShapeLevelMarginAt_struweLineJoin`; below it the leaf is `bendLeaf δ ℓ₁ d`,
  with the margin `d² / 50` of `SymplecticGeometry.isShapeLevelMarginAt_bendLeaf`, and
  `γ² / 13 ≤ d² / 50` as `d ≥ 63 γ / 32`.

The leaf over `s`, `T s = bentHandleLeaf γ (√s) ^ 2`, and its level function:

* `SymplecticGeometry.contDiff_bentHandleLeaf_sqrt_sq`: `T` is smooth on all of `ℝ`, as it is
  constant for `s ≤ 1` (`SymplecticGeometry.bentHandleLeaf_sqrt_sq_of_le_one`), and its first
  two derivatives vanish for `s < 1` (`SymplecticGeometry.deriv_bentHandleLeaf_sqrt_sq_of_lt_one`,
  `SymplecticGeometry.iteratedDeriv_two_bentHandleLeaf_sqrt_sq_of_lt_one`);
* `SymplecticGeometry.exists_bentHandleLeaf_sqrt_sq_deriv_bounds`: an absolute `A` with
  `|T' s| ≤ 2` and `s |T'' s| ≤ A / γ²` where `s ≥ 0` and `T s ≤ γ²`, from the bounds on `σ'`
  and on `σ σ''`;
* `SymplecticGeometry.bentHandleLevel γ q = q.2 - T q.1`, smooth on `ℝ × ℝ`
  (`SymplecticGeometry.contDiff_bentHandleLevel`), unlike `shapeGraphOverR σ` at `t = 0`, with
  `∂/∂t = 1`, and with the slope `T'` and `κ = -T''` on its zero level
  (`SymplecticGeometry.slope_curvature_bentHandleLevel`);
* `SymplecticGeometry.bentHandleLevel_eq_of_le`: for `1 + 16 γ² ≤ s` it is the standard level
  function `(1 + 64 t - s) / 64`;
* `SymplecticGeometry.bentHandleLevel_eq_zero_iff_of_le`: in the quadrant, for `γ² ≤ t` or
  `(1 + γ)² ≤ s`, its zero level is the standard level `64 t - s = -1`;
* `SymplecticGeometry.isShapeLevelMarginAt_bentHandleLevel`: it has the margin `γ² / 13` at the
  points of its zero level with `s ≥ 0`, that of the leaf for `s ≥ 1`
  (`SymplecticGeometry.isShapeLevelMarginAt_iff_of_graph` for both level functions), and from
  `T' = T'' = 0` for `s < 1`;
* `SymplecticGeometry.exists_isLeviPosLevelMarginAt_bentHandleLevel`: an absolute `c > 0` such
  that on the handle `t ≤ γ²`, `s ≤ (1 + γ)²` the level of `bentHandleLevel γ ∘ shape` has the
  margin `c γ⁶` of `SymplecticGeometry.IsLeviPosLevelMarginAt`, by
  `SymplecticGeometry.IsShapeLevelMarginAt.isLeviPosLevelMarginAt_comp_shape` with a bound
  `B` of order `1 / γ²` on the slope and on `s |κ|`
  (`SymplecticGeometry.exists_bentHandleLeaf_sqrt_sq_deriv_bounds`).

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.7: Lemma 4.31 for the Struwe piece, Lemma 4.32 for the pieces that end on the standard leaf,
  Proposition 4.30 for the margin conditions read on the level function, Proposition 4.33 for
  putting them together, and Theorem 4.2 for the hypersurface around the cylinder.
-/

public section

noncomputable section

namespace SymplecticGeometry

open Real Set Filter Topology
open scoped ContDiff

variable {γ : ℝ}

/-! ### The width and the leaf -/

/-- **The width of the bent leaf of the model handle**: `δ = η ℓ₁ / (1000 K)`, with
`η = sqrtJoinScale γ`, `ℓ₁ = lineSqrtJoinCenter γ`, `d = lineSqrtJoinSlope γ` and
`K = exp (4 / d²)`. -/
def bentHandleScale (γ : ℝ) : ℝ :=
  sqrtJoinScale γ * lineSqrtJoinCenter γ / (1000 * exp (4 / lineSqrtJoinSlope γ ^ 2))

theorem bentHandleScale_def (γ : ℝ) :
    bentHandleScale γ =
      sqrtJoinScale γ * lineSqrtJoinCenter γ / (1000 * exp (4 / lineSqrtJoinSlope γ ^ 2)) :=
  (rfl)

/-- **The bent leaf of the model handle**, a radius over the height `R`: the profile
`struweLineJoin δ γ ℓ₁` at `δ = bentHandleScale γ` and `ℓ₁ = lineSqrtJoinCenter γ`. It is a
cylinder around the core, then the bent leaf `bendLeaf δ ℓ₁ d`, `d = lineSqrtJoinSlope γ`, and
then `lineSqrtJoin γ ℓ₁`, which ends on the standard leaf `√(R² - 1) / 8`. -/
def bentHandleLeaf (γ R : ℝ) : ℝ :=
  struweLineJoin (bentHandleScale γ) γ (lineSqrtJoinCenter γ) R

theorem bentHandleLeaf_def (γ R : ℝ) :
    bentHandleLeaf γ R = struweLineJoin (bentHandleScale γ) γ (lineSqrtJoinCenter γ) R :=
  (rfl)

theorem bentHandleScale_pos (hγ : γ ∈ Ioc 0 (1 / 100)) : 0 < bentHandleScale γ := by
  have := sqrtJoinScale_pos hγ.1
  have := one_le_lineSqrtJoinCenter hγ
  rw [bentHandleScale_def]
  positivity

/-- **The hypothesis on the width.** For `γ ∈ (0, 1 / 100]`, `82 K δ ≤ ℓ₁ d³`, with
`δ = bentHandleScale γ`, `d = lineSqrtJoinSlope γ`, `K = exp (4 / d²)` and
`ℓ₁ = lineSqrtJoinCenter γ`: the left side is `82 η ℓ₁ / 1000`, `η = sqrtJoinScale γ`, and
`η ≤ D⁴ / 200` with `D = 2 d ≤ 2 / 25`. -/
theorem mul_exp_mul_bentHandleScale_le (hγ : γ ∈ Ioc 0 (1 / 100)) :
    82 * exp (4 / lineSqrtJoinSlope γ ^ 2) * bentHandleScale γ ≤
      lineSqrtJoinCenter γ * lineSqrtJoinSlope γ ^ 3 := by
  have hℓ := one_le_lineSqrtJoinCenter hγ
  have hη := sqrtJoinScale_le_lineSqrtLeafSlope_pow_four hγ
  have hd := lineSqrtJoinSlope_pos hγ.1
  have hd₁ := lineSqrtJoinSlope_le hγ
  have hK := exp_pos (4 / lineSqrtJoinSlope γ ^ 2)
  have e : 82 * exp (4 / lineSqrtJoinSlope γ ^ 2) *
      (sqrtJoinScale γ * lineSqrtJoinCenter γ / (1000 * exp (4 / lineSqrtJoinSlope γ ^ 2))) =
      82 * sqrtJoinScale γ / 1000 * lineSqrtJoinCenter γ := by
    field_simp
  have h₁ : 82 * sqrtJoinScale γ / 1000 ≤ lineSqrtJoinSlope γ ^ 3 := by
    rw [lineSqrtJoinSlope_def] at hd hd₁ ⊢
    nlinarith [pow_pos hd 3]
  rw [bentHandleScale_def, e, mul_comm (lineSqrtJoinCenter γ)]
  exact mul_le_mul_of_nonneg_right h₁ (by linarith)

/-- **The cylinder covers the core.** For `γ ∈ (0, 1 / 100]`, `1 ≤ H - 2 δ / 9`, with
`δ = bentHandleScale γ` and `H = ℓ₁ + δ * struweLineOffset d` the height at which the Struwe
piece of the bent leaf starts, `d = lineSqrtJoinSlope γ`, `ℓ₁ = lineSqrtJoinCenter γ`: the offset is
at least `d K / 4 ≥ 1 / d ≥ 25`, `K = exp (4 / d²)`. -/
theorem one_le_lineSqrtJoinCenter_add_bentHandleScale_mul_struweLineOffset_sub
    (hγ : γ ∈ Ioc 0 (1 / 100)) :
    1 ≤ lineSqrtJoinCenter γ + bentHandleScale γ * struweLineOffset (lineSqrtJoinSlope γ) -
      2 * bentHandleScale γ / 9 := by
  have hℓ := one_le_lineSqrtJoinCenter hγ
  have hδ := bentHandleScale_pos hγ
  have hd := lineSqrtJoinSlope_pos hγ.1
  have hd₁ := lineSqrtJoinSlope_le hγ
  have hd₂ : lineSqrtJoinSlope γ ≤ 1 / 2 := hd₁.trans (by norm_num)
  have hΨ := mul_exp_div_four_le_struweLineOffset hd hd₂
  set d := lineSqrtJoinSlope γ
  have hK : 4 / d ^ 2 ≤ exp (4 / d ^ 2) := by linarith [add_one_le_exp (4 / d ^ 2)]
  have hdK : 4 / d ≤ d * exp (4 / d ^ 2) := by
    calc 4 / d = d * (4 / d ^ 2) := by field_simp
      _ ≤ d * exp (4 / d ^ 2) := mul_le_mul_of_nonneg_left hK hd.le
  have h4 : 100 ≤ 4 / d := by rw [le_div_iff₀ hd]; linarith
  nlinarith

/-! ### The cylinder, the standard part and smoothness -/

/-- **The cylinder.** For `γ ∈ (0, 1 / 100]` and `R ≤ 1`, `bentHandleLeaf γ R = κ₀ δ`, with
`κ₀ = axisTurnRadius` and `δ = bentHandleScale γ`. -/
theorem bentHandleLeaf_of_le_one (hγ : γ ∈ Ioc 0 (1 / 100)) {R : ℝ} (hR : R ≤ 1) :
    bentHandleLeaf γ R = axisTurnRadius * bentHandleScale γ := by
  rw [bentHandleLeaf_def, struweLineJoin_of_le _ _ _
    (hR.trans (one_lt_lineSqrtJoinCenter_mul hγ).le)]
  exact bendLeaf_eqOn_Iic (bentHandleScale_pos hγ) _ _
    (mem_Iic.2 (hR.trans
      (one_le_lineSqrtJoinCenter_add_bentHandleScale_mul_struweLineOffset_sub hγ)))

/-- **The standard part.** For `γ ∈ (0, 1 / 100]` and `R ≥ √(1 + 16 γ²)`,
`bentHandleLeaf γ R = √(R² - 1) / 8`, the leaf of the level `64 t - s = -1`. -/
theorem bentHandleLeaf_eq_sqrt (hγ : γ ∈ Ioc 0 (1 / 100)) {R : ℝ} (hR : √(1 + 16 * γ ^ 2) ≤ R) :
    bentHandleLeaf γ R = √(R ^ 2 - 1) / 8 := by
  rw [bentHandleLeaf_def, (struweLineJoin_eventuallyEq_lineSqrtJoin hγ
    (lineSqrtJoinCenter_mem_Icc hγ).2 (bentHandleScale_pos hγ) (mul_exp_mul_bentHandleScale_le hγ)
    ((lineSqrtJoinCenter_mul_le_sqrt hγ).trans hR)).eq_of_nhds]
  refine lineSqrtJoin_eq_sqrt hγ _ ((sqrt_le_sqrt ?_).trans hR)
  nlinarith [sq_nonneg γ]

/-- **The bent leaf of the model handle is smooth** on all of `ℝ`, for `γ ∈ (0, 1 / 100]`: on
`(0, ∞)` by `SymplecticGeometry.contDiffOn_struweLineJoin`, and below `1` it is the smooth bent
leaf `bendLeaf δ ℓ₁ d`. -/
theorem contDiff_bentHandleLeaf (hγ : γ ∈ Ioc 0 (1 / 100)) : ContDiff ℝ ∞ (bentHandleLeaf γ) := by
  have hd := lineSqrtJoinSlope_pos hγ.1
  have hd₂ : lineSqrtJoinSlope γ ≤ 1 / 2 := (lineSqrtJoinSlope_le hγ).trans (by norm_num)
  have hδ := bentHandleScale_pos hγ
  rw [show bentHandleLeaf γ = struweLineJoin (bentHandleScale γ) γ (lineSqrtJoinCenter γ) from
    funext (bentHandleLeaf_def γ)]
  refine contDiff_iff_contDiffAt.2 fun R ↦ ?_
  rcases lt_or_ge R 1 with h | h
  · exact (contDiff_bendLeaf hδ hd hd₂ _).contDiffAt.congr_of_eventuallyEq
      (struweLineJoin_eventuallyEq_of_lt (h.trans (one_lt_lineSqrtJoinCenter_mul hγ)))
  · exact (contDiffOn_struweLineJoin hγ (lineSqrtJoinCenter_mem_Icc hγ) hδ).contDiffAt
      (Ioi_mem_nhds (by linarith))

/-! ### The slope and the lower bound -/

/-- **The slope.** For `γ ∈ (0, 1 / 100]` and every `R`, the slope of `bentHandleLeaf γ` at `R`
lies in `[0, 2 / γ]`: on the bent leaf it is in `[0, 3 / d]`, `d = lineSqrtJoinSlope γ ≥ 63 γ / 32`,
and beyond in `[1 / 8, 2 / γ]`. -/
theorem deriv_bentHandleLeaf_mem_Icc (hγ : γ ∈ Ioc 0 (1 / 100)) (R : ℝ) :
    deriv (bentHandleLeaf γ) R ∈ Icc 0 (2 / γ) := by
  have hd := lineSqrtJoinSlope_pos hγ.1
  have hd₂ : lineSqrtJoinSlope γ ≤ 1 / 2 := (lineSqrtJoinSlope_le hγ).trans (by norm_num)
  have hdγ := mul_le_lineSqrtJoinSlope hγ
  have hδ := bentHandleScale_pos hγ
  have hδ' := mul_exp_mul_bentHandleScale_le hγ
  have hℓ := lineSqrtJoinCenter_mem_Icc hγ
  rw [show bentHandleLeaf γ = struweLineJoin (bentHandleScale γ) γ (lineSqrtJoinCenter γ) from
    funext (bentHandleLeaf_def γ)]
  rcases lt_or_ge R (lineSqrtJoinCenter γ * (1 + sqrtJoinScale γ / 2)) with hB | hB
  · rw [(struweLineJoin_eventuallyEq_of_lt hB).deriv_eq]
    obtain ⟨h₀, h₁⟩ := deriv_bendLeaf_mem_Icc hδ hd hd₂ (lineSqrtJoinCenter γ) R
    refine ⟨h₀, h₁.trans ?_⟩
    rw [div_le_div_iff₀ hd hγ.1]
    linarith
  · have hy := (sub_le_self _ (by positivity : 0 ≤ bentHandleScale γ / 4)).trans
      ((struweLineJoinThirdHeight_lt hγ hℓ.2 hδ hδ').le.trans hB)
    obtain ⟨h₀, h₁⟩ := deriv_struweLineJoin_mem_Icc hγ hℓ hδ hδ' hy
    exact ⟨by linarith, h₁⟩

/-- **The bent leaf of the model handle is monotone** for `γ ∈ (0, 1 / 100]`, as its slope is
nonnegative. -/
theorem monotone_bentHandleLeaf (hγ : γ ∈ Ioc 0 (1 / 100)) : Monotone (bentHandleLeaf γ) :=
  monotone_of_deriv_nonneg ((contDiff_bentHandleLeaf hγ).differentiable (by simp))
    fun R ↦ (deriv_bentHandleLeaf_mem_Icc hγ R).1

/-- **The leaf stays outside its cylinder.** For `γ ∈ (0, 1 / 100]` and every `R`,
`κ₀ δ ≤ bentHandleLeaf γ R`, with `κ₀ = axisTurnRadius` and `δ = bentHandleScale γ`: it is that
cylinder for `R ≤ 1`, and monotone. -/
theorem axisTurnRadius_mul_le_bentHandleLeaf (hγ : γ ∈ Ioc 0 (1 / 100)) (R : ℝ) :
    axisTurnRadius * bentHandleScale γ ≤ bentHandleLeaf γ R := by
  rcases le_total R 1 with h | h
  · exact (bentHandleLeaf_of_le_one hγ h).ge
  · exact (bentHandleLeaf_of_le_one hγ le_rfl).symm.le.trans (monotone_bentHandleLeaf hγ h)

/-- **The bent leaf of the model handle is positive** for `γ ∈ (0, 1 / 100]`. -/
theorem bentHandleLeaf_pos (hγ : γ ∈ Ioc 0 (1 / 100)) (R : ℝ) : 0 < bentHandleLeaf γ R :=
  (mul_pos (by linarith [axisTurnRadius_mem_Icc.1]) (bentHandleScale_pos hγ)).trans_le
    (axisTurnRadius_mul_le_bentHandleLeaf hγ R)

/-- **The leaf below the standard part.** For `γ ∈ (0, 1 / 100]` and `R ≤ √(1 + 16 γ²)`,
`bentHandleLeaf γ R ≤ γ / 2`: the leaf is monotone, and it is `γ / 2` at `√(1 + 16 γ²)`. -/
theorem bentHandleLeaf_le_of_le_sqrt (hγ : γ ∈ Ioc 0 (1 / 100)) {R : ℝ}
    (hR : R ≤ √(1 + 16 * γ ^ 2)) : bentHandleLeaf γ R ≤ γ / 2 := by
  have := monotone_bentHandleLeaf hγ hR
  rwa [bentHandleLeaf_eq_sqrt hγ le_rfl, sq_sqrt (by positivity), add_sub_cancel_left,
    show (16 : ℝ) * γ ^ 2 = (4 * γ) ^ 2 by ring, sqrt_sq (by linarith [hγ.1]),
    show 4 * γ / 8 = γ / 2 by ring] at this

/-- **The radius of the cylinder is small.** For `γ ∈ (0, 1 / 100]`, the radius `κ₀ δ` of the
cylinder of `bentHandleLeaf γ`, `κ₀ = axisTurnRadius` and `δ = bentHandleScale γ`, is at most
`γ / 2`. -/
theorem axisTurnRadius_mul_bentHandleScale_le (hγ : γ ∈ Ioc 0 (1 / 100)) :
    axisTurnRadius * bentHandleScale γ ≤ γ / 2 :=
  (axisTurnRadius_mul_le_bentHandleLeaf hγ 1).trans
    (bentHandleLeaf_le_of_le_sqrt hγ (one_le_sqrt.2 (by nlinarith [hγ.1])))

/-! ### The second derivative -/

/-- **The second derivative of the bent leaf of the model handle.** There is an absolute `C₀` such
that for `γ ∈ (0, 1 / 100]` and every `R`, `|σ R σ''(R)| ≤ C₀ / γ²`, `σ = bentHandleLeaf γ`. -/
theorem exists_abs_bentHandleLeaf_mul_iteratedDeriv_two_le :
    ∃ C₀, ∀ γ ∈ Ioc (0 : ℝ) (1 / 100), ∀ R,
      |bentHandleLeaf γ R * iteratedDeriv 2 (bentHandleLeaf γ) R| ≤ C₀ / γ ^ 2 := by
  obtain ⟨C₁, hC₁⟩ := exists_struweLineJoin_mul_abs_iteratedDeriv_two_le
  obtain ⟨C₂, hC₂⟩ := exists_abs_bendLeaf_mul_iteratedDeriv_two_le
  have hC₂₀ : 0 ≤ C₂ := by
    simpa using (abs_nonneg _).trans (hC₂ 1 one_pos (1 / 2) ⟨by norm_num, le_rfl⟩ 0 0)
  have hM : 0 ≤ max C₁ C₂ := hC₂₀.trans (le_max_right _ _)
  refine ⟨max C₁ C₂, fun γ hγ R ↦ ?_⟩
  have hγ₂ : 0 < γ ^ 2 := pow_pos hγ.1 2
  have hd := lineSqrtJoinSlope_pos hγ.1
  have hd₂ : lineSqrtJoinSlope γ ≤ 1 / 2 := (lineSqrtJoinSlope_le hγ).trans (by norm_num)
  have hdγ := mul_le_lineSqrtJoinSlope hγ
  have hδ := bentHandleScale_pos hγ
  have hδ' := mul_exp_mul_bentHandleScale_le hγ
  have hℓ := lineSqrtJoinCenter_mem_Icc hγ
  rw [show bentHandleLeaf γ = struweLineJoin (bentHandleScale γ) γ (lineSqrtJoinCenter γ) from
    funext (bentHandleLeaf_def γ)]
  set δ := bentHandleScale γ
  set ℓ₁ := lineSqrtJoinCenter γ
  set d := lineSqrtJoinSlope γ
  rcases lt_or_ge R (ℓ₁ * (1 + sqrtJoinScale γ / 2)) with hB | hB
  · -- On the bent leaf, with `γ ≤ d`.
    have he := struweLineJoin_eventuallyEq_of_lt (δ' := δ) (ℓ' := ℓ₁) hB
    rw [he.iteratedDeriv_eq, he.eq_of_nhds]
    have hγd : γ ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hγ.1.le (by linarith [hγ.1]) 2
    calc _ ≤ C₂ / d ^ 2 := hC₂ δ hδ d ⟨hd, hd₂⟩ ℓ₁ R
      _ ≤ max C₁ C₂ / d ^ 2 := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ max C₁ C₂ / γ ^ 2 := div_le_div_of_nonneg_left hM hγ₂ hγd
  · have hy := (sub_le_self _ (by positivity : 0 ≤ δ / 4)).trans
      ((struweLineJoinThirdHeight_lt hγ hℓ.2 hδ hδ').le.trans hB)
    rw [abs_mul, abs_of_pos (struweLineJoin_pos hγ hℓ hδ hδ' hy)]
    exact (hC₁ γ hγ ℓ₁ hℓ δ hδ hδ' R hy).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) hγ₂.le)

/-! ### The margin -/

/-- **The margin of the bent leaf of the model handle.** For `γ ∈ (0, 1 / 100]` and `R > 0`, the
curve `r = bentHandleLeaf γ R` has the margin `γ² / 13` at its point over `R`. From the height
`y_s = struweLineJoinThirdHeight δ γ ℓ₁ - δ / 4` on, this is
`SymplecticGeometry.isShapeLevelMarginAt_struweLineJoin`. Below `y_s` the leaf is
`bendLeaf δ ℓ₁ d` near `R`, at most `ℓ₁ d³ / 2` there
(`SymplecticGeometry.struweLineJoin_le_of_le`), so it has the margin `d² / 50` of
`SymplecticGeometry.isShapeLevelMarginAt_bendLeaf`, and `γ² / 13 ≤ d² / 50` as
`d ≥ 63 γ / 32`. Here `δ = bentHandleScale γ`, `ℓ₁ = lineSqrtJoinCenter γ` and
`d = lineSqrtJoinSlope γ`. -/
theorem isShapeLevelMarginAt_bentHandleLeaf (hγ : γ ∈ Ioc 0 (1 / 100)) {R : ℝ} (hR : 0 < R) :
    IsShapeLevelMarginAt (γ ^ 2 / 13) (shapeGraphOverR (bentHandleLeaf γ))
      (R ^ 2, bentHandleLeaf γ R ^ 2) := by
  have hd := lineSqrtJoinSlope_pos hγ.1
  have hd₂ : lineSqrtJoinSlope γ ≤ 1 / 2 := (lineSqrtJoinSlope_le hγ).trans (by norm_num)
  have hdγ := mul_le_lineSqrtJoinSlope hγ
  have hδ := bentHandleScale_pos hγ
  have hδ' := mul_exp_mul_bentHandleScale_le hγ
  have hℓ := lineSqrtJoinCenter_mem_Icc hγ
  rw [show bentHandleLeaf γ = struweLineJoin (bentHandleScale γ) γ (lineSqrtJoinCenter γ) from
    funext (bentHandleLeaf_def γ)]
  set δ := bentHandleScale γ
  set ℓ₁ := lineSqrtJoinCenter γ
  set d := lineSqrtJoinSlope γ
  set y := struweLineJoinThirdHeight δ γ ℓ₁ - δ / 4
  rcases le_or_gt y R with hy | hy
  · exact isShapeLevelMarginAt_struweLineJoin hγ hℓ hδ hδ' hy
  -- Below `y`, the bent leaf.
  have hyB : y ≤ ℓ₁ * (1 + sqrtJoinScale γ / 2) :=
    (sub_le_self _ (by positivity)).trans (struweLineJoinThirdHeight_lt hγ hℓ.2 hδ hδ').le
  have he := struweLineJoin_eventuallyEq_of_lt (δ' := δ) (ℓ' := ℓ₁) (hy.trans_le hyB)
  refine IsShapeLevelMarginAt.congr_of_eventuallyEq_shapeGraphOverR ?_ he hR.le
  have hle := struweLineJoin_le_of_le hγ hℓ hδ hδ' (hy.le.trans hyB)
  rw [struweLineJoin_of_le δ γ ℓ₁ (hy.le.trans hyB)] at hle
  refine (isShapeLevelMarginAt_bendLeaf hδ hd hd₂ hδ' hR hle).mono ?_
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
  nlinarith [hγ.1]

/-! ### The leaf as a graph over `s` -/

/-- **The bent leaf over `s`.** For `γ ∈ (0, 1 / 100]` and `s ≤ 1`,
`bentHandleLeaf γ (√s) ^ 2 = (κ₀ δ) ^ 2`, with `κ₀ = axisTurnRadius` and
`δ = bentHandleScale γ`. -/
theorem bentHandleLeaf_sqrt_sq_of_le_one (hγ : γ ∈ Ioc 0 (1 / 100)) {s : ℝ} (hs : s ≤ 1) :
    bentHandleLeaf γ (√s) ^ 2 = (axisTurnRadius * bentHandleScale γ) ^ 2 := by
  rw [bentHandleLeaf_of_le_one hγ ((sqrt_le_sqrt hs).trans_eq sqrt_one)]

/-- For `γ ∈ (0, 1 / 100]` and `s < 1`, the leaf over `s`, `s' ↦ bentHandleLeaf γ (√s') ^ 2`, is
constant near `s`. -/
theorem bentHandleLeaf_sqrt_sq_eventuallyEq (hγ : γ ∈ Ioc 0 (1 / 100)) {s : ℝ} (hs : s < 1) :
    (fun s' ↦ bentHandleLeaf γ (√s') ^ 2) =ᶠ[𝓝 s]
      fun _ ↦ (axisTurnRadius * bentHandleScale γ) ^ 2 := by
  filter_upwards [Iio_mem_nhds hs] with x hx using bentHandleLeaf_sqrt_sq_of_le_one hγ hx.le

/-- **The leaf over `s` is smooth** on all of `ℝ`, for `γ ∈ (0, 1 / 100]`: it is constant for
`s < 1`, and the composition of smooth maps for `s > 0`. -/
theorem contDiff_bentHandleLeaf_sqrt_sq (hγ : γ ∈ Ioc 0 (1 / 100)) :
    ContDiff ℝ ∞ fun s ↦ bentHandleLeaf γ (√s) ^ 2 := by
  refine contDiff_iff_contDiffAt.2 fun s ↦ ?_
  rcases lt_or_ge s 1 with h | h
  · exact contDiffAt_const.congr_of_eventuallyEq (bentHandleLeaf_sqrt_sq_eventuallyEq hγ h)
  · exact ((contDiff_bentHandleLeaf hγ).contDiffAt.comp s
      (contDiffAt_sqrt (by linarith))).pow 2

/-- **The slope of the leaf over `s` near the core.** For `γ ∈ (0, 1 / 100]` and `s < 1`, the
derivative of `s' ↦ bentHandleLeaf γ (√s') ^ 2` vanishes at `s`. -/
theorem deriv_bentHandleLeaf_sqrt_sq_of_lt_one (hγ : γ ∈ Ioc 0 (1 / 100)) {s : ℝ} (hs : s < 1) :
    deriv (fun s' ↦ bentHandleLeaf γ (√s') ^ 2) s = 0 := by
  rw [(bentHandleLeaf_sqrt_sq_eventuallyEq hγ hs).deriv_eq, deriv_const]

/-- **The second derivative of the leaf over `s` near the core.** For `γ ∈ (0, 1 / 100]` and
`s < 1`, the second derivative of `s' ↦ bentHandleLeaf γ (√s') ^ 2` vanishes at `s`. -/
theorem iteratedDeriv_two_bentHandleLeaf_sqrt_sq_of_lt_one (hγ : γ ∈ Ioc 0 (1 / 100)) {s : ℝ}
    (hs : s < 1) : iteratedDeriv 2 (fun s' ↦ bentHandleLeaf γ (√s') ^ 2) s = 0 := by
  rw [(bentHandleLeaf_sqrt_sq_eventuallyEq hγ hs).iteratedDeriv_eq, iteratedDeriv_const]
  simp

/-- **The derivatives of the leaf over `s` below the height `γ`.** There is an absolute `A > 0`
such that for `γ ∈ (0, 1 / 100]`, `s ≥ 0` and `bentHandleLeaf γ (√s) ^ 2 ≤ γ ^ 2`, the leaf over
`s`, `T s' = bentHandleLeaf γ (√s') ^ 2`, has `|T' s| ≤ 2` and `s |T'' s| ≤ A / γ ^ 2`. -/
theorem exists_bentHandleLeaf_sqrt_sq_deriv_bounds :
    ∃ A > 0, ∀ γ ∈ Ioc (0 : ℝ) (1 / 100), ∀ s : ℝ, 0 ≤ s → bentHandleLeaf γ (√s) ^ 2 ≤ γ ^ 2 →
      |deriv (fun s' ↦ bentHandleLeaf γ (√s') ^ 2) s| ≤ 2 ∧
        s * |iteratedDeriv 2 (fun s' ↦ bentHandleLeaf γ (√s') ^ 2) s| ≤ A / γ ^ 2 := by
  obtain ⟨C₀, hC₀⟩ := exists_abs_bentHandleLeaf_mul_iteratedDeriv_two_le
  refine ⟨3 + |C₀|, by positivity, fun γ hγ s hs₀ hσγ2 ↦ ?_⟩
  have hγ₀ := hγ.1
  have hγ₁ := hγ.2
  set T : ℝ → ℝ := fun s' ↦ bentHandleLeaf γ (√s') ^ 2
  set g := 1 / γ ^ 2 with hg
  have hg₁ : 1 ≤ g := by
    rw [hg, le_div_iff₀ (by positivity)]
    nlinarith
  rw [div_eq_mul_one_div]
  rcases lt_or_ge s 1 with h1 | h1
  · rw [deriv_bentHandleLeaf_sqrt_sq_of_lt_one hγ h1,
      iteratedDeriv_two_bentHandleLeaf_sqrt_sq_of_lt_one hγ h1]
    simp only [abs_zero, mul_zero]
    exact ⟨by norm_num, by positivity⟩
  have hs' : 0 < s := by linarith
  have hR1 : 1 ≤ √s := by rw [one_le_sqrt]; exact h1
  have hσ : ContDiffAt ℝ 2 (bentHandleLeaf γ) (√s) :=
    (contDiff_bentHandleLeaf hγ).contDiffAt.of_le (by simp)
  have hd : deriv T s = _ := deriv_sq_comp_sqrt (hσ.differentiableAt two_ne_zero) hs'
  have hd2 : iteratedDeriv 2 T s = _ := iteratedDeriv_two_sq_comp_sqrt hσ hs'
  set R := √s
  set σ := bentHandleLeaf γ R
  set u := deriv (bentHandleLeaf γ) R
  set w := iteratedDeriv 2 (bentHandleLeaf γ) R
  have hσ₀ : 0 < σ := bentHandleLeaf_pos hγ R
  have hσγ : σ ≤ γ := by nlinarith
  obtain ⟨hu₀, hu₁⟩ := deriv_bentHandleLeaf_mem_Icc hγ R
  have hσu : σ * u ≤ 2 := by
    calc σ * u ≤ γ * (2 / γ) := mul_le_mul hσγ hu₁ hu₀ hγ₀.le
      _ = 2 := by field_simp
  have hu2 : u ^ 2 ≤ 4 * g := by
    calc u ^ 2 ≤ (2 / γ) ^ 2 := pow_le_pow_left₀ hu₀ hu₁ 2
      _ = 4 * g := by rw [hg]; ring
  have hw : |σ * w| ≤ C₀ * g := by
    have := hC₀ γ hγ R
    rwa [hg, mul_one_div]
  have hCg : C₀ * g ≤ |C₀| * g := mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity)
  have hv : 0 ≤ σ * u / R := by positivity
  have hv₁ : σ * u / R ≤ 2 := (div_le_self (by positivity) hR1).trans hσu
  have hsR : s = R ^ 2 := (sq_sqrt hs₀).symm
  constructor
  · rw [hd, abs_of_nonneg hv]
    exact hv₁
  · have e : s * iteratedDeriv 2 T s = u ^ 2 / 2 + σ * w / 2 - σ * u / R / 2 := by
      rw [hd2, hsR]
      field_simp
      ring
    rw [show s * |iteratedDeriv 2 T s| = |s * iteratedDeriv 2 T s| by
      rw [abs_mul, abs_of_nonneg hs₀], e]
    have hwa := abs_le.1 hw
    rw [abs_le]
    constructor <;> nlinarith


/-! ### The level function -/

/-- **The level function of the bent leaf of the model handle**: `t - σ (√s) ^ 2` at
`q = (s, t)`, with `σ = bentHandleLeaf γ`. In the quadrant its zero level is the leaf
`r = σ R`, `R = √s`, `r = √t`. Unlike `shapeGraphOverR σ`, it is smooth on all of `ℝ × ℝ`. -/
def bentHandleLevel (γ : ℝ) (q : ℝ × ℝ) : ℝ :=
  q.2 - bentHandleLeaf γ (√q.1) ^ 2

theorem bentHandleLevel_def (γ : ℝ) (q : ℝ × ℝ) :
    bentHandleLevel γ q = q.2 - bentHandleLeaf γ (√q.1) ^ 2 :=
  (rfl)

/-- A point lies on the zero level of `bentHandleLevel γ` if and only if it lies on the graph
`t = bentHandleLeaf γ (√s) ^ 2`. -/
theorem bentHandleLevel_eq_zero_iff {q : ℝ × ℝ} :
    bentHandleLevel γ q = 0 ↔ bentHandleLeaf γ (√q.1) ^ 2 = q.2 := by
  rw [bentHandleLevel_def, sub_eq_zero, eq_comm]

/-- **The level function is smooth** on `ℝ × ℝ`, for `γ ∈ (0, 1 / 100]`. -/
theorem contDiff_bentHandleLevel (hγ : γ ∈ Ioc 0 (1 / 100)) :
    ContDiff ℝ ∞ (bentHandleLevel γ) := by
  rw [show bentHandleLevel γ = fun q ↦ q.2 - bentHandleLeaf γ (√q.1) ^ 2 from
    funext (bentHandleLevel_def γ)]
  exact contDiff_snd.sub ((contDiff_bentHandleLeaf_sqrt_sq hγ).comp contDiff_fst)

/-- **The differential of the level function.** For `γ ∈ (0, 1 / 100]`, the differential of
`bentHandleLevel γ` at `q` sends `(a, b)` to `b - T' a`, with `T'` the derivative of the leaf
over `s`, `s ↦ bentHandleLeaf γ (√s) ^ 2`, at `q.1`. So `∂/∂t = 1`. -/
theorem fderiv_bentHandleLevel_apply (hγ : γ ∈ Ioc 0 (1 / 100)) (q : ℝ × ℝ) (a b : ℝ) :
    fderiv ℝ (bentHandleLevel γ) q (a, b) =
      b - deriv (fun s ↦ bentHandleLeaf γ (√s) ^ 2) q.1 * a := by
  have hT := ((contDiff_bentHandleLeaf_sqrt_sq hγ).differentiable (by simp) q.1).hasDerivAt
  have h := hasFDerivAt_snd.sub (hT.comp_hasFDerivAt q (hasFDerivAt_fst (𝕜 := ℝ) (p := q)))
  rw [show bentHandleLevel γ = Prod.snd - (fun s ↦ bentHandleLeaf γ (√s) ^ 2) ∘ Prod.fst from
    funext (bentHandleLevel_def γ), h.fderiv]
  simp [mul_comm]

/-- **The slope and `κ` of the level function.** For `γ ∈ (0, 1 / 100]` and `q` on the zero
level of `bentHandleLevel γ`, the slope `c = -Hₛ / Hₜ` and
`κ = (Hₛₛ + 2 c Hₛₜ + c² Hₜₜ) / Hₜ` of `H = bentHandleLevel γ` at `q` are `T'` and `-T''`, the
first and second derivatives of the leaf over `s`, `T s = bentHandleLeaf γ (√s) ^ 2`, at `q.1`. -/
theorem slope_curvature_bentHandleLevel (hγ : γ ∈ Ioc 0 (1 / 100)) {q : ℝ × ℝ}
    (hq : bentHandleLevel γ q = 0) :
    -fderiv ℝ (bentHandleLevel γ) q (1, 0) / fderiv ℝ (bentHandleLevel γ) q (0, 1) =
        deriv (fun s ↦ bentHandleLeaf γ (√s) ^ 2) q.1 ∧
      (fderiv ℝ (fderiv ℝ (bentHandleLevel γ)) q (1, 0) (1, 0) +
          2 * (-fderiv ℝ (bentHandleLevel γ) q (1, 0) / fderiv ℝ (bentHandleLevel γ) q (0, 1)) *
            fderiv ℝ (fderiv ℝ (bentHandleLevel γ)) q (1, 0) (0, 1) +
          (-fderiv ℝ (bentHandleLevel γ) q (1, 0) / fderiv ℝ (bentHandleLevel γ) q (0, 1)) ^ 2 *
            fderiv ℝ (fderiv ℝ (bentHandleLevel γ)) q (0, 1) (0, 1)) /
          fderiv ℝ (bentHandleLevel γ) q (0, 1) =
        -iteratedDeriv 2 (fun s ↦ bentHandleLeaf γ (√s) ^ 2) q.1 :=
  slope_curvature_eq_of_graph ((contDiff_bentHandleLevel hγ).contDiffAt.of_le (by simp))
    (by simp [fderiv_bentHandleLevel_apply hγ])
    ((contDiff_bentHandleLeaf_sqrt_sq hγ).contDiffAt.of_le (by simp))
    (bentHandleLevel_eq_zero_iff.1 hq)
    (Eventually.of_forall fun x ↦ by rw [hq, bentHandleLevel_def, sub_self])

/-- **The level function on the standard part.** For `γ ∈ (0, 1 / 100]` and
`1 + 16 γ² ≤ q.1`, `bentHandleLevel γ q = (1 + 64 q.2 - q.1) / 64`, as the leaf is the
standard one `√(R² - 1) / 8` there. -/
theorem bentHandleLevel_eq_of_le (hγ : γ ∈ Ioc 0 (1 / 100)) {q : ℝ × ℝ}
    (hq : 1 + 16 * γ ^ 2 ≤ q.1) : bentHandleLevel γ q = (1 + 64 * q.2 - q.1) / 64 := by
  have h1 : 1 ≤ q.1 := by nlinarith [sq_nonneg γ]
  rw [bentHandleLevel_def, bentHandleLeaf_eq_sqrt hγ (sqrt_le_sqrt hq), div_pow,
    sq_sqrt (by rw [sq_sqrt (by linarith)]; linarith), sq_sqrt (by linarith)]
  ring

/-- **The standard part of the level.** For `γ ∈ (0, 1 / 100]` and `q` with `0 ≤ q.1` and
`γ ^ 2 ≤ q.2` or `(1 + γ) ^ 2 ≤ q.1`, `q` lies on the zero level of `bentHandleLevel γ` if and
only if it lies on the standard level `64 t - s = -1`. Where `R = √q.1 ≥ √(1 + 16 γ²)` the leaf
is the standard one; below, it is at most `γ / 2`, so neither level passes through `q`. -/
theorem bentHandleLevel_eq_zero_iff_of_le (hγ : γ ∈ Ioc 0 (1 / 100)) {q : ℝ × ℝ} (hs : 0 ≤ q.1)
    (hq : γ ^ 2 ≤ q.2 ∨ (1 + γ) ^ 2 ≤ q.1) :
    bentHandleLevel γ q = 0 ↔ 64 * q.2 - q.1 = -1 := by
  have hγ₀ := hγ.1
  have hγ₁ := hγ.2
  have h16 : √(1 + 16 * γ ^ 2) ≤ 1 + γ := sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  rw [bentHandleLevel_def]
  rcases le_or_gt √(1 + 16 * γ ^ 2) √q.1 with h | h
  · have h1 : 1 ≤ q.1 := by
      have := (sqrt_le_sqrt (by nlinarith : (1 : ℝ) ≤ 1 + 16 * γ ^ 2)).trans h
      rwa [sqrt_one, one_le_sqrt] at this
    rw [bentHandleLeaf_eq_sqrt hγ h, div_pow, sq_sqrt (by rw [sq_sqrt hs]; linarith),
      sq_sqrt hs]
    constructor <;> intro e <;> linarith
  · have hq' : γ ^ 2 ≤ q.2 := hq.resolve_right fun h' ↦ by
      have := (sqrt_le_sqrt h').trans_lt h
      rw [sqrt_sq (by linarith)] at this
      linarith
    have hσ := bentHandleLeaf_le_of_le_sqrt hγ h.le
    have hσ₀ := bentHandleLeaf_pos hγ √q.1
    have hsq : q.1 < 1 + 16 * γ ^ 2 := by
      rw [← sqrt_lt_sqrt_iff hs]
      exact h
    refine iff_of_false (fun e ↦ ?_) (fun e ↦ ?_) <;> nlinarith

/-- **The margin of the level function.** For `γ ∈ (0, 1 / 100]` and `q` on the zero level of
`bentHandleLevel γ` with `0 ≤ q.1`, the level function has the margin `γ ^ 2 / 13` at `q`. For
`q.1 < 1` the leaf over `s` is constant near `q.1`; for `q.1 ≥ 1` the margin is that of
`isShapeLevelMarginAt_bentHandleLeaf` at `R = √q.1`, read off the graph
`t = bentHandleLeaf γ (√s) ^ 2` by `isShapeLevelMarginAt_iff_of_graph` for both level
functions. -/
theorem isShapeLevelMarginAt_bentHandleLevel (hγ : γ ∈ Ioc 0 (1 / 100)) {q : ℝ × ℝ}
    (hs : 0 ≤ q.1) (hq : bentHandleLevel γ q = 0) :
    IsShapeLevelMarginAt (γ ^ 2 / 13) (bentHandleLevel γ) q := by
  set T : ℝ → ℝ := fun s ↦ bentHandleLeaf γ (√s) ^ 2
  have hTq : T q.1 = q.2 := bentHandleLevel_eq_zero_iff.1 hq
  have ht : 0 < q.2 := hTq ▸ pow_pos (bentHandleLeaf_pos hγ _) 2
  have hT : ContDiffAt ℝ 2 T q.1 := (contDiff_bentHandleLeaf_sqrt_sq hγ).contDiffAt.of_le (by simp)
  rw [isShapeLevelMarginAt_iff_of_graph ((contDiff_bentHandleLevel hγ).contDiffAt.of_le (by simp))
    (by simp [fderiv_bentHandleLevel_apply hγ]) hT hTq
    (Eventually.of_forall fun x ↦ by rw [hq, bentHandleLevel_def, sub_self]) hs ht]
  rcases lt_or_ge q.1 1 with h1 | h1
  · rw [deriv_bentHandleLeaf_sqrt_sq_of_lt_one hγ h1,
      iteratedDeriv_two_bentHandleLeaf_sqrt_sq_of_lt_one hγ h1]
    have hε : 2 * (γ ^ 2 / 13) ≤ 1 := by nlinarith [hγ.1, hγ.2]
    refine ⟨by linarith, by linarith, ?_, ?_⟩ <;> nlinarith [mul_le_mul_of_nonneg_right hε ht.le]
  -- For `q.1 ≥ 1`, the margin of the leaf over `R`.
  have hs' : 0 < q.1 := by linarith
  have hR : 0 < √q.1 := sqrt_pos.2 hs'
  have hσ : ContDiffAt ℝ 2 (bentHandleLeaf γ) (√q.1) :=
    (contDiff_bentHandleLeaf hγ).contDiffAt.of_le (by simp)
  have hm := isShapeLevelMarginAt_bentHandleLeaf hγ hR
  rw [sq_sqrt hs, show bentHandleLeaf γ (√q.1) ^ 2 = q.2 from hTq] at hm
  have hlev : ∀ᶠ x in 𝓝 q.1,
      shapeGraphOverR (bentHandleLeaf γ) (x, T x) = shapeGraphOverR (bentHandleLeaf γ) q := by
    refine Eventually.of_forall fun x ↦ ?_
    rw [shapeGraphOverR_def, shapeGraphOverR_def, ← hTq]
    simp only [T, sqrt_sq (bentHandleLeaf_pos hγ _).le, sub_self]
  have hpos : 0 < fderiv ℝ (shapeGraphOverR (bentHandleLeaf γ)) q (0, 1) := by
    rw [fderiv_shapeGraphOverR_apply (hσ.differentiableAt two_ne_zero) hs' ht]
    simpa using sqrt_pos.2 ht
  exact (isShapeLevelMarginAt_iff_of_graph (contDiffAt_shapeGraphOverR hσ hs' ht) hpos hT hTq
    hlev hs ht).1 hm

/-! ### The margin on the complex tangencies -/

/-- **The margin of the bent hypersurface of the model handle.** There is `c > 0` such that for
`γ ∈ (0, 1 / 100]` and every `p` with `bentHandleLevel γ (shape p) = 0`,
`(shape p).2 ≤ γ ^ 2` and `(shape p).1 ≤ (1 + γ) ^ 2`, the level of
`bentHandleLevel γ ∘ shape` through `p` has the margin `c γ⁶` of `IsLeviPosLevelMarginAt`.

It is `IsShapeLevelMarginAt.isLeviPosLevelMarginAt_comp_shape` with the margin `γ² / 13` of
`isShapeLevelMarginAt_bentHandleLevel` and the bound `B = (2 + A) / γ²` on the slope `c = T'` and
on `s |κ| = s |T''|`, with `T s = bentHandleLeaf γ (√s) ^ 2` and `A` the constant of
`exists_bentHandleLeaf_sqrt_sq_deriv_bounds`. -/
theorem exists_isLeviPosLevelMarginAt_bentHandleLevel :
    ∃ c > 0, ∀ {k m : ℕ} {γ : ℝ}, γ ∈ Ioc 0 (1 / 100) →
      ∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m),
        bentHandleLevel γ (shape p) = 0 → (shape p).2 ≤ γ ^ 2 → (shape p).1 ≤ (1 + γ) ^ 2 →
        IsLeviPosLevelMarginAt (c * γ ^ 6) (bentHandleLevel γ ∘ shape) p := by
  obtain ⟨A₀, hA₀, hbounds⟩ := exists_bentHandleLeaf_sqrt_sq_deriv_bounds
  set A := 2 + A₀
  refine ⟨1 / (130 * A ^ 2), by positivity, fun {k m γ} hγ p hp ht hs ↦ ?_⟩
  have hγ₀ := hγ.1
  have hγ₁ := hγ.2
  set q := shape p
  have hs₀ : 0 ≤ q.1 := shape_fst_nonneg p
  obtain ⟨hc, hκ⟩ := slope_curvature_bentHandleLevel hγ hp
  obtain ⟨hd, hd2⟩ := hbounds γ hγ q.1 hs₀ ((bentHandleLevel_eq_zero_iff.1 hp).trans_le ht)
  set g := 1 / γ ^ 2 with hg
  have hg₀ : 10000 ≤ g := by
    rw [hg, le_div_iff₀ (by positivity)]
    nlinarith
  rw [div_eq_mul_one_div, ← hg] at hd2
  set B := A * g
  have hB1 : 1 ≤ B := by nlinarith
  have e : γ ^ 2 / 13 / (10 * B ^ 2) = 1 / (130 * A ^ 2) * γ ^ 6 := by
    rw [show B = A * (1 / γ ^ 2) from rfl]
    field_simp
    ring
  rw [← e]
  exact (isShapeLevelMarginAt_bentHandleLevel hγ hs₀ hp).isLeviPosLevelMarginAt_comp_shape
    ((contDiff_bentHandleLevel hγ).contDiffAt.of_le (by simp)) (by positivity) rfl rfl hB1
    (by rw [hc]; nlinarith) (by rw [hκ, abs_neg]; nlinarith) (by nlinarith) (by nlinarith)


end SymplecticGeometry

end
