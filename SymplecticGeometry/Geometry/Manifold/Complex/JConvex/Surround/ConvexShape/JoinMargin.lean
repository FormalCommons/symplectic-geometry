/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax.Basic
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.Margin

import Mathlib.Analysis.Convex.Mul
import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax.SmoothedAbs
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.SmoothedMax

/-!
# The margin of a smoothed maximum of two leaves over `r`

Two leaves `R = χ₁ (r)` and `R = χ₂ (r)` over `r` are joined by the smoothed maximum
`χ = fun r ↦ smoothedMax δ (χ₁ r) (χ₂ r)`. This file shows that the join keeps the margin
`ε ≥ 0` (`SymplecticGeometry.IsShapeLevelMarginAt`) that both leaves have, for every width
`δ > 0` with `δ (χ₁' r + χ₂' r) ≤ 2 r`.

* `SymplecticGeometry.isShapeLevelMarginAt_shapeGraph_smoothedMax`: the pointwise statement.
  Both sides are read through `SymplecticGeometry.isShapeLevelMarginAt_shapeGraph_iff`. With the
  weight `w = (1 + smoothedSign δ (χ₁ r - χ₂ r)) / 2` of `deriv_smoothedMax_weighted`, each of
  the two inequalities for `χ` is bounded below by the combination with weights `w`, `1 - w` of
  those for `χ₁` and `χ₂`: in the first, since `1 / χ` is at most the combination of the
  `1 / χᵢ`; in the second, by
  `SymplecticGeometry.le_iteratedDeriv_two_smoothedMax_add_pow_three_div_sub_one_div`, whose
  curvature term is nonnegative under the width condition, and by the convexity of `x ↦ x ³` on
  `[0, ∞)`, which bounds the margin term. The proof keeps the common weight `w` rather than
  going through the `min_le_*` lemmas of `ConvexShape/SmoothedMax.lean`, which would lose a factor
  of the ratio of the two slopes in the margin term.
* `SymplecticGeometry.isShapeLevelMarginAt_shapeGraph_smoothedMax_of_imp`: the same with the
  hypotheses on each leaf needed only where it is within `δ` of the other, the margin form of
  `SymplecticGeometry.isConvexShapeAt_smoothedMax_of_imp`, whose proof it adapts. Where the two
  are more than `δ` apart, the join is one of them near `r`, and so is its defining function
  near the point (`Filter.EventuallyEq.shapeGraph`).

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.7: Lemma 4.13 (d), with margins, as Propositions 4.30 and 4.33 use it.
-/

public section

namespace SymplecticGeometry

variable {r : ℝ}

/-- **The smoothed maximum of two leaves over `r` keeps their margin.** Let `χ₁`, `χ₂` be `C²`
at `r`, with `0 < r`, positive values and positive slopes at `r`, and let `δ > 0` with
`δ (χ₁' r + χ₂' r) ≤ 2 r`. If both `shapeGraph χᵢ` have the margin `ε ≥ 0` at
`(χᵢ r ², r ²)`, then so has `shapeGraph χ` at `(χ r ², r ²)`, for
`χ = fun r ↦ smoothedMax δ (χ₁ r) (χ₂ r)`. -/
theorem isShapeLevelMarginAt_shapeGraph_smoothedMax {ε δ : ℝ} {χ₁ χ₂ : ℝ → ℝ}
    (h₁ : ContDiffAt ℝ 2 χ₁ r) (h₂ : ContDiffAt ℝ 2 χ₂ r) (hr : 0 < r) (hδ : 0 < δ)
    (hε : 0 ≤ ε) (hv₁ : 0 < χ₁ r) (hv₂ : 0 < χ₂ r) (hd₁ : 0 < deriv χ₁ r)
    (hd₂ : 0 < deriv χ₂ r) (hδr : δ * (deriv χ₁ r + deriv χ₂ r) ≤ 2 * r)
    (hm₁ : IsShapeLevelMarginAt ε (shapeGraph χ₁) (χ₁ r ^ 2, r ^ 2))
    (hm₂ : IsShapeLevelMarginAt ε (shapeGraph χ₂) (χ₂ r ^ 2, r ^ 2)) :
    IsShapeLevelMarginAt ε (shapeGraph fun r ↦ smoothedMax δ (χ₁ r) (χ₂ r))
      ((smoothedMax δ (χ₁ r) (χ₂ r)) ^ 2, r ^ 2) := by
  have hd₁' := h₁.differentiableAt two_ne_zero
  have hd₂' := h₂.differentiableAt two_ne_zero
  have hv : 0 < smoothedMax δ (χ₁ r) (χ₂ r) := hv₁.trans_le (le_smoothedMax_left hδ _ _)
  have hd : 0 < deriv (fun r ↦ smoothedMax δ (χ₁ r) (χ₂ r)) r :=
    (lt_min hd₁ hd₂).trans_le (min_deriv_le_deriv_smoothedMax hd₁' hd₂')
  obtain ⟨hA₁, hB₁⟩ := (isShapeLevelMarginAt_shapeGraph_iff h₁ hr hv₁ hd₁).1 hm₁
  obtain ⟨hA₂, hB₂⟩ := (isShapeLevelMarginAt_shapeGraph_iff h₂ hr hv₂ hd₂).1 hm₂
  -- The second inequality for `χ`, without its margin term, is at least the combination of those
  -- of the `χᵢ`: the curvature that the smoothing adds pays for what the cube of the slope loses.
  have hle := le_iteratedDeriv_two_smoothedMax_add_pow_three_div_sub_one_div h₁ h₂ hδ hr hv₁ hv₂
    hd₁.le hd₂.le
  have hT : (deriv χ₁ r + deriv χ₂ r) / r ≤ 2 / δ := by
    rw [div_le_div_iff₀ hr hδ]
    linarith
  have hc := one_sub_smoothedSign_sq_div_two_mul_le hδ (sq_nonneg (deriv χ₁ r - deriv χ₂ r)) hT
    (χ₁ r - χ₂ r)
  have hinv := one_div_smoothedMax_le hδ hv₁ hv₂
  refine (isShapeLevelMarginAt_shapeGraph_iff (h₁.smoothedMax h₂ δ) hr hv hd).2 ?_
  rw [deriv_smoothedMax_weighted hd₁' hd₂'] at hle ⊢
  obtain ⟨hw₀, hw₁⟩ := one_add_smoothedSign_div_two_mem_Icc δ (χ₁ r - χ₂ r)
  rw [show (1 - smoothedSign δ (χ₁ r - χ₂ r)) / 2 = 1 - (1 + smoothedSign δ (χ₁ r - χ₂ r)) / 2
    by ring] at hle hinv
  -- The margin term of the second inequality is at most the combination of those of the `χᵢ`,
  -- by the convexity of the cube.
  have hcube := (convexOn_pow 3).2 (Set.mem_Ici.2 hd₁.le) (Set.mem_Ici.2 hd₂.le) hw₀
    (sub_nonneg.2 hw₁) (add_sub_cancel _ _)
  simp only [smul_eq_mul] at hcube
  have hεr : 0 ≤ 2 * ε / r := by positivity
  set w := (1 + smoothedSign δ (χ₁ r - χ₂ r)) / 2
  have hp₁ := mul_le_mul_of_nonneg_left hA₁ hw₀
  have hp₂ := mul_le_mul_of_nonneg_left hA₂ (sub_nonneg.2 hw₁)
  have hq₁ := mul_le_mul_of_nonneg_left hB₁ hw₀
  have hq₂ := mul_le_mul_of_nonneg_left hB₂ (sub_nonneg.2 hw₁)
  have hq₃ := mul_le_mul_of_nonneg_left hcube hεr
  simp only [div_eq_mul_inv] at hp₁ hp₂ hq₁ hq₂ hq₃ hle hc hinv ⊢
  constructor
  · linarith
  · linarith

/-- **The smoothed maximum of two leaves over `r`, piece by piece.** Let `χ₁`, `χ₂` be `C²` at
`r > 0`, `δ > 0` and `ε ≥ 0`. Suppose that `shapeGraph χ₁` has the margin `ε` at
`(χ₁ r ², r ²)` if `χ₂ r ≤ χ₁ r + δ`, that `shapeGraph χ₂` has it at `(χ₂ r ², r ²)` if
`χ₁ r ≤ χ₂ r + δ`, and that, if `|χ₁ r - χ₂ r| ≤ δ`, `χ₁` and `χ₂` have positive values and
slopes at `r` and `δ (χ₁' r + χ₂' r) ≤ 2 r`. Then `shapeGraph χ` has the margin `ε` at
`(χ r ², r ²)`, for `χ = fun r ↦ smoothedMax δ (χ₁ r) (χ₂ r)`. -/
theorem isShapeLevelMarginAt_shapeGraph_smoothedMax_of_imp {ε δ : ℝ} {χ₁ χ₂ : ℝ → ℝ}
    (h₁ : ContDiffAt ℝ 2 χ₁ r) (h₂ : ContDiffAt ℝ 2 χ₂ r) (hr : 0 < r) (hδ : 0 < δ)
    (hε : 0 ≤ ε)
    (hm₁ : χ₂ r ≤ χ₁ r + δ → IsShapeLevelMarginAt ε (shapeGraph χ₁) (χ₁ r ^ 2, r ^ 2))
    (hm₂ : χ₁ r ≤ χ₂ r + δ → IsShapeLevelMarginAt ε (shapeGraph χ₂) (χ₂ r ^ 2, r ^ 2))
    (hnear : |χ₁ r - χ₂ r| ≤ δ → 0 < χ₁ r ∧ 0 < χ₂ r ∧ 0 < deriv χ₁ r ∧ 0 < deriv χ₂ r ∧
      δ * (deriv χ₁ r + deriv χ₂ r) ≤ 2 * r) :
    IsShapeLevelMarginAt ε (shapeGraph fun r ↦ smoothedMax δ (χ₁ r) (χ₂ r))
      ((smoothedMax δ (χ₁ r) (χ₂ r)) ^ 2, r ^ 2) := by
  rcases lt_or_ge (χ₂ r + δ) (χ₁ r) with h | h
  · have he := smoothedMax_eventuallyEq_left_of_continuousAt hδ h₁.continuousAt
      h₂.continuousAt h
    rw [he.eq_of_nhds]
    exact (hm₁ (by linarith)).congr_of_eventuallyEq (he.shapeGraph hr.le _)
  rcases lt_or_ge (χ₁ r + δ) (χ₂ r) with h' | h'
  · have he := smoothedMax_eventuallyEq_right_of_continuousAt hδ h₁.continuousAt
      h₂.continuousAt h'
    rw [he.eq_of_nhds]
    exact (hm₂ (by linarith)).congr_of_eventuallyEq (he.shapeGraph hr.le _)
  obtain ⟨hv₁, hv₂, hd₁, hd₂, hδr⟩ := hnear (abs_le.2 ⟨by linarith, by linarith⟩)
  exact isShapeLevelMarginAt_shapeGraph_smoothedMax h₁ h₂ hr hδ hε hv₁ hv₂ hd₁ hd₂ hδr (hm₁ h')
    (hm₂ h)

end SymplecticGeometry

end
