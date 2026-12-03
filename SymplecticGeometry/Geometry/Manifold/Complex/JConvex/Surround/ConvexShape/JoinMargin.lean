/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax.SmoothedMin
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.Margin

import Mathlib.Analysis.Convex.Mul
import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax.SmoothedAbs
import SymplecticGeometry.Algebra.Order.Ring.Basic
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.SmoothedMax

/-!
# The margin of a smoothed maximum or minimum of two leaves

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

Over `R`, two leaves `r = ρ₁ (R)` and `r = ρ₂ (R)` are joined by the smoothed minimum
`ρ = fun R ↦ smoothedMin δ (ρ₁ R) (ρ₂ R)`, which keeps a margin `ε ≥ 0` of both leaves once
`δ ≤ ρᵢ R`, `δ (|ρ₁' R| + |ρ₂' R|) ≤ 2 R` and `2 ε (1 + ρᵢ' R ²) ≤ 1`.

* `Filter.EventuallyEq.shapeGraphOverR`: near `(R ², t)`, `shapeGraphOverR ρ` depends only on the
  germ of `ρ` at `R`.
* `SymplecticGeometry.isShapeLevelMarginAt_shapeGraphOverR_smoothedMin`: the pointwise statement,
  read through `SymplecticGeometry.isShapeLevelMarginAt_shapeGraphOverR_iff`. Since `1 / ρ` is at
  least each `1 / ρᵢ`, each inequality is written so that `1 / ρ` has a nonnegative coefficient,
  `1 - 2 ε` or `1 - 2 ε (1 + ρ'²)`; the latter is at least the combination of the
  `1 - 2 ε (1 + ρᵢ'²)` with the weights of `deriv_smoothedMin_weighted`, by the convexity of the
  square. The cube of the slope is handled by
  `abs_mul_pow_three_add_mul_pow_three_sub_pow_three_le`, and what the cube and the square lose
  is paid by the curvature of the smoothing (`one_sub_smoothedSign_sq_div_two_mul_le`), as in
  `SymplecticGeometry.le_one_div_smoothedMin_sub_deriv_pow_three_div_sub_iteratedDeriv_two` and
  `SymplecticGeometry.le_one_add_sq_div_smoothedMin_sub_iteratedDeriv_two`, whose arguments the
  proof adapts with the margin terms. The cap on `ε` by the slopes cannot be dropped: where the
  two leaves agree near `R`, the join is that leaf moved down by a constant, which raises `1 / ρ`.
* `SymplecticGeometry.isShapeLevelMarginAt_shapeGraphOverR_smoothedMin_of_imp`: the same with
  the hypotheses on each leaf needed only where it is within `δ` of the other, adapting the proof
  of `SymplecticGeometry.isConvexShapeOverRAt_smoothedMin_of_imp`.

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

/-! ### The smoothed minimum of two leaves over `R` -/

open Filter Topology in
/-- For `R ≥ 0`, `shapeGraphOverR ρ` near a point `(R ², t)` depends only on the germ of `ρ` at
`R`, since `√s` is near `R` there. -/
theorem _root_.Filter.EventuallyEq.shapeGraphOverR {R : ℝ} {ρ ρ' : ℝ → ℝ} (h : ρ =ᶠ[𝓝 R] ρ')
    (hR : 0 ≤ R) (t : ℝ) : shapeGraphOverR ρ =ᶠ[𝓝 (R ^ 2, t)] shapeGraphOverR ρ' := by
  have hsqrt : Tendsto (fun z : ℝ × ℝ ↦ √z.1) (𝓝 (R ^ 2, t)) (𝓝 R) := by
    have h := (Real.continuous_sqrt.comp continuous_fst).tendsto (R ^ 2, t)
    rwa [Function.comp_apply, Real.sqrt_sq hR] at h
  filter_upwards [h.comp_tendsto hsqrt] with z hz
  rw [shapeGraphOverR_def, shapeGraphOverR_def]
  exact congrArg (√z.2 - ·) hz

variable {R : ℝ}

/-- **The smoothed minimum of two leaves over `R` keeps their margin.** Let `ρ₁`, `ρ₂` be `C²`
at `R > 0`, let `δ > 0` with `δ ≤ ρ₁ R`, `δ ≤ ρ₂ R` and `δ (|ρ₁' R| + |ρ₂' R|) ≤ 2 R`, and let
`ε ≥ 0` with `2 ε (1 + ρᵢ' R ²) ≤ 1` for `i = 1, 2`. If both `shapeGraphOverR ρᵢ` have the
margin `ε` at `(R ², ρᵢ R ²)`, then so has `shapeGraphOverR ρ` at `(R ², ρ R ²)`, for
`ρ = fun R ↦ smoothedMin δ (ρ₁ R) (ρ₂ R)`.

The bound on `ε` by the slopes is needed: where `ρ₁` and `ρ₂` agree near `R`, `ρ` is that leaf
moved down by a constant, which raises `1 / ρ`, and the margin term of the second inequality of
`isShapeLevelMarginAt_shapeGraphOverR_iff` has the coefficient `1 - 2 ε (1 + ρ'²)` in `1 / ρ`. -/
theorem isShapeLevelMarginAt_shapeGraphOverR_smoothedMin {ε δ : ℝ} {ρ₁ ρ₂ : ℝ → ℝ}
    (h₁ : ContDiffAt ℝ 2 ρ₁ R) (h₂ : ContDiffAt ℝ 2 ρ₂ R) (hR : 0 < R) (hδ : 0 < δ)
    (hδ₁ : δ ≤ ρ₁ R) (hδ₂ : δ ≤ ρ₂ R) (hε : 0 ≤ ε) (hε₁ : 2 * ε * (1 + deriv ρ₁ R ^ 2) ≤ 1)
    (hε₂ : 2 * ε * (1 + deriv ρ₂ R ^ 2) ≤ 1)
    (hδR : δ * (|deriv ρ₁ R| + |deriv ρ₂ R|) ≤ 2 * R)
    (hm₁ : IsShapeLevelMarginAt ε (shapeGraphOverR ρ₁) (R ^ 2, ρ₁ R ^ 2))
    (hm₂ : IsShapeLevelMarginAt ε (shapeGraphOverR ρ₂) (R ^ 2, ρ₂ R ^ 2)) :
    IsShapeLevelMarginAt ε (shapeGraphOverR fun R ↦ smoothedMin δ (ρ₁ R) (ρ₂ R))
      (R ^ 2, (smoothedMin δ (ρ₁ R) (ρ₂ R)) ^ 2) := by
  have hv₂ : δ / 2 ≤ smoothedMin δ (ρ₁ R) (ρ₂ R) := div_two_le_smoothedMin hδ le_rfl hδ₁ hδ₂
  have hv : 0 < smoothedMin δ (ρ₁ R) (ρ₂ R) := by linarith
  obtain ⟨-, hA₁, hB₁, hC₁⟩ :=
    (isShapeLevelMarginAt_shapeGraphOverR_iff h₁ hR (hδ.trans_le hδ₁)).1 hm₁
  obtain ⟨-, hA₂, hB₂, hC₂⟩ :=
    (isShapeLevelMarginAt_shapeGraphOverR_iff h₂ hR (hδ.trans_le hδ₂)).1 hm₂
  have hk₁ := one_div_le_one_div_smoothedMin_left hδ hδ₁ hδ₂
  have hk₂ := one_div_le_one_div_smoothedMin_right hδ hδ₁ hδ₂
  -- The curvature that the smoothing adds pays for the loss in the cube of the slope, under the
  -- width condition, and for the loss in its square, since the join is at least `δ / 2`.
  have hT : (|deriv ρ₁ R| + |deriv ρ₂ R|) / R ≤ 2 / δ := by
    rw [div_le_div_iff₀ hR hδ]
    linarith
  have hc := one_sub_smoothedSign_sq_div_two_mul_le hδ (sq_nonneg (deriv ρ₁ R - deriv ρ₂ R)) hT
    (ρ₂ R - ρ₁ R)
  have hT' : 1 / (2 * smoothedMin δ (ρ₁ R) (ρ₂ R)) ≤ 2 / δ := by
    rw [div_le_div_iff₀ (by linarith) hδ]
    linarith
  have hc' := one_sub_smoothedSign_sq_div_two_mul_le hδ (sq_nonneg (deriv ρ₁ R - deriv ρ₂ R))
    hT' (ρ₂ R - ρ₁ R)
  refine (isShapeLevelMarginAt_shapeGraphOverR_iff (h₁.smoothedMin h₂ δ) hR hv).2 ?_
  rw [deriv_smoothedMin_weighted (h₁.differentiableAt two_ne_zero)
    (h₂.differentiableAt two_ne_zero), iteratedDeriv_two_smoothedMin_weighted h₁ h₂]
  obtain ⟨hw₀, hw₁⟩ := one_add_smoothedSign_div_two_mem_Icc δ (ρ₂ R - ρ₁ R)
  set x := deriv ρ₁ R
  set y := deriv ρ₂ R
  set s := smoothedSign δ (ρ₂ R - ρ₁ R)
  set p := iteratedDeriv 2 (smoothedAbs δ) (ρ₂ R - ρ₁ R)
  set v := smoothedMin δ (ρ₁ R) (ρ₂ R)
  set w := (1 + s) / 2 with hw
  have hs : 1 - s ^ 2 = 4 * (w * (1 - w)) := by rw [hw]; ring
  rw [hs] at hc hc'
  have hw' : 0 ≤ 1 - w := sub_nonneg.2 hw₁
  have hww : 0 ≤ w * (1 - w) := mul_nonneg hw₀ hw'
  have hE := (neg_le_abs _).trans
    (abs_mul_pow_three_add_mul_pow_three_sub_pow_three_le (x := x) (y := y) hw₀ hw₁)
  have hRi : 0 ≤ R⁻¹ := inv_nonneg.2 hR.le
  have hvi : 0 ≤ v⁻¹ := inv_nonneg.2 hv.le
  have hE' := mul_le_mul_of_nonneg_right hE hRi
  have hk₁' : 0 ≤ v⁻¹ - (ρ₁ R)⁻¹ := by simpa [one_div] using hk₁
  have hk₂' : 0 ≤ v⁻¹ - (ρ₂ R)⁻¹ := by simpa [one_div] using hk₂
  have ha : 0 ≤ 1 - 2 * ε := by linarith [mul_nonneg hε (sq_nonneg x)]
  have ha₁ : 0 ≤ 1 - 2 * ε * (1 + x ^ 2) := by linarith
  have ha₂ : 0 ≤ 1 - 2 * ε * (1 + y ^ 2) := by linarith
  have hxy : 0 ≤ (x - y) ^ 2 := sq_nonneg _
  simp only [div_eq_mul_inv, one_mul, mul_inv] at hA₁ hA₂ hB₁ hB₂ hC₁ hC₂ hc hc' hE' ⊢
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hA₁ hw₀, mul_le_mul_of_nonneg_left hA₂ hw',
      mul_nonneg (mul_nonneg hw₀ ha) hk₁', mul_nonneg (mul_nonneg hw' ha) hk₂']
  · linarith [mul_le_mul_of_nonneg_left hB₁ hw₀, mul_le_mul_of_nonneg_left hB₂ hw',
      mul_nonneg (mul_nonneg hw₀ ha₁) hk₁', mul_nonneg (mul_nonneg hw' ha₂) hk₂',
      mul_nonneg (mul_nonneg (mul_nonneg hε hww) hxy) hvi]
  · linarith [mul_le_mul_of_nonneg_left hC₁ hw₀, mul_le_mul_of_nonneg_left hC₂ hw',
      mul_nonneg (mul_nonneg (mul_nonneg hw₀ ha) (by positivity : (0 : ℝ) ≤ 1 + x ^ 2)) hk₁',
      mul_nonneg (mul_nonneg (mul_nonneg hw' ha) (by positivity : (0 : ℝ) ≤ 1 + y ^ 2)) hk₂',
      mul_nonneg (mul_nonneg (mul_nonneg hε hww) hxy) hvi]

/-- **The smoothed minimum of two leaves over `R`, piece by piece.** Let `ρ₁`, `ρ₂` be `C²` at
`R > 0`, `δ > 0` and `ε ≥ 0`. Suppose that `shapeGraphOverR ρ₁` has the margin `ε` at
`(R ², ρ₁ R ²)` if `ρ₁ R ≤ ρ₂ R + δ`, that `shapeGraphOverR ρ₂` has it at `(R ², ρ₂ R ²)` if
`ρ₂ R ≤ ρ₁ R + δ`, and that, if `|ρ₁ R - ρ₂ R| ≤ δ`, `δ ≤ ρ₁ R`, `δ ≤ ρ₂ R`,
`2 ε (1 + ρᵢ' R ²) ≤ 1` for `i = 1, 2` and `δ (|ρ₁' R| + |ρ₂' R|) ≤ 2 R`. Then
`shapeGraphOverR ρ` has the margin `ε` at `(R ², ρ R ²)`, for
`ρ = fun R ↦ smoothedMin δ (ρ₁ R) (ρ₂ R)`. -/
theorem isShapeLevelMarginAt_shapeGraphOverR_smoothedMin_of_imp {ε δ : ℝ} {ρ₁ ρ₂ : ℝ → ℝ}
    (h₁ : ContDiffAt ℝ 2 ρ₁ R) (h₂ : ContDiffAt ℝ 2 ρ₂ R) (hR : 0 < R) (hδ : 0 < δ)
    (hε : 0 ≤ ε)
    (hm₁ : ρ₁ R ≤ ρ₂ R + δ → IsShapeLevelMarginAt ε (shapeGraphOverR ρ₁) (R ^ 2, ρ₁ R ^ 2))
    (hm₂ : ρ₂ R ≤ ρ₁ R + δ → IsShapeLevelMarginAt ε (shapeGraphOverR ρ₂) (R ^ 2, ρ₂ R ^ 2))
    (hnear : |ρ₁ R - ρ₂ R| ≤ δ → δ ≤ ρ₁ R ∧ δ ≤ ρ₂ R ∧
      2 * ε * (1 + deriv ρ₁ R ^ 2) ≤ 1 ∧ 2 * ε * (1 + deriv ρ₂ R ^ 2) ≤ 1 ∧
      δ * (|deriv ρ₁ R| + |deriv ρ₂ R|) ≤ 2 * R) :
    IsShapeLevelMarginAt ε (shapeGraphOverR fun R ↦ smoothedMin δ (ρ₁ R) (ρ₂ R))
      (R ^ 2, (smoothedMin δ (ρ₁ R) (ρ₂ R)) ^ 2) := by
  rcases lt_or_ge (ρ₁ R + δ) (ρ₂ R) with h | h
  · have he := smoothedMin_eventuallyEq_left_of_continuousAt hδ h₁.continuousAt
      h₂.continuousAt h
    rw [he.eq_of_nhds]
    exact (hm₁ (by linarith)).congr_of_eventuallyEq (he.shapeGraphOverR hR.le _)
  rcases lt_or_ge (ρ₂ R + δ) (ρ₁ R) with h' | h'
  · have he := smoothedMin_eventuallyEq_right_of_continuousAt hδ h₁.continuousAt
      h₂.continuousAt h'
    rw [he.eq_of_nhds]
    exact (hm₂ (by linarith)).congr_of_eventuallyEq (he.shapeGraphOverR hR.le _)
  obtain ⟨hδ₁, hδ₂, hε₁, hε₂, hδR⟩ := hnear (abs_le.2 ⟨by linarith, by linarith⟩)
  exact isShapeLevelMarginAt_shapeGraphOverR_smoothedMin h₁ h₂ hR hδ hδ₁ hδ₂ hε hε₁ hε₂ hδR
    (hm₁ h') (hm₂ h)

end SymplecticGeometry

end
