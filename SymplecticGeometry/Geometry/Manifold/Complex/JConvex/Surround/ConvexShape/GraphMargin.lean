/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.Margin

/-!
# Margins of the leaves of shapes: rescaling, and convexity from a margin

This file collects facts about the margin `SymplecticGeometry.IsShapeLevelMarginAt` of the
defining functions `SymplecticGeometry.shapeGraph χ` (leaves `R = χ (r)`) and
`SymplecticGeometry.shapeGraphOverR ρ` (leaves `r = ρ (R)`) of the shapes of Cieliebak and
Eliashberg's model handle.

* `SymplecticGeometry.IsShapeLevelMarginAt.shapeGraph_rescale` and
  `SymplecticGeometry.IsShapeLevelMarginAt.shapeGraphOverR_rescale`: the margin of a leaf is
  kept by the rescaling of the plane of `(r, R)` by `ℓ > 0`; these are the forms with a margin of
  `SymplecticGeometry.IsConvexShapeAt.rescale`.
* `SymplecticGeometry.IsShapeLevelMarginAt.isConvexShapeAt` and
  `SymplecticGeometry.IsShapeLevelMarginAt.isConvexShapeOverRAt`: a positive margin of a leaf
  over `r` or over `R` gives the strict `i`-convexity of its shape,
  `SymplecticGeometry.IsConvexShapeAt` or `SymplecticGeometry.IsConvexShapeOverRAt`. The margin
  must be positive: the margin `0` allows equality in the inequalities of
  `SymplecticGeometry.isConvexShapeAt_iff`.

The margins are those of Cieliebak and Eliashberg's Proposition 4.30, and the rescalings those
used in their proofs of Corollary 4.11 and of the propositions of §4.7.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.7
-/

public section

namespace SymplecticGeometry

open Filter Topology

/-- **The margin of a rescaled leaf over `r`.** Let `0 < ℓ`, and let `χ` be `C²` at `r` with
`0 < r` and `0 < χ r`. If `shapeGraph χ` has the margin `ε` at `(χ r ², r ²)`, then the defining
function of the rescaled shape `r' ↦ ℓ χ (r' / ℓ)` has the margin `ε` at
`((ℓ χ r) ², (ℓ r) ²)`. -/
theorem IsShapeLevelMarginAt.shapeGraph_rescale {ε ℓ r : ℝ} {χ : ℝ → ℝ} (hℓ : 0 < ℓ)
    (hχ : ContDiffAt ℝ 2 χ r) (hr : 0 < r) (hχr : 0 < χ r)
    (h : IsShapeLevelMarginAt ε (shapeGraph χ) (χ r ^ 2, r ^ 2)) :
    IsShapeLevelMarginAt ε (shapeGraph fun r' ↦ ℓ * χ (r' / ℓ))
      ((ℓ * χ r) ^ 2, (ℓ * r) ^ 2) := by
  have hq : (ℓ ^ 2)⁻¹ • ((ℓ * χ r) ^ 2, (ℓ * r) ^ 2) = (χ r ^ 2, r ^ 2) := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp
  have hH : ContDiffAt ℝ 2 (shapeGraph χ) (χ r ^ 2, r ^ 2) :=
    contDiffAt_shapeGraph (by rwa [Real.sqrt_sq hr.le]) (by positivity) (by positivity)
  rw [shapeGraph_const_mul_comp_div_const hℓ]
  exact (isShapeLevelMarginAt_const_mul_comp_const_smul_iff hℓ (by positivity) (by rwa [hq])).2
    (by rwa [hq])

/-- **The margin of a rescaled leaf over `R`.** Let `0 < ℓ`, and let `ρ` be `C²` at `R` with
`0 < R` and `0 < ρ R`. If `shapeGraphOverR ρ` has the margin `ε` at `(R ², ρ R ²)`, then the
defining function of the rescaled leaf `r = ℓ ρ (R / ℓ)` has the margin `ε` at
`((ℓ R) ², (ℓ ρ R) ²)`. -/
theorem IsShapeLevelMarginAt.shapeGraphOverR_rescale {ε ℓ R : ℝ} {ρ : ℝ → ℝ} (hℓ : 0 < ℓ)
    (hρ : ContDiffAt ℝ 2 ρ R) (hR : 0 < R) (hρR : 0 < ρ R)
    (h : IsShapeLevelMarginAt ε (shapeGraphOverR ρ) (R ^ 2, ρ R ^ 2)) :
    IsShapeLevelMarginAt ε (shapeGraphOverR fun R' ↦ ℓ * ρ (R' / ℓ))
      ((ℓ * R) ^ 2, (ℓ * ρ R) ^ 2) := by
  have hq : (ℓ ^ 2)⁻¹ • ((ℓ * R) ^ 2, (ℓ * ρ R) ^ 2) = (R ^ 2, ρ R ^ 2) := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp
  have hH : ContDiffAt ℝ 2 (shapeGraphOverR ρ) (R ^ 2, ρ R ^ 2) :=
    contDiffAt_shapeGraphOverR (by rwa [Real.sqrt_sq hR.le]) (by positivity) (by positivity)
  rw [shapeGraphOverR_const_mul_comp_div_const hℓ]
  exact (isShapeLevelMarginAt_const_mul_comp_const_smul_iff hℓ (by positivity) (by rwa [hq])).2
    (by rwa [hq])

/-- **A positive margin of a leaf over `r` gives an `i`-convex shape.** Let `χ` be `C²` at `r`
with `0 < r` and `0 < χ r`, and let `0 < ε`. If `shapeGraph χ` has the margin `ε` at
`(χ r ², r ²)`, then `χ` is an `i`-convex shape at `r`. -/
theorem IsShapeLevelMarginAt.isConvexShapeAt {ε r : ℝ} {χ : ℝ → ℝ} (hχ : ContDiffAt ℝ 2 χ r)
    (hr : 0 < r) (hχr : 0 < χ r) (hε : 0 < ε)
    (h : IsShapeLevelMarginAt ε (shapeGraph χ) (χ r ^ 2, r ^ 2)) : IsConvexShapeAt χ r := by
  have hd : 0 < deriv χ r := by
    have := h.pos
    rw [(slope_curvature_shapeGraph_sq_sq hχ hr hχr).1] at this
    exact (div_pos_iff_of_pos_right (by positivity)).1 this
  obtain ⟨h₁, h₂⟩ := (isShapeLevelMarginAt_shapeGraph_iff hχ hr hχr hd).1 h
  have k₁ : 0 < 2 * ε * deriv χ r / r := by positivity
  have k₂ : 0 < 2 * ε * (deriv χ r ^ 3 + deriv χ r) / r := by positivity
  exact isConvexShapeAt_iff.2 ⟨hr, hχr, by linarith, by linarith⟩

/-- **A positive margin of a leaf over `R` gives an `i`-convex shape over `R`.** Let `ρ` be `C²`
at `R` with `0 < R` and `0 < ρ R`, and let `0 < ε`. If `shapeGraphOverR ρ` has the margin `ε`
at `(R ², ρ R ²)`, then `ρ` satisfies the criterion `IsConvexShapeOverRAt ρ R`. -/
theorem IsShapeLevelMarginAt.isConvexShapeOverRAt {ε R : ℝ} {ρ : ℝ → ℝ}
    (hρ : ContDiffAt ℝ 2 ρ R) (hR : 0 < R) (hρR : 0 < ρ R) (hε : 0 < ε)
    (h : IsShapeLevelMarginAt ε (shapeGraphOverR ρ) (R ^ 2, ρ R ^ 2)) :
    IsConvexShapeOverRAt ρ R := by
  obtain ⟨-, h₁, h₂, h₃⟩ := (isShapeLevelMarginAt_shapeGraphOverR_iff hρ hR hρR).1 h
  have k₁ : 0 < 2 * ε / ρ R := by positivity
  have k₂ : 0 < 2 * ε * (1 + deriv ρ R ^ 2) / ρ R := by positivity
  exact isConvexShapeOverRAt_iff.2 ⟨hR, hρR, by linarith, by linarith, by linarith⟩

end SymplecticGeometry

end
