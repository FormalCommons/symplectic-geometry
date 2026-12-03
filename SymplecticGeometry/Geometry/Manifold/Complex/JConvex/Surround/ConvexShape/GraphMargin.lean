/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.Margin

/-!
# Margins of the leaves of shapes: rescaling, scaling, shifting, and convexity from a margin

This file collects facts about the margin `SymplecticGeometry.IsShapeLevelMarginAt` of the
defining functions `SymplecticGeometry.shapeGraph χ` (leaves `R = χ (r)`) and
`SymplecticGeometry.shapeGraphOverR ρ` (leaves `r = ρ (R)`) of the shapes of Cieliebak and
Eliashberg's model handle.

* `SymplecticGeometry.IsShapeLevelMarginAt.shapeGraph_rescale` and
  `SymplecticGeometry.IsShapeLevelMarginAt.shapeGraphOverR_rescale`: the margin of a leaf is
  kept by the rescaling of the plane of `(r, R)` by `ℓ > 0`; these are the forms with a margin of
  `SymplecticGeometry.IsConvexShapeAt.rescale`.
* `SymplecticGeometry.IsShapeLevelMarginAt.shapeGraphOverR_mul_sub`: the margin of a leaf
  `r = ρ (R)` with `ρ' ≥ 0` carries over to the leaf `r = q ρ (R) - b`, for `0 < q ≤ 1` and
  `0 ≤ b`, where its radius is positive and `2 ε (1 + ρ'²) ≤ 1`.
* `SymplecticGeometry.IsShapeLevelMarginAt.shapeGraphOverR_comp_sub`: the margin of a leaf
  `r = ρ (R)` with `ρ' ≥ 0` carries over to its outward shift `r = ρ (R - H)`, `0 ≤ H`.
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

/-- **The margin of a leaf over `R`, scaled and lowered.** Let `0 < q ≤ 1` and `0 ≤ b`, let `ρ`
be `C²` at `R` with `0 < R`, and write `ρ'` for its derivative at `R`. If `0 ≤ ρ'`,
`0 < q ρ R - b`, `2 ε (1 + ρ'²) ≤ 1`, and `shapeGraphOverR ρ` has the margin `ε` at
`(R ², ρ R ²)`, then the defining function of the leaf `r = q ρ (R) - b` has the margin `ε` at
`(R ², (q ρ R - b) ²)`. -/
theorem IsShapeLevelMarginAt.shapeGraphOverR_mul_sub {ε q b R : ℝ} {ρ : ℝ → ℝ} (hq : 0 < q)
    (hq₁ : q ≤ 1) (hb : 0 ≤ b) (hρ : ContDiffAt ℝ 2 ρ R) (hR : 0 < R) (hd : 0 ≤ deriv ρ R)
    (hp : 0 < q * ρ R - b) (hε : 2 * ε * (1 + deriv ρ R ^ 2) ≤ 1)
    (h : IsShapeLevelMarginAt ε (shapeGraphOverR ρ) (R ^ 2, ρ R ^ 2)) :
    IsShapeLevelMarginAt ε (shapeGraphOverR fun R' ↦ q * ρ R' - b)
      (R ^ 2, (q * ρ R - b) ^ 2) := by
  have hpP : q * ρ R - b ≤ q * ρ R := sub_le_self _ hb
  have hP : 0 < ρ R := pos_of_mul_pos_right (hp.trans_le hpP) hq.le
  have hD : deriv (fun R' ↦ q * ρ R' - b) = fun R' ↦ q * deriv ρ R' :=
    funext fun x ↦ by rw [deriv_sub_const, deriv_const_mul_field']
  have hDD : iteratedDeriv 2 (fun R' ↦ q * ρ R' - b) R = q * iteratedDeriv 2 ρ R := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hD, deriv_const_mul_field', iteratedDeriv_succ,
      iteratedDeriv_one]
  obtain ⟨h₀, h₁, h₂, h₃⟩ := (isShapeLevelMarginAt_shapeGraphOverR_iff hρ hR hP).1 h
  refine (isShapeLevelMarginAt_shapeGraphOverR_iff (ρ := fun R' ↦ q * ρ R' - b)
    ((hρ.const_smul q).sub contDiffAt_const) hR hp).2 ?_
  rw [hDD, hD]
  dsimp only
  -- With `u = (q ρ R - b)⁻¹` and `v = (ρ R)⁻¹`, the new radius is at most `q ρ R`, so
  -- `v ≤ q u`; and `1 - 2 ε (1 + q² ρ'²) ≥ q² (1 - 2 ε (1 + ρ'²))`.
  have hu : (ρ R)⁻¹ ≤ q * (q * ρ R - b)⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hP hp]
    linarith
  have hu₀ : 0 ≤ (q * ρ R - b)⁻¹ := by positivity
  have hw : 0 ≤ R⁻¹ := by positivity
  simp only [div_eq_mul_inv, one_mul] at h₁ h₂ h₃ ⊢
  generalize (q * ρ R - b)⁻¹ = u at *
  generalize (ρ R)⁻¹ = v at *
  generalize R⁻¹ = w at *
  generalize deriv ρ R = d at *
  generalize iteratedDeriv 2 ρ R = e at *
  have hε' : 0 ≤ 1 - 2 * ε := by nlinarith [sq_nonneg d]
  have hq₂ : q * q ≤ 1 := by nlinarith
  have hdw : 0 ≤ d * w := mul_nonneg hd hw
  have hd3 : 0 ≤ d ^ 3 * w := by positivity
  refine ⟨h₀, ?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hu hε']
  · have hB : 0 ≤ 1 - 2 * ε * (1 + d ^ 2) := by linarith
    have hA : q ^ 2 * (1 - 2 * ε * (1 + d ^ 2)) ≤ 1 - 2 * ε * (1 + (q * d) ^ 2) := by
      nlinarith
    have h3 : q ^ 3 * (d ^ 3 * w) ≤ q * (d ^ 3 * w) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hd3
    nlinarith [mul_le_mul_of_nonneg_right hA hu₀,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hB) hq.le]
  · have hC : 0 ≤ (1 + d ^ 2) * (1 - 2 * ε) := by positivity
    have hA : q ^ 2 * ((1 + d ^ 2) * (1 - 2 * ε)) ≤ (1 + (q * d) ^ 2) * (1 - 2 * ε) := by
      nlinarith [sq_nonneg d]
    nlinarith [mul_le_mul_of_nonneg_right hA hu₀,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hC) hq.le]

/-- **The margin of a leaf over `R`, shifted outwards.** Let `0 ≤ H`, and let `ρ` be `C²` at
`R - H` with `0 < R - H`, `0 < ρ (R - H)` and `0 ≤ ρ' (R - H)`. If `shapeGraphOverR ρ` has the
margin `ε` at `((R - H) ², ρ (R - H) ²)`, then the defining function of the shifted leaf
`r = ρ (R - H)` has the margin `ε` at `(R ², ρ (R - H) ²)`. -/
theorem IsShapeLevelMarginAt.shapeGraphOverR_comp_sub {ε H R : ℝ} {ρ : ℝ → ℝ} (hH : 0 ≤ H)
    (hρ : ContDiffAt ℝ 2 ρ (R - H)) (hR : 0 < R - H) (hρR : 0 < ρ (R - H))
    (hd : 0 ≤ deriv ρ (R - H))
    (h : IsShapeLevelMarginAt ε (shapeGraphOverR ρ) ((R - H) ^ 2, ρ (R - H) ^ 2)) :
    IsShapeLevelMarginAt ε (shapeGraphOverR fun R' ↦ ρ (R' - H)) (R ^ 2, ρ (R - H) ^ 2) := by
  have hD : deriv (fun R' ↦ ρ (R' - H)) = fun R' ↦ deriv ρ (R' - H) :=
    funext fun x ↦ deriv_comp_sub_const ρ H x
  have hDD : iteratedDeriv 2 (fun R' ↦ ρ (R' - H)) R = iteratedDeriv 2 ρ (R - H) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hD, deriv_comp_sub_const, iteratedDeriv_succ,
      iteratedDeriv_one]
  obtain ⟨h₀, h₁, h₂, h₃⟩ := (isShapeLevelMarginAt_shapeGraphOverR_iff hρ hR hρR).1 h
  refine (isShapeLevelMarginAt_shapeGraphOverR_iff (ρ := fun R' ↦ ρ (R' - H))
    (hρ.comp R (contDiffAt_id.sub contDiffAt_const)) (by linarith) hρR).2 ?_
  rw [hDD, hD]
  -- `R` enters only through `ρ' / R` and `ρ'³ / R`, which decrease from `R - H` to `R`.
  have hle : R - H ≤ R := sub_le_self _ hH
  have k₁ := div_le_div_of_nonneg_left hd hR hle
  have k₂ := div_le_div_of_nonneg_left (pow_nonneg hd 3) hR hle
  exact ⟨h₀, by linarith, by linarith, h₃⟩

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
