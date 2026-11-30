/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Real.Sqrt
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.OverR
import Mathlib.Topology.Order.IntermediateValue
import SymplecticGeometry.Analysis.Calculus.ContDiff.Prod

/-!
# A bound on the radius of the leaves over `R`

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle/Basic.lean`). Let `ψ` be a family
of leaves, smooth in `(u, r)` on `[u₀, u₂] × [rₐ, ∞)` with `∂ψ/∂u > 0` there, where `u₀ ≥ -64 δ²`;
`exists_smoothed_gluedLeafFamily` (`CylinderLeaves/Smoothing.lean`) gives such a family with
`u₀ = -64 δ²`. Suppose that the leaves `u ∈ [u₀, u₃]` are standard, `ψ u r = √(64 r² + u)`,
from a radius `r₀ ≥ rₐ` on, and that the lowest leaf is nonnegative. Then every leaf
`u ∈ [u₀, u₂]` grows at least like the cone `8 (r - δ)` from `r₀` on: below `u₃` it is standard,
and above `u₃` it lies above the leaf `u₃`. Hence `8 (r - r₀ - δ) ≤ ψ u r` for all `r ≥ rₐ`.
These two cone bounds use only that `u ↦ ψ u r` is monotone.

Read over the height `R` (`leafOverR`, `CylinderLeaves/OverR.lean`), this says that the curves
`leafOverR ψ δ rₐ u₃' u` stay below `R / 8 + r₀ + δ` from the height `ψ u rₐ` of their corner
radius on.

## Main results

* `SymplecticGeometry.eight_mul_sub_le_sqrt`: `8 (r - δ) ≤ √(64 r² + u)` for `u ≥ -64 δ²` and
  `0 ≤ δ ≤ r`.
* `SymplecticGeometry.eight_mul_sub_le_of_eq_sqrt`: `8 (r - δ) ≤ ψ u r` for `r ≥ r₀`.
* `SymplecticGeometry.eight_mul_sub_sub_le_of_eq_sqrt`: `8 (r - r₀ - δ) ≤ ψ u r` for `r ≥ rₐ`.
* `SymplecticGeometry.leafOverR_le`: `leafOverR ψ δ rₐ u₃' u R ≤ R / 8 + r₀ + δ` from the height
  `ψ u rₐ` on (strictly above it for `u > u₃'`).

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.5–4.6.
-/

public section

open Set
open scoped ContDiff

namespace SymplecticGeometry

/-- The standard leaf `√(64 r² + u)`, for `u ≥ -64 δ²`, lies above the cone `8 (r - δ)` on
`r ≥ δ ≥ 0`. -/
theorem eight_mul_sub_le_sqrt {δ u r : ℝ} (hδ : 0 ≤ δ) (hu : -64 * δ ^ 2 ≤ u) (hr : δ ≤ r) :
    8 * (r - δ) ≤ √(64 * r ^ 2 + u) :=
  Real.le_sqrt_of_sq_le (by nlinarith)

variable {ψ : ℝ → ℝ → ℝ} {δ u₀ u₂ u₃ rₐ r₀ : ℝ}

/-- **The leaves lie above the cone.** Let `δ ≥ 0` and `-64 δ² ≤ u₀ ≤ u₃`, let `u ↦ ψ u r` be
monotone on `[u₀, u₂]` for every `r ≥ r₀`, and let the leaves `u ∈ [u₀, u₃]` be the standard
leaves `√(64 r² + u)` from `r₀ ≥ δ` on. Then every leaf `u ∈ [u₀, u₂]` satisfies
`8 (r - δ) ≤ ψ u r` for `r ≥ r₀`. -/
theorem eight_mul_sub_le_of_eq_sqrt (hδ : 0 ≤ δ)
    (hmono : ∀ r, r₀ ≤ r → MonotoneOn (fun u ↦ ψ u r) (Icc u₀ u₂))
    (hstd : ∀ u ∈ Icc u₀ u₃, ∀ r, r₀ ≤ r → ψ u r = √(64 * r ^ 2 + u))
    (hu₀ : -64 * δ ^ 2 ≤ u₀) (hu₃ : u₀ ≤ u₃) (hδr₀ : δ ≤ r₀) {u r : ℝ}
    (hu : u ∈ Icc u₀ u₂) (hr : r₀ ≤ r) : 8 * (r - δ) ≤ ψ u r := by
  rcases le_or_gt u u₃ with h | h
  · rw [hstd u ⟨hu.1, h⟩ r hr]
    exact eight_mul_sub_le_sqrt hδ (hu₀.trans hu.1) (hδr₀.trans hr)
  · calc 8 * (r - δ) ≤ ψ u₃ r := by
          rw [hstd u₃ ⟨hu₃, le_rfl⟩ r hr]
          exact eight_mul_sub_le_sqrt hδ (hu₀.trans hu₃) (hδr₀.trans hr)
      _ ≤ ψ u r := hmono r hr ⟨hu₃, h.le.trans hu.2⟩ hu h.le

/-- **The leaves lie above the shifted cone.** Let `δ ≥ 0`, `-64 δ² ≤ u₀ ≤ u₃` and
`rₐ ≤ r₀` with `δ ≤ r₀`. Let `u ↦ ψ u r` be monotone on `[u₀, u₂]` for every `r ≥ rₐ`, let the
leaves `u ∈ [u₀, u₃]` be the standard leaves `√(64 r² + u)` from `r₀` on, and let the lowest
leaf `ψ u₀` be nonnegative on `[rₐ, ∞)`. Then every leaf `u ∈ [u₀, u₂]` satisfies
`8 (r - r₀ - δ) ≤ ψ u r` for `r ≥ rₐ`. -/
theorem eight_mul_sub_sub_le_of_eq_sqrt (hδ : 0 ≤ δ)
    (hmono : ∀ r, rₐ ≤ r → MonotoneOn (fun u ↦ ψ u r) (Icc u₀ u₂))
    (hstd : ∀ u ∈ Icc u₀ u₃, ∀ r, r₀ ≤ r → ψ u r = √(64 * r ^ 2 + u))
    (h₀ : ∀ r, rₐ ≤ r → 0 ≤ ψ u₀ r)
    (hu₀ : -64 * δ ^ 2 ≤ u₀) (hu₃ : u₀ ≤ u₃) (hrₐ : rₐ ≤ r₀) (hδr₀ : δ ≤ r₀) {u r : ℝ}
    (hu : u ∈ Icc u₀ u₂) (hr : rₐ ≤ r) : 8 * (r - r₀ - δ) ≤ ψ u r := by
  rcases le_or_gt r₀ r with h | h
  · linarith [eight_mul_sub_le_of_eq_sqrt hδ (fun r' hr' ↦ hmono r' (hrₐ.trans hr')) hstd hu₀
      hu₃ hδr₀ hu h, hδr₀.trans h]
  · linarith [h₀ r hr, hmono r hr ⟨le_rfl, hu.1.trans hu.2⟩ hu hu.1]

variable {u₃' : ℝ}

/-- **The leaves over `R` lie below `R / 8 + r₀ + δ`.** Let `0 ≤ δ < rₐ ≤ r₀` and
`-64 δ² ≤ u₀ ≤ u₃`, let `ψ` be smooth in `(u, r)` on `[u₀, u₂] × [rₐ, ∞)` with `∂ψ/∂u > 0`
there, and let its leaves be `i`-convex shapes on `(u₀, u₃'] × (δ, ∞) ∪ (u₀, u₂) × (rₐ, ∞)`.
Let the leaves `u ∈ [u₀, u₃]` be the standard leaves `√(64 r² + u)` from `r₀` on, and let the
lowest leaf `ψ u₀` be nonnegative on `[rₐ, ∞)`. Then for `u ∈ (u₀, u₂)` and every height
`R ≥ ψ u rₐ`, with `R > ψ u rₐ` if `u > u₃'`, the leaf over `R` has
`leafOverR ψ δ rₐ u₃' u R ≤ R / 8 + r₀ + δ`. -/
theorem leafOverR_le (hδ : 0 ≤ δ) (hδrₐ : δ < rₐ)
    (hψ : ContDiffOn ℝ ∞ (Function.uncurry ψ) (Icc u₀ u₂ ×ˢ Ici rₐ))
    (hpos : ∀ x ∈ Icc u₀ u₂ ×ˢ Ici rₐ, 0 < deriv (fun u' ↦ ψ u' x.2) x.1)
    (hconv : ∀ x ∈ Ioc u₀ u₃' ×ˢ Ioi δ ∪ Ioo u₀ u₂ ×ˢ Ioi rₐ, IsConvexShapeAt (ψ x.1) x.2)
    (hstd : ∀ u ∈ Icc u₀ u₃, ∀ r, r₀ ≤ r → ψ u r = √(64 * r ^ 2 + u))
    (h₀ : ∀ r, rₐ ≤ r → 0 ≤ ψ u₀ r)
    (hu₀ : -64 * δ ^ 2 ≤ u₀) (hu₃ : u₀ ≤ u₃) (hrₐ : rₐ ≤ r₀) {u R : ℝ}
    (hu : u ∈ Ioo u₀ u₂) (hR : ψ u rₐ ≤ R) (hR' : u₃' < u → ψ u rₐ < R) :
    leafOverR ψ δ rₐ u₃' u R ≤ R / 8 + r₀ + δ := by
  have hδr₀ : δ ≤ r₀ := hδrₐ.le.trans hrₐ
  have huc : u ∈ Icc u₀ u₂ := Ioo_subset_Icc_self hu
  have hmono : ∀ r, rₐ ≤ r → MonotoneOn (fun u ↦ ψ u r) (Icc u₀ u₂) := fun _ hr ↦
    (contDiffOn_and_strictMonoOn_apply_right hψ hpos hr).2.monotoneOn
  -- The height `R` is reached by the leaf `u` at a radius `r ≥ rₐ`.
  have hb : R ≤ ψ u (max r₀ (R / 8 + δ)) := by
    have := eight_mul_sub_le_of_eq_sqrt hδ (fun r' hr' ↦ hmono r' (hrₐ.trans hr')) hstd hu₀
      hu₃ hδr₀ huc (le_max_left r₀ (R / 8 + δ))
    linarith [le_max_right r₀ (R / 8 + δ)]
  obtain ⟨r, hr, hrR⟩ := intermediate_value_Icc (hrₐ.trans (le_max_left _ _))
    ((hψ.uncurry_left u huc).continuousOn.mono Icc_subset_Ici_self) ⟨hR, hb⟩
  have hS : (u, r) ∈ Ioc u₀ u₃' ×ˢ Ioi δ ∪ Ioo u₀ u₂ ×ˢ Ioi rₐ := by
    rcases le_or_gt u u₃' with h | h
    · exact Or.inl ⟨⟨hu.1, h⟩, hδrₐ.trans_le hr.1⟩
    · refine Or.inr ⟨hu, hr.1.lt_of_ne ?_⟩
      rintro rfl
      exact (hR' h).ne hrR
  obtain ⟨hc, hrS⟩ := forall_isConvexShapeAt_and_lt_of_mem_union hδrₐ.le hconv hS
    (fun _ h ↦ h.2) fun _ h ↦ ⟨h.1.1, h.2⟩
  rw [← hrR, leafOverR_apply_apply hc hrS]
  linarith [eight_mul_sub_sub_le_of_eq_sqrt hδ hmono hstd h₀ hu₀ hu₃ hrₐ hδr₀ huc hr.1]

end SymplecticGeometry

end
