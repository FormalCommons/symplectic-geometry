/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.OverR
import SymplecticGeometry.Analysis.SpecialFunctions.Log.Bounds

/-!
# The slope of the leaves near the cylinder up to `3 δ`

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`). The leaves of a family
`χ` as given by `exists_convexShapeFamily_surround` have at least the Struwe slope
`1 / √(log (r / δ))` on `(δ, 3 δ]`, which is at least `20 / 21` there
(`Real.twenty_div_twenty_one_le_one_div_sqrt_log_div`). This bound survives, with small losses,
the continuation of the top leaf past `u = 1` and the smoothing of
`exists_smoothed_gluedLeafFamily`:

* `SymplecticGeometry.sub_le_deriv_gluedLeafFamily`: if the leaves `ℓ ∈ [-8 δ, 1]` of `χ` have
  slope at least `m` at `r > δ`, then each leaf `u ≥ -64 δ²` of the glued family has slope at
  least `m - max (u - 1) 0 / (16 δ²)` at `r`, by `abs_deriv_leafContinuation_sub_le` for `u > 1`.
* `SymplecticGeometry.fourteen_div_fifteen_le_deriv_of_eq_gluedLeafFamily`: a family `ψ` with
  the clauses of `exists_smoothed_gluedLeafFamily` on a rectangle `[u₃, u₄] × [r₁, r₂]`, for a
  smoothing loss `ε ≤ 1 / 100`, `u₄ ≤ u₂ ≤ 1 + δ² / 64` and `3 δ ≤ r₂`, has slope at least
  `14 / 15` on the leaves `u ∈ [-64 δ², u₂]` at the radii `r ∈ (r₁, 3 δ]`, and on the leaves
  `u ∈ [-64 δ², u₃']` that it keeps from the glued family at the radii `r ∈ (δ, 3 δ]`. The
  margin is small: `20 / 21 - 1 / 1024 - 1 / 100 > 14 / 15`. Both thresholds are explicit, so
  that they combine with the other conditions on `ε` and `u₂` of `exists_shapeFoliation_cylinder`;
  `u₂ ≤ 1 + δ² / 64` holds for all `u₂ > 1` close enough to `1`.
* `SymplecticGeometry.deriv_leafOverR_le_fifteen_div_fourteen`: read over `R` (`leafOverR`), the
  slope of these leaves is at most `15 / 14` at the heights where they take the values
  `r ∈ (r₁, 3 δ]`, or `r ∈ (δ, 3 δ]` for `u < u₃'`, by `deriv_leafOverR`.
* `SymplecticGeometry.deriv_leafOverR_le_fifteen_div_fourteen_of_mem_Ioc`: the same bound at the
  heights `R ∈ (ψ u r₁, ψ u (3 δ)]`, for `ψ` of class `C¹` on `[-64 δ², u₂] × [r₁, ∞)`, by the
  intermediate value theorem.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.5–4.6.
-/

public section

open Set Real
open scoped ContDiff

namespace SymplecticGeometry

variable {χ ψ : ℝ → ℝ → ℝ} {δ : ℝ}

/-- **A slope bound passes to the glued family.** Let `0 < δ < r`, let the top leaf `χ 1` be
differentiable at `r`, and let every leaf `ℓ ∈ [-8 δ, 1]` of `χ` have slope at least `m` at `r`.
Then for `u ≥ -64 δ²`, the leaf `u` of the glued family has slope at least
`m - max (u - 1) 0 / (16 δ²)` at `r`. -/
theorem sub_le_deriv_gluedLeafFamily {m u r : ℝ} (hδ : 0 < δ) (hr : δ < r)
    (hd : DifferentiableAt ℝ (χ 1) r) (hS : ∀ ℓ ∈ Icc (-8 * δ) 1, m ≤ deriv (χ ℓ) r)
    (hu : -64 * δ ^ 2 ≤ u) :
    m - max (u - 1) 0 / (16 * δ ^ 2) ≤ deriv (gluedLeafFamily χ u) r := by
  have hloss : 0 ≤ max (u - 1) 0 / (16 * δ ^ 2) := by positivity
  rcases le_or_gt u 1 with h | h
  · rw [gluedLeafFamily_of_le_one h]
    linarith [hS _ (signedSqrt_mem_Icc_neg_eight_mul hδ.le ⟨hu, h⟩)]
  · rw [gluedLeafFamily_of_one_le h.le, max_eq_left (sub_nonneg.2 h.le)]
    have hc := abs_le.1 (abs_deriv_leafContinuation_sub_le hd (hδ.trans hr)
      (zero_le_one.trans h.le))
    rw [abs_of_pos (sub_pos.2 h)] at hc
    -- The loss `(u - 1) / (16 r²)` is at most `(u - 1) / (16 δ²)`, as `δ < r`.
    have hle : (u - 1) / (16 * r ^ 2) ≤ (u - 1) / (16 * δ ^ 2) :=
      div_le_div_of_nonneg_left (sub_nonneg.2 h.le) (by positivity) (by nlinarith [hr])
    linarith [hc.1, hS 1 ⟨by linarith, le_rfl⟩]

/-- **The smoothed leaves have slope at least `14 / 15` up to `3 δ`.** Let `δ > 0`, let `χ 1` be
differentiable on `(δ, ∞)`, and let every leaf `ℓ ∈ [-8 δ, 1]` of `χ` have slope at least
`1 / √(log (r / δ))` on `(δ, 3 δ]`. Let `-64 δ² ≤ u₃`, `δ ≤ r₁`, `3 δ ≤ r₂`, `u₃' ≤ u₂`,
`u₄ ≤ u₂ ≤ 1 + δ² / 64` and `ε ≤ 1 / 100`. Let `ψ` be a family that is the glued family
`gluedLeafFamily χ` outside `[u₃, u₄] × [r₁, r₂]`, whose slope at each
`(u, r) ∈ [u₃, u₄] × (r₁, r₂]` is at least `μ - ε` wherever `μ` bounds from below the slopes at
`r` of the leaves `u' ∈ [u₃, min u₄ (u + ε)]` of the glued family, and which keeps the glued
family on the leaves `u ≤ u₃'`, as `exists_smoothed_gluedLeafFamily` gives. Then
`14 / 15 ≤ ∂ψ/∂r (u, r)` for `u ∈ [-64 δ², u₃']` and `r ∈ (δ, 3 δ]`, and for
`u ∈ [-64 δ², u₂]` and `r ∈ (r₁, 3 δ]`. -/
theorem fourteen_div_fifteen_le_deriv_of_eq_gluedLeafFamily {u₂ u₃ u₃' u₄ r₁ r₂ ε : ℝ}
    (hδ : 0 < δ) (hd : DifferentiableOn ℝ (χ 1) (Ioi δ))
    (hS : ∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r ∈ Ioc δ (3 * δ), 1 / √(log (r / δ)) ≤ deriv (χ ℓ) r)
    (hu₃ : -64 * δ ^ 2 ≤ u₃) (hr₁ : δ ≤ r₁) (hr₂ : 3 * δ ≤ r₂) (hu₃' : u₃' ≤ u₂)
    (hu₄ : u₄ ≤ u₂) (hu₂ : u₂ ≤ 1 + δ ^ 2 / 64) (hε : ε ≤ 1 / 100)
    (hout : ∀ x ∉ Icc u₃ u₄ ×ˢ Icc r₁ r₂, ψ x.1 x.2 = gluedLeafFamily χ x.1 x.2)
    (hslope : ∀ u ∈ Icc u₃ u₄, ∀ r ∈ Ioc r₁ r₂, ∀ μ : ℝ,
      (∀ u' ∈ Icc u₃ (min u₄ (u + ε)), μ ≤ deriv (gluedLeafFamily χ u') r) →
        μ - ε ≤ deriv (ψ u) r)
    (hkeep : ∀ u ≤ u₃', ψ u = gluedLeafFamily χ u) {u r : ℝ}
    (hx : (u, r) ∈ Icc (-64 * δ ^ 2) u₃' ×ˢ Ioc δ (3 * δ) ∪
      Icc (-64 * δ ^ 2) u₂ ×ˢ Ioc r₁ (3 * δ)) :
    14 / 15 ≤ deriv (ψ u) r := by
  -- The leaves `u' ∈ [-64 δ², u₂]` of the glued family have slope at least `14 / 15 + 1 / 100`
  -- on `(δ, 3 δ]`: the continuation loses at most `1 / 1024`.
  have hglued : ∀ u' ∈ Icc (-64 * δ ^ 2) u₂, ∀ r' ∈ Ioc δ (3 * δ),
      14 / 15 + 1 / 100 ≤ deriv (gluedLeafFamily χ u') r' := fun u' hu' r' hr' ↦ by
    have hloss : max (u' - 1) 0 / (16 * δ ^ 2) ≤ 1 / 1024 := by
      rw [div_le_iff₀ (by positivity)]
      have : max (u' - 1) 0 ≤ δ ^ 2 / 64 := max_le (by linarith [hu'.2]) (by positivity)
      linarith
    linarith [sub_le_deriv_gluedLeafFamily hδ hr'.1 (hd.differentiableAt (Ioi_mem_nhds hr'.1))
      (fun ℓ hℓ ↦ hS ℓ hℓ r' hr') hu'.1,
      twenty_div_twenty_one_le_one_div_sqrt_log_div hδ hr'.1 hr'.2]
  rcases hx with ⟨hu, hr⟩ | ⟨hu, hr⟩
  · rw [hkeep u hu.2]
    linarith [hglued u ⟨hu.1, hu.2.trans hu₃'⟩ r hr]
  have hr' : r ∈ Ioc δ (3 * δ) := ⟨hr₁.trans_lt hr.1, hr.2⟩
  by_cases hQ : u ∈ Icc u₃ u₄
  · -- On the rectangle, the smoothing loses at most `ε ≤ 1 / 100`.
    have := hslope u hQ r ⟨hr.1, hr.2.trans hr₂⟩ (14 / 15 + 1 / 100) fun u' hu' ↦
      hglued u' ⟨hu₃.trans hu'.1, (hu'.2.trans (min_le_left _ _)).trans hu₄⟩ r hr'
    linarith
  · -- Off it, the leaf is that of the glued family.
    rw [show ψ u = gluedLeafFamily χ u from funext fun r' ↦ hout (u, r') fun h ↦ hQ h.1]
    linarith [hglued u hu r hr']

/-- **The smoothed leaves over `R` have slope at most `15 / 14` up to `3 δ`.** Under the
hypotheses of `fourteen_div_fifteen_le_deriv_of_eq_gluedLeafFamily`, let the leaves `ψ u` be
`i`-convex shapes at the points of `(-64 δ², u₃'] × (δ, ∞) ∪ (-64 δ², u₂) × (r₁, ∞)`, and let
`ψ` be of class `C^n`, `n ≠ 0`, in `(u, r)` at a point `(u, r)` with `u ∈ (-64 δ², u₃')` and
`r ∈ (δ, 3 δ]`, or with `u ∈ (-64 δ², u₂)` and `r ∈ (r₁, 3 δ]`. Then the leaf `u` over `R`,
`leafOverR ψ δ r₁ u₃' u`, has slope at most `15 / 14` at the height `ψ u r`, where its value
is `r`. -/
theorem deriv_leafOverR_le_fifteen_div_fourteen {n : WithTop ℕ∞} {u₂ u₃ u₃' u₄ r₁ r₂ ε : ℝ}
    (hn : n ≠ 0) (hδ : 0 < δ) (hd : DifferentiableOn ℝ (χ 1) (Ioi δ))
    (hS : ∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r ∈ Ioc δ (3 * δ), 1 / √(log (r / δ)) ≤ deriv (χ ℓ) r)
    (hu₃ : -64 * δ ^ 2 ≤ u₃) (hr₁ : δ ≤ r₁) (hr₂ : 3 * δ ≤ r₂) (hu₃' : u₃' ≤ u₂)
    (hu₄ : u₄ ≤ u₂) (hu₂ : u₂ ≤ 1 + δ ^ 2 / 64) (hε : ε ≤ 1 / 100)
    (hout : ∀ x ∉ Icc u₃ u₄ ×ˢ Icc r₁ r₂, ψ x.1 x.2 = gluedLeafFamily χ x.1 x.2)
    (hslope : ∀ u ∈ Icc u₃ u₄, ∀ r ∈ Ioc r₁ r₂, ∀ μ : ℝ,
      (∀ u' ∈ Icc u₃ (min u₄ (u + ε)), μ ≤ deriv (gluedLeafFamily χ u') r) →
        μ - ε ≤ deriv (ψ u) r)
    (hkeep : ∀ u ≤ u₃', ψ u = gluedLeafFamily χ u)
    (hconv : ∀ x ∈ Ioc (-64 * δ ^ 2) u₃' ×ˢ Ioi δ ∪ Ioo (-64 * δ ^ 2) u₂ ×ˢ Ioi r₁,
      IsConvexShapeAt (ψ x.1) x.2) {u r : ℝ}
    (hx : (u, r) ∈ Ioo (-64 * δ ^ 2) u₃' ×ˢ Ioc δ (3 * δ) ∪
      Ioo (-64 * δ ^ 2) u₂ ×ˢ Ioc r₁ (3 * δ))
    (hs : ContDiffAt ℝ n (Function.uncurry ψ) (u, r)) :
    deriv (leafOverR ψ δ r₁ u₃' u) (ψ u r) ≤ 15 / 14 := by
  have hx' : (u, r) ∈ Ioo (-64 * δ ^ 2) u₃' ×ˢ Ioi δ ∪ Ioo (-64 * δ ^ 2) u₂ ×ˢ Ioi r₁ :=
    union_subset_union (prod_mono subset_rfl Ioc_subset_Ioi_self)
      (prod_mono subset_rfl Ioc_subset_Ioi_self) hx
  have h := fourteen_div_fifteen_le_deriv_of_eq_gluedLeafFamily hδ hd hS hu₃ hr₁ hr₂ hu₃' hu₄
    hu₂ hε hout hslope hkeep (union_subset_union (prod_mono Ioo_subset_Icc_self subset_rfl)
      (prod_mono Ioo_subset_Icc_self subset_rfl) hx)
  rw [deriv_leafOverR hn hr₁ hconv hx' hs]
  calc (deriv (ψ u) r)⁻¹ ≤ (14 / 15)⁻¹ := inv_anti₀ (by norm_num) h
    _ = 15 / 14 := by norm_num

/-- **The smoothed leaves over `R` have slope at most `15 / 14` between two heights.** Under the
hypotheses of `deriv_leafOverR_le_fifteen_div_fourteen`, with `r₁ ≤ 3 δ` and with `ψ` of class
`C¹` in `(u, r)` on `[-64 δ², u₂] × [r₁, ∞)`, let `u ∈ (-64 δ², u₂)`. Then the leaf `u` over `R`,
`leafOverR ψ δ r₁ u₃' u`, has slope at most `15 / 14` at each height `R ∈ (ψ u r₁, ψ u (3 δ)]`. -/
theorem deriv_leafOverR_le_fifteen_div_fourteen_of_mem_Ioc {u₂ u₃ u₃' u₄ r₁ r₂ ε : ℝ}
    (hδ : 0 < δ) (hd : DifferentiableOn ℝ (χ 1) (Ioi δ))
    (hS : ∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r ∈ Ioc δ (3 * δ), 1 / √(log (r / δ)) ≤ deriv (χ ℓ) r)
    (hu₃ : -64 * δ ^ 2 ≤ u₃) (hr₁ : δ ≤ r₁) (hr₁₃ : r₁ ≤ 3 * δ) (hr₂ : 3 * δ ≤ r₂)
    (hu₃' : u₃' ≤ u₂) (hu₄ : u₄ ≤ u₂) (hu₂ : u₂ ≤ 1 + δ ^ 2 / 64) (hε : ε ≤ 1 / 100)
    (hout : ∀ x ∉ Icc u₃ u₄ ×ˢ Icc r₁ r₂, ψ x.1 x.2 = gluedLeafFamily χ x.1 x.2)
    (hslope : ∀ u ∈ Icc u₃ u₄, ∀ r ∈ Ioc r₁ r₂, ∀ μ : ℝ,
      (∀ u' ∈ Icc u₃ (min u₄ (u + ε)), μ ≤ deriv (gluedLeafFamily χ u') r) →
        μ - ε ≤ deriv (ψ u) r)
    (hkeep : ∀ u ≤ u₃', ψ u = gluedLeafFamily χ u)
    (hconv : ∀ x ∈ Ioc (-64 * δ ^ 2) u₃' ×ˢ Ioi δ ∪ Ioo (-64 * δ ^ 2) u₂ ×ˢ Ioi r₁,
      IsConvexShapeAt (ψ x.1) x.2)
    (hψ : ContDiffOn ℝ 1 (Function.uncurry ψ) (Icc (-64 * δ ^ 2) u₂ ×ˢ Ici r₁))
    {u : ℝ} (hu : u ∈ Ioo (-64 * δ ^ 2) u₂) {R : ℝ} (hR : R ∈ Ioc (ψ u r₁) (ψ u (3 * δ))) :
    deriv (leafOverR ψ δ r₁ u₃' u) R ≤ 15 / 14 := by
  -- The height `R` is reached at a radius `r ∈ (r₁, 3 δ]`.
  have hc : ContinuousOn (ψ u) (Icc r₁ (3 * δ)) :=
    hψ.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      fun r hr ↦ ⟨Ioo_subset_Icc_self hu, hr.1⟩
  obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc hr₁₃ hc (Ioc_subset_Icc_self hR)
  have hr' : r₁ < r := lt_of_le_of_ne hr.1 fun h ↦ hR.1.ne (h ▸ rfl)
  have hs : ContDiffAt ℝ 1 (Function.uncurry ψ) (u, r) :=
    hψ.contDiffAt <| Filter.mem_of_superset
      (prod_mem_nhds (Icc_mem_nhds hu.1 hu.2) (Ioi_mem_nhds hr'))
      (prod_mono subset_rfl Ioi_subset_Ici_self)
  exact deriv_leafOverR_le_fifteen_div_fourteen one_ne_zero hδ hd hS hu₃ hr₁ hr₂ hu₃' hu₄ hu₂ hε
    hout hslope hkeep hconv (Or.inr ⟨hu, hr', hr.2⟩) hs

end SymplecticGeometry

end
