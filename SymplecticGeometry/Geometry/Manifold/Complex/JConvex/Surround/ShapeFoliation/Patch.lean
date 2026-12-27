/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.Basic

import SymplecticGeometry.Topology.Constructions.SumProd

/-!
# Patching a family of shapes on a rectangle

Let `Q = [ℓ₀, ℓ₁] × [r₁, r₂]` and let `E = {ℓ₀, ℓ₁} × [r₁, r₂] ∪ [ℓ₀, ℓ₁] × {r₂}` be the part of
its boundary made of the two vertical edges and the top edge. Let `ψ` be a family of functions
that is a family `ψ₀` on `Q` and a family `χ` off `Q`, where `ψ₀` and `χ` agree on `Q ∩ W` for
an open `W ⊇ E`. If `ψ₀` is smooth in `(ℓ, r)` on `Q`, with `∂ψ₀/∂ℓ > 0` and `i`-convex shapes
as members, and `χ` is so at the points of `s × [r₁, ∞)` that are off `Q` or in `W`, then `ψ` is
so on `s × [r₁, ∞)`, for any `s : Set ℝ`, except that its members are `i`-convex shapes only on
`s × (r₁, ∞)`.

The bottom edge `[ℓ₀, ℓ₁] × {r₁}` is not in `E`, so `ψ ℓ` may jump at `r₁`: this is why the
smoothness is stated within `s × [r₁, ∞)`, and the convexity only on `s × (r₁, ∞)`. This is
the step that puts the family of `SymplecticGeometry.exists_shapeFoliation_bounded_below`
(`ShapeFoliation/Smoothing.lean`) in place of a family on a rectangle.

## Main results

* `SymplecticGeometry.contDiffOn_uncurry_of_eqOn_rectangle`: the smoothness of `ψ`.
* `SymplecticGeometry.deriv_pos_of_eqOn_rectangle`: `∂ψ/∂ℓ > 0`.
* `SymplecticGeometry.isConvexShapeAt_of_eqOn_rectangle`: the members are `i`-convex shapes.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Proposition 3.25.
-/

public section

open Set Filter Topology
open scoped ContDiff

namespace SymplecticGeometry

variable {ψ ψ₀ χ : ℝ → ℝ → ℝ} {ℓ₀ ℓ₁ r₁ r₂ : ℝ} {W : Set (ℝ × ℝ)} {s : Set ℝ}

/-- A point of `Q = [ℓ₀, ℓ₁] × [r₁, r₂]` outside a set `W` that contains the vertical edges and
the top edge of `Q` lies in the open set `(ℓ₀, ℓ₁) × (-∞, r₂)`. -/
private theorem mem_Ioo_prod_Iio_of_notMem
    (hEW : {ℓ₀, ℓ₁} ×ˢ Icc r₁ r₂ ∪ Icc ℓ₀ ℓ₁ ×ˢ {r₂} ⊆ W) :
    ∀ x ∈ Icc ℓ₀ ℓ₁ ×ˢ Icc r₁ r₂, x ∉ W → x ∈ Ioo ℓ₀ ℓ₁ ×ˢ Iio r₂ := by
  rintro ⟨ℓ, r⟩ ⟨hℓ, hr⟩ hxW
  refine ⟨⟨lt_of_le_of_ne hℓ.1 ?_, lt_of_le_of_ne hℓ.2 ?_⟩, lt_of_le_of_ne hr.2 ?_⟩
  · rintro rfl; exact hxW (hEW (Or.inl ⟨Or.inl rfl, hr⟩))
  · rintro rfl; exact hxW (hEW (Or.inl ⟨Or.inr rfl, hr⟩))
  · rintro rfl; exact hxW (hEW (Or.inr ⟨hℓ, rfl⟩))

/-- Near a point of `W` or off `Q`, the patched family is `χ`. -/
private theorem eventuallyEq_of_mem_or_notMem (hWo : IsOpen W)
    (hψ₀ : ∀ x ∈ Icc ℓ₀ ℓ₁ ×ˢ Icc r₁ r₂, ψ x.1 x.2 = ψ₀ x.1 x.2)
    (hχ : ∀ x ∉ Icc ℓ₀ ℓ₁ ×ˢ Icc r₁ r₂, ψ x.1 x.2 = χ x.1 x.2)
    (hW : ∀ x ∈ Icc ℓ₀ ℓ₁ ×ˢ Icc r₁ r₂ ∩ W, ψ₀ x.1 x.2 = χ x.1 x.2) {x : ℝ × ℝ}
    (hx : x ∉ Icc ℓ₀ ℓ₁ ×ˢ Icc r₁ r₂ ∨ x ∈ W) :
    Function.uncurry ψ =ᶠ[𝓝 x] Function.uncurry χ := by
  have hO : IsOpen ((Icc ℓ₀ ℓ₁ ×ˢ Icc r₁ r₂)ᶜ ∪ W) :=
    (isClosed_Icc.prod isClosed_Icc).isOpen_compl.union hWo
  filter_upwards [hO.mem_nhds hx] with y hy
  by_cases hyQ : y ∈ Icc ℓ₀ ℓ₁ ×ˢ Icc r₁ r₂
  · exact (hψ₀ y hyQ).trans (hW y ⟨hyQ, hy.resolve_left (notMem_compl_iff.2 hyQ)⟩)
  · exact hχ y hyQ

variable (hWo : IsOpen W) (hEW : {ℓ₀, ℓ₁} ×ˢ Icc r₁ r₂ ∪ Icc ℓ₀ ℓ₁ ×ˢ {r₂} ⊆ W)
  (hψ₀ : ∀ x ∈ Icc ℓ₀ ℓ₁ ×ˢ Icc r₁ r₂, ψ x.1 x.2 = ψ₀ x.1 x.2)
  (hχ : ∀ x ∉ Icc ℓ₀ ℓ₁ ×ˢ Icc r₁ r₂, ψ x.1 x.2 = χ x.1 x.2)
  (hW : ∀ x ∈ Icc ℓ₀ ℓ₁ ×ˢ Icc r₁ r₂ ∩ W, ψ₀ x.1 x.2 = χ x.1 x.2)
include hWo hEW hψ₀ hχ hW

/-- Let `ψ` be `ψ₀` on `Q = [ℓ₀, ℓ₁] × [r₁, r₂]` and `χ` off `Q`, where `ψ₀ = χ` on `Q ∩ W` for
an open `W` that contains the vertical edges and the top edge of `Q`. If `ψ₀` is smooth in
`(ℓ, r)` on `Q`, and `χ` is smooth at the points of `s × [r₁, ∞)` off `Q` or in `W`, then `ψ` is
smooth on `s × [r₁, ∞)`. -/
theorem contDiffOn_uncurry_of_eqOn_rectangle
    (hs₀ : ContDiffOn ℝ ∞ (Function.uncurry ψ₀) (Icc ℓ₀ ℓ₁ ×ˢ Icc r₁ r₂))
    (hs : ∀ x ∈ s ×ˢ Ici r₁, x ∉ Icc ℓ₀ ℓ₁ ×ˢ Icc r₁ r₂ ∨ x ∈ W →
      ContDiffAt ℝ ∞ (Function.uncurry χ) x) :
    ContDiffOn ℝ ∞ (Function.uncurry ψ) (s ×ˢ Ici r₁) := by
  intro x hx
  by_cases hxQW : x ∉ Icc ℓ₀ ℓ₁ ×ˢ Icc r₁ r₂ ∨ x ∈ W
  · exact ((hs x hx hxQW).congr_of_eventuallyEq
      (eventuallyEq_of_mem_or_notMem hWo hψ₀ hχ hW hxQW)).contDiffWithinAt
  simp only [not_or, not_not] at hxQW
  have hxO := mem_Ioo_prod_Iio_of_notMem hEW x hxQW.1 hxQW.2
  refine (contDiffWithinAt_inter ((isOpen_Ioo.prod isOpen_Iio).mem_nhds hxO)).1 ?_
  have hDO : s ×ˢ Ici r₁ ∩ Ioo ℓ₀ ℓ₁ ×ˢ Iio r₂ ⊆ Icc ℓ₀ ℓ₁ ×ˢ Icc r₁ r₂ :=
    fun y hy ↦ ⟨Ioo_subset_Icc_self hy.2.1, hy.1.2, hy.2.2.out.le⟩
  exact ((hs₀ x hxQW.1).mono hDO).congr (fun y hy ↦ hψ₀ y (hDO hy)) (hψ₀ x hxQW.1)

/-- Let `ψ` be `ψ₀` on `Q = [ℓ₀, ℓ₁] × [r₁, r₂]` and `χ` off `Q`, where `ψ₀ = χ` on `Q ∩ W` for
an open `W` that contains the vertical edges and the top edge of `Q`. If `∂ψ₀/∂ℓ > 0` on `Q`,
and `∂χ/∂ℓ > 0` at the points of `s × [r₁, ∞)` off `Q` or in `W`, then `∂ψ/∂ℓ > 0` on
`s × [r₁, ∞)`. -/
theorem deriv_pos_of_eqOn_rectangle
    (hm₀ : ∀ x ∈ Icc ℓ₀ ℓ₁ ×ˢ Icc r₁ r₂, 0 < deriv (fun ℓ ↦ ψ₀ ℓ x.2) x.1)
    (hm : ∀ x ∈ s ×ˢ Ici r₁, x ∉ Icc ℓ₀ ℓ₁ ×ˢ Icc r₁ r₂ ∨ x ∈ W →
      0 < deriv (fun ℓ ↦ χ ℓ x.2) x.1) :
    ∀ x ∈ s ×ˢ Ici r₁, 0 < deriv (fun ℓ ↦ ψ ℓ x.2) x.1 := by
  intro x hx
  by_cases hxQW : x ∉ Icc ℓ₀ ℓ₁ ×ˢ Icc r₁ r₂ ∨ x ∈ W
  · rw [(eventuallyEq_of_mem_or_notMem hWo hψ₀ hχ hW hxQW).uncurry_right.deriv_eq]
    exact hm x hx hxQW
  simp only [not_or, not_not] at hxQW
  have hxO := mem_Ioo_prod_Iio_of_notMem hEW x hxQW.1 hxQW.2
  have hev : (fun ℓ ↦ ψ ℓ x.2) =ᶠ[𝓝 x.1] fun ℓ ↦ ψ₀ ℓ x.2 := by
    filter_upwards [isOpen_Ioo.mem_nhds hxO.1] with ℓ hℓ
    exact hψ₀ (ℓ, x.2) ⟨Ioo_subset_Icc_self hℓ, hxQW.1.2⟩
  rw [hev.deriv_eq]
  exact hm₀ x hxQW.1

/-- Let `ψ` be `ψ₀` on `Q = [ℓ₀, ℓ₁] × [r₁, r₂]` and `χ` off `Q`, where `ψ₀ = χ` on `Q ∩ W` for
an open `W` that contains the vertical edges and the top edge of `Q`. If the members of `ψ₀`
are `i`-convex shapes on `Q`, and those of `χ` are so at the points of `s × (r₁, ∞)` off `Q` or
in `W`, then the members of `ψ` are `i`-convex shapes on `s × (r₁, ∞)`. -/
theorem isConvexShapeAt_of_eqOn_rectangle
    (hc₀ : ∀ x ∈ Icc ℓ₀ ℓ₁ ×ˢ Icc r₁ r₂, IsConvexShapeAt (ψ₀ x.1) x.2)
    (hc : ∀ x ∈ s ×ˢ Ioi r₁, x ∉ Icc ℓ₀ ℓ₁ ×ˢ Icc r₁ r₂ ∨ x ∈ W →
      IsConvexShapeAt (χ x.1) x.2) :
    ∀ x ∈ s ×ˢ Ioi r₁, IsConvexShapeAt (ψ x.1) x.2 := by
  intro x hx
  by_cases hxQW : x ∉ Icc ℓ₀ ℓ₁ ×ˢ Icc r₁ r₂ ∨ x ∈ W
  · exact (hc x hx hxQW).congr_of_eventuallyEq
      (eventuallyEq_of_mem_or_notMem hWo hψ₀ hχ hW hxQW).uncurry_left
  simp only [not_or, not_not] at hxQW
  have hxO := mem_Ioo_prod_Iio_of_notMem hEW x hxQW.1 hxQW.2
  refine (hc₀ x hxQW.1).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ⟨hx.2.out, hxO.2.out⟩] with r hr
  exact hψ₀ (x.1, r) ⟨hxQW.1.1, Ioo_subset_Icc_self hr⟩

end SymplecticGeometry

end
