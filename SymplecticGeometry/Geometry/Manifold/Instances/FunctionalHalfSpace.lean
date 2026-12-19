/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Algebra.Module.LinearMap.DivisionRing

/-!
# The half-space cut out by a continuous linear functional as a model with corners

For a real normed space `E` and a nonzero continuous linear functional `f : StrongDual ℝ E`,
the closed half-space `{x : E | 0 ≤ f x}` is a model with corners on `E`,
`ContinuousLinearMap.halfSpaceModelWithCorners f hf`. Its map is the inclusion `Subtype.val`;
its inverse moves a point `x` with `f x < 0` along a fixed vector `v` with `f v = 1` until it
meets the hyperplane `f = 0`, and is the identity on the half-space.

The range of the model is the half-space, the interior of the range is the open half-space
`{x | 0 < f x}` and its frontier the hyperplane `{x | f x = 0}`. So a point of a space charted
on the half-space is an interior point exactly when its chart sends it to a point where `f` is
positive (`ContinuousLinearMap.isInteriorPoint_halfSpaceModelWithCorners_iff`).

The construction follows Tau Ceti's `TauCeti.modelWithCornersHalfSpace`, the half-space of
`E × ℝ` cut out by the last coordinate, which is the case `f = ContinuousLinearMap.snd`; the
lemmas on its range, the interior and the frontier of the range adapt
`TauCeti.range_modelWithCornersHalfSpace`, `TauCeti.interior_range_modelWithCornersHalfSpace`
and `TauCeti.frontier_range_modelWithCornersHalfSpace`.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], Chapter 1
-/

public section

open Set

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : StrongDual ℝ E)

/-- The closed half-space `{x : E | 0 ≤ f x}` cut out by a nonzero continuous linear
functional `f`, as a model with corners on `E`. Its map is the inclusion of the half-space. -/
noncomputable def halfSpaceModelWithCorners (hf : f ≠ 0) :
    ModelWithCorners ℝ E {x : E | 0 ≤ f x} := by
  have hs : ∃ v, f v = 1 := LinearMap.surjective_iff_ne_zero.mpr
    (fun h => hf (coe_injective (by simpa using h))) 1
  let v := hs.choose
  have hv : f v = 1 := hs.choose_spec
  have hr : ∀ x : E, 0 ≤ f (x + max 0 (-f x) • v) := fun x => by
    simp only [map_add, map_smul, hv, smul_eq_mul, mul_one]
    linarith [le_max_right 0 (-f x)]
  let φ : PartialEquiv {x : E | 0 ≤ f x} E := {
    toFun := Subtype.val
    invFun := fun x => ⟨x + max 0 (-f x) • v, hr x⟩
    source := univ
    target := {x | 0 ≤ f x}
    map_source' := fun x _ => x.property
    map_target' := fun _ _ => mem_univ _
    left_inv' := fun x _ => Subtype.ext <| by
      have hx : 0 ≤ f x := x.property
      simp [max_eq_left (neg_nonpos.mpr hx)]
    right_inv' := fun x (hx : 0 ≤ f x) => by
      simp [max_eq_left (neg_nonpos.mpr hx)] }
  apply ModelWithCorners.ofConvexRange φ rfl (convex_halfSpace_ge f.isLinear 0)
    continuous_subtypeVal
    ((continuous_id.add
      ((continuous_const.max f.continuous.neg).smul continuous_const)).subtype_mk _)
  exact ⟨v, mem_interior_iff_mem_nhds.mpr <| Filter.mem_of_superset
    ((isOpen_lt continuous_const f.continuous).mem_nhds (by simp [hv])) fun _ h => le_of_lt h⟩

variable (hf : f ≠ 0)

/-- The half-space model is the inclusion of the half-space. -/
@[simp] theorem coe_halfSpaceModelWithCorners :
    ⇑(f.halfSpaceModelWithCorners hf) = Subtype.val := (rfl)

/-- On the half-space, the inverse of the half-space model is the identity. -/
theorem halfSpaceModelWithCorners_symm_apply {x : E} (hx : 0 ≤ f x) :
    (f.halfSpaceModelWithCorners hf).symm x = ⟨x, hx⟩ := by
  rw [← (f.halfSpaceModelWithCorners hf).left_inv ⟨x, hx⟩, coe_halfSpaceModelWithCorners]

/-- The range of the half-space model is the half-space. -/
theorem range_halfSpaceModelWithCorners :
    range (f.halfSpaceModelWithCorners hf) = {x : E | 0 ≤ f x} := by
  rw [coe_halfSpaceModelWithCorners, Subtype.range_val]

/-- The interior of the range of the half-space model is the open half-space. -/
theorem interior_range_halfSpaceModelWithCorners :
    interior (range (f.halfSpaceModelWithCorners hf)) = {x : E | 0 < f x} := by
  have h : {x : E | 0 ≤ f x} = f ⁻¹' Ici 0 := by ext; simp
  rw [range_halfSpaceModelWithCorners, h,
    ← (f.isOpenMap_of_ne_zero hf).preimage_interior_eq_interior_preimage f.continuous]
  ext; simp

/-- The frontier of the range of the half-space model is the hyperplane `{x | f x = 0}`. -/
theorem frontier_range_halfSpaceModelWithCorners :
    frontier (range (f.halfSpaceModelWithCorners hf)) = {x : E | f x = 0} := by
  have h : {x : E | 0 ≤ f x} = f ⁻¹' Ici 0 := by ext; simp
  rw [range_halfSpaceModelWithCorners, h,
    ← (f.isOpenMap_of_ne_zero hf).preimage_frontier_eq_frontier_preimage f.continuous]
  ext; simp

variable {M : Type*} [TopologicalSpace M] [ChartedSpace {x : E | 0 ≤ f x} M]

/-- A point of a space charted on the half-space `{x | 0 ≤ f x}` is an interior point exactly
when `f` is positive at its image under its chart. -/
theorem isInteriorPoint_halfSpaceModelWithCorners_iff {x : M} :
    (f.halfSpaceModelWithCorners hf).IsInteriorPoint x ↔
      0 < f (chartAt {x : E | 0 ≤ f x} x x) := by
  rw [ModelWithCorners.IsInteriorPoint, interior_range_halfSpaceModelWithCorners, extChartAt_coe]
  simp

/-- A point of a space charted on the half-space `{x | 0 ≤ f x}` lies in its interior exactly
when `f` is positive at its image under its chart. -/
theorem mem_interior_halfSpaceModelWithCorners_iff {x : M} :
    x ∈ (f.halfSpaceModelWithCorners hf).interior M ↔ 0 < f (chartAt {x : E | 0 ≤ f x} x x) :=
  f.isInteriorPoint_halfSpaceModelWithCorners_iff hf

/-- A point of a space charted on the half-space `{x | 0 ≤ f x}` is a boundary point exactly
when `f` vanishes at its image under its chart. -/
theorem isBoundaryPoint_halfSpaceModelWithCorners_iff {x : M} :
    (f.halfSpaceModelWithCorners hf).IsBoundaryPoint x ↔
      f (chartAt {x : E | 0 ≤ f x} x x) = 0 := by
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_halfSpaceModelWithCorners,
    extChartAt_coe]
  simp

/-- A point of a space charted on the half-space `{x | 0 ≤ f x}` lies in its boundary exactly
when `f` vanishes at its image under its chart. -/
theorem mem_boundary_halfSpaceModelWithCorners_iff {x : M} :
    x ∈ (f.halfSpaceModelWithCorners hf).boundary M ↔ f (chartAt {x : E | 0 ≤ f x} x x) = 0 :=
  f.isBoundaryPoint_halfSpaceModelWithCorners_iff hf

end ContinuousLinearMap

end
