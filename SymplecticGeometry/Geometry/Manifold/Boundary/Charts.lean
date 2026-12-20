/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Orientation
public import TauCeti.Geometry.Manifold.Boundary.TangentSpace
public import TauCeti.Geometry.Manifold.VectorField.Transverse

/-!
# Boundary points in the extended charts of the half-space model

For a manifold `W` modelled on the half-space `𝓡∂ (n + 1)`, the extended chart at any point
reads a point of its target as a boundary point of `W` exactly when its zeroth coordinate
vanishes. This complements Tau Ceti's `TauCeti.ModelWithCorners.mem_boundary_euclideanHalfSpace_iff`
(in `TauCeti/Geometry/Manifold/Boundary/Charts.lean`), stated there for points of a chart source.

## Main results

* `TauCeti.extChartAt_target_subset_halfSpace`: the target of an extended chart lies in the closed
  half-space where the zeroth coordinate is nonnegative.
* `TauCeti.extChartAt_symm_mem_boundary_iff`: a point of the target is read as a boundary point
  exactly when its zeroth coordinate vanishes.
* `TauCeti.extChartAt_symm_mem_interior`: a point of the target with positive zeroth coordinate is
  read as an interior point.
* `TauCeti.extChartAt_self_apply_zero`: the extended chart at a boundary point sends it to the
  hyperplane where the zeroth coordinate vanishes.
* `TauCeti.extChartAt_self_apply_pos`: the extended chart at an interior point sends it to the
  open half-space, where the zeroth coordinate is positive.
* `TauCeti.tangentCoordChange_mem_boundaryTangentSpace`: the tangent coordinate change from the
  chart at a boundary point `p` to the chart at a boundary point `q` of its source sends
  `T_p∂W` into `T_q∂W`.
* `TauCeti.EuclideanHalfSpace.mem_interior_opens_iff`: a point of an open subset of the
  half-space is an interior point of it exactly when its zeroth coordinate is positive.
* `TauCeti.IsOutwardPointingField.isTransverseAlong_subtypeVal`: an outward field is transverse to
  the boundary.

The file also makes Tau Ceti's `TauCeti.isManifold_boundary`, that the boundary of a `C^k`
manifold modelled on `𝓡∂ (n + 1)` is a `C^k` manifold modelled on `𝓡 n`, a global instance.
-/

public section

open Set Function
open scoped Manifold ContDiff

namespace TauCeti

variable {n : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]

/-- The target of an extended chart of a manifold modelled on the half-space `𝓡∂ d` lies in the
closed half-space `{y | 0 ≤ y 0}`, the range of `𝓡∂ d`. -/
theorem extChartAt_target_subset_halfSpace {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace d) M] (x : M) :
    (extChartAt (𝓡∂ d) x).target ⊆ {y | 0 ≤ y 0} := by
  rw [← range_modelWithCornersEuclideanHalfSpace]
  exact extChartAt_target_subset_range x

/-- The extended chart of a manifold modelled on the half-space reads a point of its target as a
boundary point exactly when its zeroth coordinate vanishes. -/
theorem extChartAt_symm_mem_boundary_iff {q : W} {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : z ∈ (extChartAt (𝓡∂ (n + 1)) q).target) :
    (extChartAt (𝓡∂ (n + 1)) q).symm z ∈ (𝓡∂ (n + 1)).boundary W ↔ z 0 = 0 := by
  have hs := (extChartAt (𝓡∂ (n + 1)) q).map_target hz
  rw [extChartAt_source] at hs
  rw [ModelWithCorners.mem_boundary_euclideanHalfSpace_iff hs]
  have h := (extChartAt (𝓡∂ (n + 1)) q).right_inv hz
  rw [extChartAt_coe, comp_apply, modelWithCornersEuclideanHalfSpace_apply] at h
  rw [h]

/-- The tangent coordinate change from the chart at a boundary point `p` to the chart at a boundary
point `q` in its source, taken at `q`, sends vectors tangent to the boundary at `p` to vectors
tangent to the boundary at `q`. -/
theorem tangentCoordChange_mem_boundaryTangentSpace [IsManifold (𝓡∂ (n + 1)) 1 W]
    {p q : (𝓡∂ (n + 1)).boundary W} (hq : (q : W) ∈ (extChartAt (𝓡∂ (n + 1)) (p : W)).source)
    {v : TangentSpace (𝓡∂ (n + 1)) (p : W)} (hv : v ∈ boundaryTangentSpace p) :
    tangentCoordChange (𝓡∂ (n + 1)) (p : W) q q v ∈ boundaryTangentSpace q := by
  have hv0 := (mem_boundaryTangentSpace_iff_tangentCoordChange (mem_extChartAt_source _) v).1 hv
  have h₁ : tangentCoordChange (𝓡∂ (n + 1)) (p : W) p p v = v :=
    tangentCoordChange_self (mem_extChartAt_source _)
  have h₂ : tangentCoordChange (𝓡∂ (n + 1)) (q : W) p q
      (tangentCoordChange (𝓡∂ (n + 1)) (p : W) q q v) = v :=
    (tangentCoordChange_comp ⟨⟨hq, mem_extChartAt_source _⟩, hq⟩).trans
      (tangentCoordChange_self hq)
  refine (mem_boundaryTangentSpace_iff_tangentCoordChange hq _).2 ?_
  rw [h₂]
  rwa [h₁] at hv0

/-- A point of the target of an extended chart whose zeroth coordinate is positive is read by the
inverse chart as an interior point. -/
theorem extChartAt_symm_mem_interior {q : W} {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : z ∈ (extChartAt (𝓡∂ (n + 1)) q).target) (hz0 : 0 < z 0) :
    (extChartAt (𝓡∂ (n + 1)) q).symm z ∈ (𝓡∂ (n + 1)).interior W := by
  rw [← ModelWithCorners.compl_boundary, mem_compl_iff, extChartAt_symm_mem_boundary_iff hz]
  exact hz0.ne'

/-- The extended chart at a boundary point sends it to the boundary hyperplane. -/
theorem extChartAt_self_apply_zero {q : W} (hq : q ∈ (𝓡∂ (n + 1)).boundary W) :
    extChartAt (𝓡∂ (n + 1)) q q 0 = 0 := by
  have h := (extChartAt_symm_mem_boundary_iff (W := W) (n := n)
    (mem_extChartAt_target (I := 𝓡∂ (n + 1)) q)).1
  rw [extChartAt_to_inv] at h
  exact h hq

/-- The extended chart at an interior point sends it to the open half-space, where the zeroth
coordinate is positive. -/
theorem extChartAt_self_apply_pos {q : W} (hq : q ∈ (𝓡∂ (n + 1)).interior W) :
    0 < extChartAt (𝓡∂ (n + 1)) q q 0 :=
  (ModelWithCorners.isInteriorPoint_euclideanHalfSpace_iff (mem_chart_source _ q)).1 hq

/-- A point of an open subset `U` of the half-space is an interior point of `U` exactly when its
zeroth coordinate is positive. -/
theorem EuclideanHalfSpace.mem_interior_opens_iff {d : ℕ} [NeZero d]
    {U : TopologicalSpace.Opens (EuclideanHalfSpace d)} {x : U} :
    x ∈ (𝓡∂ d).interior U ↔ 0 < (x : EuclideanHalfSpace d).val 0 := by
  rw [ModelWithCorners.interior_open, mem_preimage]
  -- The half-space is a manifold over itself with the identity as a chart.
  exact ModelWithCorners.isInteriorPoint_euclideanHalfSpace_iff
    (e := OpenPartialHomeomorph.refl _) (mem_univ _)

/-- An outward field is transverse to the boundary. -/
theorem IsOutwardPointingField.isTransverseAlong_subtypeVal [IsManifold (𝓡∂ (n + 1)) ∞ W]
    {Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x} (hY : IsOutwardPointingField Y) :
    IsTransverseAlong (𝓡 n) Y (Subtype.val : (𝓡∂ (n + 1)).boundary W → W) :=
  isTransverseAlong_iff.2 fun x ↦ by
    simpa only [boundaryTangentSpace_def] using
      (hY.isOutwardPointing x.property).notMem_boundaryTangentSpace

/- Tau Ceti's `isManifold_boundary`, that the boundary of a `C^k` manifold modelled on the
half-space `𝓡∂ (n + 1)` is a `C^k` manifold modelled on `𝓡 n`, made a global instance. -/
attribute [instance] isManifold_boundary

end TauCeti

end
