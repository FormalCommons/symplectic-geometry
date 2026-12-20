/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# The derivative of charts and of differentiable partial homeomorphisms

When the model has no boundary, the inverse of an extended chart is differentiable, as a map
from the model vector space, at each point of the chart target. Mathlib states this within the
range of the model and on the whole target; `mdifferentiableAt_extChartAt_symm` is the pointwise
form.

For a partial homeomorphism `e` that is differentiable with differentiable inverse, Mathlib's
`OpenPartialHomeomorph.MDifferentiable.mfderiv` packages its derivative at a point `x` of its
source as a continuous linear equivalence. This file states what that equivalence and its inverse
are as maps: the derivative of `e` at `x`, and the derivative of `e.symm` at `e x`. For a chart
of the maximal `C¹` atlas, this describes how the differential of its inverse acts on subspaces;
the proof adapts that of Tau Ceti's `PartialDiffeomorph.map_mfderiv_eq_comap_mfderivWithin_symm`
(`TauCeti.Geometry.Manifold.Distribution.Diffeomorph`) from partial diffeomorphisms to charts.

## Main results

* `mdifferentiableAt_extChartAt_symm`: on a manifold whose model has no boundary, the inverse of an
  extended chart is differentiable at each point of the chart target.
* `OpenPartialHomeomorph.MDifferentiable.coe_mfderiv`: the equivalence is the derivative of `e`.
* `OpenPartialHomeomorph.MDifferentiable.coe_mfderiv_symm`: its inverse is the derivative of
  `e.symm`.
* `OpenPartialHomeomorph.map_mfderiv_symm_eq_comap_mfderiv`: for a chart of the maximal `C¹` atlas,
  the differential of its inverse carries a subspace onto the preimage of that subspace under the
  differential of the chart.
-/

public section

open scoped Manifold

/-- On a manifold whose model has no boundary, the inverse of the extended chart at `x` is
differentiable at each point of the chart target. -/
theorem mdifferentiableAt_extChartAt_symm {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {x : M} {y : E} (hy : y ∈ (extChartAt I x).target) :
    MDifferentiableAt 𝓘(𝕜, E) I (extChartAt I x).symm y :=
  (mdifferentiableOn_extChartAt_symm y hy).mdifferentiableAt (extChartAt_target_mem_nhds' hy)

namespace OpenPartialHomeomorph.MDifferentiable

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {e : OpenPartialHomeomorph M M'} (he : e.MDifferentiable I I') {x : M} (hx : x ∈ e.source)

/-- The continuous linear equivalence `he.mfderiv hx` is the derivative of `e` at `x`. -/
@[simp]
theorem coe_mfderiv : ⇑(he.mfderiv hx) = mfderiv I I' e x := (rfl)

/-- The inverse of the continuous linear equivalence `he.mfderiv hx` is the derivative of
`e.symm` at `e x`. -/
@[simp]
theorem coe_mfderiv_symm : ⇑(he.mfderiv hx).symm = mfderiv I' I e.symm (e x) := (rfl)

end OpenPartialHomeomorph.MDifferentiable

namespace OpenPartialHomeomorph

/-- For a chart `e` of the maximal `C¹` atlas and a point `z` of its target, the differential of
`e.symm` at `z` carries a subspace `V` of the model space onto the preimage of `V` under the
differential of `e` at `e.symm z`: the two differentials are inverse to each other. -/
theorem map_mfderiv_symm_eq_comap_mfderiv {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I 1 M) {z : H}
    (hz : z ∈ e.target) (V : Submodule 𝕜 E) :
    V.map ((mfderiv I I e.symm z).toLinearMap : E →ₗ[𝕜] E) =
      V.comap ((mfderiv I I e (e.symm z)).toLinearMap : E →ₗ[𝕜] E) := by
  have hd : e.MDifferentiable I I :=
    ⟨fun _ hx ↦ (mdifferentiableAt_of_mem_maximalAtlas he hx).mdifferentiableWithinAt,
      fun _ hy ↦ (mdifferentiableAt_symm_of_mem_maximalAtlas he hy).mdifferentiableWithinAt⟩
  have hx := e.map_target hz
  have h₁ := (hd.mfderiv hx).apply_symm_apply
  have h₂ := (hd.mfderiv hx).symm_apply_apply
  rw [hd.coe_mfderiv, hd.coe_mfderiv_symm, e.right_inv hz] at h₁ h₂
  refine le_antisymm ?_ fun w hw ↦ ⟨mfderiv I I e (e.symm z) w, hw, h₂ w⟩
  rintro _ ⟨v, hv, rfl⟩
  exact Submodule.mem_comap.2 ((h₁ v).symm ▸ hv)

end OpenPartialHomeomorph

end
