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

A map from a normed space that is differentiable at a point stays differentiable there when read
in an extended chart whose source contains its value
(`MDifferentiableAt.differentiableAt_extChartAt_comp`); this is the counterpart for
differentiability of Tau Ceti's `ContMDiffAt.contDiffAt_extChartAt_comp`. In the other
direction, a function on the manifold that is differentiable on a set `Ω` is differentiable in
the extension of any chart of the maximal atlas, on the part of its target that the inverse
sends into `Ω` (`MDifferentiableOn.differentiableOn_comp_extend_symm`). Two cases follow: the
extended chart at a point (`MDifferentiableOn.differentiableOn_comp_extChartAt_symm`) and, when
the model is the vector space itself, the inverse of the chart
(`MDifferentiableOn.differentiableOn_comp_symm_of_mem_maximalAtlas`).

For a partial homeomorphism `e` that is differentiable with differentiable inverse, Mathlib's
`OpenPartialHomeomorph.MDifferentiable.mfderiv` packages its derivative at a point `x` of its
source as a continuous linear equivalence. This file states what that equivalence and its inverse
are as maps: the derivative of `e` at `x`, and the derivative of `e.symm` at `e x`. From this it
describes how the derivative of `e.symm` acts on subspaces. That proof adapts the one of Tau
Ceti's `PartialDiffeomorph.map_mfderiv_eq_comap_mfderivWithin_symm`
(`TauCeti.Geometry.Manifold.Distribution.Diffeomorph`) from `C^n` partial diffeomorphisms to
partial homeomorphisms that are only differentiable with differentiable inverse.

## Main results

* `mdifferentiableAt_extChartAt_symm`: on a manifold whose model has no boundary, the inverse of an
  extended chart is differentiable at each point of the chart target.
* `MDifferentiableAt.differentiableAt_extChartAt_comp`: a map from a normed space that is
  differentiable at a point is differentiable there when read in an extended chart whose source
  contains its value.
* `MDifferentiableOn.differentiableOn_comp_extend_symm`: a function differentiable on `Ω` is
  differentiable in the extension of a chart of the maximal atlas, on the part of its target sent
  into `Ω`.
* `MDifferentiableOn.differentiableOn_comp_extChartAt_symm`: a function differentiable on `Ω` is
  differentiable in the extended chart at `p` on the part of the target sent into `Ω`.
* `MDifferentiableOn.differentiableOn_comp_symm_of_mem_maximalAtlas`: the same through the inverse
  of a chart of the maximal atlas, for a manifold modelled on a normed space.
* `OpenPartialHomeomorph.MDifferentiable.coe_mfderiv`: the equivalence is the derivative of `e`.
* `OpenPartialHomeomorph.MDifferentiable.coe_mfderiv_symm`: its inverse is the derivative of
  `e.symm`.
* `OpenPartialHomeomorph.MDifferentiable.map_mfderiv_symm_eq_comap_mfderiv`: the derivative of
  `e.symm` carries a subspace onto the preimage of that subspace under the derivative of `e`.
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

/-- A map from a normed space into a manifold which is differentiable at `z` is differentiable at
`z` when read in any extended chart whose source contains its value at `z`. -/
theorem MDifferentiableAt.differentiableAt_extChartAt_comp {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : F → M} {z : F} {y : M}
    (hf : MDifferentiableAt 𝓘(𝕜, F) I f z) (hz : f z ∈ (extChartAt I y).source) :
    DifferentiableAt 𝕜 (extChartAt I y ∘ f) z :=
  mdifferentiableAt_iff_differentiableAt.1
    ((mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I])).comp z hf)

/-- A function differentiable on `Ω` is differentiable, read through the inverse of the extension
`e.extend I` of a chart `e` of the maximal atlas, on the part of the target of `e.extend I` that
this inverse sends into `Ω`. -/
theorem MDifferentiableOn.differentiableOn_comp_extend_symm {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : M → F} {Ω : Set M}
    (hf : MDifferentiableOn I 𝓘(𝕜, F) f Ω) {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I 1 M) :
    DifferentiableOn 𝕜 (f ∘ (e.extend I).symm)
      ((e.extend I).target ∩ (e.extend I).symm ⁻¹' Ω) :=
  mdifferentiableOn_iff_differentiableOn.1 <|
    hf.comp ((mdifferentiableOn_extend_symm he).mono Set.inter_subset_left) fun _ hz ↦ hz.2

/-- A function differentiable on `Ω` is differentiable, read in the extended chart at `p`, on the
part of the chart target that the inverse chart sends into `Ω`. -/
theorem MDifferentiableOn.differentiableOn_comp_extChartAt_symm {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : M → F} {Ω : Set M}
    (hf : MDifferentiableOn I 𝓘(𝕜, F) f Ω) (p : M) :
    DifferentiableOn 𝕜 (f ∘ (extChartAt I p).symm)
      ((extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' Ω) :=
  hf.differentiableOn_comp_extend_symm (IsManifold.chart_mem_maximalAtlas p)

/-- On a manifold modelled on a normed space `E`, a function differentiable on `Ω` is
differentiable, read through the inverse of a chart `e` of the maximal atlas, on the part of the
target of `e` that `e.symm` sends into `Ω`. -/
theorem MDifferentiableOn.differentiableOn_comp_symm_of_mem_maximalAtlas {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(𝕜, E) 1 M] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : M → F} {Ω : Set M}
    (hf : MDifferentiableOn 𝓘(𝕜, E) 𝓘(𝕜, F) f Ω) {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 M) :
    DifferentiableOn 𝕜 (f ∘ e.symm) (e.target ∩ e.symm ⁻¹' Ω) := by
  simpa using hf.differentiableOn_comp_extend_symm he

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

include he in
/-- If `e` is differentiable with differentiable inverse and `z` lies in its target, the
derivative of `e.symm` at `z` carries a subspace `V` onto the preimage of `V` under the derivative
of `e` at `e.symm z`: the two derivatives are inverse to each other. -/
theorem map_mfderiv_symm_eq_comap_mfderiv {z : M'} (hz : z ∈ e.target) (V : Submodule 𝕜 E') :
    V.map ((mfderiv I' I e.symm z).toLinearMap : E' →ₗ[𝕜] E) =
      V.comap ((mfderiv I I' e (e.symm z)).toLinearMap : E →ₗ[𝕜] E') := by
  have hx := e.map_target hz
  have h₁ := (he.mfderiv hx).apply_symm_apply
  have h₂ := (he.mfderiv hx).symm_apply_apply
  rw [he.coe_mfderiv, he.coe_mfderiv_symm, e.right_inv hz] at h₁ h₂
  refine le_antisymm ?_ fun w hw ↦ ⟨mfderiv I I' e (e.symm z) w, hw, h₂ w⟩
  rintro _ ⟨v, hv, rfl⟩
  exact Submodule.mem_comap.2 ((h₁ v).symm ▸ hv)

end OpenPartialHomeomorph.MDifferentiable

end
