/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Instances.FunctionalHalfSpace
public import SymplecticGeometry.Geometry.Manifold.LocallyFlat.NormalProduct
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.ProjKerAlong
import TauCeti.Topology.OpenPartialHomeomorph.Constructions

/-!
# Normal slice charts restricted to the boundary of a half-space manifold

Let `T` be charted on the half-space `{x | 0 ≤ f x}` of a nonzero functional `f` on a
finite-dimensional real normed space `E`, with the model `I = f.halfSpaceModelWithCorners hf`, and
let `e : T → F × {x | 0 ≤ f' x}` be a normal slice chart
(`SymplecticGeometry.IsNormalSliceChart`) of a slice `C ⊆ T` with normal coordinate `ν : T → F`,
for `I` and the half-space model `I' = f'.halfSpaceModelWithCorners hf'` of a nonzero functional
`f'` on `E'`. On the source of `e`, a point lies in the manifold boundary `∂T` exactly when `f'`
vanishes at its second coordinate
(`SymplecticGeometry.IsNormalSliceChart.mem_boundary_iff_apply_snd_eq_zero`). So `e` restricts to
an open partial homeomorphism

`SymplecticGeometry.IsNormalSliceChart.boundaryChart : ∂T → F × ker f'`,

with source the points of `∂T` in the source of `e`, sending `y` to `((e y).1, (e y).2)`
(`SymplecticGeometry.IsNormalSliceChart.coe_boundaryChart_apply_snd`). It is built by Tau Ceti's
`OpenPartialHomeomorph.subtypeCoord`, with the inclusion `ContinuousLinearMap.kerToHalfSpace` of
`ker f'` into `{x | 0 ≤ f' x}` as the parametrization of the slice, and the projection
`ContinuousLinearMap.projKerAlong` onto `ker f'` as the retraction onto the slice `F × ker f'` of
`F × {x | 0 ≤ f' x}`. The construction follows Tau Ceti's `OpenPartialHomeomorph.hyperplaneChart`
and the library's `OpenPartialHomeomorph.halfBallKerChart`, which restrict a chart with values in
a half-space in the same way to the points that it sends to the bounding hyperplane.

With `∂T` charted on `ker f` (`ContinuousLinearMap.halfSpaceBoundaryChartedSpace`), the restricted
chart is a normal slice chart of the slice `S = {x : ∂T | ↑x ∈ C}` of `∂T` for the restriction of
`ν` to `∂T`, with the boundaryless models `𝓘(ℝ, ker f)` and `𝓘(ℝ, ker f')`
(`SymplecticGeometry.IsNormalSliceChart.isNormalSliceChart_boundaryChart`).

Its product chart up to the boundary,
`SymplecticGeometry.IsNormalSliceChart.productChartWithBoundary`, from `F × S` to `∂T`, is the
product chart up to the boundary of `e`, from `F × C` to `T`, read through the inclusions: when
`ν` is a normal coordinate of `C` and `C` carries the charts
`SymplecticGeometry.IsNormalCoordinate.chartedSpace`, a pair `(u, s)` lies in the source of the
first exactly when `(u, φ s)` lies in the source of the second, for
`φ = SymplecticGeometry.IsNormalCoordinate.boundarySliceHomeomorph : S ≃ₜ ∂C` followed by the
inclusion `∂C → C`
(`SymplecticGeometry.IsNormalSliceChart.mem_productChartWithBoundary_boundaryChart_source_iff`),
and then both send it to the same point of `T`
(`SymplecticGeometry.IsNormalSliceChart.coe_productChartWithBoundary_boundaryChart_apply`).
For a point `x` of `S` in the source of `e`, the product chart up to the boundary of `e` sends
`(0, φ x)` to `x`
(`productChartWithBoundary_apply_zero_boundarySliceHomeomorph`), so that `x` lies over its image
of `D ×ˢ K` when `0 ∈ D` and `φ x ∈ K`
(`coe_notMem_compl_preimage_image_productChartWithBoundary_union_empty`); both are in the
namespace `SymplecticGeometry.IsNormalSliceChart`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition A.6.2
  (the orientation sheaf of a manifold and its boundary map) and Section 4.1 (implicit atlases
  with boundary, where the boundary of a slice is a slice of the boundary).
-/

public section

open Set Topology Manifold

namespace SymplecticGeometry

namespace IsNormalSliceChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : StrongDual ℝ E} {hf : f ≠ 0}
  {T : Type*} [TopologicalSpace T] [ChartedSpace {x : E | 0 ≤ f x} T]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {f' : StrongDual ℝ E'} {hf' : f' ≠ 0}
  {F : Type*} [TopologicalSpace F] [Zero F] {ν : T → F} {C : Set T}
  {e : OpenPartialHomeomorph T (F × {x : E' | 0 ≤ f' x})}
  (he : IsNormalSliceChart (f.halfSpaceModelWithCorners hf) (f'.halfSpaceModelWithCorners hf') ν
    C e)
include he

/-- On the source of a normal slice chart for half-space models, a point lies in the manifold
boundary of `T` exactly when the functional `f'` of the model of the slice vanishes at the second
coordinate of the chart. -/
theorem mem_boundary_iff_apply_snd_eq_zero {y : T} (hy : y ∈ e.source) :
    y ∈ (f.halfSpaceModelWithCorners hf).boundary T ↔ f' (e y).2 = 0 := by
  rw [he.mem_boundary_iff hy, f'.interior_range_halfSpaceModelWithCorners hf',
    f'.coe_halfSpaceModelWithCorners, mem_ofPred_eq, not_lt]
  exact ⟨fun h ↦ le_antisymm h (e y).2.property, fun h ↦ h.le⟩

private theorem symm_kerToHalfSpace_mem_boundary {z : F × LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)}
    (hz : Prod.map id ContinuousLinearMap.kerToHalfSpace z ∈ e.target) :
    e.symm (Prod.map id ContinuousLinearMap.kerToHalfSpace z) ∈
      (f.halfSpaceModelWithCorners hf).boundary T := by
  refine (he.mem_boundary_iff_apply_snd_eq_zero (e.map_target hz)).2 ?_
  rw [e.right_inv hz, Prod.map_snd, ContinuousLinearMap.coe_kerToHalfSpace]
  exact LinearMap.mem_ker.1 z.2.property

private theorem kerToHalfSpace_projKerAlong_apply {y : T} (hy : y ∈ e.source)
    (hyb : y ∈ (f.halfSpaceModelWithCorners hf).boundary T) :
    Prod.map id ContinuousLinearMap.kerToHalfSpace
      (Prod.map id (fun x : {x : E' | 0 ≤ f' x} ↦ f'.projKerAlong
        (DFunLike.ne_iff.1 hf').choose (DFunLike.ne_iff.1 hf').choose_spec x) (e y)) = e y :=
  Prod.ext rfl (ContinuousLinearMap.kerToHalfSpace_projKerAlong _
    ((he.mem_boundary_iff_apply_snd_eq_zero hy).1 hyb))

/-- **A normal slice chart restricted to the boundary.** For a normal slice chart
`e : T → F × {x | 0 ≤ f' x}` for half-space models, the open partial homeomorphism
`∂T → F × ker f'` with source the points of the manifold boundary `∂T` in the source of `e`, that
sends `y` to `((e y).1, (e y).2)`: on the source, the second coordinate of `e` at a boundary point
lies in `ker f'` (`IsNormalSliceChart.mem_boundary_iff_apply_snd_eq_zero`). -/
noncomputable def boundaryChart [Nonempty ((f.halfSpaceModelWithCorners hf).boundary T)] :
    OpenPartialHomeomorph ((f.halfSpaceModelWithCorners hf).boundary T)
      (F × LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)) :=
  e.subtypeCoord _ inferInstance (Prod.map id ContinuousLinearMap.kerToHalfSpace)
    (Prod.map id fun x : {x : E' | 0 ≤ f' x} ↦ f'.projKerAlong
      (DFunLike.ne_iff.1 hf').choose (DFunLike.ne_iff.1 hf').choose_spec x)
    he.symm_kerToHalfSpace_mem_boundary he.kerToHalfSpace_projKerAlong_apply
    ((Function.LeftInverse.prodMap (fun _ ↦ rfl)
      (ContinuousLinearMap.leftInverse_projKerAlong_kerToHalfSpace _)).leftInvOn _)
    (continuous_id.prodMap ContinuousLinearMap.continuous_kerToHalfSpace)
    (continuous_id.prodMap (by fun_prop)).continuousOn

variable [Nonempty ((f.halfSpaceModelWithCorners hf).boundary T)]

/-- The source of the restriction of a normal slice chart to the boundary is the set of boundary
points in the source of the chart. -/
@[simp]
theorem boundaryChart_source : he.boundaryChart.source = Subtype.val ⁻¹' e.source :=
  by rw [boundaryChart, OpenPartialHomeomorph.subtypeCoord_source]

/-- The target of the restriction of a normal slice chart to the boundary is the set of pairs
`(u, z)` of `F × ker f'` with `(u, z)` in the target of the chart. -/
theorem boundaryChart_target :
    he.boundaryChart.target = Prod.map id ContinuousLinearMap.kerToHalfSpace ⁻¹' e.target :=
  by rw [boundaryChart, OpenPartialHomeomorph.subtypeCoord_target]

/-- The first coordinate of the restriction of a normal slice chart to the boundary is that of
the chart. -/
@[simp]
theorem boundaryChart_apply_fst (y : (f.halfSpaceModelWithCorners hf).boundary T) :
    (he.boundaryChart y).1 = (e y).1 := by
  rw [boundaryChart, OpenPartialHomeomorph.subtypeCoord_apply, Prod.map_fst, id_eq]

/-- On its source, the restriction of a normal slice chart to the boundary, followed by the
inclusion of `F × ker f'` into `F × {x | 0 ≤ f' x}`, is the chart. -/
theorem prodMap_kerToHalfSpace_boundaryChart_apply
    {y : (f.halfSpaceModelWithCorners hf).boundary T} (hy : (y : T) ∈ e.source) :
    Prod.map id ContinuousLinearMap.kerToHalfSpace (he.boundaryChart y) = e y := by
  have hy' : y ∈ he.boundaryChart.source := by rwa [boundaryChart_source]
  rw [boundaryChart] at hy' ⊢
  exact OpenPartialHomeomorph.subtypeCoord_parametrization_apply _ _ _ _ _ _ _ _ _ _ hy'

/-- On its source, the second coordinate of the restriction of a normal slice chart to the
boundary, as a point of the half-space `{x | 0 ≤ f' x}`, is that of the chart. -/
theorem kerToHalfSpace_boundaryChart_apply_snd {y : (f.halfSpaceModelWithCorners hf).boundary T}
    (hy : (y : T) ∈ e.source) :
    ContinuousLinearMap.kerToHalfSpace (he.boundaryChart y).2 = (e y).2 := by
  rw [← he.prodMap_kerToHalfSpace_boundaryChart_apply hy, Prod.map_snd]

/-- On its source, the second coordinate of the restriction of a normal slice chart to the
boundary is, as a point of `E'`, that of the chart. -/
theorem coe_boundaryChart_apply_snd {y : (f.halfSpaceModelWithCorners hf).boundary T}
    (hy : (y : T) ∈ e.source) : ((he.boundaryChart y).2 : E') = (e y).2 := by
  rw [← he.kerToHalfSpace_boundaryChart_apply_snd hy, ContinuousLinearMap.coe_kerToHalfSpace]

/-- On its target, the inverse of the restriction of a normal slice chart to the boundary is the
inverse of the chart, read through the inclusion of `F × ker f'` into `F × {x | 0 ≤ f' x}`. -/
theorem coe_boundaryChart_symm_apply {z : F × LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)}
    (hz : z ∈ he.boundaryChart.target) :
    (he.boundaryChart.symm z : T) = e.symm (Prod.map id ContinuousLinearMap.kerToHalfSpace z) := by
  rw [boundaryChart_target] at hz
  rw [boundaryChart]
  exact OpenPartialHomeomorph.coe_subtypeCoord_symm_apply _ _ _ _ _ _ _ _ _ _ hz

variable [FiniteDimensional ℝ E]

/-- **The restriction of a normal slice chart to the boundary is a normal slice chart** of the
boundary slice `{x : ∂T | ↑x ∈ C}` for the restriction of the normal coordinate to `∂T`, with
`∂T` charted on `ker f` (`ContinuousLinearMap.halfSpaceBoundaryChartedSpace`) and the
boundaryless models `𝓘(ℝ, ker f)` and `𝓘(ℝ, ker f')`. -/
theorem isNormalSliceChart_boundaryChart :
    IsNormalSliceChart 𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ)) 𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))
      (fun x : (f.halfSpaceModelWithCorners hf).boundary T ↦ ν x)
      {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C} he.boundaryChart where
  fst_eq y hy := by
    rw [boundaryChart_apply_fst, he.fst_eq y (by rwa [boundaryChart_source] at hy)]
  isSliceChart := TauCeti.isSliceChart_iff.2 fun y hy ↦ by
    rw [boundaryChart_source, mem_preimage] at hy
    rw [mem_ofPred_eq, he.mem_iff hy, ← he.fst_eq y hy]
    simp
  mem_interior_iff y _ := by
    simp [ModelWithCorners.interior_eq_univ]

variable (h : IsNormalCoordinate (f.halfSpaceModelWithCorners hf)
  (f'.halfSpaceModelWithCorners hf') ν C)
  [Nonempty C] [Nonempty {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C}]

/-- **The product chart of the restricted chart, on sources.** For the restriction
`IsNormalSliceChart.boundaryChart` of `e` to the boundary, a normal slice chart of the boundary
slice `S` (`IsNormalSliceChart.isNormalSliceChart_boundaryChart`), a pair `(u, s)` of `F × S` lies
in the source of its product chart up to the boundary exactly when `(u, φ s)` lies in that of `e`,
for the homeomorphism `φ = IsNormalCoordinate.boundarySliceHomeomorph : S ≃ₜ ∂C` and the charts
`IsNormalCoordinate.chartedSpace` of `C`. -/
theorem mem_productChartWithBoundary_boundaryChart_source_iff
    (p : F × {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C}) :
    letI := h.chartedSpace
    p ∈ he.isNormalSliceChart_boundaryChart.productChartWithBoundary.source ↔
      (p.1, (h.boundarySliceHomeomorph p.2 : C)) ∈ he.productChartWithBoundary.source := by
  let := h.chartedSpace
  rw [mem_productChartWithBoundary_source_iff, mem_productChartWithBoundary_source_iff,
    boundaryChart_source, mem_preimage, h.coe_coe_boundarySliceHomeomorph_apply]
  refine and_congr_right fun hs ↦ ?_
  rw [boundaryChart_target, mem_preimage, Prod.map_apply, id_eq,
    he.kerToHalfSpace_boundaryChart_apply_snd hs]

/-- **The product chart of the restricted chart.** For the restriction
`IsNormalSliceChart.boundaryChart` of `e` to the boundary, a normal slice chart of the boundary
slice `S` (`IsNormalSliceChart.isNormalSliceChart_boundaryChart`), its product chart up to the
boundary sends a pair `(u, s)` of its source to the point of `T` to which the product chart up to
the boundary of `e` sends `(u, φ s)`, for the homeomorphism
`φ = IsNormalCoordinate.boundarySliceHomeomorph : S ≃ₜ ∂C` and the charts
`IsNormalCoordinate.chartedSpace` of `C`. -/
theorem coe_productChartWithBoundary_boundaryChart_apply
    {p : F × {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C}}
    (hp : p ∈ he.isNormalSliceChart_boundaryChart.productChartWithBoundary.source) :
    letI := h.chartedSpace
    (he.isNormalSliceChart_boundaryChart.productChartWithBoundary p : T) =
      he.productChartWithBoundary (p.1, (h.boundarySliceHomeomorph p.2 : C)) := by
  let := h.chartedSpace
  have hp' := hp
  rw [mem_productChartWithBoundary_source_iff, boundaryChart_source, mem_preimage] at hp'
  rw [productChartWithBoundary_apply, productChartWithBoundary_apply,
    he.coe_boundaryChart_symm_apply hp'.2, h.coe_coe_boundarySliceHomeomorph_apply,
    Prod.map_apply, id_eq, he.kerToHalfSpace_boundaryChart_apply_snd hp'.1]

omit [Nonempty ((f.halfSpaceModelWithCorners hf).boundary T)] [FiniteDimensional ℝ E]
  [Nonempty {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C}] in
/-- A point `x` of the boundary slice `S` with `φ x ∈ K`, for the homeomorphism
`φ = IsNormalCoordinate.boundarySliceHomeomorph : S ≃ₜ ∂C` and the charts
`IsNormalCoordinate.chartedSpace` of `C`, lies in the source of `e` when `D ×ˢ K` lies in the
source of the product chart up to the boundary of `e` for some `D ∋ 0`. This is the boundary
slice form of `IsNormalSliceChart.coe_mem_source_of_prod_subset`. -/
theorem coe_coe_mem_source_of_prod_subset {D : Set F} {K : Set C}
    (hDK : D ×ˢ K ⊆ he.productChartWithBoundary.source) (h0 : (0 : F) ∈ D)
    (x : {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C})
    (hxK : letI := h.chartedSpace; (h.boundarySliceHomeomorph x : C) ∈ K) :
    ((x : (f.halfSpaceModelWithCorners hf).boundary T) : T) ∈ e.source := by
  let := h.chartedSpace
  rw [← h.coe_coe_boundarySliceHomeomorph_apply x]
  exact he.coe_mem_source_of_prod_subset hDK h0 hxK

omit [FiniteDimensional ℝ E]
  [Nonempty {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C}] in
/-- A point `x` of the boundary slice `S` with `φ x ∈ K`, for the homeomorphism
`φ = IsNormalCoordinate.boundarySliceHomeomorph : S ≃ₜ ∂C` and the charts
`IsNormalCoordinate.chartedSpace` of `C`, lies in the source of the restricted chart
`IsNormalSliceChart.boundaryChart` when `D ×ˢ K` lies in the source of the product chart up to
the boundary of `e` for some `D ∋ 0`. -/
theorem mem_boundaryChart_source_of_prod_subset {D : Set F} {K : Set C}
    (hDK : D ×ˢ K ⊆ he.productChartWithBoundary.source) (h0 : (0 : F) ∈ D)
    (x : {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C})
    (hxK : letI := h.chartedSpace; (h.boundarySliceHomeomorph x : C) ∈ K) :
    (x : (f.halfSpaceModelWithCorners hf).boundary T) ∈ he.boundaryChart.source := by
  rw [boundaryChart_source]
  exact he.coe_coe_mem_source_of_prod_subset h hDK h0 x hxK

omit [Nonempty ((f.halfSpaceModelWithCorners hf).boundary T)] [FiniteDimensional ℝ E]
  [Nonempty {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C}] in
/-- The product chart up to the boundary of `e` sends `(0, φ x)` to `x`, for a point `x` of the
boundary slice `S` in the source of `e`, the homeomorphism
`φ = IsNormalCoordinate.boundarySliceHomeomorph : S ≃ₜ ∂C` and the charts
`IsNormalCoordinate.chartedSpace` of `C`. -/
theorem productChartWithBoundary_apply_zero_boundarySliceHomeomorph
    (x : {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C})
    (hx : ((x : (f.halfSpaceModelWithCorners hf).boundary T) : T) ∈ e.source) :
    letI := h.chartedSpace
    he.productChartWithBoundary (0, (h.boundarySliceHomeomorph x : C)) = x := by
  let := h.chartedSpace
  rw [he.productChartWithBoundary_apply_zero (by rwa [h.coe_coe_boundarySliceHomeomorph_apply]),
    h.coe_coe_boundarySliceHomeomorph_apply]

omit [Nonempty ((f.halfSpaceModelWithCorners hf).boundary T)] [FiniteDimensional ℝ E]
  [Nonempty {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C}] in
/-- A point `x` of the boundary slice `S` in the source of `e`, with `φ x ∈ K` for the
homeomorphism `φ = IsNormalCoordinate.boundarySliceHomeomorph : S ≃ₜ ∂C`, is, as a point of
`∂T`, not in the union of `∅` with the complement of the preimage in `∂T` of the image
`Ψ '' (D ×ˢ K)` under the product chart up to the boundary `Ψ` of `e`, for `D ∋ 0` and the charts
`IsNormalCoordinate.chartedSpace` of `C`. This is the boundary counterpart of
`IsNormalSliceChart.coe_notMem_compl_image_productChartWithBoundary_union_boundary`, with `∅` in
place of the manifold boundary, since `∂T`, charted on `ker f`, has none. -/
theorem coe_notMem_compl_preimage_image_productChartWithBoundary_union_empty {D : Set F}
    {K : Set C} (h0 : (0 : F) ∈ D)
    (x : {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C})
    (hxK : letI := h.chartedSpace; (h.boundarySliceHomeomorph x : C) ∈ K)
    (hx : ((x : (f.halfSpaceModelWithCorners hf).boundary T) : T) ∈ e.source) :
    letI := h.chartedSpace
    (x : (f.halfSpaceModelWithCorners hf).boundary T) ∉
      (((↑) : (f.halfSpaceModelWithCorners hf).boundary T → T) ⁻¹'
        (he.productChartWithBoundary '' (D ×ˢ K)))ᶜ ∪ ∅ := by
  let := h.chartedSpace
  rw [union_empty, mem_compl_iff, not_not, mem_preimage,
    ← he.productChartWithBoundary_apply_zero_boundarySliceHomeomorph h x hx]
  exact mem_image_of_mem _ (mk_mem_prod h0 hxK)

end IsNormalSliceChart

end SymplecticGeometry

end
