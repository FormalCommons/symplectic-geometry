/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Instances.FunctionalHalfSpace
public import SymplecticGeometry.Geometry.Manifold.LocallyFlat.NormalProduct
import SymplecticGeometry.Topology.OpenPartialHomeomorph.ZeroSlice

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
(`SymplecticGeometry.IsNormalSliceChart.coe_boundaryChart_apply_snd`). It is the restriction
`OpenPartialHomeomorph.kerChart` of `e` to the points that it sends to the hyperplane
`F × ker f'`.

With `∂T` charted on `ker f` (`ContinuousLinearMap.halfSpaceBoundaryChartedSpace`), the restricted
chart is a normal slice chart of the slice `S = {x : ∂T | ↑x ∈ C}` of `∂T` for the restriction of
`ν` to `∂T`, with the boundaryless models `𝓘(ℝ, ker f)` and `𝓘(ℝ, ker f')`
(`SymplecticGeometry.IsNormalSliceChart.isNormalSliceChart_boundaryChart`). Hence the restriction
to `∂T` of a normal coordinate of `C` is a normal coordinate of `S`
(`SymplecticGeometry.IsNormalCoordinate.boundary`).

Its product chart up to the boundary,
`OpenPartialHomeomorph.zeroSliceProdChart`, from `F × S` to `∂T`, is the
product chart up to the boundary of `e`, from `F × C` to `T`, read through the inclusions: when
`ν` is a normal coordinate of `C` and `C` carries the charts
`SymplecticGeometry.IsNormalCoordinate.chartedSpace`, a pair `(u, s)` lies in the source of the
first exactly when `(u, φ s)` lies in the source of the second, for
`φ = SymplecticGeometry.IsNormalCoordinate.boundarySliceHomeomorph : S ≃ₜ ∂C` followed by the
inclusion `∂C → C`
(`SymplecticGeometry.IsNormalSliceChart.mem_zeroSliceProdChart_boundaryChart_source_iff`),
and then both send it to the same point of `T`
(`SymplecticGeometry.IsNormalSliceChart.coe_zeroSliceProdChart_boundaryChart_apply`).
For a point `x` of `S` in the source of `e`, the product chart up to the boundary of `e` sends
`(0, φ x)` to `x`
(`zeroSliceProdChart_apply_zero_boundarySliceHomeomorph`), so that `x` lies over its image
of `D ×ˢ K` when `0 ∈ D` and `φ x ∈ K`
(`coe_notMem_compl_preimage_image_zeroSliceProdChart_union_empty`); both are in the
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

/-- **A normal slice chart restricted to the boundary.** For a normal slice chart
`e : T → F × {x | 0 ≤ f' x}` for half-space models, the open partial homeomorphism
`∂T → F × ker f'` with source the points of the manifold boundary `∂T` in the source of `e`, that
sends `y` to `((e y).1, (e y).2)`: on the source, the second coordinate of `e` at a boundary point
lies in `ker f'` (`IsNormalSliceChart.mem_boundary_iff_apply_snd_eq_zero`). It is
`OpenPartialHomeomorph.kerChart` for the boundary. -/
noncomputable def boundaryChart [Nonempty ((f.halfSpaceModelWithCorners hf).boundary T)] :
    OpenPartialHomeomorph ((f.halfSpaceModelWithCorners hf).boundary T)
      (F × LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)) :=
  e.kerChart (fun _ ↦ he.mem_boundary_iff_apply_snd_eq_zero) (Classical.arbitrary _)
    (DFunLike.ne_iff.1 hf').choose (DFunLike.ne_iff.1 hf').choose_spec

variable [Nonempty ((f.halfSpaceModelWithCorners hf).boundary T)]

/-- The source of the restriction of a normal slice chart to the boundary is the set of boundary
points in the source of the chart. -/
@[simp]
theorem boundaryChart_source : he.boundaryChart.source = Subtype.val ⁻¹' e.source :=
  by rw [boundaryChart, OpenPartialHomeomorph.kerChart_source]

/-- The target of the restriction of a normal slice chart to the boundary is the set of pairs
`(u, z)` of `F × ker f'` with `(u, z)` in the target of the chart. -/
theorem boundaryChart_target :
    he.boundaryChart.target = Prod.map id ContinuousLinearMap.kerToHalfSpace ⁻¹' e.target :=
  by rw [boundaryChart, OpenPartialHomeomorph.kerChart_target]

/-- The first coordinate of the restriction of a normal slice chart to the boundary is that of
the chart. -/
@[simp]
theorem boundaryChart_apply_fst (y : (f.halfSpaceModelWithCorners hf).boundary T) :
    (he.boundaryChart y).1 = (e y).1 := by
  rw [boundaryChart, OpenPartialHomeomorph.kerChart_apply, Prod.map_fst, id_eq]

/-- On its source, the restriction of a normal slice chart to the boundary, followed by the
inclusion of `F × ker f'` into `F × {x | 0 ≤ f' x}`, is the chart. -/
theorem prodMap_kerToHalfSpace_boundaryChart_apply
    {y : (f.halfSpaceModelWithCorners hf).boundary T} (hy : (y : T) ∈ e.source) :
    Prod.map id ContinuousLinearMap.kerToHalfSpace (he.boundaryChart y) = e y := by
  rw [boundaryChart]
  exact OpenPartialHomeomorph.prodMap_kerToHalfSpace_kerChart_apply _ _ _ _ hy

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
  exact OpenPartialHomeomorph.coe_kerChart_symm_apply _ _ _ _ hz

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
theorem mem_zeroSliceProdChart_boundaryChart_source_iff
    (p : F × {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C}) :
    letI := h.chartedSpace
    p ∈ (he.boundaryChart.zeroSliceProdChart
        he.isNormalSliceChart_boundaryChart.mem_iff_fst_eq_zero).source ↔
      (p.1, (h.boundarySliceHomeomorph p.2 : C)) ∈
          (e.zeroSliceProdChart he.mem_iff_fst_eq_zero).source := by
  let := h.chartedSpace
  rw [OpenPartialHomeomorph.mem_zeroSliceProdChart_source,
    OpenPartialHomeomorph.mem_zeroSliceProdChart_source,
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
theorem coe_zeroSliceProdChart_boundaryChart_apply
    {p : F × {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C}}
    (hp : p ∈ (he.boundaryChart.zeroSliceProdChart
        he.isNormalSliceChart_boundaryChart.mem_iff_fst_eq_zero).source) :
    letI := h.chartedSpace
    ((he.boundaryChart.zeroSliceProdChart
        he.isNormalSliceChart_boundaryChart.mem_iff_fst_eq_zero) p : T) =
      (e.zeroSliceProdChart he.mem_iff_fst_eq_zero) (p.1, (h.boundarySliceHomeomorph p.2 : C)) := by
  let := h.chartedSpace
  have hp' := hp
  rw [OpenPartialHomeomorph.mem_zeroSliceProdChart_source, boundaryChart_source,
    mem_preimage] at hp'
  rw [OpenPartialHomeomorph.zeroSliceProdChart_apply,
    OpenPartialHomeomorph.zeroSliceProdChart_apply,
    he.coe_boundaryChart_symm_apply hp'.2, h.coe_coe_boundarySliceHomeomorph_apply,
    Prod.map_apply, id_eq, he.kerToHalfSpace_boundaryChart_apply_snd hp'.1]

omit [Nonempty ((f.halfSpaceModelWithCorners hf).boundary T)] [FiniteDimensional ℝ E]
  [Nonempty {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C}] in
/-- A point `x` of the boundary slice `S` with `φ x ∈ K`, for the homeomorphism
`φ = IsNormalCoordinate.boundarySliceHomeomorph : S ≃ₜ ∂C` and the charts
`IsNormalCoordinate.chartedSpace` of `C`, lies in the source of `e` when `D ×ˢ K` lies in the
source of the product chart up to the boundary of `e` for some `D ∋ 0`. This is the boundary
slice form of `OpenPartialHomeomorph.coe_mem_source_of_prod_subset_zeroSliceProdChart_source`. -/
theorem coe_coe_mem_source_of_prod_subset {D : Set F} {K : Set C}
    (hDK : D ×ˢ K ⊆ (e.zeroSliceProdChart he.mem_iff_fst_eq_zero).source) (h0 : (0 : F) ∈ D)
    (x : {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C})
    (hxK : letI := h.chartedSpace; (h.boundarySliceHomeomorph x : C) ∈ K) :
    ((x : (f.halfSpaceModelWithCorners hf).boundary T) : T) ∈ e.source := by
  let := h.chartedSpace
  rw [← h.coe_coe_boundarySliceHomeomorph_apply x]
  exact e.coe_mem_source_of_prod_subset_zeroSliceProdChart_source _ hDK h0 hxK

omit [FiniteDimensional ℝ E]
  [Nonempty {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C}] in
/-- A point `x` of the boundary slice `S` with `φ x ∈ K`, for the homeomorphism
`φ = IsNormalCoordinate.boundarySliceHomeomorph : S ≃ₜ ∂C` and the charts
`IsNormalCoordinate.chartedSpace` of `C`, lies in the source of the restricted chart
`IsNormalSliceChart.boundaryChart` when `D ×ˢ K` lies in the source of the product chart up to
the boundary of `e` for some `D ∋ 0`. -/
theorem mem_boundaryChart_source_of_prod_subset {D : Set F} {K : Set C}
    (hDK : D ×ˢ K ⊆ (e.zeroSliceProdChart he.mem_iff_fst_eq_zero).source) (h0 : (0 : F) ∈ D)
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
theorem zeroSliceProdChart_apply_zero_boundarySliceHomeomorph
    (x : {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C})
    (hx : ((x : (f.halfSpaceModelWithCorners hf).boundary T) : T) ∈ e.source) :
    letI := h.chartedSpace
    (e.zeroSliceProdChart he.mem_iff_fst_eq_zero) (0, (h.boundarySliceHomeomorph x : C)) = x := by
  let := h.chartedSpace
  rw [e.zeroSliceProdChart_mk_zero
      he.mem_iff_fst_eq_zero (by rwa [h.coe_coe_boundarySliceHomeomorph_apply]),
    h.coe_coe_boundarySliceHomeomorph_apply]

omit [Nonempty ((f.halfSpaceModelWithCorners hf).boundary T)] [FiniteDimensional ℝ E]
  [Nonempty {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C}] in
/-- A point `x` of the boundary slice `S` in the source of `e`, with `φ x ∈ K` for the
homeomorphism `φ = IsNormalCoordinate.boundarySliceHomeomorph : S ≃ₜ ∂C`, is, as a point of
`∂T`, not in the union of `∅` with the complement of the preimage in `∂T` of the image
`Ψ '' (D ×ˢ K)` under the product chart up to the boundary `Ψ` of `e`, for `D ∋ 0` and the charts
`IsNormalCoordinate.chartedSpace` of `C`. This is the boundary counterpart of
`IsNormalSliceChart.coe_notMem_compl_image_zeroSliceProdChart_union_boundary`, with `∅` in
place of the manifold boundary, since `∂T`, charted on `ker f`, has none. -/
theorem coe_notMem_compl_preimage_image_zeroSliceProdChart_union_empty {D : Set F}
    {K : Set C} (h0 : (0 : F) ∈ D)
    (x : {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C})
    (hxK : letI := h.chartedSpace; (h.boundarySliceHomeomorph x : C) ∈ K)
    (hx : ((x : (f.halfSpaceModelWithCorners hf).boundary T) : T) ∈ e.source) :
    letI := h.chartedSpace
    (x : (f.halfSpaceModelWithCorners hf).boundary T) ∉
      (((↑) : (f.halfSpaceModelWithCorners hf).boundary T → T) ⁻¹'
        ((e.zeroSliceProdChart he.mem_iff_fst_eq_zero) '' (D ×ˢ K)))ᶜ ∪ ∅ := by
  let := h.chartedSpace
  rw [union_empty, notMem_compl_iff, mem_preimage,
    ← he.zeroSliceProdChart_apply_zero_boundarySliceHomeomorph h x hx]
  exact mem_image_of_mem _ (mk_mem_prod h0 hxK)

end IsNormalSliceChart

namespace IsNormalCoordinate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : StrongDual ℝ E} {hf : f ≠ 0} {T : Type*} [TopologicalSpace T]
  [ChartedSpace {x : E | 0 ≤ f x} T]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {f' : StrongDual ℝ E'} {hf' : f' ≠ 0}
  {F : Type*} [TopologicalSpace F] [Zero F] {ν : T → F} {C : Set T}

/-- **The restriction of a normal coordinate to the boundary.** If `ν` is a normal coordinate of
`C ⊆ T` for half-space models, then its restriction to the manifold boundary `∂T`, charted on
`ker f` (`ContinuousLinearMap.halfSpaceBoundaryChartedSpace`), is a normal coordinate of the
boundary slice `{x : ∂T | ↑x ∈ C}`, for the boundaryless models `𝓘(ℝ, ker f)` and
`𝓘(ℝ, ker f')`: at each point, the normal slice chart of `ν` restricted to the boundary
(`IsNormalSliceChart.isNormalSliceChart_boundaryChart`) is one. -/
theorem boundary
    (h : IsNormalCoordinate (f.halfSpaceModelWithCorners hf) (f'.halfSpaceModelWithCorners hf')
      ν C) :
    IsNormalCoordinate 𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ)) 𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))
      (fun x : (f.halfSpaceModelWithCorners hf).boundary T ↦ ν x)
      {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C} := by
  refine isNormalCoordinate_iff.2 fun x hx ↦ ?_
  have : Nonempty ((f.halfSpaceModelWithCorners hf).boundary T) := ⟨x⟩
  have he := h.isNormalSliceChart_chart ⟨x, hx⟩
  exact ⟨he.boundaryChart, by simpa using h.mem_chart_source ⟨x, hx⟩,
    he.isNormalSliceChart_boundaryChart⟩

end IsNormalCoordinate

end SymplecticGeometry

end
