/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.LocallyFlat.NormalCoordinate
public import SymplecticGeometry.Geometry.Manifold.ModelDimension
public import TauCeti.Topology.OpenPartialHomeomorph.Basic
public import TauCeti.Topology.Sets.OpenCover
import Mathlib.Topology.LocalAtTarget
import TauCeti.Geometry.Manifold.Boundary.Invariance
import TauCeti.Topology.Constructions.Basic

/-!
# The product neighbourhood of a normal slice chart

Let `e : T → F × H'` be a normal slice chart (`SymplecticGeometry.IsNormalSliceChart`) of the
slice `C ⊆ T` cut out by the normal coordinate `ν : T → F`. This file gives the point-set topology
of `T` near a point of the slice that the chart sees.

`SymplecticGeometry.IsNormalSliceChart.productChartWithBoundary` is the open partial
homeomorphism `(u, d) ↦ e.symm (u, (e d).2)` from `F × C` to `T`, built from Tau Ceti's
`TauCeti.IsSliceChart.subtypeChart` of the slice chart
`SymplecticGeometry.IsNormalSliceChart.isSliceChart_trans_prodComm`. Its source is the set of
pairs `(u, d)` with `d` in the source of `e` and `(u, (e d).2)` in the target of `e`
(`SymplecticGeometry.IsNormalSliceChart.productChartWithBoundary_source`), so it reaches the
points of the slice on the manifold boundary of `T`. On its source it sends `(u, d)` to the
manifold boundary of `T` exactly when `d` lies there, which Mathlib's
`OpenPartialHomeomorph.IsImage` states
(`SymplecticGeometry.IsNormalSliceChart.isImage_boundary`, and
`SymplecticGeometry.IsNormalSliceChart.isImage_interior` for the manifold interior). For the
charts `SymplecticGeometry.IsNormalCoordinate.chartedSpace` of the slice, it maps the pairs whose
second component lies in the manifold boundary of `C` onto the boundary points of its target
(`SymplecticGeometry.IsNormalSliceChart.isImage_boundary_slice`); so the preimage of the
boundary of `T` under the chart restricted to its source is the set of those pairs
(`SymplecticGeometry.IsNormalSliceChart.sourceRestrict_preimage_boundary_productChartWithBoundary`),
and each point off `∂T` of the image of a product `D ×ˢ K` inside the source is the image of a
pair `(u, d)` of `D ×ˢ K` with `d ∉ ∂C`
(`SymplecticGeometry.IsNormalSliceChart.exists_eq_productChartWithBoundary_of_mem_image`); each
such `Ψ (u, d)` lies in that image and off `∂T`
(`IsNormalSliceChart.productChartWithBoundary_apply_notMem_compl_image_union_boundary`).
The chart maps a product `D ×ˢ K` of compact sets inside its source onto a compact set
(`SymplecticGeometry.IsNormalSliceChart.isCompact_image_productChartWithBoundary`), which is a
neighbourhood of a point `z` of the slice in the source of `e` when `D` is a neighbourhood of `0`
and `K` one of `z`
(`SymplecticGeometry.IsNormalSliceChart.image_mem_nhds_productChartWithBoundary`). For `F` a
pseudometric space and `T` an `R1Space`, each compact neighbourhood of such a `z` in `C` contains
one, `K₁`, with `closedBall 0 r ×ˢ K₁` inside the source for some `r > 0`
(`IsNormalSliceChart.exists_closedBall_prod_subset_productChartWithBoundary_source`).

`SymplecticGeometry.IsNormalSliceChart.productChart` is its restriction to the pairs `(u, d)`
with `d` an interior point of `T` (`SymplecticGeometry.IsNormalSliceChart.productChart_def`).

* Its source is the set of pairs `(u, d)` for which `d` is an interior point of `T` in the source
  of `e` and `(u, (e d).2)` lies in the target of `e`
  (`SymplecticGeometry.IsNormalSliceChart.productChart_source`). For the charts
  `SymplecticGeometry.IsNormalCoordinate.chartedSpace` of the slice, these `d` are the points of
  the manifold interior of `C` in the source of `e`
  (`SymplecticGeometry.IsNormalCoordinate.interior_eq`).
* Its target is the set of interior points `y` of `T` in the source of `e` for which
  `(0, (e y).2)` lies in the target of `e`
  (`SymplecticGeometry.IsNormalSliceChart.productChart_target`), and its inverse sends such a `y`
  to `((e y).1, e.symm (0, (e y).2))`
  (`SymplecticGeometry.IsNormalSliceChart.productChart_symm_apply_fst` and
  `SymplecticGeometry.IsNormalSliceChart.coe_productChart_symm_apply_snd`). On its source, the
  product chart lands in the source of `e` and keeps the first coordinate of `e`
  (`SymplecticGeometry.IsNormalSliceChart.productChart_mem_source` and
  `SymplecticGeometry.IsNormalSliceChart.apply_productChart_fst`).
* It sends `(0, d)` to `d` (`SymplecticGeometry.IsNormalSliceChart.productChart_apply_zero`), its
  values are interior points of `T`
  (`SymplecticGeometry.IsNormalSliceChart.productChart_mem_interior`), and it is an open
  embedding of its source into the manifold interior of `T`, bundled as the continuous map
  `SymplecticGeometry.IsNormalSliceChart.productChartInterior`
  (`SymplecticGeometry.IsNormalSliceChart.isOpenEmbedding_productChartInterior`). The only point of
  its source that it sends to a point `x` of the slice is `(0, x)`
  (`SymplecticGeometry.IsNormalSliceChart.productChartInterior_preimage_singleton`). So if
  `j : X → C` sends only `x₀` to `x`, the product chart after `id × j` sends only `(0, x₀)` to `x`
  (`SymplecticGeometry.IsNormalSliceChart.preimage_singleton_subset_of_coe_eq_productChart`).
* For the charts `SymplecticGeometry.IsNormalCoordinate.chartedSpace` of the slice, with manifold
  interior `C°`, the points of `C°` in the source of `e` form an open set `V_e`
  (`SymplecticGeometry.IsNormalCoordinate.interiorSliceSource`); the sets `V_e` of the charts
  `SymplecticGeometry.IsNormalCoordinate.chart` at the points of `C°` cover `C°`
  (`SymplecticGeometry.IsNormalCoordinate.isOpenCover_interiorSliceSource`). The points `(u, y)` of
  `F × C°` with `(u, y)` in the source of the product chart form an open set `W'`
  (`SymplecticGeometry.IsNormalSliceChart.productChartInteriorSource`). On `W'` the product chart
  is an open embedding into the manifold interior of `T`
  (`SymplecticGeometry.IsNormalSliceChart.isOpenEmbedding_productChartInteriorSlice`), and the
  zero section `y ↦ (0, y)` maps `V_e` into `W'`
  (`SymplecticGeometry.IsNormalSliceChart.zeroSectionInteriorSlice`). The only point of `W'` that
  the product chart sends to a point `y` of `V_e` is `(0, y)`
  (`SymplecticGeometry.IsNormalSliceChart.productChartInteriorSlice_preimage_singleton`).

Over `ℝ`, with `E`, `F` and `E'` finite-dimensional, the dimension count that goes with a normal
slice chart with nonempty source, `finrank ℝ E = finrank ℝ F + finrank ℝ E'`, is
`OpenPartialHomeomorph.finrank_eq_of_chartedSpace` for `e`, followed by `Module.finrank_prod`
(`SymplecticGeometry.IsNormalSliceChart.finrank_eq_add`). For a normal coordinate of a nonempty
slice, every point of the slice lies in the source of such a chart, so the count holds
(`SymplecticGeometry.IsNormalCoordinate.finrank_eq_add`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3 (the
  virtual orientation sheaf, whose compatibility with the footprint maps `ψ_IJ` of an implicit atlas
  involves the zero set of `s_(J∖I)` in `X_J^reg` over `X_I^reg`, a slice of the kind studied here).
-/

public section

open Set Topology Manifold TopologicalSpace

namespace SymplecticGeometry

namespace IsNormalSliceChart

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {T : Type*} [TopologicalSpace T] [ChartedSpace H T]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} {F : Type*} [TopologicalSpace F] [Zero F]
  {ν : T → F} {C : Set T} {e : OpenPartialHomeomorph T (F × H')}
  (he : IsNormalSliceChart I I' ν C e) [Nonempty C]
include he

/-- **The product chart of a normal slice chart up to the boundary**: the open partial
homeomorphism `(u, d) ↦ e.symm (u, (e d).2)` from `F × C` to `T`, defined where `d` lies in the
source of `e` and `(u, (e d).2)` lies in the target of `e`
(`SymplecticGeometry.IsNormalSliceChart.productChartWithBoundary_source`). Unlike
`SymplecticGeometry.IsNormalSliceChart.productChart`, it also reaches the points of the slice on
the manifold boundary of `T`. -/
noncomputable def productChartWithBoundary : OpenPartialHomeomorph (F × C) T :=
  ((OpenPartialHomeomorph.refl F).prod he.isSliceChart_trans_prodComm.subtypeChart).trans e.symm

@[simp]
theorem productChartWithBoundary_apply (p : F × C) :
    he.productChartWithBoundary p = e.symm (p.1, (e p.2).2) := by
  simp [productChartWithBoundary]

/-- The source of the product chart up to the boundary: the pairs `(u, d)` for which `d` lies in
the source of `e` and `(u, (e d).2)` lies in the target of `e`. -/
theorem productChartWithBoundary_source :
    he.productChartWithBoundary.source =
      {p : F × C | (p.2 : T) ∈ e.source ∧ (p.1, (e p.2).2) ∈ e.target} := by
  ext p
  simp [productChartWithBoundary, Homeomorph.coe_prodComm]

/-- A pair `(u, d)` lies in the source of the product chart up to the boundary exactly when `d`
lies in the source of `e` and `(u, (e d).2)` lies in the target of `e`. -/
@[simp]
theorem mem_productChartWithBoundary_source_iff {p : F × C} :
    p ∈ he.productChartWithBoundary.source ↔
      (p.2 : T) ∈ e.source ∧ (p.1, (e p.2).2) ∈ e.target := by
  rw [productChartWithBoundary_source, mem_ofPred_eq]

/-- The first component of the inverse of the product chart up to the boundary is the first
coordinate of `e`. -/
@[simp]
theorem productChartWithBoundary_symm_apply_fst (y : T) :
    (he.productChartWithBoundary.symm y).1 = (e y).1 := by
  simp [productChartWithBoundary]

/-- At a point `y` with `(0, (e y).2)` in the target of `e`, the second component of the inverse
of the product chart up to the boundary is the point `e.symm (0, (e y).2)` of the slice. -/
theorem coe_productChartWithBoundary_symm_apply_snd {y : T}
    (hy : ((0 : F), (e y).2) ∈ e.target) :
    ((he.productChartWithBoundary.symm y).2 : T) = e.symm (0, (e y).2) := by
  simp [productChartWithBoundary, Homeomorph.coe_prodComm, hy]

/-- The target of the product chart up to the boundary: the points `y` in the source of `e` for
which `(0, (e y).2)` lies in the target of `e`. -/
theorem productChartWithBoundary_target :
    he.productChartWithBoundary.target =
      {y : T | y ∈ e.source ∧ ((0 : F), (e y).2) ∈ e.target} := by
  ext y
  simp [productChartWithBoundary, Homeomorph.coe_prodComm]

/-- The product chart up to the boundary sends a point of its source into the source of `e`. -/
theorem productChartWithBoundary_mem_source {p : F × C}
    (hp : p ∈ he.productChartWithBoundary.source) :
    he.productChartWithBoundary p ∈ e.source := by
  rw [mem_productChartWithBoundary_source_iff] at hp
  rw [productChartWithBoundary_apply]
  exact e.map_target hp.2

/-- On its source, the product chart up to the boundary keeps the first coordinate: the first
coordinate of `e` at the image of `(u, d)` is `u`. -/
theorem apply_productChartWithBoundary_fst {p : F × C}
    (hp : p ∈ he.productChartWithBoundary.source) :
    (e (he.productChartWithBoundary p)).1 = p.1 := by
  rw [mem_productChartWithBoundary_source_iff] at hp
  rw [productChartWithBoundary_apply, e.right_inv hp.2]

/-- The product chart up to the boundary sends a point `(0, d)` with `d` in the source of `e`
to `d`. -/
theorem productChartWithBoundary_apply_zero {d : C} (hd : (d : T) ∈ e.source) :
    he.productChartWithBoundary (0, d) = d := by
  rw [productChartWithBoundary_apply, he.mk_zero_snd_eq hd d.property, e.left_inv hd]

/-- A point `(0, d)` lies in the source of the product chart up to the boundary exactly when `d`
lies in the source of `e`. -/
theorem mk_zero_mem_productChartWithBoundary_source_iff {d : C} :
    ((0 : F), d) ∈ he.productChartWithBoundary.source ↔ (d : T) ∈ e.source := by
  rw [mem_productChartWithBoundary_source_iff, and_iff_left_iff_imp]
  intro hd
  rw [he.mk_zero_snd_eq hd d.property]
  exact e.map_source hd

/-- A point `x ∈ K` lies in the source of `e` when `D ×ˢ K` lies in the source of the product
chart up to the boundary for some `D ∋ 0`. -/
theorem coe_mem_source_of_prod_subset {D : Set F} {K : Set C}
    (hDK : D ×ˢ K ⊆ he.productChartWithBoundary.source) (h0 : (0 : F) ∈ D) {x : C}
    (hxK : x ∈ K) : (x : T) ∈ e.source :=
  he.mk_zero_mem_productChartWithBoundary_source_iff.1 (hDK (mk_mem_prod h0 hxK))

/-- The product chart up to the boundary maps the pairs `(u, d)` of its source with `d` in the
manifold interior of `T` exactly onto the points of its target in the manifold interior of `T`:
interiority is decided by the second coordinate of `e`, which the chart keeps. -/
theorem isImage_interior :
    he.productChartWithBoundary.IsImage (Prod.snd ⁻¹' (Subtype.val ⁻¹' I.interior T))
      (I.interior T) := by
  intro p hp
  rw [mem_productChartWithBoundary_source_iff] at hp
  rw [mem_preimage, mem_preimage, productChartWithBoundary_apply,
    he.mem_interior_iff _ (e.map_target hp.2), e.right_inv hp.2, he.mem_interior_iff _ hp.1]

/-- The product chart up to the boundary maps the pairs `(u, d)` of its source with `d` in the
manifold boundary of `T` exactly onto the points of its target in the manifold boundary of
`T`. -/
theorem isImage_boundary :
    he.productChartWithBoundary.IsImage (Prod.snd ⁻¹' (Subtype.val ⁻¹' I.boundary T))
      (I.boundary T) := by
  simpa only [← preimage_compl, ModelWithCorners.compl_interior] using he.isImage_interior.compl

/-- On its source, the product chart up to the boundary sends `(u, d)` to a point of the
manifold interior of `T` exactly when `d` is one. -/
theorem productChartWithBoundary_mem_interior_iff {p : F × C}
    (hp : p ∈ he.productChartWithBoundary.source) :
    he.productChartWithBoundary p ∈ I.interior T ↔ (p.2 : T) ∈ I.interior T := by
  rw [he.isImage_interior hp, mem_preimage, mem_preimage]

/-- On its source, the product chart up to the boundary sends `(u, d)` to a point of the
manifold boundary of `T` exactly when `d` is one. -/
theorem productChartWithBoundary_mem_boundary_iff {p : F × C}
    (hp : p ∈ he.productChartWithBoundary.source) :
    he.productChartWithBoundary p ∈ I.boundary T ↔ (p.2 : T) ∈ I.boundary T := by
  rw [he.isImage_boundary hp, mem_preimage, mem_preimage]

/-- The image under the product chart up to the boundary of a product `D ×ˢ K` of compact sets
inside its source is compact. -/
theorem isCompact_image_productChartWithBoundary {D : Set F} {K : Set C} (hD : IsCompact D)
    (hK : IsCompact K) (hDK : D ×ˢ K ⊆ he.productChartWithBoundary.source) :
    IsCompact (he.productChartWithBoundary '' (D ×ˢ K)) :=
  (hD.prod hK).image_of_continuousOn (he.productChartWithBoundary.continuousOn.mono hDK)

/-- For a point `z` of the slice in the source of `e`, a neighbourhood `D` of `0` in `F` and a
neighbourhood `K` of `z` in `C`, the image of `D ×ˢ K` under the product chart up to the boundary
is a neighbourhood of `z` in `T`. -/
theorem image_mem_nhds_productChartWithBoundary {z : C} (hz : (z : T) ∈ e.source) {D : Set F}
    {K : Set C} (hD : D ∈ 𝓝 0) (hK : K ∈ 𝓝 z) :
    he.productChartWithBoundary '' (D ×ˢ K) ∈ 𝓝 (z : T) := by
  have h := he.productChartWithBoundary.image_mem_nhds
    (he.mk_zero_mem_productChartWithBoundary_source_iff.2 hz) (prod_mem_nhds hD hK)
  rwa [he.productChartWithBoundary_apply_zero hz] at h

/-- **The product chart of a normal slice chart**: the open partial homeomorphism
`(u, d) ↦ e.symm (u, (e d).2)` from `F × C` to `T`, defined where `d` is an interior point of `T`
in the source of `e` and `(u, (e d).2)` lies in the target of `e`
(`SymplecticGeometry.IsNormalSliceChart.productChart_source`). It moves a point `d` of the slice
off the slice along the normal coordinate `u`. It is the product chart up to the boundary
`SymplecticGeometry.IsNormalSliceChart.productChartWithBoundary` restricted to the pairs whose
second component is an interior point of `T` in the source of `e`
(`SymplecticGeometry.IsNormalSliceChart.productChart_def`). -/
noncomputable def productChart : OpenPartialHomeomorph (F × C) T :=
  he.productChartWithBoundary.restrOpen (Prod.snd ⁻¹' (Subtype.val ⁻¹' (e.source ∩ I.interior T)))
    ((he.isOpen_source_inter_interior.preimage continuous_subtypeVal).preimage continuous_snd)

/-- The product chart is the product chart up to the boundary restricted to the pairs whose
second component is an interior point of `T` in the source of `e`. -/
theorem productChart_def :
    he.productChart = he.productChartWithBoundary.restrOpen
      (Prod.snd ⁻¹' (Subtype.val ⁻¹' (e.source ∩ I.interior T)))
      ((he.isOpen_source_inter_interior.preimage continuous_subtypeVal).preimage continuous_snd) :=
  (rfl)

/-- The source of the product chart: the pairs `(u, d)` for which `d` is an interior point of `T`
in the source of `e` and `(u, (e d).2)` lies in the target of `e`. -/
theorem productChart_source :
    he.productChart.source =
      {p : F × C | (p.2 : T) ∈ e.source ∩ I.interior T ∧ (p.1, (e p.2).2) ∈ e.target} := by
  ext p
  rw [productChart_def, OpenPartialHomeomorph.restrOpen_source,
    productChartWithBoundary_source]
  simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage]
  tauto

/-- A pair `(u, d)` lies in the source of the product chart exactly when `d` is an interior point
of `T` in the source of `e` and `(u, (e d).2)` lies in the target of `e`. -/
@[simp]
theorem mem_productChart_source_iff {p : F × C} :
    p ∈ he.productChart.source ↔
      (p.2 : T) ∈ e.source ∩ I.interior T ∧ (p.1, (e p.2).2) ∈ e.target := by
  rw [productChart_source, mem_ofPred_eq]

/-- The product chart agrees with the product chart up to the boundary. -/
theorem coe_productChart : ⇑he.productChart = he.productChartWithBoundary := by
  rw [productChart_def, OpenPartialHomeomorph.coe_restrOpen]

/-- The inverse of the product chart agrees with that of the product chart up to the boundary. -/
theorem coe_productChart_symm : ⇑he.productChart.symm = he.productChartWithBoundary.symm := by
  rw [productChart_def, OpenPartialHomeomorph.coe_restrOpen_symm]

/-- The source of the product chart lies in that of the product chart up to the boundary. -/
theorem productChart_source_subset :
    he.productChart.source ⊆ he.productChartWithBoundary.source := by
  rw [productChart_def, OpenPartialHomeomorph.restrOpen_source]
  exact inter_subset_left

@[simp]
theorem productChart_apply (p : F × C) : he.productChart p = e.symm (p.1, (e p.2).2) := by
  rw [coe_productChart, productChartWithBoundary_apply]

/-- The first component of the inverse of the product chart is the first coordinate of `e`. -/
@[simp]
theorem productChart_symm_apply_fst (y : T) : (he.productChart.symm y).1 = (e y).1 := by
  rw [coe_productChart_symm, productChartWithBoundary_symm_apply_fst]

/-- At a point `y` with `(0, (e y).2)` in the target of `e`, the second component of the inverse
of the product chart is the point `e.symm (0, (e y).2)` of the slice. -/
theorem coe_productChart_symm_apply_snd {y : T} (hy : ((0 : F), (e y).2) ∈ e.target) :
    ((he.productChart.symm y).2 : T) = e.symm (0, (e y).2) := by
  rw [coe_productChart_symm, he.coe_productChartWithBoundary_symm_apply_snd hy]

/-- The target of the product chart: the interior points `y` of `T` in the source of `e` for which
`(0, (e y).2)` lies in the target of `e`. -/
theorem productChart_target :
    he.productChart.target =
      {y : T | y ∈ e.source ∩ I.interior T ∧ ((0 : F), (e y).2) ∈ e.target} := by
  ext y
  have h : y ∈ he.productChart.target ↔ (y ∈ e.source ∧ ((0 : F), (e y).2) ∈ e.target) ∧
      ((he.productChart.symm y).2 : T) ∈ e.source ∩ I.interior T := by
    rw [productChart_def]
    simp [productChartWithBoundary_target]
  have h' (hy : y ∈ e.source) (ht : ((0 : F), (e y).2) ∈ e.target) :
      ((he.productChart.symm y).2 : T) ∈ e.source ∩ I.interior T ↔ y ∈ I.interior T := by
    have hs := e.map_target ht
    rw [he.coe_productChart_symm_apply_snd ht, mem_inter_iff, he.mem_interior_iff _ hs,
      e.right_inv ht, he.mem_interior_iff y hy, and_iff_right hs]
  rw [h, mem_ofPred_eq, mem_inter_iff]
  exact ⟨fun ⟨⟨hy, ht⟩, hi⟩ ↦ ⟨⟨hy, (h' hy ht).1 hi⟩, ht⟩,
    fun ⟨⟨hy, hi⟩, ht⟩ ↦ ⟨⟨hy, ht⟩, (h' hy ht).2 hi⟩⟩

/-- The product chart sends a point of its source into the source of `e`. -/
theorem productChart_mem_source {p : F × C} (hp : p ∈ he.productChart.source) :
    he.productChart p ∈ e.source := by
  rw [coe_productChart]
  exact he.productChartWithBoundary_mem_source (he.productChart_source_subset hp)

/-- On its source, the product chart keeps the first coordinate: the first coordinate of `e` at
the image of `(u, d)` is `u`. -/
theorem apply_productChart_fst {p : F × C} (hp : p ∈ he.productChart.source) :
    (e (he.productChart p)).1 = p.1 := by
  rw [coe_productChart]
  exact he.apply_productChartWithBoundary_fst (he.productChart_source_subset hp)

/-- The product chart sends a point `(0, d)` with `d` in the source of `e` to `d`. -/
theorem productChart_apply_zero {d : C} (hd : (d : T) ∈ e.source) :
    he.productChart (0, d) = d := by
  rw [coe_productChart, he.productChartWithBoundary_apply_zero hd]

/-- A point `(0, d)` lies in the source of the product chart exactly when `d` is an interior point
of `T` in the source of `e`. -/
theorem mk_zero_mem_productChart_source_iff {d : C} :
    ((0 : F), d) ∈ he.productChart.source ↔ (d : T) ∈ e.source ∩ I.interior T := by
  rw [productChart_def, OpenPartialHomeomorph.restrOpen_source, mem_inter_iff,
    mk_zero_mem_productChartWithBoundary_source_iff, mem_preimage, mem_preimage, mem_inter_iff]
  tauto

/-- The product chart takes its values on its source in the manifold interior of `T`: interiority
is decided by the second coordinate of `e`, which the product chart keeps from a point of the
interior. -/
theorem productChart_mem_interior {p : F × C} (hp : p ∈ he.productChart.source) :
    he.productChart p ∈ I.interior T := by
  rw [coe_productChart, he.productChartWithBoundary_mem_interior_iff
    (he.productChart_source_subset hp)]
  exact ((he.mem_productChart_source_iff).1 hp).1.2

/-- The product chart of a normal slice chart transported along a homeomorphism `φ`
(`SymplecticGeometry.IsNormalSliceChart.homeomorph_trans`), followed by `φ`, is the product chart
of the original chart after `g × φ_C`, where `φ_C : C → C` is the restriction of `φ`. -/
theorem apply_productChart_homeomorph_trans (φ : T ≃ₜ T) (g : F ≃ₜ F) (hg : g 0 = 0)
    (hC : ∀ y, φ y ∈ C ↔ y ∈ C) (hint : ∀ y, φ y ∈ I.interior T ↔ y ∈ I.interior T)
    (hν : ∀ y, ν (φ y) = g (ν y)) (φC : C → C) (hφC : ∀ c, (φC c : T) = φ c) (p : F × C) :
    φ ((he.homeomorph_trans φ g hg hC hint hν).productChart p) =
      he.productChart (g p.1, φC p.2) := by
  simp [hφC]

/-- A pair lies in the source of the product chart of a normal slice chart transported along a
homeomorphism `φ` exactly when its image under `g × φ_C` lies in the source of the product chart
of the original chart. -/
theorem mem_productChart_source_homeomorph_trans (φ : T ≃ₜ T) (g : F ≃ₜ F) (hg : g 0 = 0)
    (hC : ∀ y, φ y ∈ C ↔ y ∈ C) (hint : ∀ y, φ y ∈ I.interior T ↔ y ∈ I.interior T)
    (hν : ∀ y, ν (φ y) = g (ν y)) (φC : C → C) (hφC : ∀ c, (φC c : T) = φ c) {p : F × C} :
    p ∈ (he.homeomorph_trans φ g hg hC hint hν).productChart.source ↔
      (g p.1, φC p.2) ∈ he.productChart.source := by
  simp [hφC, hint]

/-- Let `g : T' → T` be an open partial homeomorphism that agrees with `f` on its source, and
suppose that `g` followed by `e` is a normal slice chart of `(ν ∘ f, f⁻¹(C))`
(`SymplecticGeometry.IsNormalSliceChart.trans`). If a pair `p` lies in the source of the product
chart of `g.trans e`, then its image under `id × f_C` lies in the source of the product chart of
`e`, where `f_C : f⁻¹(C) → C` is the restriction of `f`. -/
theorem mem_productChart_source_trans {E₀ H₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀]
    [TopologicalSpace H₀] {I₀ : ModelWithCorners 𝕜 E₀ H₀} {T' : Type*} [TopologicalSpace T']
    [ChartedSpace H₀ T'] {f : T' → T} (g : OpenPartialHomeomorph T' T)
    (hfg : ∀ y ∈ g.source, f y = g y) [Nonempty (f ⁻¹' C)]
    (he' : IsNormalSliceChart I₀ I' (ν ∘ f) (f ⁻¹' C) (g.trans e)) {p : F × f ⁻¹' C}
    (hp : p ∈ he'.productChart.source) :
    (p.1, C.restrictPreimage f p.2) ∈ he.productChart.source := by
  rw [mem_productChart_source_iff] at hp ⊢
  obtain ⟨⟨hps, hpT⟩, hpt, -⟩ := hp
  have hfp : f p.2 = g p.2 := hfg _ hps.1
  simp only [Set.restrictPreimage_coe, hfp, mem_inter_iff]
  refine ⟨⟨hps.2, (he.mem_interior_iff _ hps.2).2 ((he'.mem_interior_iff _ hps).1 hpT)⟩, hpt⟩

/-- Let `g : T' → T` be an open partial homeomorphism that agrees with `f` on its source, and
suppose that `g` followed by `e` is a normal slice chart of `(ν ∘ f, f⁻¹(C))`
(`SymplecticGeometry.IsNormalSliceChart.trans`). On its source, the product chart of `g.trans e`,
followed by `f`, is the product chart of `e` after `id × f_C`, where `f_C : f⁻¹(C) → C` is the
restriction of `f`. -/
theorem apply_productChart_trans {E₀ H₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀]
    [TopologicalSpace H₀] {I₀ : ModelWithCorners 𝕜 E₀ H₀} {T' : Type*} [TopologicalSpace T']
    [ChartedSpace H₀ T'] {f : T' → T} (g : OpenPartialHomeomorph T' T)
    (hfg : ∀ y ∈ g.source, f y = g y) [Nonempty (f ⁻¹' C)]
    (he' : IsNormalSliceChart I₀ I' (ν ∘ f) (f ⁻¹' C) (g.trans e)) {p : F × f ⁻¹' C}
    (hp : p ∈ he'.productChart.source) :
    f (he'.productChart p) = he.productChart (p.1, C.restrictPreimage f p.2) := by
  rw [mem_productChart_source_iff] at hp
  obtain ⟨⟨⟨hpg, -⟩, -⟩, -, hpgt⟩ := hp
  simp only [mem_preimage, OpenPartialHomeomorph.coe_trans, Function.comp_apply] at hpgt
  have hfp : f p.2 = g p.2 := hfg _ hpg
  rw [productChart_apply, productChart_apply, OpenPartialHomeomorph.coe_trans_symm,
    OpenPartialHomeomorph.coe_trans, Function.comp_apply, Function.comp_apply,
    hfg _ (g.map_target hpgt), g.right_inv hpgt]
  simp [hfp]

/-- The product chart `(u, d) ↦ e.symm (u, (e d).2)` of a normal slice chart, as a continuous map
from its source to the manifold interior of `T`. -/
noncomputable def productChartInterior : C(he.productChart.source, I.interior T) :=
  ⟨fun p ↦ ⟨he.productChart p, he.productChart_mem_interior p.property⟩,
    he.productChart.continuousOn.domRestrict.subtype_mk _⟩

@[simp]
theorem coe_productChartInterior_apply (p : he.productChart.source) :
    (he.productChartInterior p : T) = he.productChart p :=
  (rfl)

/-- **The product chart is an open embedding** of its source into the manifold interior of `T`. -/
theorem isOpenEmbedding_productChartInterior : IsOpenEmbedding he.productChartInterior := by
  have h := he.productChart.isOpenEmbedding_restrict
  exact h.codRestrict _ _

/-- The product chart sends the point `(0, x)` of its source to `x`. -/
theorem productChartInterior_mk_zero {x : C} (hx : (x : T) ∈ e.source)
    (hxT : (x : T) ∈ I.interior T) :
    he.productChartInterior ⟨((0 : F), x), he.mk_zero_mem_productChart_source_iff.2 ⟨hx, hxT⟩⟩ =
      ⟨x, hxT⟩ :=
  Subtype.ext ((he.coe_productChartInterior_apply _).trans (he.productChart_apply_zero hx))

/-- The only point of the source of the product chart that it sends to `x` is `(0, x)`. -/
theorem productChartInterior_preimage_singleton {x : C} (hx : (x : T) ∈ e.source)
    (hxT : (x : T) ∈ I.interior T) :
    he.productChartInterior ⁻¹' {⟨x, hxT⟩} ⊆
      {⟨((0 : F), x), he.mk_zero_mem_productChart_source_iff.2 ⟨hx, hxT⟩⟩} := fun _ hq ↦
  he.isOpenEmbedding_productChartInterior.injective
    ((mem_singleton_iff.1 hq).trans (he.productChartInterior_mk_zero hx hxT).symm)

/-- **The product chart read through `id × j` sends only the base point to `x`.** Let `j : X → C`
send no point other than `x₀` to `x`, let `U ⊆ F × X` contain `(0, x₀)` and be mapped into the
source of the product chart by `id × j`, and let `g : U → T°` be the product chart after
`id × j`. Then the only point of `U` that `g` sends to `x` is `(0, x₀)`. -/
theorem preimage_singleton_subset_of_coe_eq_productChart {x : C} (hx : (x : T) ∈ e.source)
    (hxT : (x : T) ∈ I.interior T) {X : Type*} (j : X → C) {x₀ : X} (hj : j ⁻¹' {x} ⊆ {x₀})
    {U : Set (F × X)} (hx₀U : ((0 : F), x₀) ∈ U)
    (hUj : ∀ p ∈ U, (p.1, j p.2) ∈ he.productChart.source) (g : U → I.interior T)
    (hgj : ∀ p : U, (g p : T) = he.productChart ((p : F × X).1, j (p : F × X).2)) :
    g ⁻¹' {⟨x, hxT⟩} ⊆ {⟨((0 : F), x₀), hx₀U⟩} := fun p hp ↦ by
  -- the point `(p.1, j p.2)` of the source goes to `x` under the product chart, so it is `(0, x)`
  have hq : he.productChartInterior ⟨_, hUj p p.property⟩ = ⟨x, hxT⟩ :=
    Subtype.ext ((he.coe_productChartInterior_apply _).trans
      ((hgj p).symm.trans (congrArg Subtype.val (mem_singleton_iff.1 hp))))
  obtain ⟨h1, h2⟩ := Prod.mk.inj
    (congrArg Subtype.val (he.productChartInterior_preimage_singleton hx hxT
      (mem_singleton_iff.2 hq)))
  exact mem_singleton_iff.2 (Subtype.ext (Prod.ext h1 (hj h2)))

end IsNormalSliceChart

section Metric

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {T : Type*} [TopologicalSpace T] [ChartedSpace H T]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} {F : Type*} [PseudoMetricSpace F] [Zero F]
  {ν : T → F} {C : Set T} {e : OpenPartialHomeomorph T (F × H')}
  (he : IsNormalSliceChart I I' ν C e) [Nonempty C]

namespace IsNormalSliceChart

open Metric

include he in
/-- **A closed ball times a compact neighbourhood inside the product chart.** Let `z` be a point
of the slice in the source of `e`, and `K` a compact neighbourhood of `z` in `C`, with `T` an
`R1Space`. Then `K` contains a compact neighbourhood `K₁` of `z` in `C` such that, for some
`r > 0`, the product `closedBall 0 r ×ˢ K₁`, with the ball taken in `F`, lies in the
source of the product chart up to the boundary. -/
theorem exists_closedBall_prod_subset_productChartWithBoundary_source [R1Space T] {z : C}
    (hz : (z : T) ∈ e.source) {K : Set C} (hK : IsCompact K) (hKz : K ∈ 𝓝 z) :
    ∃ K₁ ⊆ K, IsCompact K₁ ∧ K₁ ∈ 𝓝 z ∧ ∃ r : ℝ, 0 < r ∧
      closedBall (0 : F) r ×ˢ K₁ ⊆ he.productChartWithBoundary.source := by
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1
    (he.productChartWithBoundary.open_source.mem_nhds
      (he.mk_zero_mem_productChartWithBoundary_source_iff.2 hz))
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 hU
  obtain ⟨K₁, hK₁z, hK₁, hK₁KV⟩ := exists_mem_nhds_isCompact_mapsTo_of_isCompact_mem_nhds
    continuous_id (Filter.inter_mem hKz hV) hK hKz
  exact ⟨K₁, fun y hy ↦ (hK₁KV hy).1, hK₁, hK₁z, r, hr,
    fun p hp ↦ hUV ⟨hrU hp.1, (hK₁KV hp.2).2⟩⟩

include he in
/-- **A closed ball times a neighbourhood inside the product chart, landing in an open set.** Let
`z` be a point of the slice in the source of `e`, and `U` an open neighbourhood of `z` in `T`.
Then for some `r > 0` and some neighbourhood `v` of `z` in `C`, the product
`closedBall 0 r ×ˢ v`, with the ball taken in `F`, lies in the source of the product chart up to
the boundary, which sends it into `U`. -/
theorem exists_closedBall_prod_subset_inter_preimage {z : C} (hz : (z : T) ∈ e.source)
    {U : Set T} (hU : IsOpen U) (hzU : (z : T) ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ∃ v ∈ 𝓝 z, closedBall (0 : F) r ×ˢ v ⊆
      he.productChartWithBoundary.source ∩ he.productChartWithBoundary ⁻¹' U := by
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1
    ((he.productChartWithBoundary.continuousOn.isOpen_inter_preimage
      he.productChartWithBoundary.open_source hU).mem_nhds
      ⟨he.mk_zero_mem_productChartWithBoundary_source_iff.2 hz, by
        rw [mem_preimage, he.productChartWithBoundary_apply_zero hz]; exact hzU⟩)
  obtain ⟨r, hr, hru⟩ := nhds_basis_closedBall.mem_iff.1 hu
  exact ⟨r, hr, v, hv, fun p hp ↦ huv ⟨hru hp.1, hp.2⟩⟩

end IsNormalSliceChart

end Metric

section Interior

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {T : Type*} [TopologicalSpace T] [ChartedSpace H T]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} {F : Type*} [TopologicalSpace F] [Zero F]
  {ν : T → F} {C : Set T} {e : OpenPartialHomeomorph T (F × H')}
  (h : IsNormalCoordinate I I' ν C) (he : IsNormalSliceChart I I' ν C e)

namespace IsNormalCoordinate

variable (e) in
/-- The open set `V_e` of the points of the manifold interior `C°` of the slice, for the charts
`IsNormalCoordinate.chartedSpace`, that lie in the source of `e`. -/
def interiorSliceSource :
    letI := h.chartedSpace
    Opens (I'.interior C) :=
  letI := h.chartedSpace
  ⟨{y | ((y : C) : T) ∈ e.source},
    e.open_source.preimage (continuous_subtypeVal.comp continuous_subtypeVal)⟩

@[simp]
theorem mem_interiorSliceSource_iff
    (y : letI := h.chartedSpace; I'.interior C) :
    y ∈ h.interiorSliceSource e ↔ ((y : C) : T) ∈ e.source :=
  Iff.rfl

/-- The open sets `V_e` of the normal slice charts `IsNormalCoordinate.chart` at the points of
the manifold interior `C°` of the slice cover `C°`. -/
theorem isOpenCover_interiorSliceSource :
    letI := h.chartedSpace
    IsOpenCover fun y : I'.interior C ↦ h.interiorSliceSource (h.chart (y : C)) :=
  letI := h.chartedSpace
  .of_forall_exists_mem fun y ↦ ⟨y, h.mem_chart_source (y : C)⟩

end IsNormalCoordinate

namespace IsNormalSliceChart

variable [Nonempty C]

include he in
/-- The open set `W' ⊆ F × C°` of the points `(u, y)` such that `(u, y)` lies in the source of
the product chart `IsNormalSliceChart.productChart` of `e`, where `C°` is the manifold interior of
the slice for the charts `IsNormalCoordinate.chartedSpace`. -/
noncomputable def productChartInteriorSource :
    letI := h.chartedSpace
    Opens (F × I'.interior C) :=
  letI := h.chartedSpace
  ⟨Prod.map id Subtype.val ⁻¹' he.productChart.source,
    he.productChart.open_source.preimage (continuous_id.prodMap continuous_subtypeVal)⟩

@[simp]
theorem mem_productChartInteriorSource_iff
    (p : letI := h.chartedSpace; F × I'.interior C) :
    p ∈ productChartInteriorSource h he ↔ (p.1, (p.2 : C)) ∈ he.productChart.source :=
  Iff.rfl

/-- The product chart `(u, y) ↦ e.symm (u, (e y).2)` on `W' ⊆ F × C°`, as a continuous map to
the manifold interior `T°` of `T`. -/
noncomputable def productChartInteriorSlice :
    letI := h.chartedSpace
    C(productChartInteriorSource h he, I.interior T) :=
  letI := h.chartedSpace
  he.productChartInterior.comp
    (((ContinuousMap.id F).prodMap (ContinuousMap.subtypeVal (I'.interior C))).restrictPreimage
      he.productChart.source)

@[simp]
theorem coe_productChartInteriorSlice_apply (p : productChartInteriorSource h he) :
    letI := h.chartedSpace
    (productChartInteriorSlice h he p : T) =
      he.productChart ((p : F × I'.interior C).1, ((p : F × I'.interior C).2 : C)) :=
  he.coe_productChartInterior_apply _

variable [FiniteDimensional 𝕜 E'] in
/-- **The product chart on `W' ⊆ F × C°` is an open embedding** into `T°`. -/
theorem isOpenEmbedding_productChartInteriorSlice :
    IsOpenEmbedding (productChartInteriorSlice h he) := by
  let := h.chartedSpace
  refine he.isOpenEmbedding_productChartInterior.comp ?_
  -- the map `W' → W` is the restriction of the open embedding `F × C° → F × C`
  have hι : IsOpenEmbedding (Prod.map (id : F → F) (Subtype.val : I'.interior C → C)) :=
    IsOpenEmbedding.id.prodMap
      (I'.isOpen_interior_of_finiteDimensional C).isOpenEmbedding_subtypeVal
  exact hι.restrictPreimage he.productChart.source

include he in
theorem mk_zero_mem_productChartInteriorSource
    (y : letI := h.chartedSpace; I'.interior C)
    (hy : y ∈ h.interiorSliceSource e) :
    ((0 : F), y) ∈ productChartInteriorSource h he :=
  he.mk_zero_mem_productChart_source_iff.2 ⟨hy, (h.mem_interior_iff y.val).1 y.property⟩

/-- The only point of `W' ⊆ F × C°` that the product chart sends to a point `y` of `C°` in the
source of `e` is `(0, y)`. -/
theorem productChartInteriorSlice_preimage_singleton
    (y : letI := h.chartedSpace; I'.interior C)
    (hx : ((y : C) : T) ∈ e.source) (hxT : ((y : C) : T) ∈ I.interior T) :
    productChartInteriorSlice h he ⁻¹' {⟨y, hxT⟩} ⊆
      {⟨((0 : F), y), mk_zero_mem_productChartInteriorSource h he y
        ((h.mem_interiorSliceSource_iff y).2 hx)⟩} :=
  letI := h.chartedSpace
  he.preimage_singleton_subset_of_coe_eq_productChart hx hxT Subtype.val
    (fun _ hz ↦ mem_singleton_iff.2 (Subtype.ext hz)) _
    (fun p hp ↦ (mem_productChartInteriorSource_iff h he p).1 hp) _
    (coe_productChartInteriorSlice_apply h he)

/-- The zero section `y ↦ (0, y)` from `V_e` to `W' ⊆ F × C°`. -/
noncomputable def zeroSectionInteriorSlice :
    letI := h.chartedSpace
    C(h.interiorSliceSource e, productChartInteriorSource h he) :=
  letI := h.chartedSpace
  ⟨fun y ↦ ⟨((0 : F), y), mk_zero_mem_productChartInteriorSource h he y y.property⟩,
    by fun_prop⟩

@[simp]
theorem coe_zeroSectionInteriorSlice_apply (y : h.interiorSliceSource e) :
    letI := h.chartedSpace
    (zeroSectionInteriorSlice h he y : F × I'.interior C) = ((0 : F), (y : I'.interior C)) :=
  (rfl)

end IsNormalSliceChart

end Interior

section Boundary

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {T : Type*} [TopologicalSpace T] [ChartedSpace H T]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} {F : Type*} [TopologicalSpace F] [Zero F]
  {ν : T → F} {C : Set T} {e : OpenPartialHomeomorph T (F × H')}
  (h : IsNormalCoordinate I I' ν C) (he : IsNormalSliceChart I I' ν C e) [Nonempty C]

namespace IsNormalSliceChart

include h in
/-- The product chart up to the boundary maps the pairs `(u, d)` of its source with `d` in the
manifold boundary of the slice exactly onto the points of its target in the manifold boundary of
`T`, for the charts `IsNormalCoordinate.chartedSpace` of the slice. -/
theorem isImage_boundary_slice :
    letI := h.chartedSpace
    he.productChartWithBoundary.IsImage (univ ×ˢ I'.boundary C) (I.boundary T) := by
  rw [univ_prod, h.boundary_eq]
  exact he.isImage_boundary

include h in
/-- **The preimage of the boundary under the product chart up to the boundary**: within its source,
it is the set of pairs `(u, d)` with `d` in the manifold boundary of the slice, for the charts
`IsNormalCoordinate.chartedSpace`. -/
theorem source_inter_preimage_boundary_productChartWithBoundary :
    letI := h.chartedSpace
    he.productChartWithBoundary.source ∩ he.productChartWithBoundary ⁻¹' I.boundary T =
      he.productChartWithBoundary.source ∩ (univ ×ˢ I'.boundary C) :=
  (isImage_boundary_slice h he).preimage_eq

include h in
/-- The product chart up to the boundary, restricted to its source, pulls the manifold boundary of
`T` back to the pairs `(u, d)` with `d` in the manifold boundary of the slice, for the charts
`IsNormalCoordinate.chartedSpace`. This is the hypothesis on the boundaries of
`TauCeti.singularHomologyComplUnionIsoOfIsOpenEmbedding` for this chart. -/
theorem sourceRestrict_preimage_boundary_productChartWithBoundary :
    letI := h.chartedSpace
    he.productChartWithBoundary.sourceRestrict ⁻¹' I.boundary T =
      Subtype.val ⁻¹' (Prod.snd ⁻¹' I'.boundary C) := by
  ext p
  rw [mem_preimage, OpenPartialHomeomorph.sourceRestrict_apply,
    isImage_boundary_slice h he p.property, univ_prod, mem_preimage, mem_preimage, mem_preimage]

include h in
/-- Each point of the image `Ψ '' (D ×ˢ K)` under the product chart up to the boundary `Ψ` that
does not lie on the manifold boundary of `T` is `Ψ (u, d)` for some `u ∈ D` and some `d ∈ K`
off the manifold boundary of the slice, for the charts `IsNormalCoordinate.chartedSpace`. -/
theorem exists_eq_productChartWithBoundary_of_mem_image {D : Set F} {K : Set C}
    (hDK : D ×ˢ K ⊆ he.productChartWithBoundary.source) {t : T}
    (ht : t ∈ he.productChartWithBoundary '' (D ×ˢ K)) (htB : t ∉ I.boundary T) :
    letI := h.chartedSpace
    ∃ u ∈ D, ∃ d ∈ K, d ∉ I'.boundary C ∧ he.productChartWithBoundary (u, d) = t := by
  obtain ⟨⟨u, d⟩, hud, rfl⟩ := ht
  exact ⟨u, hud.1, d, hud.2,
    fun hd ↦ htB ((isImage_boundary_slice h he (hDK hud)).2 ⟨mem_univ u, hd⟩), rfl⟩

include h in
/-- Conversely, for `u ∈ D` and `d ∈ K` off the manifold boundary of the slice, with `D ×ˢ K`
inside the source of the product chart up to the boundary `Ψ`, the point `Ψ (u, d)` lies in the
image `Ψ '' (D ×ˢ K)` and off the manifold boundary of `T`, for the charts
`IsNormalCoordinate.chartedSpace`. -/
theorem productChartWithBoundary_apply_notMem_compl_image_union_boundary {D : Set F}
    {K : Set C} (hDK : D ×ˢ K ⊆ he.productChartWithBoundary.source) {u : F} (hu : u ∈ D)
    {d : C} (hd : d ∈ K) (hdB : letI := h.chartedSpace; d ∉ I'.boundary C) :
    letI := h.chartedSpace
    he.productChartWithBoundary (u, d) ∉
      (he.productChartWithBoundary '' (D ×ˢ K))ᶜ ∪ I.boundary T := by
  rintro (ht | ht)
  · exact ht (mem_image_of_mem _ (mk_mem_prod hu hd))
  · exact hdB ((isImage_boundary_slice h he (hDK (mk_mem_prod hu hd))).1 ht).2

include h in
/-- A point `x ∈ K` of the slice in the manifold interior of `T` lies in the image
`Ψ '' (D ×ˢ K)` under the product chart up to the boundary `Ψ`, for `D ∋ 0` with `D ×ˢ K` inside
the source of `Ψ`, and off the manifold boundary of `T`. -/
theorem coe_notMem_compl_image_productChartWithBoundary_union_boundary {D : Set F} {K : Set C}
    (hDK : D ×ˢ K ⊆ he.productChartWithBoundary.source) (h0 : (0 : F) ∈ D) {x : C}
    (hxK : x ∈ K) (hxT : (x : T) ∈ I.interior T) :
    (x : T) ∉ (he.productChartWithBoundary '' (D ×ˢ K))ᶜ ∪ I.boundary T := by
  have := productChartWithBoundary_apply_notMem_compl_image_union_boundary h he hDK h0 hxK
    (h.notMem_boundary_of_coe_mem_interior hxT)
  rwa [he.productChartWithBoundary_apply_zero (he.coe_mem_source_of_prod_subset hDK h0 hxK)]
    at this

end IsNormalSliceChart

end Boundary

section FiniteDimensional


variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {T : Type*} [TopologicalSpace T]
  [ChartedSpace H T] {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ν : T → F} {C : Set T} {e : OpenPartialHomeomorph T (F × H')}

namespace IsNormalSliceChart

/-- **The dimension count of a normal slice chart.** If the source of a normal slice chart `e` is
nonempty, the dimension of the model of `T` is the sum of the dimensions of the normal space `F`
and of the model of the slice. This is invariance of dimension for `e`, and holds for any open
partial homeomorphism from `T` to `F × H'`. -/
theorem finrank_eq_add (_he : IsNormalSliceChart I I' ν C e) {x : T} (hx : x ∈ e.source) :
    Module.finrank ℝ E = Module.finrank ℝ F + Module.finrank ℝ E' := by
  rw [OpenPartialHomeomorph.finrank_eq_of_chartedSpace e I (𝓘(ℝ, F).prod I') ⟨x, hx⟩,
    Module.finrank_prod]

end IsNormalSliceChart

/-- **The dimension count of a normal coordinate.** If the slice `C` cut out by a normal
coordinate is nonempty, the dimension of the model of `T` is the sum of the dimensions of the
normal space `F` and of the model of the slice: a point of `C` lies in the source of a normal
slice chart (`IsNormalSliceChart.finrank_eq_add`). -/
theorem IsNormalCoordinate.finrank_eq_add [Nonempty C] (h : IsNormalCoordinate I I' ν C) :
    Module.finrank ℝ E = Module.finrank ℝ F + Module.finrank ℝ E' := by
  obtain ⟨x⟩ := ‹Nonempty C›
  exact (h.isNormalSliceChart_chart x).finrank_eq_add (h.mem_chart_source x)

end FiniteDimensional

end SymplecticGeometry

end
