/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.CrossOpenEmbedding
public import SymplecticGeometry.Geometry.Manifold.LocallyFlat.NormalProduct
import SymplecticGeometry.Topology.OpenPartialHomeomorph.SourceRestrict
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Basic

/-!
# The cross product carried into a slice chart at a boundary point

Let `e` be a normal slice chart (`SymplecticGeometry.IsNormalSliceChart`) of the slice `C ⊆ T`
cut out by a normal coordinate `ν : T → F`, with `F` a real normed space of dimension `r`, and
let `Ψ = SymplecticGeometry.IsNormalSliceChart.productChartWithBoundary`, the open partial
homeomorphism `(u, d) ↦ e.symm (u, (e d).2)` from `F × C` to `T`, which reaches the points of the
slice on the manifold boundary of `T`. Let `z` be a point of `C` in the source of `e`.

* Every compact neighbourhood `K` of `z` in `C` contains a compact neighbourhood `K₁` of `z` with
  `D ×ˢ K₁` inside the source of `Ψ` for some closed ball `D` of positive radius about `0` in
  `F`
  (`IsNormalSliceChart.exists_closedBall_prod_subset_productChartWithBoundary_source`).
  A class of `H_(n+1)(C, (C ∖ K) ∪ ∂C)` moves to `K₁` by the map of pairs induced by the
  identity of `C`.
* For such `D` and `K₁`, the set `K' = Ψ '' (D ×ˢ K₁)` is compact
  (`SymplecticGeometry.IsNormalSliceChart.isCompact_image_productChartWithBoundary`) and, when
  `D` and `K₁` are neighbourhoods of `0` and of `z`, a neighbourhood of `z` in `T`
  (`SymplecticGeometry.IsNormalSliceChart.image_mem_nhds_productChartWithBoundary`).
* For the charts `SymplecticGeometry.IsNormalCoordinate.chartedSpace` of the slice, the map

  `H_p(F, F ∖ {0}; k) ⊗ H_q(C, (C ∖ K) ∪ ∂C; k) ⟶ H_(p+q)(T, (T ∖ K') ∪ ∂T; k)`

  (`SymplecticGeometry.IsNormalSliceChart.productChartWithBoundaryCross`) lifts a class `a` at
  the origin to `D`, through the inverse of the restriction `H_p(F, F ∖ D) ⟶ H_p(F, F ∖ {0})`,
  an isomorphism since `D` is star-convex about `0` (Tau Ceti's
  `TauCeti.isIso_singularHomologyMap_compl_of_starConvex`), then takes the cross product with a
  class `α` of `C` carried into `T` along `Ψ` restricted to its source
  (`SymplecticGeometry.singularHomologyCrossComplUnionOfIsOpenEmbedding`, with `X = F`, `Y = C`,
  `P = D`, `Q = K`, `B = ∂C` and `B' = ∂T`, the preimage of `∂T` being given by
  `IsNormalSliceChart.sourceRestrict_preimage_boundary_productChartWithBoundary`),
  and multiplies the coefficients `k ⊗ k` by the left unitor. Its value at `a ⊗ α`, with `a` in
  degree `r` and `α` in degree `n + 1`, is the class `β ∈ H_(r+n+1)(T, (T ∖ K') ∪ ∂T; k)` of the
  product of `a` and `α`. The normal factor comes first, as in [Pardon2016], Remark 4.4.1.

## Main definitions

* `SymplecticGeometry.IsNormalSliceChart.productChartWithBoundaryCross`: the cross product with a
  class at the origin of `F`, carried into `T` by the product chart up to the boundary.

## Main results

* `IsNormalSliceChart.exists_closedBall_prod_subset_productChartWithBoundary_source`:
  the choice of `D` and of the smaller compact neighbourhood `K₁`.
* `SymplecticGeometry.IsNormalSliceChart.isCompact_image_productChartWithBoundary` and
  `SymplecticGeometry.IsNormalSliceChart.image_mem_nhds_productChartWithBoundary`: `K'` is a
  compact neighbourhood of `z` in `T`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition A.6.2
  and Section 4.1, Remark 4.4.1 (the normal factor written first).
* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.B: the cross product.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Set Topology Metric TauCeti

universe w

namespace SymplecticGeometry

namespace IsNormalSliceChart

section Topology

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {T : Type*} [TopologicalSpace T] [ChartedSpace H T]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {F : Type*} [PseudoMetricSpace F] [Zero F]
  {ν : T → F} {C : Set T} {e : OpenPartialHomeomorph T (F × H')}
  (he : IsNormalSliceChart I I' ν C e) [Nonempty C]
include he

/-- **A closed ball times a compact neighbourhood inside the product chart.** Let `z` be a point
of the slice in the source of `e`, and `K` a compact neighbourhood of `z` in `C`, with `T`
Hausdorff. Then `K` contains a compact neighbourhood `K₁` of `z` in `C` such that, for some
`r > 0`, the product of the closed ball of radius `r` about `0` in `F` with `K₁` lies in the
source of the product chart up to the boundary. -/
theorem exists_closedBall_prod_subset_productChartWithBoundary_source [T2Space T] {z : C}
    (hz : (z : T) ∈ e.source) {K : Set C} (hK : IsCompact K) (hKz : K ∈ 𝓝 z) :
    ∃ K₁ ⊆ K, IsCompact K₁ ∧ K₁ ∈ 𝓝 z ∧ ∃ r : ℝ, 0 < r ∧
      closedBall (0 : F) r ×ˢ K₁ ⊆ he.productChartWithBoundary.source := by
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1
    (he.productChartWithBoundary.open_source.mem_nhds
      (he.mk_zero_mem_productChartWithBoundary_source_iff.2 hz))
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 hU
  -- Separate `z` from the compact set of points of `K` off the interior `O` of `K ∩ V`; the
  -- points of `K` outside the open set `B` around that compact set form `K₁`.
  set O := interior (K ∩ V)
  have hzO : z ∈ O := mem_interior_iff_mem_nhds.2 (Filter.inter_mem hKz hV)
  obtain ⟨U', B, hU', hB, hzU', hAB, hUB⟩ := SeparatedNhds.of_isCompact_isCompact
    isCompact_singleton (hK.diff isOpen_interior) (disjoint_singleton_left.2 fun h ↦ h.2 hzO)
  refine ⟨K \ B, sdiff_subset, hK.diff hB, ?_, r, hr, ?_⟩
  · exact Filter.mem_of_superset (Filter.inter_mem hKz (hU'.mem_nhds (hzU' rfl)))
      fun y hy ↦ ⟨hy.1, disjoint_left.1 hUB hy.2⟩
  · rintro ⟨u, y⟩ ⟨hu, hy⟩
    have hyO : y ∈ O := by_contra fun h ↦ hy.2 (hAB ⟨hy.1, h⟩)
    exact hUV ⟨hrU hu, (interior_subset hyO).2⟩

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

end Topology

section Cross

variable (k : Type w) [CommRing k]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {T : Type w} [TopologicalSpace T] [T2Space T] [ChartedSpace H T]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {ν : T → F} {C : Set T} {e : OpenPartialHomeomorph T (F × H')}
  (h : IsNormalCoordinate I I' ν C) (he : IsNormalSliceChart I I' ν C e) [Nonempty C]

/-- **The cross product carried into `T` by the product chart up to the boundary.** Let `D` be
the closed ball of radius `r ≥ 0` about `0` in `F` and `K` a compact subset of the slice with
`D ×ˢ K` inside the source of the product chart `Ψ` up to the boundary, and let
`K' = Ψ '' (D ×ˢ K)`. With the charts `IsNormalCoordinate.chartedSpace` of the slice, this is the
map `H_p(F, F ∖ {0}; k) ⊗ H_q(C, (C ∖ K) ∪ ∂C; k) ⟶ H_n(T, (T ∖ K') ∪ ∂T; k)`, for
`p + q = n`, made of the inverse of the restriction `H_p(F, F ∖ D) ⟶ H_p(F, F ∖ {0})` on the
first factor, the cross product of pairs carried along `Ψ` restricted to its source
(`singularHomologyCrossComplUnionOfIsOpenEmbedding`), and the multiplication `k ⊗ k ⟶ k` of the
coefficients by the left unitor. -/
def productChartWithBoundaryCross {r : ℝ} (hr : 0 ≤ r) {K : Set C} (hK : IsCompact K)
    (hDK : closedBall (0 : F) r ×ˢ K ⊆ he.productChartWithBoundary.source)
    (p q n : ℕ) (hpq : p + q = n) :
    letI := h.chartedSpace
    localHomology (ModuleCat.of k k) ({0} : Set F) p ⊗
        (TopPair.ofSubset (X := TopCat.of C) (Kᶜ ∪ I'.boundary C)).singularHomology
          (ModuleCat.of k k) q ⟶
      (TopPair.ofSubset (X := TopCat.of T)
        ((he.productChartWithBoundary '' (closedBall 0 r ×ˢ K))ᶜ ∪ I.boundary T)).singularHomology
          (ModuleCat.of k k) n :=
  letI := h.chartedSpace
  haveI := isIso_singularHomologyMap_compl_of_starConvex (ModuleCat.of k k)
    ((convex_closedBall (0 : F) r).starConvex (mem_closedBall_self hr))
    (mem_closedBall_self hr) isBounded_closedBall p
  (inv (TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of F))
      (compl_subset_compl.2 (singleton_subset_iff.2 (mem_closedBall_self hr))))
      (ModuleCat.of k k) p) ▷ _) ≫
    singularHomologyCrossComplUnionOfIsOpenEmbedding (𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k))
      he.productChartWithBoundary.open_source he.productChartWithBoundary.sourceRestrict
      he.productChartWithBoundary.isOpenEmbedding_sourceRestrict
      (isClosed_closedBall.prod hK.isClosed) hDK
      (he.productChartWithBoundary.sourceRestrict_preimage_image hDK)
      (isCompact_image_productChartWithBoundary he (isCompact_closedBall 0 r) hK hDK).isClosed
      (he.productChartWithBoundary.image_subset_range_sourceRestrict hDK)
      (sourceRestrict_preimage_boundary_productChartWithBoundary h he) p q n hpq ≫
    TopPair.singularHomologyCoefficientMap (λ_ (𝟙_ (ModuleCat.{w} k))).hom _ n

/-- `productChartWithBoundaryCross` is the inverse of the restriction from the closed ball to
the origin on the first factor, followed by `singularHomologyCrossComplUnionOfIsOpenEmbedding`
along the product chart restricted to its source, and by the multiplication of the coefficients
by the left unitor. -/
theorem productChartWithBoundaryCross_def {r : ℝ} (hr : 0 ≤ r) {K : Set C} (hK : IsCompact K)
    (hDK : closedBall (0 : F) r ×ˢ K ⊆ he.productChartWithBoundary.source)
    (p q n : ℕ) (hpq : p + q = n) :
    productChartWithBoundaryCross k h he hr hK hDK p q n hpq =
      letI := h.chartedSpace
      haveI := isIso_singularHomologyMap_compl_of_starConvex (ModuleCat.of k k)
        ((convex_closedBall (0 : F) r).starConvex (mem_closedBall_self hr))
        (mem_closedBall_self hr) isBounded_closedBall p
      (inv (TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of F))
          (compl_subset_compl.2 (singleton_subset_iff.2 (mem_closedBall_self hr))))
          (ModuleCat.of k k) p) ▷ _) ≫
        singularHomologyCrossComplUnionOfIsOpenEmbedding (𝟙_ (ModuleCat.{w} k))
          (𝟙_ (ModuleCat.{w} k))
          he.productChartWithBoundary.open_source he.productChartWithBoundary.sourceRestrict
          he.productChartWithBoundary.isOpenEmbedding_sourceRestrict
          (isClosed_closedBall.prod hK.isClosed) hDK
          (he.productChartWithBoundary.sourceRestrict_preimage_image hDK)
          (isCompact_image_productChartWithBoundary he (isCompact_closedBall 0 r) hK hDK).isClosed
          (he.productChartWithBoundary.image_subset_range_sourceRestrict hDK)
          (sourceRestrict_preimage_boundary_productChartWithBoundary h he) p q n hpq ≫
        TopPair.singularHomologyCoefficientMap (λ_ (𝟙_ (ModuleCat.{w} k))).hom _ n :=
  (rfl)

end Cross

end IsNormalSliceChart

end SymplecticGeometry

end
