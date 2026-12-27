/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.CrossAt
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.CrossOpenEmbedding
public import SymplecticGeometry.Geometry.Manifold.LocallyFlat.HalfSpaceBoundary
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Stalk
import SymplecticGeometry.Topology.OpenPartialHomeomorph.SourceRestrict
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Coefficients
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Basic

/-!
# The cross product carried into a slice chart at a boundary point

Let `e` be a normal slice chart (`SymplecticGeometry.IsNormalSliceChart`) of the slice `C ⊆ T`
cut out by a normal coordinate `ν : T → F`, with `F` a finite-dimensional real normed space, and
let `Ψ = SymplecticGeometry.IsNormalSliceChart.productChartWithBoundary`, the open partial
homeomorphism `(u, d) ↦ e.symm (u, (e d).2)` from `F × C` to `T`, which reaches the points of the
slice on the manifold boundary of `T`.

Let `D` be a closed ball about `0` in `F` and `K` a compact subset of `C` with `D ×ˢ K` inside
the source of `Ψ`; the file of `Ψ` shows that such `D` and `K` exist around each point of `C` in
the source of `e`
(`IsNormalSliceChart.exists_closedBall_prod_subset_productChartWithBoundary_source`),
and that `K' = Ψ '' (D ×ˢ K)` is compact
(`SymplecticGeometry.IsNormalSliceChart.isCompact_image_productChartWithBoundary`). For the
charts `SymplecticGeometry.IsNormalCoordinate.chartedSpace` of the slice, the map

`H_p(F, F ∖ {0}; k) ⊗ H_q(C, (C ∖ K) ∪ ∂C; k) ⟶ H_(p+q)(T, (T ∖ K') ∪ ∂T; k)`

(`SymplecticGeometry.IsNormalSliceChart.productChartWithBoundaryCross`) lifts a class `a` at
the origin to `D`, through the inverse of the restriction `H_p(F, F ∖ D) ⟶ H_p(F, F ∖ {0})`,
an isomorphism since `D` is star-convex about `0` (Tau Ceti's
`TauCeti.isIso_singularHomologyMap_compl_of_starConvex`), then takes the cross product with a
class `α` of `C` carried into `T` along `Ψ` restricted to its source
(`SymplecticGeometry.singularHomologyCrossComplUnionOfIsOpenEmbedding`, with `X = F`, `Y = C`,
`P = D`, `Q = K`, `B = ∂C` and `B' = ∂T`, the preimage of `∂T` being given by
`IsNormalSliceChart.sourceRestrict_preimage_boundary_productChartWithBoundary`),
and multiplies the coefficients `k ⊗ k` by the left unitor. The normal factor comes first, as in
[Pardon2016], Remark 4.4.1.

At a point `Ψ (u, d)` with `u ∈ D` and `d ∈ K ∖ ∂C`, this map followed by the restriction to the
local homology of `T` is the restriction of the lifted class to `u` tensored with the restriction
to `d`, then the cross product at the point `(u, d)` (`SymplecticGeometry.localHomologyMulCrossAt`),
carried into `T` by the excision isomorphisms at a point along the inclusion of the source of `Ψ`
and along `Ψ`
(`SymplecticGeometry.IsNormalSliceChart.productChartWithBoundaryCross_comp_ofSubsetMap_id`). It is
read off the chart-free reading
`SymplecticGeometry.singularHomologyCrossComplUnionOfIsOpenEmbedding_comp_ofSubsetMap_id`, with the
change of coefficients moved past the maps of local homology. Every point of `K'` off `∂T`, which
includes every interior point of `T` in the interior of `K'`, is such a point `Ψ (u, d)`
(`SymplecticGeometry.IsNormalSliceChart.exists_eq_productChartWithBoundary_of_mem_image`).

A point `x ∈ K` of the slice in the source of `e` is `Ψ (0, x)`. If it lies in the manifold
interior `T°` of `T`, the reading there can be put in the form that the stalk isomorphisms of the
slice use. In the degrees `dim F`, `dim C` and `dim T`, the map followed by the restriction to `x`
is the restriction of the second factor to `x`, then the cross product at `(0, x)`, then the
isomorphism `SymplecticGeometry.IsNormalSliceChart.localHomologyProductChartIso` into the local
homology of `T°` at `x`, and last the excision of `T° ⊆ T`
(`productChartWithBoundaryCross_comp_ofSubsetMap_id_eq_localHomologyProductChartIso`, in the
namespace `SymplecticGeometry.IsNormalSliceChart`).

The same construction for the restriction of `Ψ` to the points of its source over `∂C`, which
lands in `∂T`, gives the boundary companion
`H_p(F, F ∖ {0}; k) ⊗ H_q(∂C, ∂C ∖ K; k) ⟶ H_(p+q)(∂T, ∂T ∖ K'; k)`
(`SymplecticGeometry.IsNormalSliceChart.productChartWithBoundaryCrossBoundary`). Its reading in
local homology at the point of `∂T` that the restricted chart gives to `(u, d)`, for `u ∈ D` and
`d ∈ K ∩ ∂C`, has the same shape as the interior one, the excisions now being taken along the
restricted chart and its source
(`productChartWithBoundaryCrossBoundary_comp_ofSubsetMap_id`, in the namespace
`SymplecticGeometry.IsNormalSliceChart`). When `T` and `C` are charted on half-spaces, the
restriction of `e` to `∂T` (`SymplecticGeometry.IsNormalSliceChart.boundaryChart`) is a normal
slice chart of the boundary slice `S = {x : ∂T | ↑x ∈ C}`, which
`SymplecticGeometry.IsNormalCoordinate.boundarySliceHomeomorph` identifies with `∂C`, and at a
point `x` of `S` over `K` in the source of `e` the reading can be put in the form of the interior
one: the second factor restricted to `x`, the cross product at `(0, x)`, the change of slice from
`∂C` to `S`, the isomorphism `localHomologyProductChartIso` of the restricted chart, and the
excision of the interior of `∂T`, which is all of `∂T`
(`productChartWithBoundaryCrossBoundary_comp_ofSubsetMap_id_eq_localHomologyProductChartIso`, in
the namespace `SymplecticGeometry.IsNormalSliceChart`). It is read off the previous lemma through
`localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyMap_prodMap` (in the same namespace)
for the restricted chart, whose product chart is that of `e` over `∂C`
(`SymplecticGeometry.IsNormalSliceChart.coe_productChartWithBoundary_boundaryChart_apply`). The
two companions meet
the connecting maps of the triples `(C, (C ∖ K) ∪ ∂C, C ∖ K)` and `(T, (T ∖ K') ∪ ∂T, T ∖ K')`
with the sign `(-1) ^ p`
(`singularHomologyMap_ofSubsetInnerPairMap_productChartWithBoundaryCrossBoundary_tmul`, in the
namespace `SymplecticGeometry.IsNormalSliceChart`): this specializes the chart-free formula
`singularHomologyMap_ofSubsetInnerPairMap_singularHomologyCrossComplUnionOfIsOpenEmbedding_tmul`
(in the namespace `SymplecticGeometry`),
with the change of coefficients moved past the connecting maps
(`TauCeti.TopTriple.singularHomologyδOfSubset_coefficient_naturality`).

## Main definitions

* `SymplecticGeometry.IsNormalSliceChart.productChartWithBoundaryCross`: the cross product with a
  class at the origin of `F`, carried into `T` by the product chart up to the boundary.
* `SymplecticGeometry.IsNormalSliceChart.productChartWithBoundaryCrossBoundary`: its companion on
  the boundary, carried by the product chart restricted to the points over `∂C`.

## Main results

* `SymplecticGeometry.IsNormalSliceChart.productChartWithBoundaryCross_comp_ofSubsetMap_id`: its
  reading in local homology at the points `Ψ (u, d)`, `u ∈ D`, `d ∈ K ∖ ∂C`.
* `productChartWithBoundaryCross_comp_ofSubsetMap_id_eq_localHomologyProductChartIso` (in the
  same namespace): its reading at the points of `K` in `T°`, through `localHomologyProductChartIso`.
* `productChartWithBoundaryCrossBoundary_comp_ofSubsetMap_id` (in the same namespace): the reading
  of the boundary companion in local homology at the points of `∂T` over `Ψ (u, d)`, `d ∈ K ∩ ∂C`.
* `productChartWithBoundaryCrossBoundary_comp_ofSubsetMap_id_eq_localHomologyProductChartIso` (in
  the same namespace): for half-space models, its reading at the points of the boundary slice
  over `K`, through `localHomologyProductChartIso` of the restricted chart.
* `singularHomologyMap_ofSubsetInnerPairMap_productChartWithBoundaryCrossBoundary_tmul` (in the
  same namespace): the connecting map of the carried cross product, with the sign `(-1) ^ p`.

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

section Cross

variable (k : Type w) [CommRing k]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {T : Type w} [TopologicalSpace T] [T2Space T] [ChartedSpace H T]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {ν : T → F} {C : Set T} {e : OpenPartialHomeomorph T (F × H')}
  (h : IsNormalCoordinate I I' ν C) (he : IsNormalSliceChart I I' ν C e) [Nonempty C]

/-- **The cross product carried into `T` by the product chart up to the boundary.** Let `D` be
`closedBall 0 r` in `F`, for some `r ≥ 0`, and `K` a compact subset of the slice with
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
      (fun _ ⟨a, ha, hy⟩ ↦
        ⟨⟨a, hDK ha⟩, (OpenPartialHomeomorph.sourceRestrict_apply _ _).trans hy⟩)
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
          (fun _ ⟨a, ha, hy⟩ ↦
            ⟨⟨a, hDK ha⟩, (OpenPartialHomeomorph.sourceRestrict_apply _ _).trans hy⟩)
          (sourceRestrict_preimage_boundary_productChartWithBoundary h he) p q n hpq ≫
        TopPair.singularHomologyCoefficientMap (λ_ (𝟙_ (ModuleCat.{w} k))).hom _ n :=
  (rfl)

/-- **The cross product carried into `T` by the product chart, read at a point.** In the setting
of `productChartWithBoundaryCross`, let `u ∈ D = closedBall 0 r` and `d ∈ K` off the manifold
boundary of the slice, and let `w = (u, d)` as a point of the source of the product chart `Ψ`.
Then `productChartWithBoundaryCross` followed by the restriction to the local homology of `T` at
`Ψ (u, d)` is the tensor product of the restriction from the origin to `u` through `D` (the
inverse of the restriction `H_p(F, F ∖ D) ⟶ H_p(F, F ∖ {0})`, then the restriction
`H_p(F, F ∖ D) ⟶ H_p(F, F ∖ {u})`) and of the restriction to the local homology of the slice at
`d`, followed by the cross product at the point `(u, d)` with the coefficients multiplied by the
left unitor (`localHomologyMulCrossAt`), by the inverse of the excision at `w` along the inclusion
of the source of `Ψ` in `F × C` (`TauCeti.localHomologyIsoOfIsOpenEmbedding`), and by the map of
local homology induced by `Ψ` restricted to its source, an isomorphism. By
`exists_eq_productChartWithBoundary_of_mem_image`, every point of `Ψ '' (D ×ˢ K)` off the
manifold boundary of `T` is such a point `Ψ (u, d)`. -/
@[reassoc]
theorem productChartWithBoundaryCross_comp_ofSubsetMap_id {r : ℝ} (hr : 0 ≤ r) {K : Set C}
    (hK : IsCompact K) (hDK : closedBall (0 : F) r ×ˢ K ⊆ he.productChartWithBoundary.source)
    {u : F} (hu : u ∈ closedBall (0 : F) r) {d : C} (hd : d ∈ K)
    (hdB : letI := h.chartedSpace; d ∉ I'.boundary C) (p q n : ℕ) (hpq : p + q = n) :
    letI := h.chartedSpace
    haveI := isIso_singularHomologyMap_compl_of_starConvex (ModuleCat.of k k)
      ((convex_closedBall (0 : F) r).starConvex (mem_closedBall_self hr))
      (mem_closedBall_self hr) isBounded_closedBall p
    productChartWithBoundaryCross k h he hr hK hDK p q n hpq ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of T))
          (subset_compl_singleton_iff.2
            (productChartWithBoundary_apply_notMem_compl_image_union_boundary h he hDK hu hd
              hdB)))
          (𝟙_ (ModuleCat.{w} k)) n =
      ((inv (TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of F))
          (compl_subset_compl.2 (singleton_subset_iff.2 (mem_closedBall_self hr))))
          (ModuleCat.of k k) p) ≫
          TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of F))
            (compl_subset_compl.2 (singleton_subset_iff.2 hu))) (𝟙_ (ModuleCat.{w} k)) p) ⊗ₘ
        TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of C))
          (subset_compl_singleton_iff.2
            (show d ∉ Kᶜ ∪ I'.boundary C from
              fun hd' ↦ ((mem_union _ _ _).1 hd').elim (· hd) hdB)))
          (𝟙_ (ModuleCat.{w} k)) q) ≫
        localHomologyMulCrossAt (λ_ (𝟙_ (ModuleCat.{w} k))).hom u d p q n hpq ≫
        (localHomologyIsoOfIsOpenEmbedding (𝟙_ (ModuleCat.{w} k))
          he.productChartWithBoundary.open_source.isOpenEmbedding_subtypeVal
          ⟨(u, d), mem_of_subset_of_mem hDK (mk_mem_prod hu hd)⟩ n).inv ≫
        localHomologyMap (𝟙_ (ModuleCat.{w} k)) he.productChartWithBoundary.sourceRestrict
          (he.productChartWithBoundary.sourceRestrict_preimage_singleton
            (mem_of_subset_of_mem hDK (mk_mem_prod hu hd))).subset n := by
  have hw := mem_of_subset_of_mem hDK (mk_mem_prod hu hd)
  have hj : he.productChartWithBoundary.sourceRestrict ⟨(u, d), hw⟩ =
      he.productChartWithBoundary (u, d) :=
    OpenPartialHomeomorph.sourceRestrict_apply _ _
  -- The chart-free reading lands at the point `Ψ` restricted to its source at `w`, which is
  -- `Ψ (u, d)` only up to `OpenPartialHomeomorph.sourceRestrict_apply`; both sides are split
  -- through the restriction from that point to `Ψ (u, d)`.
  have hS : ({he.productChartWithBoundary (u, d)} : Set T) ⊆
      {he.productChartWithBoundary.sourceRestrict ⟨(u, d), hw⟩} := by rw [hj]
  have h₁ : (he.productChartWithBoundary '' (closedBall 0 r ×ˢ K))ᶜ ∪ I.boundary T ⊆
      {he.productChartWithBoundary.sourceRestrict ⟨(u, d), hw⟩}ᶜ := by
    rw [hj]
    exact subset_compl_singleton_iff.2
      (productChartWithBoundary_apply_notMem_compl_image_union_boundary h he hDK hu hd hdB)
  have e₂ : localHomologyMap (𝟙_ (ModuleCat.{w} k)) he.productChartWithBoundary.sourceRestrict
      (he.productChartWithBoundary.sourceRestrict_preimage_singleton hw).subset n =
      (localHomologyIsoOfIsOpenEmbedding (𝟙_ (ModuleCat.{w} k))
          he.productChartWithBoundary.isOpenEmbedding_sourceRestrict ⟨(u, d), hw⟩ n).hom ≫
        localHomologyRestriction _ hS n := by
    rw [localHomologyIsoOfIsOpenEmbedding_hom]
    exact (localHomologyMap_comp_localHomologyRestriction _ _ hS _ n).symm
  rw [e₂, localHomologyRestriction_def]
  refine (congrArg (productChartWithBoundaryCross k h he hr hK hDK p q n hpq ≫ ·)
    (congrArg (TopPair.singularHomologyMap · (𝟙_ (ModuleCat.{w} k)) n)
      (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq (g := 𝟙 (TopCat.of T))
        (g' := 𝟙 (TopCat.of T)) h₁ (compl_subset_compl.2 hS) _
        (Category.comp_id _)).symm)).trans ?_
  rw [TopPair.singularHomologyMap_comp, productChartWithBoundaryCross_def]
  simp only [Category.assoc]
  rw [← TopPair.singularHomologyMap_singularHomologyCoefficientMap_assoc]
  -- The chart-free reading at `w`.
  have key := singularHomologyCrossComplUnionOfIsOpenEmbedding_comp_ofSubsetMap_id
    (𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k))
    he.productChartWithBoundary.open_source he.productChartWithBoundary.sourceRestrict
    he.productChartWithBoundary.isOpenEmbedding_sourceRestrict
    (isClosed_closedBall.prod hK.isClosed) hDK
    (he.productChartWithBoundary.sourceRestrict_preimage_image hDK)
    (isCompact_image_productChartWithBoundary he (isCompact_closedBall 0 r) hK hDK).isClosed
    (fun _ ⟨a, ha, hy⟩ ↦
      ⟨⟨a, hDK ha⟩, (OpenPartialHomeomorph.sourceRestrict_apply _ _).trans hy⟩)
    (sourceRestrict_preimage_boundary_productChartWithBoundary h he) hu hd hdB p q n hpq
  rw [reassoc_of% key, whiskerRight_comp_tensorHom_assoc,
    localHomologyMulCrossAt_eq_comp_singularHomologyMap_prodComplSingletonIso]
  simp only [Category.assoc]
  -- The two sides agree up to the cross product at `(u, d)` and `TopPair.prodComplSingletonIso`.
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
  -- The change of coefficients `λ` commutes with the maps of local homology at `w`.
  rw [localHomologyIsoOfIsOpenEmbedding_hom_coefficient_naturality_assoc,
    localHomologyIsoOfIsOpenEmbedding_inv_coefficient_naturality_assoc]

/-- **The boundary companion of `productChartWithBoundaryCross`.** In the setting of
`productChartWithBoundaryCross`, with `D = closedBall 0 r` and `K' = Ψ '' (D ×ˢ K)`, this is the
map `H_p(F, F ∖ {0}; k) ⊗ H_q(∂C, ∂C ∖ K; k) ⟶ H_n(∂T, ∂T ∖ K'; k)`, for `p + q = n`, made in the
same way from the restriction of `Ψ` to the points of its source over `∂C`, which lands in `∂T`:
the inverse of the restriction `H_p(F, F ∖ D) ⟶ H_p(F, F ∖ {0})` on the first factor, the cross
product carried along that restriction (`singularHomologyCrossComplUnionOfIsOpenEmbedding` for
the data restricted to `∂C` by `ContinuousMap.restrictProdSubtype`, with empty extra pieces),
and the multiplication `k ⊗ k ⟶ k` of the coefficients by the left unitor. The subspaces of the
pairs of `∂C` and `∂T` are written `(∂C ∖ K) ∪ ∅` and `(∂T ∖ K') ∪ ∅`, as that instance has
them. -/
def productChartWithBoundaryCrossBoundary {r : ℝ} (hr : 0 ≤ r) {K : Set C} (hK : IsCompact K)
    (hDK : closedBall (0 : F) r ×ˢ K ⊆ he.productChartWithBoundary.source)
    (p q n : ℕ) (hpq : p + q = n) :
    letI := h.chartedSpace
    localHomology (ModuleCat.of k k) ({0} : Set F) p ⊗
        (TopPair.ofSubset (X := TopCat.of (I'.boundary C))
          ((((↑) : I'.boundary C → C) ⁻¹' K)ᶜ ∪ ∅)).singularHomology (ModuleCat.of k k) q ⟶
      (TopPair.ofSubset (X := TopCat.of (I.boundary T))
        ((((↑) : I.boundary T → T) ⁻¹' (he.productChartWithBoundary '' (closedBall 0 r ×ˢ K)))ᶜ ∪
          ∅)).singularHomology (ModuleCat.of k k) n :=
  letI := h.chartedSpace
  haveI := isIso_singularHomologyMap_compl_of_starConvex (ModuleCat.of k k)
    ((convex_closedBall (0 : F) r).starConvex (mem_closedBall_self hr))
    (mem_closedBall_self hr) isBounded_closedBall p
  (inv (TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of F))
      (compl_subset_compl.2 (singleton_subset_iff.2 (mem_closedBall_self hr))))
      (ModuleCat.of k k) p) ▷ _) ≫
    singularHomologyCrossComplUnionOfIsOpenEmbedding (𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k))
      (he.productChartWithBoundary.open_source.preimage
        ((ContinuousMap.id F).prodMap (ContinuousMap.subtypeVal (I'.boundary C))).continuous)
      (he.productChartWithBoundary.sourceRestrict.restrictProdSubtype
        (sourceRestrict_preimage_boundary_productChartWithBoundary h he))
      (he.productChartWithBoundary.sourceRestrict.isOpenEmbedding_restrictProdSubtype _
        he.productChartWithBoundary.isOpenEmbedding_sourceRestrict)
      ((isClosed_closedBall.prod hK.isClosed).preimage
        (continuous_id.prodMap continuous_subtypeVal)) (fun _ hz ↦ hDK hz)
      (ContinuousMap.restrictProdSubtype_preimage_preimage_subtypeVal _ _
        (he.productChartWithBoundary.sourceRestrict_preimage_image hDK))
      ((isCompact_image_productChartWithBoundary he (isCompact_closedBall 0 r) hK
        hDK).isClosed.preimage continuous_subtypeVal)
      (ContinuousMap.preimage_subtypeVal_subset_range_restrictProdSubtype _ _
        (fun _ ⟨a, ha, hy⟩ ↦
          ⟨⟨a, hDK ha⟩, (OpenPartialHomeomorph.sourceRestrict_apply _ _).trans hy⟩))
      (B := ∅) (B' := ∅) (by simp only [preimage_empty]) p q n hpq ≫
    TopPair.singularHomologyCoefficientMap (λ_ (𝟙_ (ModuleCat.{w} k))).hom _ n

/-- `productChartWithBoundaryCrossBoundary` is the inverse of the restriction from the closed
ball to the origin on the first factor, followed by
`singularHomologyCrossComplUnionOfIsOpenEmbedding` for the data restricted to `∂C`, and by the
multiplication of the coefficients by the left unitor. -/
theorem productChartWithBoundaryCrossBoundary_def {r : ℝ} (hr : 0 ≤ r) {K : Set C}
    (hK : IsCompact K) (hDK : closedBall (0 : F) r ×ˢ K ⊆ he.productChartWithBoundary.source)
    (p q n : ℕ) (hpq : p + q = n) :
    productChartWithBoundaryCrossBoundary k h he hr hK hDK p q n hpq =
      letI := h.chartedSpace
      haveI := isIso_singularHomologyMap_compl_of_starConvex (ModuleCat.of k k)
        ((convex_closedBall (0 : F) r).starConvex (mem_closedBall_self hr))
        (mem_closedBall_self hr) isBounded_closedBall p
      (inv (TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of F))
          (compl_subset_compl.2 (singleton_subset_iff.2 (mem_closedBall_self hr))))
          (ModuleCat.of k k) p) ▷ _) ≫
        singularHomologyCrossComplUnionOfIsOpenEmbedding (𝟙_ (ModuleCat.{w} k))
          (𝟙_ (ModuleCat.{w} k))
          (he.productChartWithBoundary.open_source.preimage
            ((ContinuousMap.id F).prodMap (ContinuousMap.subtypeVal (I'.boundary C))).continuous)
          (he.productChartWithBoundary.sourceRestrict.restrictProdSubtype
            (sourceRestrict_preimage_boundary_productChartWithBoundary h he))
          (he.productChartWithBoundary.sourceRestrict.isOpenEmbedding_restrictProdSubtype _
            he.productChartWithBoundary.isOpenEmbedding_sourceRestrict)
          ((isClosed_closedBall.prod hK.isClosed).preimage
            (continuous_id.prodMap continuous_subtypeVal)) (fun _ hz ↦ hDK hz)
          (ContinuousMap.restrictProdSubtype_preimage_preimage_subtypeVal _ _
            (he.productChartWithBoundary.sourceRestrict_preimage_image hDK))
          ((isCompact_image_productChartWithBoundary he (isCompact_closedBall 0 r) hK
            hDK).isClosed.preimage continuous_subtypeVal)
          (ContinuousMap.preimage_subtypeVal_subset_range_restrictProdSubtype _ _
            (fun _ ⟨a, ha, hy⟩ ↦
              ⟨⟨a, hDK ha⟩, (OpenPartialHomeomorph.sourceRestrict_apply _ _).trans hy⟩))
          (B := ∅) (B' := ∅) (by simp only [preimage_empty]) p q n hpq ≫
        TopPair.singularHomologyCoefficientMap (λ_ (𝟙_ (ModuleCat.{w} k))).hom _ n :=
  (rfl)

/-- **The boundary companion `productChartWithBoundaryCrossBoundary`, read at a point.** In the
setting of `productChartWithBoundaryCrossBoundary`, let `Ψ∂` be the restriction of the product
chart `Ψ` (restricted to its source) to the points over `∂C`, let `u ∈ D = closedBall 0 r` and
`d` a point of `∂C` in `K`, and let `w = (u, d)` as a point of the source of `Ψ∂`. Then
`productChartWithBoundaryCrossBoundary` followed by the restriction to the local homology of `∂T`
at `Ψ∂ w` is the tensor product of the restriction from the origin to `u` through `D` (the inverse
of the restriction `H_p(F, F ∖ D) ⟶ H_p(F, F ∖ {0})`, then the restriction
`H_p(F, F ∖ D) ⟶ H_p(F, F ∖ {u})`) and of the restriction to the local homology of `∂C` at `d`,
followed by the cross product at the point `(u, d)` with the coefficients multiplied by the left
unitor (`localHomologyMulCrossAt`), by the inverse of the excision at `w` along the inclusion of
the source of `Ψ∂` in `F × ∂C`, and by the excision at `w` along `Ψ∂`
(`TauCeti.localHomologyIsoOfIsOpenEmbedding`). The point `Ψ∂ w` of `∂T` lies over `Ψ (u, d)`
(`ContinuousMap.coe_restrictProdSubtype_apply` and `OpenPartialHomeomorph.sourceRestrict_apply`).
This is the boundary counterpart of `productChartWithBoundaryCross_comp_ofSubsetMap_id`; no point
of `∂C` is excluded, since the extra pieces of the pairs are empty. -/
@[reassoc]
theorem productChartWithBoundaryCrossBoundary_comp_ofSubsetMap_id {r : ℝ} (hr : 0 ≤ r)
    {K : Set C} (hK : IsCompact K)
    (hDK : closedBall (0 : F) r ×ˢ K ⊆ he.productChartWithBoundary.source)
    {u : F} (hu : u ∈ closedBall (0 : F) r) {d : letI := h.chartedSpace; I'.boundary C}
    (hd : (d : C) ∈ K) (p q n : ℕ) (hpq : p + q = n) :
    letI := h.chartedSpace
    haveI := isIso_singularHomologyMap_compl_of_starConvex (ModuleCat.of k k)
      ((convex_closedBall (0 : F) r).starConvex (mem_closedBall_self hr))
      (mem_closedBall_self hr) isBounded_closedBall p
    productChartWithBoundaryCrossBoundary k h he hr hK hDK p q n hpq ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of (I.boundary T)))
          (subset_compl_singleton_iff.2
            (show he.productChartWithBoundary.sourceRestrict.restrictProdSubtype
                (sourceRestrict_preimage_boundary_productChartWithBoundary h he)
                ⟨(u, d), hDK (mk_mem_prod hu hd)⟩ ∉
              (((↑) : I.boundary T → T) ⁻¹'
                (he.productChartWithBoundary '' (closedBall 0 r ×ˢ K)))ᶜ ∪ ∅ from
              fun hb ↦ hb.elim (fun hb ↦ hb ⟨(u, d), mk_mem_prod hu hd,
                ((ContinuousMap.coe_restrictProdSubtype_apply _
                  (sourceRestrict_preimage_boundary_productChartWithBoundary h he)
                  ⟨(u, d), hDK (mk_mem_prod hu hd)⟩).trans
                  (OpenPartialHomeomorph.sourceRestrict_apply _ _)).symm⟩) id)))
          (𝟙_ (ModuleCat.{w} k)) n =
      ((inv (TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of F))
          (compl_subset_compl.2 (singleton_subset_iff.2 (mem_closedBall_self hr))))
          (ModuleCat.of k k) p) ≫
          TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of F))
            (compl_subset_compl.2 (singleton_subset_iff.2 hu))) (𝟙_ (ModuleCat.{w} k)) p) ⊗ₘ
        TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of (I'.boundary C)))
          (subset_compl_singleton_iff.2
            (show d ∉ (((↑) : I'.boundary C → C) ⁻¹' K)ᶜ ∪ ∅ from
              fun hd' ↦ hd'.elim (· hd) id)))
          (𝟙_ (ModuleCat.{w} k)) q) ≫
        localHomologyMulCrossAt (λ_ (𝟙_ (ModuleCat.{w} k))).hom u d p q n hpq ≫
        (localHomologyIsoOfIsOpenEmbedding (𝟙_ (ModuleCat.{w} k))
          (he.productChartWithBoundary.open_source.preimage
            ((ContinuousMap.id F).prodMap
              (ContinuousMap.subtypeVal (I'.boundary C))).continuous).isOpenEmbedding_subtypeVal
          ⟨(u, d), hDK (mk_mem_prod hu hd)⟩ n).inv ≫
        (localHomologyIsoOfIsOpenEmbedding (𝟙_ (ModuleCat.{w} k))
          (he.productChartWithBoundary.sourceRestrict.isOpenEmbedding_restrictProdSubtype _
            he.productChartWithBoundary.isOpenEmbedding_sourceRestrict)
          ⟨(u, d), hDK (mk_mem_prod hu hd)⟩ n).hom := by
  let := h.chartedSpace
  rw [productChartWithBoundaryCrossBoundary_def]
  simp only [Category.assoc]
  rw [← TopPair.singularHomologyMap_singularHomologyCoefficientMap]
  -- The chart-free reading at `w`, for the data restricted to `∂C`.
  have key := singularHomologyCrossComplUnionOfIsOpenEmbedding_comp_ofSubsetMap_id
    (𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k))
    (he.productChartWithBoundary.open_source.preimage
      ((ContinuousMap.id F).prodMap (ContinuousMap.subtypeVal (I'.boundary C))).continuous)
    (he.productChartWithBoundary.sourceRestrict.restrictProdSubtype
      (sourceRestrict_preimage_boundary_productChartWithBoundary h he))
    (he.productChartWithBoundary.sourceRestrict.isOpenEmbedding_restrictProdSubtype _
      he.productChartWithBoundary.isOpenEmbedding_sourceRestrict)
    ((isClosed_closedBall.prod hK.isClosed).preimage
      (continuous_id.prodMap continuous_subtypeVal)) (fun _ hz ↦ hDK hz)
    (ContinuousMap.restrictProdSubtype_preimage_preimage_subtypeVal _ _
      (he.productChartWithBoundary.sourceRestrict_preimage_image hDK))
    ((isCompact_image_productChartWithBoundary he (isCompact_closedBall 0 r) hK
      hDK).isClosed.preimage continuous_subtypeVal)
    (ContinuousMap.preimage_subtypeVal_subset_range_restrictProdSubtype _ _
      (fun _ ⟨a, ha, hy⟩ ↦
        ⟨⟨a, hDK ha⟩, (OpenPartialHomeomorph.sourceRestrict_apply _ _).trans hy⟩))
    (B := ∅) (B' := ∅) (by simp only [preimage_empty]) (x := u) (y := d) hu hd
    (notMem_empty d) p q n hpq
  rw [reassoc_of% key, whiskerRight_comp_tensorHom_assoc,
    localHomologyMulCrossAt_eq_comp_singularHomologyMap_prodComplSingletonIso]
  simp only [Category.assoc]
  -- The change of coefficients `λ` commutes with the excisions at `w`.
  rw [localHomologyIsoOfIsOpenEmbedding_hom_coefficient_naturality,
    localHomologyIsoOfIsOpenEmbedding_inv_coefficient_naturality_assoc]

/-- **The connecting map of `productChartWithBoundaryCross`.** In the setting of
`productChartWithBoundaryCross`, with `D = closedBall 0 r` and `K' = Ψ '' (D ×ˢ K)`, let
`a ∈ H_p(F, F ∖ {0}; k)`, `α ∈ H_q(C, (C ∖ K) ∪ ∂C; k)` and `γ ∈ H_q'(∂C, ∂C ∖ K; k)`, with
`q' + 1 = q`, be such that the image of `γ` under the map
`H_q'(∂C, ∂C ∖ K) ⟶ H_q'((C ∖ K) ∪ ∂C, C ∖ K)` induced by the inclusion of `∂C` is the image of
`α` under the connecting map of the triple `(C, (C ∖ K) ∪ ∂C, C ∖ K)`. Then the image of
`productChartWithBoundaryCrossBoundary` of `a ⊗ γ` under the map
`H_n'(∂T, ∂T ∖ K') ⟶ H_n'((T ∖ K') ∪ ∂T, T ∖ K')` induced by the inclusion of `∂T` is
`(-1) ^ p` times the image of `productChartWithBoundaryCross` of `a ⊗ α` under the connecting
map of the triple `(T, (T ∖ K') ∪ ∂T, T ∖ K')`. So, in the form of the hypothesis on `β` in
`orientationSheafBoundaryMap_germ_eq_of_singularHomologyδOfSubset`, a class `γ` that serves as
`β` for `α` on `C` gives the class `(-1) ^ p` times the image of `a ⊗ γ`, which serves as `β`
for the image of `a ⊗ α` on `T`. The normal factor is written first, so the sign is
`(-1) ^ dim F` in the degree `p = dim F` of the classes at the origin of `F`. -/
theorem singularHomologyMap_ofSubsetInnerPairMap_productChartWithBoundaryCrossBoundary_tmul
    {r : ℝ} (hr : 0 ≤ r) {K : Set C} (hK : IsCompact K)
    (hDK : closedBall (0 : F) r ×ˢ K ⊆ he.productChartWithBoundary.source)
    {p q q' n n' : ℕ} (hpq : p + q = n) (hq : q' + 1 = q) (hpq' : p + q' = n')
    (a : ↑(localHomology (ModuleCat.of k k) ({0} : Set F) p))
    (α : letI := h.chartedSpace
      ↑((TopPair.ofSubset (X := TopCat.of C) (Kᶜ ∪ I'.boundary C)).singularHomology
        (ModuleCat.of k k) q))
    (γ : letI := h.chartedSpace
      ↑((TopPair.ofSubset (X := TopCat.of (I'.boundary C))
        ((((↑) : I'.boundary C → C) ⁻¹' K)ᶜ ∪ ∅)).singularHomology (ModuleCat.of k k) q'))
    (hγ : letI := h.chartedSpace
      TopPair.singularHomologyMap (TopTriple.ofSubsetInnerPairMap
        (subset_union_left (s := Kᶜ) (t := I'.boundary C))
        (TopCat.ofHom (ContinuousMap.subtypeVal (I'.boundary C)))
        (fun y ↦ mem_union_right _ y.property)
        (fun _ (hy : _ ∈ (((↑) : I'.boundary C → C) ⁻¹' K)ᶜ ∪ ∅) ↦ hy.elim id False.elim))
        (ModuleCat.of k k) q' γ =
      TopTriple.singularHomologyδOfSubset (ModuleCat.of k k) (X := TopCat.of C)
        (subset_union_left (s := Kᶜ) (t := I'.boundary C)) q q' hq α) :
    TopPair.singularHomologyMap (TopTriple.ofSubsetInnerPairMap
        (subset_union_left (s := (he.productChartWithBoundary '' (closedBall 0 r ×ˢ K))ᶜ)
          (t := I.boundary T))
        (TopCat.ofHom (ContinuousMap.subtypeVal (I.boundary T)))
        (fun b ↦ mem_union_right _ b.property)
        (S := (((↑) : I.boundary T → T) ⁻¹'
          (he.productChartWithBoundary '' (closedBall 0 r ×ˢ K)))ᶜ ∪ ∅)
        (fun _ hb ↦ hb.elim id False.elim)) (ModuleCat.of k k) n'
      (productChartWithBoundaryCrossBoundary k h he hr hK hDK p q' n' hpq' (a ⊗ₜ γ)) =
      ((-1 : ℤ) ^ p) • TopTriple.singularHomologyδOfSubset (ModuleCat.of k k) (X := TopCat.of T)
        (subset_union_left (s := (he.productChartWithBoundary '' (closedBall 0 r ×ˢ K))ᶜ)
          (t := I.boundary T)) n n' (by omega)
        (productChartWithBoundaryCross k h he hr hK hDK p q n hpq (a ⊗ₜ α)) := by
  let := h.chartedSpace
  rw [productChartWithBoundaryCrossBoundary_def, productChartWithBoundaryCross_def]
  simp only [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.whiskerRight_apply]
  -- Move the change of coefficients past the inclusion on the left and past the connecting map
  -- on the right; what is left is the chart-free formula for the lifted class. Term-mode steps,
  -- not `rw`: the coefficients are `ModuleCat.of k k` in the goal and `𝟙_ (ModuleCat k)` in the
  -- naturality lemmas, which agree only by unfolding.
  rw [← ConcreteCategory.comp_apply]
  refine (ConcreteCategory.congr_hom (TopPair.singularHomologyMap_singularHomologyCoefficientMap
    (λ_ (𝟙_ (ModuleCat.{w} k))).hom _ n') _).symm.trans ?_
  refine (congrArg _
    (singularHomologyMap_ofSubsetInnerPairMap_singularHomologyCrossComplUnionOfIsOpenEmbedding_tmul
      (𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k))
      he.productChartWithBoundary.open_source he.productChartWithBoundary.sourceRestrict
      he.productChartWithBoundary.isOpenEmbedding_sourceRestrict
      (isClosed_closedBall.prod hK.isClosed) hDK
      (he.productChartWithBoundary.sourceRestrict_preimage_image hDK)
      (isCompact_image_productChartWithBoundary he (isCompact_closedBall 0 r) hK hDK).isClosed
      (fun _ ⟨a, ha, hy⟩ ↦
        ⟨⟨a, hDK ha⟩, (OpenPartialHomeomorph.sourceRestrict_apply _ _).trans hy⟩)
      (sourceRestrict_preimage_boundary_productChartWithBoundary h he) hpq hq hpq' _ α γ
      hγ)).trans ?_
  exact (map_zsmul (TopPair.singularHomologyCoefficientMap (λ_ (𝟙_ (ModuleCat.{w} k))).hom _
    n').hom _ _).trans (congrArg _
      (TopTriple.singularHomologyδOfSubset_coefficient_naturality_apply _ _ _ _ _ _))

end Cross

section ProductChartIso

open Module

variable (k : Type w) [CommRing k]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {T : Type w} [TopologicalSpace T] [T2Space T] [ChartedSpace H T]
  {E' : Type w} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ν : T → F} {C : Set T} {e : OpenPartialHomeomorph T (F × H')}
  (h : IsNormalCoordinate I I' ν C) (he : IsNormalSliceChart I I' ν C e) [Nonempty C]

/-- **The carried cross product read through the product chart at a point of the slice.** In the
setting of `productChartWithBoundaryCross`, in the degrees `b = dim F`, `a = dim E'` and
`n = dim E = b + a`, let `x ∈ K` be a point of the slice in the source of `e` and in the manifold
interior `T°` of `T`. Then `productChartWithBoundaryCross` followed by the restriction to the local
homology of `T` at `x` is the identity on the first factor tensored with the restriction to the
local homology of the slice at `x` on the second, followed by the cross product at the point
`(0, x)` with the coefficients multiplied by the left unitor (`localHomologyMulCrossAt`) in
degree `b + a`, the isomorphism `localHomologyProductChartIso` into the local homology of `T°`
at `x`, and the excision isomorphism of the inclusion `T° ⊆ T`. -/
@[reassoc]
theorem productChartWithBoundaryCross_comp_ofSubsetMap_id_eq_localHomologyProductChartIso
    {r : ℝ} (hr : 0 ≤ r) {K : Set C} (hK : IsCompact K)
    (hDK : closedBall (0 : F) r ×ˢ K ⊆ he.productChartWithBoundary.source) {x : C} (hxK : x ∈ K)
    (hx : (x : T) ∈ e.source) (hxT : (x : T) ∈ I.interior T) :
    let := h.chartedSpace
    productChartWithBoundaryCross k h he hr hK hDK (finrank ℝ F) (finrank ℝ E') (finrank ℝ E)
        (he.finrank_eq_add hx).symm ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of T))
          (subset_compl_singleton_iff.2
            (coe_notMem_compl_image_productChartWithBoundary_union_boundary h he hDK
              (mem_closedBall_self hr) hxK hx hxT)))
          (ModuleCat.of k k) (finrank ℝ E) =
      (_ ◁ TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of C))
          (subset_compl_singleton_iff.2
            (show x ∉ Kᶜ ∪ I'.boundary C from fun hx' ↦ ((mem_union _ _ _).1 hx').elim (· hxK)
              (h.notMem_boundary_of_coe_mem_interior hxT))))
          (ModuleCat.of k k) (finrank ℝ E')) ≫
        localHomologyMulCrossAt (λ_ (𝟙_ (ModuleCat.{w} k))).hom (0 : F) x (finrank ℝ F)
          (finrank ℝ E') _ rfl ≫
        (he.localHomologyProductChartIso k x hx hxT).hom ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
          (I.isOpenEmbedding_subtypeVal_interior T) ⟨x, hxT⟩ (finrank ℝ E)).hom := by
  let := h.chartedSpace
  -- Pass to the cross product in degree `dim E`, the degree that the left side ends in.
  have hcross : localHomologyMulCrossAt (λ_ (𝟙_ (ModuleCat.{w} k))).hom (0 : F) x
      (finrank ℝ F) (finrank ℝ E') _ rfl =
      localHomologyMulCrossAt (λ_ (𝟙_ (ModuleCat.{w} k))).hom (0 : F) x (finrank ℝ F)
          (finrank ℝ E') (finrank ℝ E) (he.finrank_eq_add hx).symm ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) ({((0 : F), x)} : Set (F × C)))
          (he.finrank_eq_add hx)) := by
    rw [localHomologyMulCrossAt_eq_comp_eqToHom _ _ _ _ _ _ (he.finrank_eq_add hx).symm,
      Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [hcross, Category.assoc]
  have hdB : x ∉ I'.boundary C := h.notMem_boundary_of_coe_mem_interior hxT
  have h0 := mem_closedBall_self (x := (0 : F)) hr
  have hw := mem_of_subset_of_mem hDK (mk_mem_prod h0 hxK)
  have hw' := he.mk_zero_mem_productChart_source_iff.2 ⟨hx, hxT⟩
  have hS : ({(x : T)} : Set T) ⊆ {he.productChartWithBoundary (0, x)} := by
    rw [he.productChartWithBoundary_apply_zero hx]
  have h₁ : (he.productChartWithBoundary '' (closedBall 0 r ×ˢ K))ᶜ ∪ I.boundary T ⊆
      {he.productChartWithBoundary (0, x)}ᶜ := subset_compl_singleton_iff.2
    (productChartWithBoundary_apply_notMem_compl_image_union_boundary h he hDK h0 hxK hdB)
  -- Restriction to `x` is restriction to `Ψ (0, x)` followed by the change of point.
  refine (congrArg (productChartWithBoundaryCross k h he hr hK hDK _ _ _ _ ≫ ·)
    (congrArg (TopPair.singularHomologyMap · (ModuleCat.of k k) (finrank ℝ E))
      (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq (g := 𝟙 (TopCat.of T))
        (g' := 𝟙 (TopCat.of T))
        h₁ (compl_subset_compl.2 hS) _ (Category.comp_id _)).symm)).trans ?_
  rw [TopPair.singularHomologyMap_comp, ← localHomologyRestriction_def _ hS]
  -- `erw`: the reading at `Ψ (0, x)` has the coefficients `𝟙_ (ModuleCat k)`, which is
  -- `ModuleCat.of k k` by definition.
  erw [productChartWithBoundaryCross_comp_ofSubsetMap_id_assoc k h he hr hK hDK h0 hxK hdB]
  erw [IsIso.inv_hom_id, id_tensorHom, localHomologyMap_comp_localHomologyRestriction]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  -- The excisions along the sources of `Ψ` and of its restriction to `T°`.
  have hιW := localHomologyIsoOfIsOpenEmbedding_inv_subtypeVal_comp_localHomologyMap_inclusion
    (ModuleCat.of k k) he.productChart.open_source.isOpenEmbedding_subtypeVal
    he.productChartWithBoundary.open_source.isOpenEmbedding_subtypeVal
    he.productChart_source_subset ⟨((0 : F), x), hw'⟩ (finrank ℝ E)
  -- `productChartWithBoundaryCross_comp_ofSubsetMap_id` has the coefficients `𝟙_ (ModuleCat k)`,
  -- which is `ModuleCat.of k k` by definition.
  change (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
      he.productChartWithBoundary.open_source.isOpenEmbedding_subtypeVal
      ⟨((0 : F), x), hw⟩ (finrank ℝ E)).inv ≫
    localHomologyMap (ModuleCat.of k k) he.productChartWithBoundary.sourceRestrict _ _ = _
  have key := (Iso.eq_inv_comp _).2
      (he.localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyProductChartIso_hom k x hx hxT)
  -- `key` writes the point as `↑⟨(0, x), _⟩`, which is `(0, x)` by definition.
  refine Eq.trans ?_ ((congrArg (· ≫ (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
    (I.isOpenEmbedding_subtypeVal_interior T) ⟨x, hxT⟩ (finrank ℝ E)).hom) key.symm).trans
      (Category.assoc _ _ _))
  rw [Category.assoc, localHomologyIsoOfIsOpenEmbedding_hom, localHomologyMap_comp, ← hιW,
    Category.assoc, localHomologyMap_comp]
  congr 1
  refine localHomologyMap_congr _ (ContinuousMap.ext fun p ↦ ?_) _ _
  exact (OpenPartialHomeomorph.sourceRestrict_apply _ _).trans
    ((congrFun he.coe_productChart _).symm.trans (he.coe_productChartInterior_apply p).symm)

end ProductChartIso

section HalfSpace

open Module

variable (k : Type w) [CommRing k]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : StrongDual ℝ E} {hf : f ≠ 0}
  {T : Type w} [TopologicalSpace T] [T2Space T] [ChartedSpace {x : E | 0 ≤ f x} T]
  {E' : Type w} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {f' : StrongDual ℝ E'} {hf' : f' ≠ 0}
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ν : T → F} {C : Set T} {e : OpenPartialHomeomorph T (F × {x : E' | 0 ≤ f' x})}
  (h : IsNormalCoordinate (f.halfSpaceModelWithCorners hf) (f'.halfSpaceModelWithCorners hf') ν C)
  (he : IsNormalSliceChart (f.halfSpaceModelWithCorners hf) (f'.halfSpaceModelWithCorners hf') ν
    C e) [Nonempty C]

/-- **The boundary companion read through the product chart at a point of the boundary slice.**
Let `T` and the slice `C` be charted on half-spaces, with the models
`I = f.halfSpaceModelWithCorners hf` and `I' = f'.halfSpaceModelWithCorners hf'`, and let
`φ = IsNormalCoordinate.boundarySliceHomeomorph : S ≃ₜ ∂C`, where `S = {x : ∂T | ↑x ∈ C}` is the
boundary slice, of which the restricted chart `e∂ = IsNormalSliceChart.boundaryChart` is a normal
slice chart (`IsNormalSliceChart.isNormalSliceChart_boundaryChart`, with `∂T` charted on
`ker f`). In the setting of `productChartWithBoundaryCrossBoundary`, in the degrees `b = dim F`,
`a = dim (ker f')` and `n = dim (ker f) = b + a`, let `x` be a point of `S` in the source of `e`
with `φ x ∈ K`. Then `productChartWithBoundaryCrossBoundary` followed by the restriction to the
local homology of `∂T` at `x` is the identity on the first factor tensored with the restriction to
the local homology of `∂C` at `φ x` on the second, followed by the cross product at the point
`(0, φ x)` with the coefficients multiplied by the left unitor (`localHomologyMulCrossAt`), the
map of local homology of `id × φ⁻¹ : F × ∂C → F × S`, which sends `(0, φ x)` to `(0, x)`, the
isomorphism `localHomologyProductChartIso` of `e∂` at `x` into the local homology of the manifold
interior of `∂T` at `x`, and the excision isomorphism of the inclusion of that interior, which is
all of `∂T`, into `∂T`. This is the boundary counterpart of
`productChartWithBoundaryCross_comp_ofSubsetMap_id_eq_localHomologyProductChartIso`. -/
@[reassoc]
theorem productChartWithBoundaryCrossBoundary_comp_ofSubsetMap_id_eq_localHomologyProductChartIso
    {r : ℝ} (hr : 0 ≤ r) {K : Set C} (hK : IsCompact K)
    (hDK : closedBall (0 : F) r ×ˢ K ⊆ he.productChartWithBoundary.source)
    (x : {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C})
    (hxK : letI := h.chartedSpace; (h.boundarySliceHomeomorph x : C) ∈ K)
    (hx : ((x : (f.halfSpaceModelWithCorners hf).boundary T) : T) ∈ e.source) :
    letI := h.chartedSpace
    haveI : Nonempty ((f.halfSpaceModelWithCorners hf).boundary T) := ⟨x⟩
    productChartWithBoundaryCrossBoundary k h he hr hK hDK (finrank ℝ F)
        (finrank ℝ (LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)))
        (finrank ℝ (LinearMap.ker (f : E →ₗ[ℝ] ℝ)))
        (he.isNormalSliceChart_boundaryChart.finrank_eq_add
          (x := (x : (f.halfSpaceModelWithCorners hf).boundary T))
          (by rwa [boundaryChart_source])).symm ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap
          (𝟙 (TopCat.of ((f.halfSpaceModelWithCorners hf).boundary T)))
          (subset_compl_singleton_iff.2
            (show (x : (f.halfSpaceModelWithCorners hf).boundary T) ∉
                (((↑) : (f.halfSpaceModelWithCorners hf).boundary T → T) ⁻¹'
                  (he.productChartWithBoundary '' (closedBall 0 r ×ˢ K)))ᶜ ∪ ∅ from
              fun hb ↦ hb.elim (fun hb ↦ hb ⟨(0, (h.boundarySliceHomeomorph x : C)),
                mk_mem_prod (mem_closedBall_self hr) hxK,
                (he.productChartWithBoundary_apply_zero
                  (by rwa [h.coe_coe_boundarySliceHomeomorph_apply])).trans
                  (h.coe_coe_boundarySliceHomeomorph_apply x)⟩) id)))
          (ModuleCat.of k k) (finrank ℝ (LinearMap.ker (f : E →ₗ[ℝ] ℝ))) =
      (_ ◁ TopPair.singularHomologyMap (TopPair.ofSubsetMap
          (𝟙 (TopCat.of ((f'.halfSpaceModelWithCorners hf').boundary C)))
          (subset_compl_singleton_iff.2
            (show h.boundarySliceHomeomorph x ∉
                (((↑) : (f'.halfSpaceModelWithCorners hf').boundary C → C) ⁻¹' K)ᶜ ∪ ∅ from
              fun hx' ↦ hx'.elim (· hxK) id)))
          (ModuleCat.of k k) (finrank ℝ (LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)))) ≫
        localHomologyMulCrossAt (λ_ (𝟙_ (ModuleCat.{w} k))).hom (0 : F)
          (h.boundarySliceHomeomorph x) (finrank ℝ F)
          (finrank ℝ (LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))) _ rfl ≫
        localHomologyMap (ModuleCat.of k k)
          ((ContinuousMap.id F).prodMap h.boundarySliceHomeomorph.symm.toContinuousMap)
          (ContinuousMap.preimage_id_prodMap_singleton_subset
            h.boundarySliceHomeomorph.symm.toContinuousMap (0 : F)
            (x := h.boundarySliceHomeomorph x) (y := x)
            (fun _ hy ↦ h.boundarySliceHomeomorph.symm_apply_eq.1 hy))
          _ ≫
        (he.isNormalSliceChart_boundaryChart.localHomologyProductChartIso k x
          (by rwa [boundaryChart_source])
          (by simp [ModelWithCorners.interior_eq_univ])).hom ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
          (ModelWithCorners.isOpenEmbedding_subtypeVal_interior
            (I := modelWithCornersSelf ℝ (LinearMap.ker (f : E →ₗ[ℝ] ℝ)))
            ((f.halfSpaceModelWithCorners hf).boundary T))
          ⟨x, by simp [ModelWithCorners.interior_eq_univ]⟩
          (finrank ℝ (LinearMap.ker (f : E →ₗ[ℝ] ℝ)))).hom := by
  let := h.chartedSpace
  have : Nonempty ((f.halfSpaceModelWithCorners hf).boundary T) := ⟨x⟩
  have : Nonempty {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C} := ⟨x⟩
  have hxs : (x : (f.halfSpaceModelWithCorners hf).boundary T) ∈ he.boundaryChart.source := by
    rwa [boundaryChart_source]
  have hxT : (x : (f.halfSpaceModelWithCorners hf).boundary T) ∈
      (modelWithCornersSelf ℝ (LinearMap.ker (f : E →ₗ[ℝ] ℝ))).interior
        ((f.halfSpaceModelWithCorners hf).boundary T) := by
    simp [ModelWithCorners.interior_eq_univ]
  have hn := he.isNormalSliceChart_boundaryChart.finrank_eq_add hxs
  have hd : ((h.boundarySliceHomeomorph x : C) : T) ∈ e.source := by
    rwa [h.coe_coe_boundarySliceHomeomorph_apply]
  have h0 := mem_closedBall_self (x := (0 : F)) hr
  have hU := he.productChartWithBoundary.open_source.preimage
    ((ContinuousMap.id F).prodMap (ContinuousMap.subtypeVal
      ((f'.halfSpaceModelWithCorners hf').boundary C))).continuous
  have hw := hDK (mk_mem_prod h0 hxK)
  -- The restricted product chart sends `(0, φ x)` to `x`.
  have hpt : he.productChartWithBoundary.sourceRestrict.restrictProdSubtype
      (sourceRestrict_preimage_boundary_productChartWithBoundary h he)
      ⟨(0, h.boundarySliceHomeomorph x), hw⟩ = (x : (f.halfSpaceModelWithCorners hf).boundary T) :=
    Subtype.ext ((((ContinuousMap.coe_restrictProdSubtype_apply _ _ _).trans
      (OpenPartialHomeomorph.sourceRestrict_apply _ _)).trans
      (he.productChartWithBoundary_apply_zero hd)).trans
        (h.coe_coe_boundarySliceHomeomorph_apply x))
  have hS : ({(x : (f.halfSpaceModelWithCorners hf).boundary T)} :
      Set ((f.halfSpaceModelWithCorners hf).boundary T)) ⊆
      {he.productChartWithBoundary.sourceRestrict.restrictProdSubtype
        (sourceRestrict_preimage_boundary_productChartWithBoundary h he)
        ⟨(0, h.boundarySliceHomeomorph x), hw⟩} := by rw [hpt]
  have h₁ : (((↑) : (f.halfSpaceModelWithCorners hf).boundary T → T) ⁻¹'
      (he.productChartWithBoundary '' (closedBall 0 r ×ˢ K)))ᶜ ∪ ∅ ⊆
      {he.productChartWithBoundary.sourceRestrict.restrictProdSubtype
        (sourceRestrict_preimage_boundary_productChartWithBoundary h he)
        ⟨(0, h.boundarySliceHomeomorph x), hw⟩}ᶜ := by
    rw [hpt]
    exact subset_compl_singleton_iff.2 fun hb ↦ hb.elim (fun hb ↦ hb ⟨(0, _),
      mk_mem_prod h0 hxK, (he.productChartWithBoundary_apply_zero hd).trans
        (h.coe_coe_boundarySliceHomeomorph_apply x)⟩) id
  -- Restriction to `x` is restriction to the image of `(0, φ x)` followed by the change of point.
  refine (congrArg (productChartWithBoundaryCrossBoundary k h he hr hK hDK _ _ _ _ ≫ ·)
    (congrArg (TopPair.singularHomologyMap · (ModuleCat.of k k) _)
      (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq
        (g := 𝟙 (TopCat.of ((f.halfSpaceModelWithCorners hf).boundary T)))
        (g' := 𝟙 (TopCat.of ((f.halfSpaceModelWithCorners hf).boundary T)))
        h₁ (compl_subset_compl.2 hS) _ (Category.comp_id _)).symm)).trans ?_
  rw [TopPair.singularHomologyMap_comp, ← localHomologyRestriction_def _ hS]
  -- `erw`: the reading at `(0, φ x)` has the coefficients `𝟙_ (ModuleCat k)`, which is
  -- `ModuleCat.of k k` by definition.
  erw [productChartWithBoundaryCrossBoundary_comp_ofSubsetMap_id_assoc k h he hr hK hDK h0 hxK]
  erw [IsIso.inv_hom_id, id_tensorHom]
  have hj : h.boundarySliceHomeomorph.symm.toContinuousMap ⁻¹' {x} ⊆
      {h.boundarySliceHomeomorph x} := fun _ hy ↦ h.boundarySliceHomeomorph.symm_apply_eq.1 hy
  -- Pass to the cross product in degree `dim (ker f)`, the degree that the left side ends in.
  have hcross : localHomologyMulCrossAt (λ_ (𝟙_ (ModuleCat.{w} k))).hom (0 : F)
      (h.boundarySliceHomeomorph x) (finrank ℝ F)
      (finrank ℝ (LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))) _ rfl =
      localHomologyMulCrossAt (λ_ (𝟙_ (ModuleCat.{w} k))).hom (0 : F)
          (h.boundarySliceHomeomorph x) (finrank ℝ F)
          (finrank ℝ (LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))) _ hn.symm ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k)
          ({((0 : F), h.boundarySliceHomeomorph x)} : Set (F × _))) hn) := by
    rw [localHomologyMulCrossAt_eq_comp_eqToHom _ _ _ _ _ _ hn.symm, Category.assoc,
      eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [hcross, Category.assoc, ← eqToHom_naturality_assoc (fun m ↦ localHomologyMap
    (ModuleCat.of k k)
    ((ContinuousMap.id F).prodMap h.boundarySliceHomeomorph.symm.toContinuousMap)
    (ContinuousMap.preimage_id_prodMap_singleton_subset _ (0 : F) hj) m) hn]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  -- The restricted product chart, as a map into the manifold interior of `∂T`, which is all of it.
  let g : C((ContinuousMap.id F).prodMap (ContinuousMap.subtypeVal
        ((f'.halfSpaceModelWithCorners hf').boundary C)) ⁻¹' he.productChartWithBoundary.source,
      (modelWithCornersSelf ℝ (LinearMap.ker (f : E →ₗ[ℝ] ℝ))).interior
        ((f.halfSpaceModelWithCorners hf).boundary T)) :=
    (he.productChartWithBoundary.sourceRestrict.restrictProdSubtype
      (sourceRestrict_preimage_boundary_productChartWithBoundary h he)).codRestrict _
      fun _ ↦ by simp [ModelWithCorners.interior_eq_univ]
  have hUj : ∀ p ∈ (ContinuousMap.id F).prodMap (ContinuousMap.subtypeVal
        ((f'.halfSpaceModelWithCorners hf').boundary C)) ⁻¹' he.productChartWithBoundary.source,
      (p.1, h.boundarySliceHomeomorph.symm.toContinuousMap p.2) ∈
        he.isNormalSliceChart_boundaryChart.productChart.source := fun p hp ↦ by
    have hp' := (he.mem_productChartWithBoundary_boundaryChart_source_iff h
      (p.1, h.boundarySliceHomeomorph.symm p.2)).2 (by simpa using hp)
    rw [mem_productChartWithBoundary_source_iff] at hp'
    rw [mem_productChart_source_iff]
    exact ⟨⟨hp'.1, by simp [ModelWithCorners.interior_eq_univ]⟩, hp'.2⟩
  have hgj : ∀ p, (g p : (f.halfSpaceModelWithCorners hf).boundary T) =
      he.isNormalSliceChart_boundaryChart.productChart
        (p.val.1, h.boundarySliceHomeomorph.symm.toContinuousMap p.val.2) :=
    fun p ↦ Subtype.ext <| by
      have hp := he.isNormalSliceChart_boundaryChart.productChart_source_subset (hUj p p.property)
      rw [he.isNormalSliceChart_boundaryChart.coe_productChart,
        he.coe_productChartWithBoundary_boundaryChart_apply h hp]
      simp [g, OpenPartialHomeomorph.sourceRestrict_apply]
  have key := localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyMap_prodMap
    he.isNormalSliceChart_boundaryChart
    k x hxs hxT h.boundarySliceHomeomorph.symm.toContinuousMap hj hU hw hUj g hgj
  -- The left side has the coefficients `𝟙_ (ModuleCat k)`, which is `ModuleCat.of k k` by
  -- definition; the excisions are restated with `ModuleCat.of k k`, and `exact` closes the goal.
  have hΨ : (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k) hU.isOpenEmbedding_subtypeVal
        ⟨(0, h.boundarySliceHomeomorph x), hw⟩ (finrank ℝ (LinearMap.ker (f : E →ₗ[ℝ] ℝ)))).inv ≫
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
        (he.productChartWithBoundary.sourceRestrict.isOpenEmbedding_restrictProdSubtype _
          he.productChartWithBoundary.isOpenEmbedding_sourceRestrict)
        ⟨(0, h.boundarySliceHomeomorph x), hw⟩ (finrank ℝ (LinearMap.ker (f : E →ₗ[ℝ] ℝ)))).hom ≫
      localHomologyRestriction (ModuleCat.of k k) hS _ =
      localHomologyMap (ModuleCat.of k k)
          ((ContinuousMap.id F).prodMap h.boundarySliceHomeomorph.symm.toContinuousMap)
          (ContinuousMap.preimage_id_prodMap_singleton_subset _ (0 : F) hj) _ ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k)
          ({((0 : F), x)} : Set (F × _))) hn) ≫
        (he.isNormalSliceChart_boundaryChart.localHomologyProductChartIso k x hxs hxT).hom ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
          (ModelWithCorners.isOpenEmbedding_subtypeVal_interior
            (I := modelWithCornersSelf ℝ (LinearMap.ker (f : E →ₗ[ℝ] ℝ)))
            ((f.halfSpaceModelWithCorners hf).boundary T)) ⟨x, hxT⟩ _).hom := by
    rw [Iso.inv_comp_eq, reassoc_of% key]
    -- Both sides are maps of local homology induced by the restricted product chart.
    rw [localHomologyIsoOfIsOpenEmbedding_hom, localHomologyIsoOfIsOpenEmbedding_hom,
      localHomologyMap_comp_localHomologyRestriction, localHomologyMap_comp]
    congr 1
    ext p
    simp [g]
  exact hΨ

end HalfSpace

end IsNormalSliceChart

end SymplecticGeometry

end
