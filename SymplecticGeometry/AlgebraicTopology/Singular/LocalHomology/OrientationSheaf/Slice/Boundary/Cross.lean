/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.CrossAt
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.CrossOpenEmbedding
public import SymplecticGeometry.Geometry.Manifold.LocallyFlat.NormalProduct
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Stalk
import SymplecticGeometry.Topology.OpenPartialHomeomorph.SourceRestrict
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.ChartComparison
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

## Main definitions

* `SymplecticGeometry.IsNormalSliceChart.productChartWithBoundaryCross`: the cross product with a
  class at the origin of `F`, carried into `T` by the product chart up to the boundary.

## Main results

* `SymplecticGeometry.IsNormalSliceChart.productChartWithBoundaryCross_comp_ofSubsetMap_id`: its
  reading in local homology at the points `Ψ (u, d)`, `u ∈ D`, `d ∈ K ∖ ∂C`.
* `productChartWithBoundaryCross_comp_ofSubsetMap_id_eq_localHomologyProductChartIso` (in the
  same namespace): its reading at the points of `K` in `T°`, through `localHomologyProductChartIso`.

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
  -- The change of coefficients `λ` commutes with the maps of local homology at `w`.
  have hcoeff {M N : Type w} [TopologicalSpace M] [TopologicalSpace N] [T1Space N] {ι : M → N}
      (hι : IsOpenEmbedding ι) (x : M) :
      (localHomologyIsoOfIsOpenEmbedding (𝟙_ (ModuleCat.{w} k) ⊗ 𝟙_ (ModuleCat.{w} k)) hι x
          n).hom ≫
          TopPair.singularHomologyCoefficientMap (λ_ (𝟙_ (ModuleCat.{w} k))).hom _ n =
        TopPair.singularHomologyCoefficientMap (λ_ (𝟙_ (ModuleCat.{w} k))).hom _ n ≫
          (localHomologyIsoOfIsOpenEmbedding (𝟙_ (ModuleCat.{w} k)) hι x n).hom := by
    rw [localHomologyIsoOfIsOpenEmbedding_hom, localHomologyIsoOfIsOpenEmbedding_hom]
    exact localHomologyMap_coefficient_naturality _ _ _ n
  have hcoeff' := hcoeff he.productChartWithBoundary.open_source.isOpenEmbedding_subtypeVal
    ⟨(u, d), hw⟩
  rw [← Iso.eq_inv_comp, ← Category.assoc, ← Iso.comp_inv_eq] at hcoeff'
  -- The two sides agree up to the cross product at `(u, d)` and `TopPair.prodComplSingletonIso`.
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
  rw [reassoc_of%
      (hcoeff he.productChartWithBoundary.isOpenEmbedding_sourceRestrict ⟨(u, d), hw⟩),
    reassoc_of% hcoeff']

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
              (disjoint_left.1 I'.disjoint_interior_boundary ((h.mem_interior_iff x).2 hxT)))))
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
  have hdB : x ∉ I'.boundary C :=
    disjoint_left.1 I'.disjoint_interior_boundary ((h.mem_interior_iff x).2 hxT)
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
  let ι := ContinuousMap.inclusion he.productChart_source_subset
  have hι := (ContinuousMap.preimage_inclusion_singleton he.productChart_source_subset
    ⟨((0 : F), x), hw'⟩).le
  have hιW : (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
        he.productChart.open_source.isOpenEmbedding_subtypeVal
        ⟨((0 : F), x), hw'⟩ (finrank ℝ E)).inv ≫
      localHomologyMap (ModuleCat.of k k) ι hι (finrank ℝ E) =
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
        he.productChartWithBoundary.open_source.isOpenEmbedding_subtypeVal
        ⟨((0 : F), x), he.productChart_source_subset hw'⟩ (finrank ℝ E)).inv := by
    rw [Iso.inv_comp_eq, Iso.eq_comp_inv, localHomologyIsoOfIsOpenEmbedding_hom,
      localHomologyIsoOfIsOpenEmbedding_hom, localHomologyMap_comp]
    exact localHomologyMap_congr _ rfl _ _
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

end IsNormalSliceChart

end SymplecticGeometry

end
