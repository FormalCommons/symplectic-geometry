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

## Main definitions

* `SymplecticGeometry.IsNormalSliceChart.productChartWithBoundaryCross`: the cross product with a
  class at the origin of `F`, carried into `T` by the product chart up to the boundary.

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

end Cross

end IsNormalSliceChart

end SymplecticGeometry

end
