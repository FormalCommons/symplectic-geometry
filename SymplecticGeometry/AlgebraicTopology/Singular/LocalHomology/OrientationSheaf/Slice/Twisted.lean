/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ZeroSectionCross
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.KSheaf
public import SymplecticGeometry.Geometry.Manifold.LocallyFlat.NormalProduct
public import SymplecticGeometry.Topology.Sheaves.Compose
public import SymplecticGeometry.Topology.Sheaves.PullbackComp
public import SymplecticGeometry.Topology.Sheaves.Restrict

/-!
# The twisted slice isomorphism over the source of a normal slice chart

Let `T` be a Hausdorff space charted with corners `I` on a finite-dimensional real normed space
`E`, let `ν : T → F` be a normal coordinate of a slice `C ⊆ T`
(`SymplecticGeometry.IsNormalCoordinate`), with `F` finite-dimensional and `C` charted by
`SymplecticGeometry.IsNormalCoordinate.chartedSpace` on a model with corners `I'` on a
finite-dimensional `E'`, and let `e` be a normal slice chart of `(ν, C)`
(`SymplecticGeometry.IsNormalSliceChart`). Write `T°` and `C°` for the manifold interiors,
`i° : C° → T°` for `SymplecticGeometry.IsNormalCoordinate.interiorInclusion`, `G` and `G_C` for
the sheaves of the orientation K-sheaves of `T°` and `C°`, `L = k ⊗ o_F` with `o_F` the integral
orientation line of `F`, and `V_e ⊆ C°` for the open set of the points that lie in the source of
`e` (`SymplecticGeometry.IsNormalCoordinate.interiorSliceSource`).

This file builds, for a nonempty `C` (the product chart needs a point of `C` to be defined, and
then `dim E = dim F + dim E'` by `IsNormalCoordinate.finrank_eq_add`), the isomorphism of
sheaves of `k`-modules on `V_e`

`(Hom_k(L, i°^* G))|_{V_e} ≅ G_C|_{V_e}`

(`SymplecticGeometry.IsNormalSliceChart.twistedSliceIso`), as the composite of three steps
(`SymplecticGeometry.IsNormalSliceChart.twistedSliceIso_def`):

* moving the twist `Hom_k(L, -)` past the restriction to `V_e`
  (`CategoryTheory.Functor.sheafPushforwardContinuousCompSheafComposeIso` at the inclusion of
  `V_e`);
* on `V_e`, the map `i°` is the product chart `W' → T°` after the zero section `V_e → W'`, where
  `W' ⊆ F × C°` is the set of points `(u, y)` with `(u, y)` in the source of
  `SymplecticGeometry.IsNormalSliceChart.productChart`
  (`SymplecticGeometry.IsNormalSliceChart.productChartInteriorSource`). The product chart
  `W' → T°` and the inclusion `W' → F × C°` are open embeddings, so both pull back the local
  homology K-sheaves to that of `W'` (`SymplecticGeometry.localHomologyKSheafPullbackIso`), and
  `(i°^* G)|_{V_e}` is the restriction to `V_e` of the pullback along the zero section
  `C° → F × C°` of the sheaf `P` of the local homology K-sheaf of `F × C°`
  (`SymplecticGeometry.prodOrientationKSheaf`). This is
  `SymplecticGeometry.IsNormalSliceChart.sliceRestrictPullbackIso`;
* the cross product with the orientation line of `F` along the zero section
  (`SymplecticGeometry.orientationLineCrossSheafIso` for `Y = C°`), restricted to `V_e`.

Each step is a named isomorphism, so that the stalks of the composite can be computed step by
step.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3
  (the slices) and Definition A.6.2 (the orientation sheaf).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Set Topology Manifold TopologicalSpace Module
  TauCeti
open scoped TensorProduct

universe w

namespace SymplecticGeometry

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {T : Type w} [TopologicalSpace T] [ChartedSpace H T]
  {E' : Type w} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F : Type w} [NormedAddCommGroup F]
  {ν : T → F} {C : Set T} {e : OpenPartialHomeomorph T (F × H')}
  (h : IsNormalCoordinate I I' ν C) (he : IsNormalSliceChart I I' ν C e)

namespace IsNormalSliceChart

section Spaces

variable [Nonempty C]

/-- On `V_e`, the inclusion `i° : C° → T°` is the product chart after the zero section. -/
theorem inclusion'_comp_interiorInclusion :
    letI := h.chartedSpace
    (Opens.inclusion' (X := TopCat.of _) (h.interiorSliceSource e)) ≫
        TopCat.ofHom h.interiorInclusion =
      TopCat.ofHom (zeroSectionInteriorSlice h he) ≫
        TopCat.ofHom (productChartInteriorSlice h he) := by
  let := h.chartedSpace
  ext y
  -- both sides send `y` to `he.productChart (0, y)`; the composites are applied by unfolding
  -- composition in `TopCat`, as `ConcreteCategory.comp_apply` does not match their sources
  exact (he.productChart_apply_zero ((h.mem_interiorSliceSource_iff _).1 y.property)).symm.trans
    ((congrArg (fun p ↦ he.productChart (p.1, (p.2 : C)))
      (coe_zeroSectionInteriorSlice_apply h he y)).symm.trans
      (coe_productChartInteriorSlice_apply h he _).symm)

/-- The zero section `V_e → W'`, followed by the inclusion `W' → F × C°`, is the inclusion
`V_e → C°` followed by the zero section `C° → F × C°`. -/
theorem zeroSectionInteriorSlice_comp_inclusion' :
    letI := h.chartedSpace
    TopCat.ofHom (zeroSectionInteriorSlice h he) ≫
        (Opens.inclusion' (X := TopCat.of _) (productChartInteriorSource h he)) =
      (Opens.inclusion' (X := TopCat.of _) (h.interiorSliceSource e)) ≫
        TopCat.zeroSectionProd F (I'.interior C) := by
  let := h.chartedSpace
  -- both sides send `y` to `(0, y)`
  exact TopCat.hom_ext (ContinuousMap.ext fun y ↦ coe_zeroSectionInteriorSlice_apply h he y)

end Spaces

section Sheaves

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Nonempty C] [T2Space T] (k : Type w) [CommRing k]

/-- **The product chart and the inclusion pull back the local homology K-sheaves to the same
K-sheaf.** The pullback along the product chart `W' → T°` of the
orientation K-sheaf of `T°` is isomorphic to the pullback along the inclusion `W' → F × C°` of
the local homology K-sheaf `prodOrientationKSheaf` of `F × C°`: by excision along these open
embeddings (`localHomologyKSheafPullbackIso`), both are the orientation K-sheaf of `W'`, which
is modelled on `F × E'` (the dimensions agree by
`IsNormalCoordinate.finrank_eq_add`). -/
def productChartKSheafPullbackIso :
    letI := h.chartedSpace
    haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
    haveI := ChartedSpace.locallyCompactSpace E' (I'.interior C)
    haveI : LocallyCompactSpace ((Opens.toTopCat (TopCat.of (F × I'.interior C))).obj
        (productChartInteriorSource h he)) :=
      (productChartInteriorSource h he).isOpen.locallyCompactSpace
    (TopCat.KSheaf.pullback (TopCat.ofHom (productChartInteriorSlice h he))
        (isOpenEmbedding_productChartInteriorSlice h he).injective).obj
        (orientationKSheaf (ModuleCat.of k k) (I.interior T) E) ≅
      (TopCat.KSheaf.pullback
          (Opens.inclusion' (X := TopCat.of _) (productChartInteriorSource h he))
          (Opens.isOpenEmbedding (X := TopCat.of _)
            (productChartInteriorSource h he)).injective).obj
        (prodOrientationKSheaf k F (I'.interior C) E') :=
  letI := h.chartedSpace
  haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
  haveI := ChartedSpace.locallyCompactSpace E' (I'.interior C)
  haveI : LocallyCompactSpace ((Opens.toTopCat (TopCat.of (F × I'.interior C))).obj
      (productChartInteriorSource h he)) :=
    (productChartInteriorSource h he).isOpen.locallyCompactSpace
  letI : ChartedSpace (F × E') (F × I'.interior C) := prodChartedSpace _ _ _ _
  have hW := (orientationKSheaf_obj (ModuleCat.of k k) (productChartInteriorSource h he)
    (F × E')).trans (by rw [Module.finrank_prod])
  localHomologyKSheafPullbackIso (ModuleCat.of k k) (isOpenEmbedding_productChartInteriorSlice h he)
      _ ((orientationKSheaf_obj (ModuleCat.of k k) (I.interior T) E).trans
        (by rw [h.finrank_eq_add])) hW ≪≫
    (localHomologyKSheafPullbackIso (ModuleCat.of k k)
      (Opens.isOpenEmbedding (X := TopCat.of _) (productChartInteriorSource h he)) _
      (prodOrientationKSheaf_obj (E' := E') k F (I'.interior C)) hW).symm

theorem productChartKSheafPullbackIso_def :
    letI := h.chartedSpace
    haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
    haveI := ChartedSpace.locallyCompactSpace E' (I'.interior C)
    haveI : LocallyCompactSpace ((Opens.toTopCat (TopCat.of (F × I'.interior C))).obj
        (productChartInteriorSource h he)) :=
      (productChartInteriorSource h he).isOpen.locallyCompactSpace
    letI : ChartedSpace (F × E') (F × I'.interior C) := prodChartedSpace _ _ _ _
    productChartKSheafPullbackIso h he k =
      localHomologyKSheafPullbackIso (ModuleCat.of k k)
          (isOpenEmbedding_productChartInteriorSlice h he)
          (finrank ℝ F + finrank ℝ E')
          ((orientationKSheaf_obj (ModuleCat.of k k) (I.interior T) E).trans
            (by rw [h.finrank_eq_add]))
          ((orientationKSheaf_obj (ModuleCat.of k k) (productChartInteriorSource h he)
            (F × E')).trans (by rw [Module.finrank_prod])) ≪≫
        (localHomologyKSheafPullbackIso (ModuleCat.of k k)
          (Opens.isOpenEmbedding (X := TopCat.of _) (productChartInteriorSource h he))
          (finrank ℝ F + finrank ℝ E')
          (prodOrientationKSheaf_obj (E' := E') k F (I'.interior C))
          -- the open set `W'` and the space `(Opens.toTopCat _).obj W'` agree by unfolding
          ((orientationKSheaf_obj (ModuleCat.of k k) (productChartInteriorSource h he)
            (F × E')).trans (by rw [Module.finrank_prod]; rfl))).symm :=
  (rfl)

/-- **The pullback of the orientation sheaf of `T°` to `V_e`, through the product chart.** The
restriction to `V_e` of `i°^* G` is isomorphic to the restriction
to `V_e` of `z^* P`, where `z : C° → F × C°` is the zero section and `P` is the sheaf of the local
homology K-sheaf `prodOrientationKSheaf` of `F × C°`. On `V_e` the map `i°` is the product chart
after the zero section `V_e → W'` (`inclusion'_comp_interiorInclusion`), and that zero section
followed by the inclusion `W' → F × C°` is `z` on `V_e`
(`zeroSectionInteriorSlice_comp_inclusion'`); in between,
`productChartKSheafPullbackIso` identifies the two pullbacks to `W'`
(`sliceRestrictPullbackIso_def`). -/
def sliceRestrictPullbackIso :
    letI := h.chartedSpace
    haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
    haveI := ChartedSpace.locallyCompactSpace E' (I'.interior C)
    (Opens.sheafRestrict (X := TopCat.of _) (h.interiorSliceSource e)).obj
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom h.interiorInclusion)).obj
          ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
            (orientationKSheaf (ModuleCat.of k k) (I.interior T) E))) ≅
      (Opens.sheafRestrict (X := TopCat.of _) (h.interiorSliceSource e)).obj
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.zeroSectionProd F (I'.interior C))).obj
          ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × I'.interior C))).inverse.obj
            (prodOrientationKSheaf k F (I'.interior C) E'))) :=
  letI := h.chartedSpace
  haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
  haveI := ChartedSpace.locallyCompactSpace E' (I'.interior C)
  haveI : LocallyCompactSpace ((Opens.toTopCat (TopCat.of (F × I'.interior C))).obj
      (productChartInteriorSource h he)) :=
    (productChartInteriorSource h he).isOpen.locallyCompactSpace
  (Opens.pullbackCompSheafRestrictIso (ModuleCat.{w} k) _ _
      (inclusion'_comp_interiorInclusion h he)).app _ ≪≫
    ((TopCat.Sheaf.pullbackComp (ModuleCat.{w} k) _ _).app _).symm ≪≫
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) _).mapIso
      ((TopCat.Sheaf.sheafEquivKSheafInversePullbackIso
          (isOpenEmbedding_productChartInteriorSlice h he).injective).app _ ≪≫
        (TopCat.sheafEquivKSheaf _ _).inverse.mapIso (productChartKSheafPullbackIso h he k) ≪≫
        ((TopCat.Sheaf.sheafEquivKSheafInversePullbackIso
          (Opens.isOpenEmbedding (X := TopCat.of _)
            (productChartInteriorSource h he)).injective).app _).symm) ≪≫
    (TopCat.Sheaf.pullbackComp (ModuleCat.{w} k) _ _).app _ ≪≫
    ((Opens.pullbackCompSheafRestrictIso (ModuleCat.{w} k) _ _
      (zeroSectionInteriorSlice_comp_inclusion' h he).symm).app _).symm

theorem sliceRestrictPullbackIso_def :
    letI := h.chartedSpace
    haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
    haveI := ChartedSpace.locallyCompactSpace E' (I'.interior C)
    haveI : LocallyCompactSpace ((Opens.toTopCat (TopCat.of (F × I'.interior C))).obj
        (productChartInteriorSource h he)) :=
      (productChartInteriorSource h he).isOpen.locallyCompactSpace
    sliceRestrictPullbackIso h he k =
      (Opens.pullbackCompSheafRestrictIso (ModuleCat.{w} k) _ _
          (inclusion'_comp_interiorInclusion h he)).app _ ≪≫
        ((TopCat.Sheaf.pullbackComp (ModuleCat.{w} k) _ _).app _).symm ≪≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k) _).mapIso
          ((TopCat.Sheaf.sheafEquivKSheafInversePullbackIso
              (isOpenEmbedding_productChartInteriorSlice h he).injective).app _ ≪≫
            (TopCat.sheafEquivKSheaf _ _).inverse.mapIso
              (productChartKSheafPullbackIso h he k) ≪≫
            ((TopCat.Sheaf.sheafEquivKSheafInversePullbackIso
              (Opens.isOpenEmbedding (X := TopCat.of _)
                (productChartInteriorSource h he)).injective).app _).symm) ≪≫
        (TopCat.Sheaf.pullbackComp (ModuleCat.{w} k) _ _).app _ ≪≫
        ((Opens.pullbackCompSheafRestrictIso (ModuleCat.{w} k) _ _
          (zeroSectionInteriorSlice_comp_inclusion' h he).symm).app _).symm :=
  (rfl)

/-- **The twisted slice isomorphism over the source of a normal slice chart.** Let `ν` be a
normal coordinate of a slice `C ⊆ T`, with `C` charted by `IsNormalCoordinate.chartedSpace`, let
`e` be a normal slice chart of `(ν, C)`, and suppose that `C` is nonempty. Write `G` and `G_C`
for the sheaves of the orientation K-sheaves of `T°` and `C°`, `i° : C° → T°` for the inclusion,
`L = k ⊗ o_F`, and `V_e` for the points of `C°` in the source of `e`. Then the restriction to
`V_e` of `Hom_k(L, i°^* G)` is isomorphic to the restriction to `V_e` of `G_C`.

It moves the twist past the restriction (`Functor.sheafPushforwardContinuousCompSheafComposeIso`
at the inclusion of `V_e`), identifies
`(i°^* G)|_{V_e}` with `(z^* P)|_{V_e}` (`sliceRestrictPullbackIso`), and restricts to `V_e` the
cross product with the orientation line of `F` along the zero section
(`orientationLineCrossSheafIso`); see `twistedSliceIso_def`. -/
def twistedSliceIso :
    letI := h.chartedSpace
    haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
    haveI := ChartedSpace.locallyCompactSpace E' (I'.interior C)
    (Opens.sheafRestrict (X := TopCat.of _) (h.interiorSliceSource e)).obj
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).obj
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom h.interiorInclusion)).obj
            ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
              (orientationKSheaf (ModuleCat.of k k) (I.interior T) E)))) ≅
      (Opens.sheafRestrict (X := TopCat.of _) (h.interiorSliceSource e)).obj
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I'.interior C))).inverse.obj
          (orientationKSheaf (ModuleCat.of k k) (I'.interior C) E')) :=
  letI := h.chartedSpace
  haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
  haveI := ChartedSpace.locallyCompactSpace E' (I'.interior C)
  -- Instance search does not find `Opens.isContinuous_functor_isOpenEmbedding_ofHom_val` for
  -- the open `V_e` of `C°`, so the instance is given here.
  haveI := (Opens.isOpenEmbedding_ofHom_val (X := TopCat.of (I'.interior C))
    (h.interiorSliceSource e)).functor_isContinuous
  ((Functor.sheafPushforwardContinuousCompSheafComposeIso
      (Opens.isOpenEmbedding_ofHom_val (X := TopCat.of (I'.interior C))
        (h.interiorSliceSource e)).functor _ _ _).app _).symm ≪≫
    (sheafCompose _ _).mapIso (sliceRestrictPullbackIso h he k) ≪≫
    (Functor.sheafPushforwardContinuousCompSheafComposeIso
      (Opens.isOpenEmbedding_ofHom_val (X := TopCat.of (I'.interior C))
        (h.interiorSliceSource e)).functor _ _ _).app _ ≪≫
    (Opens.sheafRestrict (X := TopCat.of _) (h.interiorSliceSource e)).mapIso
      (orientationLineCrossSheafIso k F (I'.interior C) E')

theorem twistedSliceIso_def :
    letI := h.chartedSpace
    haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
    haveI := ChartedSpace.locallyCompactSpace E' (I'.interior C)
    haveI := (Opens.isOpenEmbedding_ofHom_val (X := TopCat.of (I'.interior C))
      (h.interiorSliceSource e)).functor_isContinuous
    twistedSliceIso h he k =
      ((Functor.sheafPushforwardContinuousCompSheafComposeIso
          (Opens.isOpenEmbedding_ofHom_val (X := TopCat.of (I'.interior C))
            (h.interiorSliceSource e)).functor _ _ _).app _).symm ≪≫
        (sheafCompose _ _).mapIso (sliceRestrictPullbackIso h he k) ≪≫
        (Functor.sheafPushforwardContinuousCompSheafComposeIso
          (Opens.isOpenEmbedding_ofHom_val (X := TopCat.of (I'.interior C))
            (h.interiorSliceSource e)).functor _ _ _).app _ ≪≫
        (Opens.sheafRestrict (X := TopCat.of _) (h.interiorSliceSource e)).mapIso
          (orientationLineCrossSheafIso k F (I'.interior C) E') :=
  (rfl)

end Sheaves

end IsNormalSliceChart

end SymplecticGeometry

end
