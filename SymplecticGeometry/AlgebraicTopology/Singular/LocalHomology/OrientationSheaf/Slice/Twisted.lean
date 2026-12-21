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
  (`TopologicalSpace.Opens.sheafComposeSheafRestrictIso`);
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

open Opens in
omit [FiniteDimensional ℝ E] in
/-- A step of `stalkFunctor_map_sliceRestrictPullbackIso_hom`: the target side. The stalk maps
of the last two isomorphisms of `sliceRestrictPullbackIso`, read through `sheafRestrictStalkIso`
and `TopCat.Sheaf.stalkPullbackIso`, are `stalkPullbackIso` along the inclusion `W' → F × C°`
at the point `(0, y)` of `W'`. -/
private theorem stalk_sliceRestrictPullbackIso_target (y : h.interiorSliceSource e) :
    letI := h.chartedSpace
    haveI := ChartedSpace.locallyCompactSpace E' (I'.interior C)
    haveI : LocallyCompactSpace ((Opens.toTopCat (TopCat.of (F × I'.interior C))).obj
        (productChartInteriorSource h he)) :=
      (productChartInteriorSource h he).isOpen.locallyCompactSpace
  (TopCat.Sheaf.stalkPullbackIso (TopCat.ofHom (zeroSectionInteriorSlice h he))
      ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
        (Opens.inclusion' (X := TopCat.of _) (productChartInteriorSource h he))).obj
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × I'.interior C))).inverse.obj
          (prodOrientationKSheaf k F (I'.interior C) E'))) y).inv ≫
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
      ((TopCat.Sheaf.pullbackComp (ModuleCat.{w} k) _ _).app _ ≪≫
        ((Opens.pullbackCompSheafRestrictIso (ModuleCat.{w} k) _ _
          (zeroSectionInteriorSlice_comp_inclusion' h he).symm).app
            ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × I'.interior C))).inverse.obj
              (prodOrientationKSheaf k F (I'.interior C) E'))).symm).hom.hom ≫
    ((h.interiorSliceSource e).sheafRestrictStalkIso
      ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.zeroSectionProd F (I'.interior C))).obj
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × I'.interior C))).inverse.obj
          (prodOrientationKSheaf k F (I'.interior C) E'))) y).hom ≫
    (TopCat.Sheaf.stalkPullbackIso (TopCat.zeroSectionProd F (I'.interior C)) _ y).hom =
  (TopCat.Sheaf.stalkPullbackIso
      (Opens.inclusion' (X := TopCat.of _) (productChartInteriorSource h he))
      ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × I'.interior C))).inverse.obj
          (prodOrientationKSheaf k F (I'.interior C) E')) (zeroSectionInteriorSlice h he y)).hom ≫
    eqToHom (congrArg (TopCat.Presheaf.stalk _) (ConcreteCategory.congr_hom
      (zeroSectionInteriorSlice_comp_inclusion' h he) y)) := by
  let := h.chartedSpace
  have := ChartedSpace.locallyCompactSpace E' (I'.interior C)
  have : LocallyCompactSpace ((Opens.toTopCat (TopCat.of (F × I'.interior C))).obj
      (productChartInteriorSource h he)) :=
    (productChartInteriorSource h he).isOpen.locallyCompactSpace
  have K :=
    (stalkPullbackIso_inv_comp_sheafRestrictStalkIso_inv_comp_stalkFunctor_map_of_comp_eq_assoc
    (TopCat.zeroSectionProd F (I'.interior C)).hom _
    (zeroSectionInteriorSlice_comp_inclusion' h he).symm _ y
    ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
      ((TopCat.Sheaf.pullbackComp (ModuleCat.{w} k) (TopCat.ofHom (zeroSectionInteriorSlice h he))
        (Opens.inclusion' (X := TopCat.of _) (productChartInteriorSource h he))).inv.app
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × I'.interior C))).inverse.obj
          (prodOrientationKSheaf k F (I'.interior C) E'))).hom)).trans
    ((Category.assoc _ _ _).trans (whisker_eq _
      (TopCat.Sheaf.stalkPullbackIso_inv_comp_stalkFunctor_map_pullbackComp_inv_app
      (TopCat.ofHom (zeroSectionInteriorSlice h he))
      (Opens.inclusion' (X := TopCat.of _) (productChartInteriorSource h he)) _ y)))
  have hM := (Iso.inv_comp_eq _).1 ((Iso.inv_comp_eq _).1 K)
  have hmM := (whisker_eq ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
      ((TopCat.Sheaf.pullbackComp (ModuleCat.{w} k) _ _).app _ ≪≫
        ((Opens.pullbackCompSheafRestrictIso (ModuleCat.{w} k) _ _
          (zeroSectionInteriorSlice_comp_inclusion' h he).symm).app
            ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × I'.interior C))).inverse.obj
              (prodOrientationKSheaf k F (I'.interior C) E'))).symm).hom.hom)
      (CategoryTheory.Functor.map_comp _ _ _).symm).trans
      ((CategoryTheory.Functor.map_comp _ _ _).symm.trans
      ((congrArg (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
        (congrArg (fun φ ↦ φ.hom) ((TopCat.Sheaf.pullbackComp (ModuleCat.{w} k) _ _).app _ ≪≫
        ((Opens.pullbackCompSheafRestrictIso (ModuleCat.{w} k) _ _
          (zeroSectionInteriorSlice_comp_inclusion' h he).symm).app
            ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × I'.interior C))).inverse.obj
              (prodOrientationKSheaf k F (I'.interior C) E'))).symm).hom_inv_id)).trans
        (CategoryTheory.Functor.map_id _ _)))
  refine (Iso.inv_comp_eq _).2 ?_
  exact (Iso.comp_hom_eq_id (eqToIso (congrArg (TopCat.Presheaf.stalk _)
      (ConcreteCategory.congr_hom (zeroSectionInteriorSlice_comp_inclusion' h he).symm y)) ≪≫
    (TopCat.Sheaf.stalkPullbackIso (Opens.inclusion' (X := TopCat.of _)
      (productChartInteriorSource h he)) _ (zeroSectionInteriorSlice h he y)).symm ≪≫
    (TopCat.Sheaf.stalkPullbackIso (TopCat.ofHom (zeroSectionInteriorSlice h he)) _ y).symm)).1
    ((Category.assoc _ _ _).trans (((whisker_eq _ hM).symm.trans hmM)))

open TopCat.Sheaf in
/-- A step of `stalkFunctor_map_sliceRestrictPullbackIso_hom`: the middle isomorphism. At a
point `w` of `W'`, its stalk map, read through `stalkPullbackIso` and `sheafStalkIso` on both
sides, is the component of `productChartKSheafPullbackIso` on `{w}`, up to the maps of the
K-sheaves along `Compacts.map_singleton`. -/
private theorem stalk_sliceRestrictPullbackIso_productChart (y : h.interiorSliceSource e) :
    letI := h.chartedSpace
    haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
    haveI := ChartedSpace.locallyCompactSpace E' (I'.interior C)
    haveI : LocallyCompactSpace ((Opens.toTopCat (TopCat.of (F × I'.interior C))).obj
        (productChartInteriorSource h he)) :=
      (productChartInteriorSource h he).isOpen.locallyCompactSpace
  (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (zeroSectionInteriorSlice h he y)).map
    ((TopCat.Sheaf.sheafEquivKSheafInversePullbackIso
        (isOpenEmbedding_productChartInteriorSlice h he).injective).app
          (orientationKSheaf (ModuleCat.of k k) (I.interior T) E) ≪≫
      (TopCat.sheafEquivKSheaf _ _).inverse.mapIso (productChartKSheafPullbackIso h he k) ≪≫
      ((TopCat.Sheaf.sheafEquivKSheafInversePullbackIso
        (Opens.isOpenEmbedding (X := TopCat.of _) (productChartInteriorSource h he)).injective).app
          (prodOrientationKSheaf k F (I'.interior C) E')).symm).hom.hom ≫
    (TopCat.Sheaf.stalkPullbackIso
      (Opens.inclusion' (X := TopCat.of _) (productChartInteriorSource h he))
      ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × I'.interior C))).inverse.obj
          (prodOrientationKSheaf k F (I'.interior C) E')) (zeroSectionInteriorSlice h he y)).hom ≫
    (TopCat.KSheaf.sheafStalkIso (prodOrientationKSheaf k F (I'.interior C) E')
      (Opens.inclusion' (X := TopCat.of _) (productChartInteriorSource h he)
        (zeroSectionInteriorSlice h he y))).hom =
  (TopCat.Sheaf.stalkPullbackIso (TopCat.ofHom (productChartInteriorSlice h he))
      ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
          (orientationKSheaf (ModuleCat.of k k) (I.interior T) E))
        (zeroSectionInteriorSlice h he y)).hom ≫
    (TopCat.KSheaf.sheafStalkIso (orientationKSheaf (ModuleCat.of k k) (I.interior T) E)
      (TopCat.ofHom (productChartInteriorSlice h he) (zeroSectionInteriorSlice h he y))).hom ≫
    (orientationKSheaf (ModuleCat.of k k) (I.interior T) E).obj.map (eqToHom (congrArg Opposite.op
      (Compacts.map_singleton (TopCat.ofHom (productChartInteriorSlice h he)).hom.continuous
        (zeroSectionInteriorSlice h he y)).symm)) ≫
    (productChartKSheafPullbackIso h he k).hom.hom.app
      (Opposite.op {zeroSectionInteriorSlice h he y}) ≫
    (prodOrientationKSheaf k F (I'.interior C) E').obj.map (eqToHom (congrArg Opposite.op
      (Compacts.map_singleton (Opens.inclusion' (X := TopCat.of _)
        (productChartInteriorSource h he)).hom.continuous (zeroSectionInteriorSlice h he y)))) := by
  let := h.chartedSpace
  have := ChartedSpace.locallyCompactSpace E (I.interior T)
  have := ChartedSpace.locallyCompactSpace E' (I'.interior C)
  have : LocallyCompactSpace ((Opens.toTopCat (TopCat.of (F × I'.interior C))).obj
      (productChartInteriorSource h he)) :=
    (productChartInteriorSource h he).isOpen.locallyCompactSpace
  have Cj := (Iso.inv_comp_eq ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k)
      (zeroSectionInteriorSlice h he y)).mapIso ((sheafToPresheaf _ _).mapIso
        ((TopCat.Sheaf.sheafEquivKSheafInversePullbackIso
          (Opens.isOpenEmbedding (X := TopCat.of _)
            (productChartInteriorSource h he)).injective).app
            (prodOrientationKSheaf k F (I'.interior C) E'))))).2
    (stalkFunctor_map_sheafEquivKSheafInversePullbackIso_hom_app_comp_sheafStalkIso_hom_comp_map
      (Opens.isOpenEmbedding (X := TopCat.of _) (productChartInteriorSource h he)).injective
      (prodOrientationKSheaf k F (I'.interior C) E') (zeroSectionInteriorSlice h he y)).symm
  refine ((((CategoryTheory.Functor.map_comp _ _ _).trans
    (whisker_eq _ (CategoryTheory.Functor.map_comp _ _ _))) =≫ _).trans ?_)
  refine (Category.assoc _ _ _).trans ?_
  refine (whisker_eq _ ((Category.assoc _ _ _).trans (whisker_eq _ Cj))).trans ?_
  refine (whisker_eq _ (TopCat.KSheaf.sheafStalkIso_hom_naturality_assoc _ _ _)).trans ?_
  refine (stalkFunctor_map_sheafEquivKSheafInversePullbackIso_hom_app_comp_sheafStalkIso_hom_assoc
    (isOpenEmbedding_productChartInteriorSlice h he).injective _ _ _).trans ?_
  exact (Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [T2Space T] in
/-- On `V_e`, the product chart sends `(0, y)` to `i° y`. -/
private theorem productChartInteriorSlice_zeroSectionInteriorSlice (y : h.interiorSliceSource e) :
    letI := h.chartedSpace
    TopCat.ofHom (productChartInteriorSlice h he) (zeroSectionInteriorSlice h he y) =
      TopCat.ofHom h.interiorInclusion y := by
  let := h.chartedSpace
  exact Subtype.ext ((coe_productChartInteriorSlice_apply h he _).trans
    ((congrArg (fun p ↦ he.productChart (p.1, (p.2 : C)))
      (coe_zeroSectionInteriorSlice_apply h he y)).trans
    (he.productChart_apply_zero ((h.mem_interiorSliceSource_iff _).1 y.property))))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [T2Space T] in
/-- On `V_e`, the inclusion `W' → F × C°` sends the point `(0, y)` of `W'` to `(0, y)`. -/
private theorem inclusion'_zeroSectionInteriorSlice (y : h.interiorSliceSource e) :
    letI := h.chartedSpace
    Opens.inclusion' (X := TopCat.of _) (productChartInteriorSource h he)
        (zeroSectionInteriorSlice h he y) = TopCat.zeroSectionProd F (I'.interior C) y :=
  coe_zeroSectionInteriorSlice_apply h he y

/-- A step of `stalkFunctor_map_sliceRestrictPullbackIso_hom`: the identity it reduces to once
the outer isomorphisms are computed, with the points written through
`productChartInteriorSlice_zeroSectionInteriorSlice` and `inclusion'_zeroSectionInteriorSlice`. -/
private theorem stalk_sliceRestrictPullbackIso_final (y : h.interiorSliceSource e) :
    letI := h.chartedSpace
    haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
    haveI := ChartedSpace.locallyCompactSpace E' (I'.interior C)
    haveI : LocallyCompactSpace ((Opens.toTopCat (TopCat.of (F × I'.interior C))).obj
        (productChartInteriorSource h he)) :=
      (productChartInteriorSource h he).isOpen.locallyCompactSpace
  (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (zeroSectionInteriorSlice h he y)).map
    ((TopCat.Sheaf.sheafEquivKSheafInversePullbackIso
        (isOpenEmbedding_productChartInteriorSlice h he).injective).app
          (orientationKSheaf (ModuleCat.of k k) (I.interior T) E) ≪≫
      (TopCat.sheafEquivKSheaf _ _).inverse.mapIso (productChartKSheafPullbackIso h he k) ≪≫
      ((TopCat.Sheaf.sheafEquivKSheafInversePullbackIso
        (Opens.isOpenEmbedding (X := TopCat.of _) (productChartInteriorSource h he)).injective).app
          (prodOrientationKSheaf k F (I'.interior C) E')).symm).hom.hom ≫
    ((TopCat.Sheaf.stalkPullbackIso
      (Opens.inclusion' (X := TopCat.of _) (productChartInteriorSource h he))
      ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × I'.interior C))).inverse.obj
          (prodOrientationKSheaf k F (I'.interior C) E')) (zeroSectionInteriorSlice h he y)).hom ≫
      eqToHom (congrArg (TopCat.Presheaf.stalk
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × I'.interior C))).inverse.obj
          (prodOrientationKSheaf k F (I'.interior C) E')).presheaf)
        (inclusion'_zeroSectionInteriorSlice h he y))) ≫
    (TopCat.KSheaf.sheafStalkIso (prodOrientationKSheaf k F (I'.interior C) E')
      (TopCat.zeroSectionProd F (I'.interior C) y)).hom ≫
    (prodOrientationKSheaf k F (I'.interior C) E').obj.map (eqToHom (congrArg Opposite.op
      (show ({TopCat.zeroSectionProd F (I'.interior C) y} : Compacts (F × I'.interior C)) =
        Compacts.map (Opens.inclusion' (X := TopCat.of _) (productChartInteriorSource h he))
          (Opens.inclusion' (X := TopCat.of _) (productChartInteriorSource h he)).hom.continuous
          {zeroSectionInteriorSlice h he y} from
        ((congrArg (fun x ↦ ({x} : Compacts _)) (ConcreteCategory.congr_hom
          (zeroSectionInteriorSlice_comp_inclusion' h he) y)).symm.trans
        (Compacts.map_singleton
          (Opens.inclusion' (X := TopCat.of _) (productChartInteriorSource h he)).hom.continuous
          (zeroSectionInteriorSlice h he y)).symm)))) =
  (TopCat.Sheaf.stalkPullbackIso (TopCat.ofHom (productChartInteriorSlice h he))
      ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
          (orientationKSheaf (ModuleCat.of k k) (I.interior T) E))
      (zeroSectionInteriorSlice h he y)).hom ≫
    eqToHom (congrArg (TopCat.Presheaf.stalk
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
          (orientationKSheaf (ModuleCat.of k k) (I.interior T) E)).presheaf)
        (productChartInteriorSlice_zeroSectionInteriorSlice h he y)) ≫
    (TopCat.KSheaf.sheafStalkIso (orientationKSheaf (ModuleCat.of k k) (I.interior T) E)
      (TopCat.ofHom h.interiorInclusion y)).hom ≫
    (orientationKSheaf (ModuleCat.of k k) (I.interior T) E).obj.map (eqToHom (congrArg Opposite.op
      (show ({TopCat.ofHom h.interiorInclusion y} : Compacts (I.interior T)) =
        Compacts.map (TopCat.ofHom (productChartInteriorSlice h he))
          (TopCat.ofHom (productChartInteriorSlice h he)).hom.continuous
          {zeroSectionInteriorSlice h he y} from
        ((congrArg (fun x ↦ ({x} : Compacts _)) (ConcreteCategory.congr_hom
          (inclusion'_comp_interiorInclusion h he) y)).trans
          (Compacts.map_singleton (TopCat.ofHom (productChartInteriorSlice h he)).hom.continuous
            (zeroSectionInteriorSlice h he y)).symm)))) ≫
    (productChartKSheafPullbackIso h he k).hom.hom.app
      (Opposite.op {zeroSectionInteriorSlice h he y}) := by
  let := h.chartedSpace
  have := ChartedSpace.locallyCompactSpace E (I.interior T)
  have := ChartedSpace.locallyCompactSpace E' (I'.interior C)
  have : LocallyCompactSpace ((Opens.toTopCat (TopCat.of (F × I'.interior C))).obj
      (productChartInteriorSource h he)) :=
    (productChartInteriorSource h he).isOpen.locallyCompactSpace
  have hα := stalk_sliceRestrictPullbackIso_productChart h he k y
  have trP : ∀ (a b : F × I'.interior C) (hab : a = b),
      eqToHom (congrArg (TopCat.Presheaf.stalk
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × I'.interior C))).inverse.obj
          (prodOrientationKSheaf k F (I'.interior C) E')).presheaf) hab) ≫
        (TopCat.KSheaf.sheafStalkIso (prodOrientationKSheaf k F (I'.interior C) E') b).hom =
      (TopCat.KSheaf.sheafStalkIso (prodOrientationKSheaf k F (I'.interior C) E') a).hom ≫
        (prodOrientationKSheaf k F (I'.interior C) E').obj.map
          (eqToHom (congrArg (fun x ↦ Opposite.op ({x} : Compacts (F × I'.interior C))) hab)) := by
    rintro a b rfl
    simp
  have trO : ∀ (a b : I.interior T) (hab : a = b),
      eqToHom (congrArg (TopCat.Presheaf.stalk
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
          (orientationKSheaf (ModuleCat.of k k) (I.interior T) E)).presheaf) hab) ≫
        (TopCat.KSheaf.sheafStalkIso
          (orientationKSheaf (ModuleCat.of k k) (I.interior T) E) b).hom =
      (TopCat.KSheaf.sheafStalkIso (orientationKSheaf (ModuleCat.of k k) (I.interior T) E) a).hom ≫
        (orientationKSheaf (ModuleCat.of k k) (I.interior T) E).obj.map
          (eqToHom (congrArg (fun x ↦ Opposite.op ({x} : Compacts (I.interior T))) hab)) := by
    rintro a b rfl
    simp
  refine Eq.trans ?_ (whisker_eq _ ((Category.assoc _ _ _).symm.trans
    ((trO (TopCat.ofHom (productChartInteriorSlice h he) (zeroSectionInteriorSlice h he y))
      (TopCat.ofHom h.interiorInclusion y)
      (productChartInteriorSlice_zeroSectionInteriorSlice h he y) =≫ _).trans
      (Category.assoc _ _ _)))).symm
  refine (whisker_eq _ ((Category.assoc _ _ _).trans
    (whisker_eq _ ((Category.assoc _ _ _).symm.trans
      ((trP _ _ (inclusion'_zeroSectionInteriorSlice h he y) =≫ _).trans
        (Category.assoc _ _ _)))))).trans ?_
  refine ((Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _))).symm.trans ?_
  refine (hα =≫ _).trans ?_
  refine (Category.assoc _ _ _).trans
    (whisker_eq _ ((Category.assoc _ _ _).trans (whisker_eq _ ?_)))
  -- What is left is an identity of maps between values of the two K-sheaves: the two maps of
  -- `prodOrientationKSheaf` along `eqToHom`s after `φ` cancel, and the two maps of the
  -- orientation K-sheaf along `eqToHom`s compose to the one on the left.
  have key : ∀ {a b c : (Compacts (I.interior T))ᵒᵖ} {a' b' c' : (Compacts (F × I'.interior C))ᵒᵖ}
      (p : a = b) (p₁ : a = c) (p₂ : c = b)
      (φ : (orientationKSheaf (ModuleCat.of k k) (I.interior T) E).obj.obj b ⟶
        (prodOrientationKSheaf k F (I'.interior C) E').obj.obj a')
      (q₁ : a' = b') (q₂ : b' = c') (q₃ : c' = a'),
      ((orientationKSheaf (ModuleCat.of k k) (I.interior T) E).obj.map (eqToHom p) ≫ φ ≫
          (prodOrientationKSheaf k F (I'.interior C) E').obj.map (eqToHom q₁)) ≫
          (prodOrientationKSheaf k F (I'.interior C) E').obj.map (eqToHom q₂) ≫
          (prodOrientationKSheaf k F (I'.interior C) E').obj.map (eqToHom q₃) =
        (orientationKSheaf (ModuleCat.of k k) (I.interior T) E).obj.map (eqToHom p₁) ≫
          (orientationKSheaf (ModuleCat.of k k) (I.interior T) E).obj.map (eqToHom p₂) ≫ φ := by
    intros
    subst_vars
    simp
  exact key _ _ _ _ _ _ _

open Opens TopCat.Sheaf in
/-- **The stalks of `sliceRestrictPullbackIso`.** At a point `y` of `V_e`, read the stalks of both
sides through `TopologicalSpace.Opens.sheafRestrictStalkIso`, `TopCat.Sheaf.stalkPullbackIso`
(along `i°` and along the zero section `C° → F × C°`) and `TopCat.KSheaf.sheafStalkIso` (at
`i° y` and at `(0, y)`). Then the stalk map of `sliceRestrictPullbackIso` is the component of
`productChartKSheafPullbackIso` on `{w}`, `w = (0, y) ∈ W'`, between the values of the two
K-sheaves on the images `{i° y}` and `{(0, y)}` of `{w}` (`Compacts.map_singleton`). -/
theorem stalkFunctor_map_sliceRestrictPullbackIso_hom (y : h.interiorSliceSource e) :
    letI := h.chartedSpace
    haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
    haveI := ChartedSpace.locallyCompactSpace E' (I'.interior C)
    haveI : LocallyCompactSpace ((Opens.toTopCat (TopCat.of (F × I'.interior C))).obj
        (productChartInteriorSource h he)) :=
      (productChartInteriorSource h he).isOpen.locallyCompactSpace
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of (h.interiorSliceSource e))
        y).map (sliceRestrictPullbackIso h he k).hom.hom ≫
      ((h.interiorSliceSource e).sheafRestrictStalkIso
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.zeroSectionProd F (I'.interior C))).obj
          ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × I'.interior C))).inverse.obj
            (prodOrientationKSheaf k F (I'.interior C) E'))) y).hom ≫
      (TopCat.Sheaf.stalkPullbackIso (TopCat.zeroSectionProd F (I'.interior C)) _ y).hom ≫
      (TopCat.KSheaf.sheafStalkIso (prodOrientationKSheaf k F (I'.interior C) E') _).hom ≫
      (prodOrientationKSheaf k F (I'.interior C) E').obj.map (eqToHom (congrArg Opposite.op
        (show ({TopCat.zeroSectionProd F (I'.interior C) y} : Compacts (F × I'.interior C)) =
          Compacts.map (Opens.inclusion' (X := TopCat.of _) (productChartInteriorSource h he))
            (Opens.inclusion' (X := TopCat.of _) (productChartInteriorSource h he)).hom.continuous
            {zeroSectionInteriorSlice h he y} from
          ((congrArg (fun x ↦ ({x} : Compacts _)) (ConcreteCategory.congr_hom
            (zeroSectionInteriorSlice_comp_inclusion' h he) y)).symm.trans
          (Compacts.map_singleton
            (Opens.inclusion' (X := TopCat.of _) (productChartInteriorSource h he)).hom.continuous
            (zeroSectionInteriorSlice h he y)).symm)))) =
    ((h.interiorSliceSource e).sheafRestrictStalkIso
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom h.interiorInclusion)).obj
          ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
            (orientationKSheaf (ModuleCat.of k k) (I.interior T) E))) y).hom ≫
      (TopCat.Sheaf.stalkPullbackIso (TopCat.ofHom h.interiorInclusion) _ y).hom ≫
      (TopCat.KSheaf.sheafStalkIso (orientationKSheaf (ModuleCat.of k k) (I.interior T) E) _).hom ≫
      (orientationKSheaf (ModuleCat.of k k) (I.interior T) E).obj.map (eqToHom (congrArg Opposite.op
        (show ({TopCat.ofHom h.interiorInclusion y} : Compacts (I.interior T)) =
          Compacts.map (TopCat.ofHom (productChartInteriorSlice h he))
            (TopCat.ofHom (productChartInteriorSlice h he)).hom.continuous
            {zeroSectionInteriorSlice h he y} from
          ((congrArg (fun x ↦ ({x} : Compacts _)) (ConcreteCategory.congr_hom
            (inclusion'_comp_interiorInclusion h he) y)).trans
            (Compacts.map_singleton (TopCat.ofHom (productChartInteriorSlice h he)).hom.continuous
              (zeroSectionInteriorSlice h he y)).symm)))) ≫
      (productChartKSheafPullbackIso h he k).hom.hom.app
        (Opposite.op {zeroSectionInteriorSlice h he y}) := by
  let := h.chartedSpace
  have := ChartedSpace.locallyCompactSpace E (I.interior T)
  have := ChartedSpace.locallyCompactSpace E' (I'.interior C)
  have : LocallyCompactSpace ((Opens.toTopCat (TopCat.of (F × I'.interior C))).obj
      (productChartInteriorSource h he)) :=
    (productChartInteriorSource h he).isOpen.locallyCompactSpace
  have hsplit : (sliceRestrictPullbackIso h he k).hom.hom =
      ((Opens.pullbackCompSheafRestrictIso (ModuleCat.{w} k) _ _
          (inclusion'_comp_interiorInclusion h he)).app _).hom.hom ≫
        (((TopCat.Sheaf.pullbackComp (ModuleCat.{w} k) _ _).app _).symm ≪≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k) _).mapIso
          ((TopCat.Sheaf.sheafEquivKSheafInversePullbackIso
              (isOpenEmbedding_productChartInteriorSlice h he).injective).app _ ≪≫
            (TopCat.sheafEquivKSheaf _ _).inverse.mapIso
              (productChartKSheafPullbackIso h he k) ≪≫
            ((TopCat.Sheaf.sheafEquivKSheafInversePullbackIso
              (Opens.isOpenEmbedding (X := TopCat.of _)
                (productChartInteriorSource h he)).injective).app _).symm) ≪≫
        ((TopCat.Sheaf.pullbackComp (ModuleCat.{w} k) _ _).app _ ≪≫
        ((Opens.pullbackCompSheafRestrictIso (ModuleCat.{w} k) _ _
          (zeroSectionInteriorSlice_comp_inclusion' h he).symm).app _).symm)).hom.hom := by
    rw [sliceRestrictPullbackIso_def, Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom]
  rw [hsplit, Functor.map_comp, Category.assoc]
  refine (Iso.inv_comp_eq _).1 ((Iso.inv_comp_eq _).1 ?_)
  refine (stalkPullbackIso_inv_comp_sheafRestrictStalkIso_inv_comp_stalkFunctor_map_of_comp_eq_assoc
    h.interiorInclusion _ (inclusion'_comp_interiorInclusion h he) _ y _).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (eqToHom_comp_iff (C := ModuleCat.{w} k) _ _ _).2 ?_
  refine (stalkPullbackIso_ofHom_comp_inv_comp_stalkFunctor_map_pullbackComp_trans_assoc
    (zeroSectionInteriorSlice h he) (productChartInteriorSlice h he) _ _ _ y _).trans ?_
  have hT := stalk_sliceRestrictPullbackIso_target h he k y
  have hT2 := hT =≫
    ((TopCat.KSheaf.sheafStalkIso (prodOrientationKSheaf k F (I'.interior C) E') _).hom ≫
      (prodOrientationKSheaf k F (I'.interior C) E').obj.map (eqToHom (congrArg Opposite.op
        (show ({TopCat.zeroSectionProd F (I'.interior C) y} : Compacts (F × I'.interior C)) =
          Compacts.map (Opens.inclusion' (X := TopCat.of _) (productChartInteriorSource h he))
            (Opens.inclusion' (X := TopCat.of _) (productChartInteriorSource h he)).hom.continuous
            {zeroSectionInteriorSlice h he y} from
          ((congrArg (fun x ↦ ({x} : Compacts _)) (ConcreteCategory.congr_hom
            (zeroSectionInteriorSlice_comp_inclusion' h he) y)).symm.trans
          (Compacts.map_singleton
            (Opens.inclusion' (X := TopCat.of _) (productChartInteriorSource h he)).hom.continuous
            (zeroSectionInteriorSlice h he y)).symm)))))
  simp only [Category.assoc] at hT2
  refine (whisker_eq _ (whisker_eq _ hT2)).trans ?_
  refine (Iso.inv_comp_eq _).2 ?_
  exact stalk_sliceRestrictPullbackIso_final h he k y

/-- **The twisted slice isomorphism over the source of a normal slice chart.** Let `ν` be a
normal coordinate of a slice `C ⊆ T`, with `C` charted by `IsNormalCoordinate.chartedSpace`, let
`e` be a normal slice chart of `(ν, C)`, and suppose that `C` is nonempty. Write `G` and `G_C`
for the sheaves of the orientation K-sheaves of `T°` and `C°`, `i° : C° → T°` for the inclusion,
`L = k ⊗ o_F`, and `V_e` for the points of `C°` in the source of `e`. Then the restriction to
`V_e` of `Hom_k(L, i°^* G)` is isomorphic to the restriction to `V_e` of `G_C`.

It moves the twist past the restriction (`Opens.sheafComposeSheafRestrictIso`), identifies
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
  ((Opens.sheafComposeSheafRestrictIso _ _).app _).symm ≪≫
    (sheafCompose _ _).mapIso (sliceRestrictPullbackIso h he k) ≪≫
    (Opens.sheafComposeSheafRestrictIso _ _).app _ ≪≫
    (Opens.sheafRestrict (X := TopCat.of _) (h.interiorSliceSource e)).mapIso
      (orientationLineCrossSheafIso k F (I'.interior C) E')

theorem twistedSliceIso_def :
    letI := h.chartedSpace
    haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
    haveI := ChartedSpace.locallyCompactSpace E' (I'.interior C)
    twistedSliceIso h he k =
      ((Opens.sheafComposeSheafRestrictIso _ _).app _).symm ≪≫
        (sheafCompose _ _).mapIso (sliceRestrictPullbackIso h he k) ≪≫
        (Opens.sheafComposeSheafRestrictIso _ _).app _ ≪≫
        (Opens.sheafRestrict (X := TopCat.of _) (h.interiorSliceSource e)).mapIso
          (orientationLineCrossSheafIso k F (I'.interior C) E') :=
  (rfl)

end Sheaves

end IsNormalSliceChart

end SymplecticGeometry

end
