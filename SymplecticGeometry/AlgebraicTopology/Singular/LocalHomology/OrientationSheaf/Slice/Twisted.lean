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
step. For the second step, `localHomologyMap_comp_productChartKSheafPullbackIso_hom_hom_app`
(in `SymplecticGeometry.IsNormalSliceChart`) gives the components of the isomorphism of
K-sheaves on `W'` as maps of local homology: the excision isomorphism of the inclusion after
the inverse of that of the product chart. At a point `y` of `V_e`,
`stalkFunctor_map_sliceRestrictPullbackIso_hom` reads the stalk map of the second step as the
component of that isomorphism on the point `(0, y)` of `W'`, and
`localHomologyMap_comp_stalkFunctor_map_sliceRestrictPullbackIso_hom` puts the two together: the
stalk map is the excision isomorphism of the inclusion at `(0, y)` after the inverse of that of
the product chart.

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

/-- On `V_e`, the product chart sends `(0, y)` to `i° y`. -/
theorem productChartInteriorSlice_zeroSectionInteriorSlice (y : h.interiorSliceSource e) :
    letI := h.chartedSpace
    TopCat.ofHom (productChartInteriorSlice h he) (zeroSectionInteriorSlice h he y) =
      TopCat.ofHom h.interiorInclusion y := by
  let := h.chartedSpace
  exact Subtype.ext ((coe_productChartInteriorSlice_apply h he _).trans
    ((congrArg (fun p ↦ he.productChart (p.1, (p.2 : C)))
      (coe_zeroSectionInteriorSlice_apply h he y)).trans
    (he.productChart_apply_zero ((h.mem_interiorSliceSource_iff _).1 y.property))))

/-- On `V_e`, the inclusion `W' → F × C°` sends the point `(0, y)` of `W'` to `(0, y)`. -/
theorem inclusion'_zeroSectionInteriorSlice (y : h.interiorSliceSource e) :
    letI := h.chartedSpace
    Opens.inclusion' (X := TopCat.of _) (productChartInteriorSource h he)
        (zeroSectionInteriorSlice h he y) = TopCat.zeroSectionProd F (I'.interior C) y :=
  coe_zeroSectionInteriorSlice_apply h he y

/-- On `V_e`, the product chart maps the compact set `{(0, y)}` of `W'` to `{i° y}`. -/
theorem compactsMap_productChartInteriorSlice_singleton (y : h.interiorSliceSource e) :
    letI := h.chartedSpace
    Compacts.map (TopCat.ofHom (productChartInteriorSlice h he))
        (TopCat.ofHom (productChartInteriorSlice h he)).hom.continuous
        {zeroSectionInteriorSlice h he y} =
      {TopCat.ofHom h.interiorInclusion y} := by
  let := h.chartedSpace
  exact (Compacts.map_singleton _ _).trans
    (congrArg _ (productChartInteriorSlice_zeroSectionInteriorSlice h he y))

/-- On `V_e`, the inclusion `W' → F × C°` maps the compact set `{(0, y)}` of `W'` to
`{(0, y)}`. -/
theorem compactsMap_inclusion'_singleton (y : h.interiorSliceSource e) :
    letI := h.chartedSpace
    Compacts.map (Opens.inclusion' (X := TopCat.of _) (productChartInteriorSource h he))
        (Opens.inclusion' (X := TopCat.of _) (productChartInteriorSource h he)).hom.continuous
        {zeroSectionInteriorSlice h he y} =
      {TopCat.zeroSectionProd F (I'.interior C) y} := by
  let := h.chartedSpace
  exact (Compacts.map_singleton _ _).trans
    (congrArg _ (inclusion'_zeroSectionInteriorSlice h he y))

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

/-- **The components of `productChartKSheafPullbackIso` in local homology.** Let `K ⊆ W'` be
compact, `p : W' → T°` the product chart, `ι : W' → F × C°` the inclusion, and
`n = dim F + dim E'`, with `T₁ = p(K)` and `T₂ = ι(K)`. The map
`Hₙ(W', W' ∖ K) → Hₙ(T°, T° ∖ T₁)` induced by `p`, followed by the component at `K` of
`productChartKSheafPullbackIso`, is the map `Hₙ(W', W' ∖ K) → Hₙ(F × C°, F × C° ∖ T₂)` induced
by `ι`. The values of the two pulled back K-sheaves at `K` are read as these local homology
groups through `orientationKSheaf_obj` for `T°` (with `IsNormalCoordinate.finrank_eq_add`) and
`prodOrientationKSheaf_obj`. So the component is the excision isomorphism of `ι` after the
inverse of that of `p`. -/
theorem localHomologyMap_comp_productChartKSheafPullbackIso_hom_hom_app :
    letI := h.chartedSpace
    haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
    haveI := ChartedSpace.locallyCompactSpace E' (I'.interior C)
    haveI : LocallyCompactSpace ((Opens.toTopCat (TopCat.of (F × I'.interior C))).obj
        (productChartInteriorSource h he)) :=
      (productChartInteriorSource h he).isOpen.locallyCompactSpace
    ∀ (K : (Compacts (TopCat.of (productChartInteriorSource h he)))ᵒᵖ) {T₁ : Set (I.interior T)}
      (h₁ : productChartInteriorSlice h he '' (K.unop : Set _) = T₁)
      {T₂ : Set (F × I'.interior C)}
      (h₂ : Subtype.val '' (K.unop : Set (productChartInteriorSource h he)) = T₂),
    CategoryStruct.comp
        (X := (localHomologyKPresheaf (ModuleCat.of k k) (productChartInteriorSource h he)
          (finrank ℝ F + finrank ℝ E')).obj K)
        (localHomologyMap (ModuleCat.of k k) (productChartInteriorSlice h he)
          (S := (K.unop : Set _)) (T := T₁)
          (by subst h₁; exact
            ((isOpenEmbedding_productChartInteriorSlice h he).injective.preimage_image _).subset)
          (finrank ℝ F + finrank ℝ E'))
        (eqToHom (by
            subst h₁
            rw [TopCat.KSheaf.pullback_obj_obj, orientationKSheaf_obj, h.finrank_eq_add]
            rfl) ≫
          (productChartKSheafPullbackIso h he k).hom.hom.app K ≫
          eqToHom (by
            subst h₂
            exact congrArg (fun P ↦ ((TopCat.KPresheaf.pullback
              (Opens.inclusion' (X := TopCat.of _) (productChartInteriorSource h he))).obj P).obj K)
              (prodOrientationKSheaf_obj (E' := E') k F (I'.interior C)))) =
      localHomologyMap (ModuleCat.of k k)
        (Opens.inclusion' (X := TopCat.of _) (productChartInteriorSource h he)).hom
        (M := productChartInteriorSource h he) (S := (K.unop : Set _)) (T := T₂)
        (by subst h₂; exact ((Opens.isOpenEmbedding (X := TopCat.of _)
          (productChartInteriorSource h he)).injective.preimage_image _).subset)
        (finrank ℝ F + finrank ℝ E') := by
  intro K T₁ h₁ T₂ h₂
  subst h₁ h₂
  -- the statement has this instance on `(Opens.toTopCat _).obj W'`; the lemmas below are applied
  -- on the subtype `W'`
  have : LocallyCompactSpace (productChartInteriorSource h he) := by
    let := h.chartedSpace
    have := ChartedSpace.locallyCompactSpace E' (I'.interior C)
    exact (productChartInteriorSource h he).isOpen.locallyCompactSpace
  rw [productChartKSheafPullbackIso_def]
  -- `erw`: the K-sheaves on `W'` and on `(Opens.toTopCat _).obj W'` are the same only by
  -- unfolding, and the maps of local homology start at objects that are equal to those of the
  -- K-presheaves only by `TauCeti.localHomologyKPresheaf_obj`
  erw [Iso.trans_hom, Iso.symm_hom, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    localHomologyKSheafPullbackIso_inv_hom_app]
  erw [Category.assoc, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id]
  exact localHomologyMap_comp_localHomologyKSheafPullbackIso_hom_hom_app_assoc _ _ _ _ _ K rfl _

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
and `TopCat.Sheaf.stalkPullbackIso`, are the inverse of `stalkPullbackIso` along the inclusion
`W' → F × C°` at the point `(0, y)` of `W'`. -/
private theorem stalk_sliceRestrictPullbackIso_target (y : h.interiorSliceSource e) :
    letI := h.chartedSpace
    haveI := ChartedSpace.locallyCompactSpace E' (I'.interior C)
    haveI : LocallyCompactSpace ((Opens.toTopCat (TopCat.of (F × I'.interior C))).obj
        (productChartInteriorSource h he)) :=
      (productChartInteriorSource h he).isOpen.locallyCompactSpace
  (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (zeroSectionInteriorSlice h he))
      ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
        (Opens.inclusion' (X := TopCat.of _) (productChartInteriorSource h he))).obj
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × I'.interior C))).inverse.obj
          (prodOrientationKSheaf k F (I'.interior C) E'))) y).hom ≫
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
    (TopCat.Sheaf.stalkPullbackIso _ (TopCat.zeroSectionProd F (I'.interior C)) _ y).inv =
  (TopCat.Sheaf.stalkPullbackIso _
      (Opens.inclusion' (X := TopCat.of _) (productChartInteriorSource h he))
      ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × I'.interior C))).inverse.obj
          (prodOrientationKSheaf k F (I'.interior C) E')) (zeroSectionInteriorSlice h he y)).inv ≫
    eqToHom (congrArg (TopCat.Presheaf.stalk _) (ConcreteCategory.congr_hom
      (zeroSectionInteriorSlice_comp_inclusion' h he) y)) := by
  let := h.chartedSpace
  have := ChartedSpace.locallyCompactSpace E' (I'.interior C)
  have : LocallyCompactSpace ((Opens.toTopCat (TopCat.of (F × I'.interior C))).obj
      (productChartInteriorSource h he)) :=
    (productChartInteriorSource h he).isOpen.locallyCompactSpace
  -- the stalk map of the inverse composite, read through the same identifications, is
  -- `stalkPullbackIso` along the inclusion `W' → F × C°` and then along the zero section
  have K :=
    (stalkPullbackIso_hom_comp_sheafRestrictStalkIso_inv_comp_stalkFunctor_map_of_comp_eq_assoc
    (TopCat.zeroSectionProd F (I'.interior C)).hom _
    (zeroSectionInteriorSlice_comp_inclusion' h he).symm _ y
    ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
      ((TopCat.Sheaf.pullbackComp (ModuleCat.{w} k) (TopCat.ofHom (zeroSectionInteriorSlice h he))
        (Opens.inclusion' (X := TopCat.of _) (productChartInteriorSource h he))).inv.app
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × I'.interior C))).inverse.obj
          (prodOrientationKSheaf k F (I'.interior C) E'))).hom)).trans
    ((Category.assoc _ _ _).trans (whisker_eq _
      (TopCat.Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackComp_inv_app
      (TopCat.ofHom (zeroSectionInteriorSlice h he))
      (Opens.inclusion' (X := TopCat.of _) (productChartInteriorSource h he)) _ y)))
  -- the stalk maps of the composite and of its inverse cancel
  have hΦ := Functor.map_inv_hom'
    (sheafToPresheaf _ _ ⋙ TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y)
    ((TopCat.Sheaf.pullbackComp (ModuleCat.{w} k) _ _).app _ ≪≫
      ((Opens.pullbackCompSheafRestrictIso (ModuleCat.{w} k) _ _
        (zeroSectionInteriorSlice_comp_inclusion' h he).symm).app
          ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × I'.interior C))).inverse.obj
            (prodOrientationKSheaf k F (I'.interior C) E'))).symm)
  rw [Functor.comp_map, Functor.comp_map, ObjectProperty.ι_map, ObjectProperty.ι_map,
    Iso.trans_inv, Iso.symm_inv, ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp,
    Category.assoc] at hΦ
  -- `K` solved for the two `stalkPullbackIso`s, with its terms written as in `hΦ` and in the
  -- goal: they agree with those of `K` up to unfolding (`TopCat.ofHom_hom`, `Iso.app_hom`)
  have hK : (TopCat.Sheaf.stalkPullbackIso _
        (Opens.inclusion' (X := TopCat.of _) (productChartInteriorSource h he))
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × I'.interior C))).inverse.obj
          (prodOrientationKSheaf k F (I'.interior C) E')) (zeroSectionInteriorSlice h he y)).hom ≫
      (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (zeroSectionInteriorSlice h he))
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (Opens.inclusion' (X := TopCat.of _) (productChartInteriorSource h he))).obj
          ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × I'.interior C))).inverse.obj
            (prodOrientationKSheaf k F (I'.interior C) E'))) y).hom =
      eqToHom (congrArg (TopCat.Presheaf.stalk _) (ConcreteCategory.congr_hom
        (zeroSectionInteriorSlice_comp_inclusion' h he) y)) ≫
      (TopCat.Sheaf.stalkPullbackIso _ (TopCat.zeroSectionProd F (I'.interior C))
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × I'.interior C))).inverse.obj
          (prodOrientationKSheaf k F (I'.interior C) E')) y).hom ≫
      ((h.interiorSliceSource e).sheafRestrictStalkIso
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.zeroSectionProd F (I'.interior C))).obj
          ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × I'.interior C))).inverse.obj
            (prodOrientationKSheaf k F (I'.interior C) E'))) y).inv ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
        ((Opens.pullbackCompSheafRestrictIso (ModuleCat.{w} k) _ _
          (zeroSectionInteriorSlice_comp_inclusion' h he).symm).app
            ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × I'.interior C))).inverse.obj
              (prodOrientationKSheaf k F (I'.interior C) E'))).hom.hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
        ((TopCat.Sheaf.pullbackComp (ModuleCat.{w} k) (TopCat.ofHom (zeroSectionInteriorSlice h he))
          (Opens.inclusion' (X := TopCat.of _) (productChartInteriorSource h he))).app
            ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × I'.interior C))).inverse.obj
              (prodOrientationKSheaf k F (I'.interior C) E'))).inv.hom :=
    (eqToHom_comp_iff _ _ _).1 K.symm
  refine (Iso.eq_inv_comp _).2 ?_
  -- The goal is not type correct at reducible transparency, so `hK` and `hΦ` cannot be used by
  -- `rw` or `simp` in it; they are used through this statement about arbitrary morphisms.
  have key : ∀ {A A' B Y Y' Z Z' : ModuleCat.{w} k} (hA : A = A') (p₁ : A ⟶ Y') (p₂ : Y' ⟶ Y)
      (P : A' ≅ B) (Q : Z ≅ B) (n₁ : Z ⟶ Z') (n₂ : Z' ⟶ Y) (m : Y ⟶ Z),
      p₁ ≫ p₂ = eqToHom hA ≫ P.hom ≫ Q.inv ≫ n₁ ≫ n₂ → n₁ ≫ n₂ ≫ m = 𝟙 Z →
        p₁ ≫ p₂ ≫ m ≫ Q.hom ≫ P.inv = eqToHom hA := by
    intro _ _ _ _ _ _ _ _ p₁ p₂ _ _ _ _ _ hp hn
    rw [← Category.assoc p₁, hp]
    simp [reassoc_of% hn]
  exact key _ _ _ _ _ _ _ _ hK hΦ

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
    (TopCat.Sheaf.stalkPullbackIso _
      (Opens.inclusion' (X := TopCat.of _) (productChartInteriorSource h he))
      ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × I'.interior C))).inverse.obj
          (prodOrientationKSheaf k F (I'.interior C) E')) (zeroSectionInteriorSlice h he y)).inv ≫
    (TopCat.KSheaf.sheafStalkIso (prodOrientationKSheaf k F (I'.interior C) E')
      (Opens.inclusion' (X := TopCat.of _) (productChartInteriorSource h he)
        (zeroSectionInteriorSlice h he y))).hom =
  (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (productChartInteriorSlice h he))
      ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
          (orientationKSheaf (ModuleCat.of k k) (I.interior T) E))
        (zeroSectionInteriorSlice h he y)).inv ≫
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
    ((TopCat.Sheaf.stalkPullbackIso _
      (Opens.inclusion' (X := TopCat.of _) (productChartInteriorSource h he))
      ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × I'.interior C))).inverse.obj
          (prodOrientationKSheaf k F (I'.interior C) E')) (zeroSectionInteriorSlice h he y)).inv ≫
      eqToHom (congrArg (TopCat.Presheaf.stalk
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × I'.interior C))).inverse.obj
          (prodOrientationKSheaf k F (I'.interior C) E')).presheaf)
        (inclusion'_zeroSectionInteriorSlice h he y))) ≫
    (TopCat.KSheaf.sheafStalkIso (prodOrientationKSheaf k F (I'.interior C) E')
      (TopCat.zeroSectionProd F (I'.interior C) y)).hom ≫
    (prodOrientationKSheaf k F (I'.interior C) E').obj.map (eqToHom (congrArg Opposite.op
      (compactsMap_inclusion'_singleton h he y).symm)) =
  (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (productChartInteriorSlice h he))
      ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
          (orientationKSheaf (ModuleCat.of k k) (I.interior T) E))
      (zeroSectionInteriorSlice h he y)).inv ≫
    eqToHom (congrArg (TopCat.Presheaf.stalk
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
          (orientationKSheaf (ModuleCat.of k k) (I.interior T) E)).presheaf)
        (productChartInteriorSlice_zeroSectionInteriorSlice h he y)) ≫
    (TopCat.KSheaf.sheafStalkIso (orientationKSheaf (ModuleCat.of k k) (I.interior T) E)
      (TopCat.ofHom h.interiorInclusion y)).hom ≫
    (orientationKSheaf (ModuleCat.of k k) (I.interior T) E).obj.map (eqToHom (congrArg Opposite.op
      (compactsMap_productChartInteriorSlice_singleton h he y).symm)) ≫
    (productChartKSheafPullbackIso h he k).hom.hom.app
      (Opposite.op {zeroSectionInteriorSlice h he y}) := by
  let := h.chartedSpace
  have := ChartedSpace.locallyCompactSpace E (I.interior T)
  have := ChartedSpace.locallyCompactSpace E' (I'.interior C)
  have : LocallyCompactSpace ((Opens.toTopCat (TopCat.of (F × I'.interior C))).obj
      (productChartInteriorSource h he)) :=
    (productChartInteriorSource h he).isOpen.locallyCompactSpace
  have hα := stalk_sliceRestrictPullbackIso_productChart h he k y
  refine Eq.trans ?_ (whisker_eq _ ((Category.assoc _ _ _).symm.trans
    ((TopCat.KSheaf.eqToHom_comp_sheafStalkIso_hom _
      (productChartInteriorSlice_zeroSectionInteriorSlice h he y) =≫ _).trans
      (Category.assoc _ _ _)))).symm
  refine (whisker_eq _ ((Category.assoc _ _ _).trans
    (whisker_eq _ ((Category.assoc _ _ _).symm.trans
      ((TopCat.KSheaf.eqToHom_comp_sheafStalkIso_hom _
        (inclusion'_zeroSectionInteriorSlice h he y) =≫ _).trans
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
sides through `TopologicalSpace.Opens.sheafRestrictStalkIso`, the inverse of
`TopCat.Sheaf.stalkPullbackIso` (along `i°` and along the zero section `C° → F × C°`) and
`TopCat.KSheaf.sheafStalkIso` (at `i° y` and at `(0, y)`). Then the stalk map of
`sliceRestrictPullbackIso` is the component of
`productChartKSheafPullbackIso` on `{w}`, `w = (0, y) ∈ W'`, between the values of the two
K-sheaves on the images `{i° y}` and `{(0, y)}` of `{w}` (`Compacts.map_singleton`). -/
@[reassoc]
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
      (TopCat.Sheaf.stalkPullbackIso _ (TopCat.zeroSectionProd F (I'.interior C)) _ y).inv ≫
      (TopCat.KSheaf.sheafStalkIso (prodOrientationKSheaf k F (I'.interior C) E') _).hom ≫
      (prodOrientationKSheaf k F (I'.interior C) E').obj.map (eqToHom (congrArg Opposite.op
        (compactsMap_inclusion'_singleton h he y).symm)) =
    ((h.interiorSliceSource e).sheafRestrictStalkIso
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom h.interiorInclusion)).obj
          ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
            (orientationKSheaf (ModuleCat.of k k) (I.interior T) E))) y).hom ≫
      (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom h.interiorInclusion) _ y).inv ≫
      (TopCat.KSheaf.sheafStalkIso (orientationKSheaf (ModuleCat.of k k) (I.interior T) E) _).hom ≫
      (orientationKSheaf (ModuleCat.of k k) (I.interior T) E).obj.map (eqToHom (congrArg Opposite.op
        (compactsMap_productChartInteriorSlice_singleton h he y).symm)) ≫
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
  refine (Iso.inv_comp_eq _).1 ((Iso.eq_inv_comp _).2 ?_)
  refine (stalkPullbackIso_hom_comp_sheafRestrictStalkIso_inv_comp_stalkFunctor_map_of_comp_eq_assoc
    h.interiorInclusion _ (inclusion'_comp_interiorInclusion h he) _ y _).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (eqToHom_comp_iff (C := ModuleCat.{w} k) _ _ _).2 ?_
  refine (stalkPullbackIso_ofHom_comp_hom_comp_stalkFunctor_map_pullbackComp_trans_assoc
    (zeroSectionInteriorSlice h he) (productChartInteriorSlice h he) _ _ _ y _).trans ?_
  have hT := stalk_sliceRestrictPullbackIso_target h he k y
  have hT2 := hT =≫
    ((TopCat.KSheaf.sheafStalkIso (prodOrientationKSheaf k F (I'.interior C) E') _).hom ≫
      (prodOrientationKSheaf k F (I'.interior C) E').obj.map (eqToHom (congrArg Opposite.op
        (compactsMap_inclusion'_singleton h he y).symm)))
  simp only [Category.assoc] at hT2
  refine (whisker_eq _ (whisker_eq _ hT2)).trans ?_
  refine (Iso.eq_inv_comp _).1 ?_
  exact stalk_sliceRestrictPullbackIso_final h he k y

/-- **The stalks of `sliceRestrictPullbackIso` in local homology.** Let `y` be a point of `V_e`,
`w = (0, y) ∈ W'`, `p : W' → T°` the product chart, `ι : W' → F × C°` the inclusion, and
`n = dim F + dim E'`. Read the stalk at `y` of the source of `sliceRestrictPullbackIso` as
`Hₙ(T°, T° ∖ {i° y})`, through `TopologicalSpace.Opens.sheafRestrictStalkIso`, the inverse of
`TopCat.Sheaf.stalkPullbackIso` along `i°`, `TopCat.KSheaf.sheafStalkIso`, `orientationKSheaf_obj`
and `IsNormalCoordinate.finrank_eq_add`, and the stalk of its target as
`Hₙ(F × C°, F × C° ∖ {(0, y)})` in the same way, along the zero section and with
`prodOrientationKSheaf_obj`. Then the map `Hₙ(W', W' ∖ {w}) → Hₙ(T°, T° ∖ {i° y})` induced by
`p`, followed by the stalk map of `sliceRestrictPullbackIso`, is the map
`Hₙ(W', W' ∖ {w}) → Hₙ(F × C°, F × C° ∖ {(0, y)})` induced by `ι`. Both of these maps are
isomorphisms (`TauCeti.isIso_localHomologyMap_singleton_of_isOpenEmbedding`), so the stalk map is
the excision isomorphism of `ι` after the inverse of that of `p`. -/
theorem localHomologyMap_comp_stalkFunctor_map_sliceRestrictPullbackIso_hom
    (y : h.interiorSliceSource e) :
    letI := h.chartedSpace
    haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
    haveI := ChartedSpace.locallyCompactSpace E' (I'.interior C)
    haveI : LocallyCompactSpace ((Opens.toTopCat (TopCat.of (F × I'.interior C))).obj
        (productChartInteriorSource h he)) :=
      (productChartInteriorSource h he).isOpen.locallyCompactSpace
    localHomologyMap (ModuleCat.of k k) (productChartInteriorSlice h he)
        (S := {zeroSectionInteriorSlice h he y}) (T := {TopCat.ofHom h.interiorInclusion y})
        (fun _ hx ↦ (isOpenEmbedding_productChartInteriorSlice h he).injective
          ((mem_singleton_iff.1 hx).trans
            (productChartInteriorSlice_zeroSectionInteriorSlice h he y).symm))
        (finrank ℝ F + finrank ℝ E') ≫
      eqToHom (by rw [orientationKSheaf_obj, h.finrank_eq_add]; rfl) ≫
      ((h.interiorSliceSource e).sheafRestrictStalkIso
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom h.interiorInclusion)).obj
            ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
              (orientationKSheaf (ModuleCat.of k k) (I.interior T) E))) y ≪≫
        (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom h.interiorInclusion) _ y).symm ≪≫
        TopCat.KSheaf.sheafStalkIso (orientationKSheaf (ModuleCat.of k k) (I.interior T) E)
          _).inv ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of (h.interiorSliceSource e))
        y).map (sliceRestrictPullbackIso h he k).hom.hom ≫
      ((h.interiorSliceSource e).sheafRestrictStalkIso
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.zeroSectionProd F (I'.interior C))).obj
            ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × I'.interior C))).inverse.obj
              (prodOrientationKSheaf k F (I'.interior C) E'))) y ≪≫
        (TopCat.Sheaf.stalkPullbackIso _ (TopCat.zeroSectionProd F (I'.interior C)) _ y).symm ≪≫
        TopCat.KSheaf.sheafStalkIso (prodOrientationKSheaf k F (I'.interior C) E') _).hom ≫
      eqToHom (by rw [prodOrientationKSheaf_obj]; rfl) =
    localHomologyMap (ModuleCat.of k k)
      (Opens.inclusion' (X := TopCat.of _) (productChartInteriorSource h he)).hom
      (M := productChartInteriorSource h he) (S := {zeroSectionInteriorSlice h he y})
      (T := {TopCat.zeroSectionProd F (I'.interior C) y})
      (fun _ hx ↦ (Opens.isOpenEmbedding (X := TopCat.of _)
        (productChartInteriorSource h he)).injective
          ((mem_singleton_iff.1 hx).trans (inclusion'_zeroSectionInteriorSlice h he y).symm))
      (finrank ℝ F + finrank ℝ E') := by
  let := h.chartedSpace
  have := ChartedSpace.locallyCompactSpace E (I.interior T)
  have := ChartedSpace.locallyCompactSpace E' (I'.interior C)
  have : LocallyCompactSpace ((Opens.toTopCat (TopCat.of (F × I'.interior C))).obj
      (productChartInteriorSource h he)) :=
    (productChartInteriorSource h he).isOpen.locallyCompactSpace
  have hS := stalkFunctor_map_sliceRestrictPullbackIso_hom h he k y
  have hP := localHomologyMap_comp_productChartKSheafPullbackIso_hom_hom_app h he k
    (Opposite.op {zeroSectionInteriorSlice h he y})
    (T₁ := {TopCat.ofHom h.interiorInclusion y})
    (by
      simp only [Compacts.coe_singleton, image_singleton]
      exact congrArg _ (productChartInteriorSlice_zeroSectionInteriorSlice h he y))
    (T₂ := {TopCat.zeroSectionProd F (I'.interior C) y})
    (by
      simp only [Compacts.coe_singleton, image_singleton]
      exact congrArg _ (inclusion'_zeroSectionInteriorSlice h he y))
  refine Eq.trans ?_ hP
  refine congrArg (CategoryStruct.comp _ ·) ?_
  rw [eqToHom_comp_iff, Iso.inv_comp_eq]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc] at hS ⊢
  simp only [eqToHom_map] at hS
  simp only [eqToHom_trans_assoc]
  -- `erw`: the `eqToHom` into the value at `{w}` of the pullback along the product chart agrees
  -- with the one in `hS`, into the value at the image of `{w}`, only by unfolding that pullback
  erw [← reassoc_of% hS]
  exact whisker_eq _ <| whisker_eq _ <| whisker_eq _ <| whisker_eq _ (eqToHom_trans _ _).symm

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
