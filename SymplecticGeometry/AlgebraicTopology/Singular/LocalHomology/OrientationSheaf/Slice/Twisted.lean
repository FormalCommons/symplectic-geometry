/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ZeroSectionCross
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Stalk
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.KSheaf
public import SymplecticGeometry.Geometry.Manifold.LocallyFlat.NormalProduct
public import SymplecticGeometry.Topology.Sheaves.Compose.Basic
public import SymplecticGeometry.Topology.Sheaves.Pullback.Comp
public import SymplecticGeometry.Topology.Sheaves.Restrict.Stalks
import SymplecticGeometry.Topology.Sheaves.Restrict.Compose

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
  homology K-sheaves to that of `W'` (`TauCeti.localHomologyKSheafPullbackIso`), and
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

For the whole of `twistedSliceIso`,
`stalkFunctor_map_twistedSliceIso_hom_comp_sheafRestrictStalkIso_hom` shows that the first and
third steps are the identity on stalks, so that the stalk map at `y` is `Hom_k(L, -)` of that of
`sliceRestrictPullbackIso` followed by that of `orientationLineCrossSheafIso`. Then
`twistedSliceIso_stalk_apply` reads it in local homology: a germ of the source, read as a linear
map `φ : L → Hₙ(T°, T° ∖ {i° y})`, and its image, read as a class `u` of `Hₐ(C°, C° ∖ {y})` with
`a = dim E'`, satisfy that `φ l` is the image under the product chart of the class of
`Hₙ(W', W' ∖ {(0, y)})` that excision along the inclusion `W' → F × C°` sends to the cross
product `orientationLineCross` of `l` and `u`.

Finally, `orientationSheafInteriorStalkIso_inv_twistedSliceIso_stalk` compares the stalk map,
read on the stalks over `C°` (`TopologicalSpace.Opens.sheafRestrictStalkMap`), with the stalk
isomorphism `IsNormalSliceChart.orientationSheafStalkEquiv` of `e` at `y`,
`(orientationSheaf k T I)_y ≃ L ⊗ (orientationSheaf k C I')_y`. Read a germ `s` of
`Hom_k(L, i°^* G)` at `y` as a linear map `L → (orientationSheaf k T I)_y`, and its image in
`(orientationSheaf k C I')_y`, through
`orientationSheafInteriorStalkIso`. Since `L` is invertible, a linear map `L → P` with
`P ≃ L ⊗ N` amounts to an element of `N` (`Module.Invertible.linearMapEquivOfEquivTensor`), and
the image of `s` is the element that the map of `s` gives. The proof puts
`twistedSliceIso_stalk_apply` together with
`IsNormalSliceChart.orientationSheafStalkEquiv_productChartInteriorSlice`, which reads the stalk
isomorphism through the same product chart on `W'`. Since that stalk isomorphism does not depend
on the chart (`IsNormalSliceChart.orientationSheafStalkEquiv_eq`), neither do the stalk maps of
`twistedSliceIso` at a point of `C°` in the sources of two charts
(`sheafRestrictStalkMap_twistedSliceIso_eq`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3 (the
  compatibility of the isomorphisms of the virtual orientation sheaf with the footprint maps `ψ_IJ`,
  which needs a comparison of the orientation sheaf of the zero set of `s_(J∖I)` in `X_J^reg` over
  `X_I^reg`, a slice, with that of `X_J^reg` twisted by the orientation line of `E_(J∖I)`, here for
  a general slice) and Definition A.6.2 (the orientation sheaf of a manifold).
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

/-- On `V_e`, the point `(0, y)` of `W'` is the only one that the product chart sends to
`i° y`. -/
theorem preimage_productChartInteriorSlice_subset (y : h.interiorSliceSource e) :
    letI := h.chartedSpace
    TopCat.ofHom (productChartInteriorSlice h he) ⁻¹' {TopCat.ofHom h.interiorInclusion y} ⊆
      {zeroSectionInteriorSlice h he y} := by
  let := h.chartedSpace
  exact fun _ hp ↦ (productChartInteriorSlice_preimage_singleton h he y.val
    ((h.mem_interiorSliceSource_iff y.val).1 y.property) _ hp).trans
      (Subtype.ext (coe_zeroSectionInteriorSlice_apply h he y).symm)

/-- On `V_e`, the inclusion `W' → F × C°` sends the point `(0, y)` of `W'` to `(0, y)`. -/
theorem inclusion'_zeroSectionInteriorSlice (y : h.interiorSliceSource e) :
    letI := h.chartedSpace
    Opens.inclusion' (X := TopCat.of _) (productChartInteriorSource h he)
        (zeroSectionInteriorSlice h he y) = TopCat.zeroSectionProd F (I'.interior C) y :=
  coe_zeroSectionInteriorSlice_apply h he y

/-- On `V_e`, the point `(0, y)` of `W'` is the only one that the inclusion `W' → F × C°` sends
to `(0, y)`. -/
theorem preimage_inclusion'_zeroSectionProd (y : h.interiorSliceSource e) :
    letI := h.chartedSpace
    Opens.inclusion' (X := TopCat.of _) (productChartInteriorSource h he) ⁻¹'
        {TopCat.zeroSectionProd F (I'.interior C) y} =
      {zeroSectionInteriorSlice h he y} := by
  let := h.chartedSpace
  exact Set.ext fun v ↦ ⟨fun hv ↦ (Opens.isOpenEmbedding (X := TopCat.of _)
    (productChartInteriorSource h he)).injective
      ((mem_singleton_iff.1 hv).trans (inclusion'_zeroSectionInteriorSlice h he y).symm),
    fun hv ↦ (mem_singleton_iff.1 hv) ▸ inclusion'_zeroSectionInteriorSlice h he y⟩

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
`productChartKSheafPullbackIso` identifies the two pullbacks to `W'`, through
`TopCat.Sheaf.pullbackObjIsoOfKSheafPullbackIso`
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
    ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).app _).symm ≪≫
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) _).mapIso
      (TopCat.Sheaf.pullbackObjIsoOfKSheafPullbackIso
        (isOpenEmbedding_productChartInteriorSlice h he).injective
        (Opens.isOpenEmbedding (X := TopCat.of _) (productChartInteriorSource h he)).injective
        (productChartKSheafPullbackIso h he k)) ≪≫
    (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).app _ ≪≫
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
        ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).app _).symm ≪≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k) _).mapIso
          (TopCat.Sheaf.pullbackObjIsoOfKSheafPullbackIso
            (isOpenEmbedding_productChartInteriorSlice h he).injective
            (Opens.isOpenEmbedding (X := TopCat.of _) (productChartInteriorSource h he)).injective
            (productChartKSheafPullbackIso h he k)) ≪≫
        (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).app _ ≪≫
        ((Opens.pullbackCompSheafRestrictIso (ModuleCat.{w} k) _ _
          (zeroSectionInteriorSlice_comp_inclusion' h he).symm).app _).symm :=
  (rfl)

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
    (TopCat.Sheaf.pullbackObjIsoOfKSheafPullbackIso
      (isOpenEmbedding_productChartInteriorSlice h he).injective
      (Opens.isOpenEmbedding (X := TopCat.of _) (productChartInteriorSource h he)).injective
      (productChartKSheafPullbackIso h he k)).hom.hom ≫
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
  -- the stalk map of the middle isomorphism is the component of `productChartKSheafPullbackIso`
  -- on `{w}`, up to the maps of the K-sheaves along `Compacts.map_singleton`
  have hα :=
    TopCat.Sheaf.stalkFunctor_map_pullbackObjIsoOfKSheafPullbackIso_hom_comp_sheafStalkIso_hom
      (f := TopCat.ofHom (productChartInteriorSlice h he))
      (g := Opens.inclusion' (X := TopCat.of _) (productChartInteriorSource h he))
      (isOpenEmbedding_productChartInteriorSlice h he).injective
      (Opens.isOpenEmbedding (X := TopCat.of _) (productChartInteriorSource h he)).injective
      (productChartKSheafPullbackIso h he k) (zeroSectionInteriorSlice h he y)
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
  rw [sliceRestrictPullbackIso_def, Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom,
    Functor.map_comp, Category.assoc]
  refine (Iso.inv_comp_eq _).1 ((Iso.eq_inv_comp _).2 ?_)
  refine (stalkPullbackIso_hom_comp_sheafRestrictStalkIso_inv_comp_stalkFunctor_map_of_comp_eq_assoc
    h.interiorInclusion _ (inclusion'_comp_interiorInclusion h he) _ y _).trans ?_
  refine (eqToHom_comp_iff (C := ModuleCat.{w} k) _ _ _).2 ?_
  refine (stalkPullbackIso_ofHom_comp_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_trans_assoc
    (zeroSectionInteriorSlice h he) (productChartInteriorSlice h he) _ _ _ y _).trans ?_
  -- the stalk maps of the last two isomorphisms are the inverse of `stalkPullbackIso` along the
  -- inclusion `W' → F × C°` at the point `(0, y)` of `W'`
  have hT :=
    stalkPullbackIso_stalkFunctor_map_pullbackCompIsoOfEq_trans_pullbackCompSheafRestrictIso
      (C := ModuleCat.{w} k) (TopCat.zeroSectionProd F (I'.interior C)).hom
      (h.interiorSliceSource e) (zeroSectionInteriorSlice h he)
      (Opens.inclusion' (X := TopCat.of _) (productChartInteriorSource h he))
      (zeroSectionInteriorSlice_comp_inclusion' h he)
      ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × I'.interior C))).inverse.obj
        (prodOrientationKSheaf k F (I'.interior C) E')) y
  have hT2 := hT =≫
    ((TopCat.KSheaf.sheafStalkIso (prodOrientationKSheaf k F (I'.interior C) E') _).hom ≫
      (prodOrientationKSheaf k F (I'.interior C) E').obj.map (eqToHom (congrArg Opposite.op
        (compactsMap_inclusion'_singleton h he y).symm)))
  simp only [Category.assoc] at hT2
  refine (whisker_eq _ (whisker_eq _ hT2)).trans ?_
  refine (Iso.eq_inv_comp _).1 ?_
  exact stalk_sliceRestrictPullbackIso_final h he k y

/-- `stalkFunctor_map_sliceRestrictPullbackIso_hom` composed on the right with a morphism `φ`. -/
-- Written out, not generated by `@[reassoc]`: an object at which two of the composites meet is
-- spelled differently on the two sides of the junction, and the spellings agree only by
-- unfolding, so the generated form keeps a composite `(_ ≫ _) ≫ φ` on the right side.
theorem stalkFunctor_map_sliceRestrictPullbackIso_hom_assoc (y : h.interiorSliceSource e)
    {Z : ModuleCat.{w} k}
    (φ : letI := h.chartedSpace
      haveI := ChartedSpace.locallyCompactSpace E' (I'.interior C)
      (prodOrientationKSheaf k F (I'.interior C) E').obj.obj (Opposite.op
        (Compacts.map (Opens.inclusion' (X := TopCat.of _) (productChartInteriorSource h he))
          (Opens.inclusion' (X := TopCat.of _) (productChartInteriorSource h he)).hom.continuous
          {zeroSectionInteriorSlice h he y})) ⟶ Z) :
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
        (compactsMap_inclusion'_singleton h he y).symm)) ≫ φ =
    ((h.interiorSliceSource e).sheafRestrictStalkIso
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom h.interiorInclusion)).obj
          ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
            (orientationKSheaf (ModuleCat.of k k) (I.interior T) E))) y).hom ≫
      (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom h.interiorInclusion) _ y).inv ≫
      (TopCat.KSheaf.sheafStalkIso (orientationKSheaf (ModuleCat.of k k) (I.interior T) E) _).hom ≫
      (orientationKSheaf (ModuleCat.of k k) (I.interior T) E).obj.map (eqToHom (congrArg Opposite.op
        (compactsMap_productChartInteriorSlice_singleton h he y).symm)) ≫
      (productChartKSheafPullbackIso h he k).hom.hom.app
        (Opposite.op {zeroSectionInteriorSlice h he y}) ≫ φ :=
  ((reassoc_of% stalkFunctor_map_sliceRestrictPullbackIso_hom h he k y) φ).trans
    (Category.assoc _ _ _)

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
        (preimage_productChartInteriorSlice_subset h he y)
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
      (preimage_inclusion'_zeroSectionProd h he y).subset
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
  ((Functor.sheafPushforwardContinuousCompSheafComposeIso
      (Opens.isOpenEmbedding_ofHomVal (X := TopCat.of (I'.interior C))
        (h.interiorSliceSource e)).functor _ _ _).app _).symm ≪≫
    (sheafCompose _ _).mapIso (sliceRestrictPullbackIso h he k) ≪≫
    (Functor.sheafPushforwardContinuousCompSheafComposeIso
      (Opens.isOpenEmbedding_ofHomVal (X := TopCat.of (I'.interior C))
        (h.interiorSliceSource e)).functor _ _ _).app _ ≪≫
    (Opens.sheafRestrict (X := TopCat.of _) (h.interiorSliceSource e)).mapIso
      (orientationLineCrossSheafIso k F (I'.interior C) E')

theorem twistedSliceIso_def :
    letI := h.chartedSpace
    haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
    haveI := ChartedSpace.locallyCompactSpace E' (I'.interior C)
    twistedSliceIso h he k =
      ((Functor.sheafPushforwardContinuousCompSheafComposeIso
          (Opens.isOpenEmbedding_ofHomVal (X := TopCat.of (I'.interior C))
            (h.interiorSliceSource e)).functor _ _ _).app _).symm ≪≫
        (sheafCompose _ _).mapIso (sliceRestrictPullbackIso h he k) ≪≫
        (Functor.sheafPushforwardContinuousCompSheafComposeIso
          (Opens.isOpenEmbedding_ofHomVal (X := TopCat.of (I'.interior C))
            (h.interiorSliceSource e)).functor _ _ _).app _ ≪≫
        (Opens.sheafRestrict (X := TopCat.of _) (h.interiorSliceSource e)).mapIso
          (orientationLineCrossSheafIso k F (I'.interior C) E') :=
  (rfl)

/-- **The stalks of `twistedSliceIso`, step by step.** At a point `y` of `V_e`, read the stalks
of the restrictions to `V_e` as stalks on `C°` (`TopologicalSpace.Opens.sheafRestrictStalkIso`)
and the stalks of the twists `Hom_k(L, -)` as `Hom_k(L, -)` of stalks
(`TopCat.Presheaf.stalkCompIso`). Then the stalk map of `twistedSliceIso` is `Hom_k(L, -)` of
the stalk map of `sliceRestrictPullbackIso`, followed by the stalk map of
`orientationLineCrossSheafIso` at `y`: the first and third steps of `twistedSliceIso_def` are the
identity on stalks. -/
theorem stalkFunctor_map_twistedSliceIso_hom_comp_sheafRestrictStalkIso_hom
    (y : h.interiorSliceSource e) :
    letI := h.chartedSpace
    haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
    haveI := ChartedSpace.locallyCompactSpace E' (I'.interior C)
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of (h.interiorSliceSource e))
        y).map (twistedSliceIso h he k).hom.hom ≫
      ((h.interiorSliceSource e).sheafRestrictStalkIso
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I'.interior C))).inverse.obj
          (orientationKSheaf (ModuleCat.of k k) (I'.interior C) E')) y).hom =
    ((h.interiorSliceSource e).sheafRestrictStalkIso
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).obj
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom h.interiorInclusion)).obj
            ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
              (orientationKSheaf (ModuleCat.of k k) (I.interior T) E)))) y).hom ≫
      (TopCat.Presheaf.stalkCompIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))
        (y : I'.interior C)
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom h.interiorInclusion)).obj
            ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
              (orientationKSheaf (ModuleCat.of k k) (I.interior T) E))).presheaf).hom ≫
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))).map
        (((h.interiorSliceSource e).sheafRestrictStalkIso
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom h.interiorInclusion)).obj
            ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
              (orientationKSheaf (ModuleCat.of k k) (I.interior T) E))) y).inv ≫
          (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of (h.interiorSliceSource e))
            y).map (sliceRestrictPullbackIso h he k).hom.hom ≫
          ((h.interiorSliceSource e).sheafRestrictStalkIso
            ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
              (TopCat.zeroSectionProd F (I'.interior C))).obj
              ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k)
                (TopCat.of (F × I'.interior C))).inverse.obj
                (prodOrientationKSheaf k F (I'.interior C) E'))) y).hom) ≫
      (TopCat.Presheaf.stalkCompIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))
        (y : I'.interior C)
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.zeroSectionProd F (I'.interior C))).obj
          ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × I'.interior C))).inverse.obj
            (prodOrientationKSheaf k F (I'.interior C) E'))).presheaf).inv ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (y : I'.interior C)).map
        (orientationLineCrossSheafIso k F (I'.interior C) E').hom.hom := by
  let := h.chartedSpace
  have := ChartedSpace.locallyCompactSpace E (I.interior T)
  have := ChartedSpace.locallyCompactSpace E' (I'.interior C)
  have h1 := Opens.stalkFunctor_map_sheafPushforwardContinuousCompSheafComposeIso_inv_app_hom
    (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))) (h.interiorSliceSource e) y
    ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom h.interiorInclusion)).obj
      ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
        (orientationKSheaf (ModuleCat.of k k) (I.interior T) E)))
  have h4 := Opens.sheafRestrictStalkIso_hom_naturality (X := TopCat.of (I'.interior C))
    (h.interiorSliceSource e) (orientationLineCrossSheafIso k F (I'.interior C) E').hom y
  -- `erw`, here and below: the steps of `twistedSliceIso_def` are stated on `C°` and on
  -- `TopCat.of C°`, whose topologies agree only by unfolding, which `rw` does not see; for the
  -- same reason the steps below are chained as terms
  erw [twistedSliceIso_def, Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom,
    Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom,
    Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom]
  simp only [Iso.symm_hom, Iso.app_inv, Iso.app_hom, Functor.mapIso_hom, Functor.map_comp,
    Category.assoc]
  erw [h4]
  have hA := Opens.stalkFunctor_map_sheafPushforwardContinuousCompSheafComposeIso_hom_app_hom_assoc
    (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))) (h.interiorSliceSource e) y
    ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.zeroSectionProd F (I'.interior C))).obj
      ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × I'.interior C))).inverse.obj
        (prodOrientationKSheaf k F (I'.interior C) E')))
    ((TopCat.Presheaf.stalkCompIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))
        (y : I'.interior C)
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.zeroSectionProd F (I'.interior C))).obj
          ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (F × I'.interior C))).inverse.obj
            (prodOrientationKSheaf k F (I'.interior C) E'))).presheaf).inv ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (y : I'.interior C)).map
        (orientationLineCrossSheafIso k F (I'.interior C) E').hom.hom)
  refine (whisker_eq _ (whisker_eq _ ((whisker_eq _ (whisker_eq _
    (Iso.hom_inv_id_assoc _ _).symm)).trans hA))).trans ?_
  refine (whisker_eq _ (whisker_eq _ (Category.assoc _ _ _))).trans ?_
  refine (whisker_eq _
    (TopCat.Presheaf.stalkFunctor_map_sheafCompose_map_hom_comp_stalkCompIso_hom_assoc
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))
      (X := TopCat.of (h.interiorSliceSource e)) y (sliceRestrictPullbackIso h he k).hom
      _)).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((h1 =≫ _).trans
    ((Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _))))

/-- A step of `twistedSliceIso_stalk_apply`:
`localHomologyMap_comp_stalkFunctor_map_sliceRestrictPullbackIso_hom`
read elementwise, with the stalk map of `sliceRestrictPullbackIso` written through the stalks on
`C°`. -/
private theorem sliceRestrictPullbackIso_stalk_apply (y : h.interiorSliceSource e)
    (x : letI := h.chartedSpace
      haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
      ↑(((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom h.interiorInclusion)).obj
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
          (orientationKSheaf (ModuleCat.of k k) (I.interior T) E))).presheaf.stalk
            (y : I'.interior C))) :
    letI := h.chartedSpace
    haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
    haveI := ChartedSpace.locallyCompactSpace E' (I'.interior C)
    (orientationKSheafStalkIso k (I.interior T) (TopCat.ofHom h.interiorInclusion y)).hom
        ((TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k) (TopCat.ofHom h.interiorInclusion)
          ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
            (orientationKSheaf (ModuleCat.of k k) (I.interior T) E)) y).inv x) =
      (eqToHom (by rw [h.finrank_eq_add]) :
        localHomology (ModuleCat.of k k) ({TopCat.ofHom h.interiorInclusion y} : Set (I.interior T))
          (finrank ℝ F + finrank ℝ E') ⟶
        localHomology (ModuleCat.of k k) ({TopCat.ofHom h.interiorInclusion y} : Set (I.interior T))
          (finrank ℝ E))
        (localHomologyMap (ModuleCat.of k k) (productChartInteriorSlice h he)
          (S := {zeroSectionInteriorSlice h he y}) (T := {TopCat.ofHom h.interiorInclusion y})
          (preimage_productChartInteriorSlice_subset h he y)
          (finrank ℝ F + finrank ℝ E')
          ((localHomologyIsoOfIsOpenEmbeddingOfPreimage (ModuleCat.of k k)
            (Opens.isOpenEmbedding (X := TopCat.of _) (productChartInteriorSource h he))
            (preimage_inclusion'_zeroSectionProd h he y) isClosed_singleton
            (singleton_subset_iff.2 ⟨_, inclusion'_zeroSectionInteriorSlice h he y⟩)
            (finrank ℝ F + finrank ℝ E')).inv
            ((TopCat.KSheaf.sheafStalkIso (prodOrientationKSheaf k F (I'.interior C) E')
                (TopCat.zeroSectionProd F (I'.interior C) y)).hom
              ((TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
                (TopCat.zeroSectionProd F (I'.interior C))
                ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k)
                  (TopCat.of (F × I'.interior C))).inverse.obj
                  (prodOrientationKSheaf k F (I'.interior C) E')) y).inv
                ((((h.interiorSliceSource e).sheafRestrictStalkIso
                  ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom h.interiorInclusion)).obj
                    ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k)
                      (TopCat.of (I.interior T))).inverse.obj
                      (orientationKSheaf (ModuleCat.of k k) (I.interior T) E))) y).inv ≫
                  (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k)
                    (X := TopCat.of (h.interiorSliceSource e)) y).map
                    (sliceRestrictPullbackIso h he k).hom.hom ≫
                  ((h.interiorSliceSource e).sheafRestrictStalkIso
                    ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
                      (TopCat.zeroSectionProd F (I'.interior C))).obj
                      ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k)
                        (TopCat.of (F × I'.interior C))).inverse.obj
                        (prodOrientationKSheaf k F (I'.interior C) E'))) y).hom) x))))) := by
  let := h.chartedSpace
  have := ChartedSpace.locallyCompactSpace E (I.interior T)
  have := ChartedSpace.locallyCompactSpace E' (I'.interior C)
  have key : ∀ {A B B' B'' D X Y Z : ModuleCat.{w} k} (lp : A ⟶ B) [IsIso lp]
      (e₁ : B ≅ B') (ρ : X ≅ Y) (σ : Y ≅ Z) (τ : Z ≅ B') (N : X ⟶ D) (ex : A ≅ D)
      (_ : lp ≫ e₁.hom ≫ (ρ ≪≫ σ ≪≫ τ).inv ≫ N = ex.hom) (ε : B' ≅ B'') (ed : B ⟶ B'')
      (_ : e₁.hom ≫ ε.hom = ed) (x : Y) (c : D) (_ : N (ρ.inv x) = c),
      (τ ≪≫ ε).hom (σ.hom x) = ed (lp (ex.inv c)) := by
    intro A B B' B'' D X Y Z lp _ e₁ ρ σ τ N ex hL ε ed hed x c hc
    subst hc hed
    have h1 : (ρ ≪≫ σ ≪≫ τ).inv ≫ N ≫ ex.inv ≫ lp ≫ e₁.hom = 𝟙 _ := by
      rw [← cancel_epi (lp ≫ e₁.hom)]
      simp only [Category.assoc, reassoc_of% hL, Iso.hom_inv_id_assoc, Category.comp_id]
    have h2 : (σ ≪≫ τ).hom = ρ.inv ≫ N ≫ ex.inv ≫ lp ≫ e₁.hom := by
      rw [Iso.trans_inv, Category.assoc, Iso.inv_comp_eq, Category.comp_id] at h1
      exact h1.symm
    have h3 := ConcreteCategory.congr_hom (h2 =≫ ε.hom) x
    simpa only [Iso.trans_hom, Category.assoc, ConcreteCategory.comp_apply] using h3
  have := isIso_localHomologyMap_singleton_of_isOpenEmbedding (ModuleCat.of k k)
    (productChartInteriorSlice h he)
    (isOpenEmbedding_productChartInteriorSlice h he)
    (productChartInteriorSlice_zeroSectionInteriorSlice h he y)
    (preimage_productChartInteriorSlice_subset h he y)
    (finrank ℝ F + finrank ℝ E')
  rw [orientationKSheafStalkIso_def]
  exact @key _ _ _ _ _ _ _ _ _ this
    (eqToIso (show localHomology (ModuleCat.of k k)
        ({TopCat.ofHom h.interiorInclusion y} : Set (I.interior T)) (finrank ℝ F + finrank ℝ E') =
      (orientationKSheaf (ModuleCat.of k k) (I.interior T) E).obj.obj
        (Opposite.op {TopCat.ofHom h.interiorInclusion y}) by
      rw [orientationKSheaf_obj, h.finrank_eq_add]; rfl)) _ _ _ _
    (localHomologyIsoOfIsOpenEmbeddingOfPreimage (ModuleCat.of k k)
      (Opens.isOpenEmbedding (X := TopCat.of _) (productChartInteriorSource h he))
      (preimage_inclusion'_zeroSectionProd h he y) isClosed_singleton
      (singleton_subset_iff.2 ⟨_, inclusion'_zeroSectionInteriorSlice h he y⟩)
      (finrank ℝ F + finrank ℝ E'))
    ((localHomologyMap_comp_stalkFunctor_map_sliceRestrictPullbackIso_hom h he k y).trans
      (localHomologyIsoOfIsOpenEmbeddingOfPreimage_hom _ _ _ _ _ _).symm)
    (eqToIso (congrArg (fun P ↦ P.obj (Opposite.op ({TopCat.ofHom h.interiorInclusion y} :
      Compacts (TopCat.of (I.interior T)))))
      (orientationKSheaf_obj (ModuleCat.of k k) (I.interior T) E)))
    (eqToHom (congrArg (localHomology (ModuleCat.of k k)
      ({TopCat.ofHom h.interiorInclusion y} : Set (I.interior T))) h.finrank_eq_add.symm))
    (by simp only [eqToIso.hom, eqToHom_trans]) x _ rfl

/-- **The stalks of `twistedSliceIso` in local homology.** Let `y` be a point of `V_e`,
`w = (0, y) ∈ W'`, `p : W' → T°` the product chart, `n = dim F + dim E'` and `a = dim E'`. Read a
germ `t` at `y` of the source of `twistedSliceIso` as a linear map
`φ : L → Hₙ(T°, T° ∖ {i° y})`, through `TopologicalSpace.Opens.sheafRestrictStalkIso`,
`TopCat.Presheaf.stalkCompIso`, the inverse of `TopCat.Sheaf.stalkPullbackIso` along `i°` and
`orientationKSheafStalkIso` (with `IsNormalCoordinate.finrank_eq_add` for the degree), and read
its image as a class `u` of `Hₐ(C°, C° ∖ {y})` through `sheafRestrictStalkIso` and
`orientationKSheafStalkIso`. Then for every `l ∈ L`, `φ l` is the image under the map induced by
`p` of the class of `Hₙ(W', W' ∖ {w})` that excision along the inclusion `W' → F × C°`
(`TauCeti.localHomologyIsoOfIsOpenEmbeddingOfPreimage`) sends to the cross product
`orientationLineCross` of `l` and `u`. -/
theorem twistedSliceIso_stalk_apply (y : h.interiorSliceSource e)
    (t : letI := h.chartedSpace
      haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
      haveI := ChartedSpace.locallyCompactSpace E' (I'.interior C)
      ↑((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k)
        (X := TopCat.of (h.interiorSliceSource e)) y).obj
        ((Opens.sheafRestrict (X := TopCat.of _) (h.interiorSliceSource e)).obj
          ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).obj
            ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom h.interiorInclusion)).obj
              ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
                (orientationKSheaf (ModuleCat.of k k) (I.interior T) E))))).obj))
    (l : k ⊗[ℤ] orientationModule F) :
    letI := h.chartedSpace
    haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
    haveI := ChartedSpace.locallyCompactSpace E' (I'.interior C)
    (orientationKSheafStalkIso k (I.interior T) (TopCat.ofHom h.interiorInclusion y)).hom
        ((TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k) (TopCat.ofHom h.interiorInclusion)
          ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
            (orientationKSheaf (ModuleCat.of k k) (I.interior T) E)) y).inv
          (((TopCat.Presheaf.stalkCompIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))
            (y : I'.interior C)
            ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom h.interiorInclusion)).obj
              ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
                (orientationKSheaf (ModuleCat.of k k) (I.interior T) E))).presheaf).hom
            (((h.interiorSliceSource e).sheafRestrictStalkIso
              ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).obj
                ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom h.interiorInclusion)).obj
                  ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k)
                    (TopCat.of (I.interior T))).inverse.obj
                    (orientationKSheaf (ModuleCat.of k k) (I.interior T) E)))) y).hom t)).hom l)) =
      (eqToHom (by rw [h.finrank_eq_add]) :
        localHomology (ModuleCat.of k k) ({TopCat.ofHom h.interiorInclusion y} : Set (I.interior T))
          (finrank ℝ F + finrank ℝ E') ⟶
        localHomology (ModuleCat.of k k) ({TopCat.ofHom h.interiorInclusion y} : Set (I.interior T))
          (finrank ℝ E))
        (localHomologyMap (ModuleCat.of k k) (productChartInteriorSlice h he)
          (S := {zeroSectionInteriorSlice h he y}) (T := {TopCat.ofHom h.interiorInclusion y})
          (preimage_productChartInteriorSlice_subset h he y)
          (finrank ℝ F + finrank ℝ E')
          ((localHomologyIsoOfIsOpenEmbeddingOfPreimage (ModuleCat.of k k)
            (Opens.isOpenEmbedding (X := TopCat.of _) (productChartInteriorSource h he))
            (preimage_inclusion'_zeroSectionProd h he y) isClosed_singleton
            (singleton_subset_iff.2 ⟨_, inclusion'_zeroSectionInteriorSlice h he y⟩)
            (finrank ℝ F + finrank ℝ E')).inv
            (orientationLineCross k F (y : I'.interior C) (finrank ℝ E') (l ⊗ₜ
              (orientationKSheafStalkIso k (I'.interior C) (y : I'.interior C)).hom
                (((h.interiorSliceSource e).sheafRestrictStalkIso
                  ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k)
                    (TopCat.of (I'.interior C))).inverse.obj
                    (orientationKSheaf (ModuleCat.of k k) (I'.interior C) E')) y).hom
                  ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k)
                    (X := TopCat.of (h.interiorSliceSource e)) y).map
                    (twistedSliceIso h he k).hom.hom t)))))) := by
  let := h.chartedSpace
  have := ChartedSpace.locallyCompactSpace E (I.interior T)
  have := ChartedSpace.locallyCompactSpace E' (I'.interior C)
  have hM := ConcreteCategory.congr_hom
    (stalkFunctor_map_twistedSliceIso_hom_comp_sheafRestrictStalkIso_hom h he k y) t
  simp only [ConcreteCategory.comp_apply] at hM
  -- `erw`: as in `stalkFunctor_map_twistedSliceIso_hom_comp_sheafRestrictStalkIso_hom`, the
  -- stalks on `C°` and on `TopCat.of C°` agree only by unfolding
  erw [hM,
    ← orientationLineCrossSheafIso_stalk_apply k F (I'.interior C) E' (y : I'.interior C) _ l]
  erw [Iso.inv_hom_id_apply, ModuleCat.ihom_map_apply]
  exact sliceRestrictPullbackIso_stalk_apply h he k y _

/-- **The stalks of `twistedSliceIso`, compared with the stalk isomorphism of the chart.** Let `y`
be a point of `V_e`. Read a germ `s` at `y` of `Hom_k(L, i°^* G)` as a linear map
`φ : L → (orientationSheaf k T I)_y`, through `TopCat.Presheaf.stalkCompIso`, the inverse of
`TopCat.Sheaf.stalkPullbackIso` along `i°`, `orientationKSheafStalkIso` for `T°` and the inverse
of `orientationSheafInteriorStalkIso` for `T`. Read its image under the stalk map of
`twistedSliceIso` at `y` (`TopologicalSpace.Opens.sheafRestrictStalkMap`) in the stalk at `y` of
`orientationSheaf k C I'`, through `orientationKSheafStalkIso` for `C°` and the inverse of
`orientationSheafInteriorStalkIso` for `C`. Then that image is the element that
`Module.Invertible.linearMapEquivOfEquivTensor` attaches to `φ` through the stalk isomorphism
`IsNormalSliceChart.orientationSheafStalkEquiv` of `e` at `y`: the stalk map of
`twistedSliceIso` is that stalk isomorphism with the invertible factor `L` cancelled. -/
theorem orientationSheafInteriorStalkIso_inv_twistedSliceIso_stalk (y : h.interiorSliceSource e)
    (s : letI := h.chartedSpace
      haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
      ↑(TopCat.Presheaf.stalk (X := TopCat.of (I'.interior C))
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).obj
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom h.interiorInclusion)).obj
            ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
              (orientationKSheaf (ModuleCat.of k k) (I.interior T) E)))).obj
        (y : I'.interior C))) :
    letI := h.chartedSpace
    haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
    haveI := ChartedSpace.locallyCompactSpace E' (I'.interior C)
    (orientationSheafInteriorStalkIso k C I' (y : I'.interior C)).inv
        ((orientationKSheafStalkIso k (I'.interior C) (y : I'.interior C)).hom
          (Opens.sheafRestrictStalkMap (X := TopCat.of (I'.interior C)) (h.interiorSliceSource e)
            (twistedSliceIso h he k).hom y s)) =
      Module.Invertible.linearMapEquivOfEquivTensor
        (he.orientationSheafStalkEquiv k ((y : I'.interior C) : C)
          ((h.mem_interiorSliceSource_iff (y : I'.interior C)).1 y.property)
          ((h.mem_interior_iff _).1 (y : I'.interior C).property) (y : I'.interior C).property)
        (((TopCat.Presheaf.stalkCompIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))
            (y : I'.interior C)
            ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom h.interiorInclusion)).obj
              ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
                (orientationKSheaf (ModuleCat.of k k) (I.interior T) E))).presheaf).hom s ≫
          (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k) (TopCat.ofHom h.interiorInclusion)
            ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
              (orientationKSheaf (ModuleCat.of k k) (I.interior T) E)) y).inv ≫
          (orientationKSheafStalkIso k (I.interior T) (TopCat.ofHom h.interiorInclusion y)).hom ≫
          (orientationSheafInteriorStalkIso k T I
            ⟨((y : I'.interior C) : C),
              (h.mem_interior_iff _).1 (y : I'.interior C).property⟩).inv).hom) := by
  let := h.chartedSpace
  have := ChartedSpace.locallyCompactSpace E (I.interior T)
  have := ChartedSpace.locallyCompactSpace E' (I'.interior C)
  -- read `s` as the image of the germ `t` of the restriction to `V_e`
  obtain ⟨t, rfl⟩ : ∃ t, ((h.interiorSliceSource e).sheafRestrictStalkIso
      ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).obj
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom h.interiorInclusion)).obj
          ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
            (orientationKSheaf (ModuleCat.of k k) (I.interior T) E)))) y).hom t = s :=
    ⟨_, Iso.inv_hom_id_apply _ s⟩
  rw [Opens.sheafRestrictStalkMap_def, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    Iso.hom_inv_id_apply]
  rw [← LinearEquiv.symm_apply_eq]
  refine LinearMap.ext fun l ↦ ?_
  rw [Module.Invertible.linearMapEquivOfEquivTensor_symm_apply, LinearEquiv.symm_apply_eq]
  have hy := mk_zero_mem_productChartInteriorSource h he (y : I'.interior C) y.property
  have hx := (h.mem_interiorSliceSource_iff (y : I'.interior C)).1 y.property
  have h₂ := productChartInteriorSlice_preimage_singleton h he (y : I'.interior C) hx
    ((h.mem_interior_iff _).1 (y : I'.interior C).property)
  -- the change of degree commutes with excision along `W'` and with the product chart
  have hdeg := ConcreteCategory.congr_hom (eqToHom_naturality (fun m ↦
    (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
      (productChartInteriorSource h he).isOpenEmbedding' ⟨((0 : F), y), hy⟩ m).inv ≫
      localHomologyMap (ModuleCat.of k k) (productChartInteriorSlice h he) h₂ m)
    (he.finrank_eq_add hx).symm)
  simp only [ConcreteCategory.comp_apply] at hdeg
  rw [← he.orientationSheafStalkEquiv_productChartInteriorSlice k h (y : I'.interior C) hx _,
    ← hdeg]
  refine congrArg _ ?_
  have hT := twistedSliceIso_stalk_apply h he k y t l
  have hA := ConcreteCategory.congr_hom
    (localHomologyIsoOfIsOpenEmbeddingOfPreimage_singleton_inv_comp (ModuleCat.of k k)
      (Opens.isOpenEmbedding (X := TopCat.of _) (productChartInteriorSource h he))
      (productChartInteriorSlice h he) (x' := ⟨((0 : F), (y : I'.interior C)), hy⟩)
      (Subtype.ext (coe_zeroSectionInteriorSlice_apply h he y))
      (preimage_inclusion'_zeroSectionProd h he y) isClosed_singleton
      (singleton_subset_iff.2 ⟨_, inclusion'_zeroSectionInteriorSlice h he y⟩) h₂
      (finrank ℝ F + finrank ℝ E'))
  simp only [ConcreteCategory.comp_apply] at hA
  exact congrArg _ (hT.trans (congrArg _ (hA _))).symm

/-- **The stalk maps of `twistedSliceIso` do not depend on the normal slice chart.** For two
normal slice charts `e` and `e₂` of `(ν, C)` and a point `y` of `C°` in both sources, the stalk
maps at `y` of the isomorphisms `twistedSliceIso` of `e` and of `e₂`, read on the stalks over `C°`
(`TopologicalSpace.Opens.sheafRestrictStalkMap`), are equal. -/
theorem sheafRestrictStalkMap_twistedSliceIso_eq
    {e₂ : OpenPartialHomeomorph T (F × H')} (he₂ : IsNormalSliceChart I I' ν C e₂)
    (y : letI := h.chartedSpace; I'.interior C)
    (hy : y ∈ h.interiorSliceSource e) (hy₂ : y ∈ h.interiorSliceSource e₂) :
    letI := h.chartedSpace
    haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
    haveI := ChartedSpace.locallyCompactSpace E' (I'.interior C)
    Opens.sheafRestrictStalkMap (X := TopCat.of (I'.interior C)) (h.interiorSliceSource e)
        (twistedSliceIso h he k).hom ⟨y, hy⟩ =
      Opens.sheafRestrictStalkMap (X := TopCat.of (I'.interior C)) (h.interiorSliceSource e₂)
        (twistedSliceIso h he₂ k).hom ⟨y, hy₂⟩ := by
  let := h.chartedSpace
  have := ChartedSpace.locallyCompactSpace E (I.interior T)
  have := ChartedSpace.locallyCompactSpace E' (I'.interior C)
  refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  have h₁ := orientationSheafInteriorStalkIso_inv_twistedSliceIso_stalk h he k ⟨y, hy⟩ s
  have h₂ := orientationSheafInteriorStalkIso_inv_twistedSliceIso_stalk h he₂ k ⟨y, hy₂⟩ s
  rw [he.orientationSheafStalkEquiv_eq k he₂ _ _ ((h.mem_interiorSliceSource_iff y).1 hy₂)] at h₁
  have h₃ := congrArg (orientationKSheafStalkIso k (I'.interior C) y).inv
    (congrArg (orientationSheafInteriorStalkIso k C I' y).hom (h₁.trans h₂.symm))
  simpa only [Iso.inv_hom_id_apply, Iso.hom_inv_id_apply] using h₃

end Sheaves

end IsNormalSliceChart

end SymplecticGeometry

end
