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

This file builds, when `dim E = dim F + dim E'` (which `IsNormalSliceChart.finrank_eq_add` gives
as soon as the source of `e` is nonempty), the isomorphism of sheaves of `k`-modules on `V_e`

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

namespace IsNormalCoordinate

variable (e) in
/-- The open set `V_e` of the points of the manifold interior `C°` of the slice, for the charts
`IsNormalCoordinate.chartedSpace`, that lie in the source of the normal slice chart `e`. -/
def interiorSliceSource :
    letI := h.chartedSpace
    Opens (TopCat.of (I'.interior C)) :=
  letI := h.chartedSpace
  ⟨{y | ((y : C) : T) ∈ e.source},
    e.open_source.preimage (continuous_subtypeVal.comp continuous_subtypeVal)⟩

theorem mem_interiorSliceSource_iff
    (y : @ModelWithCorners.interior _ _ _ _ _ _ _ I' C _ h.chartedSpace) :
    y ∈ h.interiorSliceSource e ↔ ((y : C) : T) ∈ e.source :=
  Iff.rfl

end IsNormalCoordinate

namespace IsNormalSliceChart

section Spaces

variable [Nonempty C]

include he in
/-- The open set `W' ⊆ F × C°` of the points `(u, y)` such that `(u, y)` lies in the source of
the product chart `IsNormalSliceChart.productChart` of `e`. -/
def productChartInteriorSource :
    letI := h.chartedSpace
    Opens (TopCat.of (F × I'.interior C)) :=
  letI := h.chartedSpace
  ⟨{p | (p.1, (p.2 : C)) ∈ he.productChart.source},
    he.productChart.open_source.preimage
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))⟩

theorem mem_productChartInteriorSource_iff
    (p : F × @ModelWithCorners.interior _ _ _ _ _ _ _ I' C _ h.chartedSpace) :
    p ∈ productChartInteriorSource h he ↔ (p.1, (p.2 : C)) ∈ he.productChart.source :=
  Iff.rfl

/-- The product chart `(u, y) ↦ e.symm (u, (e y).2)` on `W' ⊆ F × C°`, as a continuous map to
the manifold interior `T°` of `T`. -/
def productChartInteriorSlice :
    letI := h.chartedSpace
    C(productChartInteriorSource h he, I.interior T) :=
  letI := h.chartedSpace
  he.productChartInterior.comp
    ⟨fun p ↦ ⟨((p : F × I'.interior C).1, ((p : F × I'.interior C).2 : C)), p.property⟩,
      by fun_prop⟩

@[simp]
theorem coe_productChartInteriorSlice_apply
    (p : productChartInteriorSource h he) :
    letI := h.chartedSpace
    (productChartInteriorSlice h he p : T) =
      he.productChart ((p : F × I'.interior C).1, ((p : F × I'.interior C).2 : C)) :=
  he.coe_productChartInterior_apply _

variable [FiniteDimensional ℝ E'] in
/-- **The product chart on `W' ⊆ F × C°` is an open embedding** into `T°`. -/
theorem isOpenEmbedding_productChartInteriorSlice :
    IsOpenEmbedding (productChartInteriorSlice h he) := by
  let := h.chartedSpace
  refine he.isOpenEmbedding_productChartInterior.comp ?_
  -- the map `W' → W` is the restriction of the open embedding `F × C° → F × C`
  have hι : IsOpenEmbedding (Prod.map (id : F → F) (Subtype.val : I'.interior C → C)) :=
    IsOpenEmbedding.id.prodMap (I'.interiorOpens C).isOpen.isOpenEmbedding_subtypeVal
  exact hι.restrictPreimage he.productChart.source

include he in
theorem mk_zero_mem_productChartInteriorSource
    (y : @ModelWithCorners.interior _ _ _ _ _ _ _ I' C _ h.chartedSpace)
    (hy : y ∈ h.interiorSliceSource e) :
    ((0 : F), y) ∈ productChartInteriorSource h he :=
  he.mk_zero_mem_productChart_source_iff.2 ⟨hy, (h.interiorInclusion y).property⟩

/-- The zero section `y ↦ (0, y)` from `V_e` to `W' ⊆ F × C°`. -/
def zeroSectionInteriorSlice :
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

/-- On `V_e`, the inclusion `i° : C° → T°` is the product chart after the zero section. -/
theorem inclusion'_comp_interiorInclusion :
    letI := h.chartedSpace
    (h.interiorSliceSource e).inclusion' ≫ TopCat.ofHom h.interiorInclusion =
      TopCat.ofHom (zeroSectionInteriorSlice h he) ≫
        TopCat.ofHom (productChartInteriorSlice h he) := by
  let := h.chartedSpace
  ext y
  exact congrArg Subtype.val
    (he.productChartInterior_mk_zero (x := y.1) y.2 (h.interiorInclusion y.1).property).symm

/-- The zero section `V_e → W'`, followed by the inclusion `W' → F × C°`, is the inclusion
`V_e → C°` followed by the zero section `C° → F × C°`. -/
theorem zeroSectionInteriorSlice_comp_inclusion' :
    letI := h.chartedSpace
    TopCat.ofHom (zeroSectionInteriorSlice h he) ≫ (productChartInteriorSource h he).inclusion' =
      (h.interiorSliceSource e).inclusion' ≫
        TopCat.zeroSectionProd F (I'.interior C) := by
  let := h.chartedSpace
  -- both composites send `y` to `(0, y)`
  ext y <;> rfl

end Spaces

section Sheaves

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Nonempty C] [T2Space T] (k : Type w) [CommRing k]

omit [FiniteDimensional ℝ E] in
/-- The local homology K-sheaf `K ↦ H_(b+a)(W', W' ∖ K; k)` of the open set `W' ⊆ F × C°`, with
`b = dim F` and `a = dim E'`. It is a K-sheaf because `W'` is modelled on `F × E'`. -/
def productChartInteriorSourceKSheaf :
    letI := h.chartedSpace
    TopCat.KSheaf (ModuleCat.{w} k) (TopCat.of (productChartInteriorSource h he)) :=
  letI := h.chartedSpace
  letI : ChartedSpace (F × E') (F × I'.interior C) := prodChartedSpace _ _ _ _
  ⟨localHomologyKPresheaf (ModuleCat.of k k) (productChartInteriorSource h he)
      (finrank ℝ F + finrank ℝ E'),
    isKSheaf_localHomologyKPresheaf (ModuleCat.of k k) _ (E := F × E')
      (Module.finrank_prod (R := ℝ) (M := F) (M' := E'))⟩

omit [FiniteDimensional ℝ E] in
@[simp]
theorem productChartInteriorSourceKSheaf_obj :
    letI := h.chartedSpace
    (productChartInteriorSourceKSheaf h he k).obj =
      localHomologyKPresheaf (ModuleCat.of k k) (productChartInteriorSource h he)
        (finrank ℝ F + finrank ℝ E') :=
  (rfl)

/-- **The product chart and the inclusion pull back the local homology K-sheaves to the same
K-sheaf.** When `dim E = dim F + dim E'`, the pullback along the product chart `W' → T°` of the
orientation K-sheaf of `T°` is isomorphic to the pullback along the inclusion `W' → F × C°` of
the local homology K-sheaf `prodOrientationKSheaf` of `F × C°`: both are the local homology
K-sheaf of `W'` (`productChartInteriorSourceKSheaf`), by excision along open embeddings. -/
def productChartKSheafPullbackIso (hn : finrank ℝ E = finrank ℝ F + finrank ℝ E') :
    letI := h.chartedSpace
    haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
    haveI := ChartedSpace.locallyCompactSpace E' (I'.interior C)
    haveI : LocallyCompactSpace ((Opens.toTopCat (TopCat.of (F × I'.interior C))).obj
        (productChartInteriorSource h he)) :=
      (productChartInteriorSource h he).isOpen.locallyCompactSpace
    (TopCat.KSheaf.pullback (TopCat.ofHom (productChartInteriorSlice h he))
        (isOpenEmbedding_productChartInteriorSlice h he).injective).obj
        (orientationKSheaf (ModuleCat.of k k) (I.interior T) E) ≅
      (TopCat.KSheaf.pullback (productChartInteriorSource h he).inclusion'
          (productChartInteriorSource h he).isOpenEmbedding.injective).obj
        (prodOrientationKSheaf k F (I'.interior C) E') :=
  letI := h.chartedSpace
  haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
  haveI := ChartedSpace.locallyCompactSpace E' (I'.interior C)
  haveI : LocallyCompactSpace ((Opens.toTopCat (TopCat.of (F × I'.interior C))).obj
      (productChartInteriorSource h he)) :=
    (productChartInteriorSource h he).isOpen.locallyCompactSpace
  localHomologyKSheafPullbackIso (ModuleCat.of k k) (isOpenEmbedding_productChartInteriorSlice h he)
      _ ((orientationKSheaf_obj (ModuleCat.of k k) (I.interior T) E).trans (by rw [hn]))
      (productChartInteriorSourceKSheaf_obj h he k) ≪≫
    (localHomologyKSheafPullbackIso (ModuleCat.of k k)
      (productChartInteriorSource h he).isOpenEmbedding _
      (prodOrientationKSheaf_obj (E' := E') k F (I'.interior C))
      (productChartInteriorSourceKSheaf_obj h he k)).symm

theorem productChartKSheafPullbackIso_def (hn : finrank ℝ E = finrank ℝ F + finrank ℝ E') :
    letI := h.chartedSpace
    haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
    haveI := ChartedSpace.locallyCompactSpace E' (I'.interior C)
    haveI : LocallyCompactSpace ((Opens.toTopCat (TopCat.of (F × I'.interior C))).obj
        (productChartInteriorSource h he)) :=
      (productChartInteriorSource h he).isOpen.locallyCompactSpace
    productChartKSheafPullbackIso h he k hn =
      localHomologyKSheafPullbackIso (ModuleCat.of k k)
          (isOpenEmbedding_productChartInteriorSlice h he) _
          ((orientationKSheaf_obj (ModuleCat.of k k) (I.interior T) E).trans (by rw [hn]))
          (productChartInteriorSourceKSheaf_obj h he k) ≪≫
        (localHomologyKSheafPullbackIso (ModuleCat.of k k)
          (productChartInteriorSource h he).isOpenEmbedding _
          (prodOrientationKSheaf_obj (E' := E') k F (I'.interior C))
          (productChartInteriorSourceKSheaf_obj h he k)).symm :=
  (rfl)

/-- **The pullback of the orientation sheaf of `T°` to `V_e`, through the product chart.** When
`dim E = dim F + dim E'`, the restriction to `V_e` of `i°^* G` is isomorphic to the restriction
to `V_e` of `z^* P`, where `z : C° → F × C°` is the zero section and `P` is the sheaf of the local
homology K-sheaf `prodOrientationKSheaf` of `F × C°`. On `V_e` the map `i°` is the product chart
after the zero section (`inclusion'_comp_interiorInclusion`), and the zero section followed by the
inclusion of `W'` is `z` (`zeroSectionInteriorSlice_comp_inclusion'`); in between,
`productChartKSheafPullbackIso` identifies the two pullbacks to `W'`
(`sliceRestrictPullbackIso_def`). -/
def sliceRestrictPullbackIso (hn : finrank ℝ E = finrank ℝ F + finrank ℝ E') :
    letI := h.chartedSpace
    haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
    haveI := ChartedSpace.locallyCompactSpace E' (I'.interior C)
    (h.interiorSliceSource e).sheafRestrict.obj
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom h.interiorInclusion)).obj
          ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
            (orientationKSheaf (ModuleCat.of k k) (I.interior T) E))) ≅
      (h.interiorSliceSource e).sheafRestrict.obj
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
        (TopCat.sheafEquivKSheaf _ _).inverse.mapIso (productChartKSheafPullbackIso h he k hn) ≪≫
        ((TopCat.Sheaf.sheafEquivKSheafInversePullbackIso
          (productChartInteriorSource h he).isOpenEmbedding.injective).app _).symm) ≪≫
    (TopCat.Sheaf.pullbackComp (ModuleCat.{w} k) _ _).app _ ≪≫
    ((Opens.pullbackCompSheafRestrictIso (ModuleCat.{w} k) _ _
      (zeroSectionInteriorSlice_comp_inclusion' h he).symm).app _).symm

theorem sliceRestrictPullbackIso_def (hn : finrank ℝ E = finrank ℝ F + finrank ℝ E') :
    letI := h.chartedSpace
    haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
    haveI := ChartedSpace.locallyCompactSpace E' (I'.interior C)
    haveI : LocallyCompactSpace ((Opens.toTopCat (TopCat.of (F × I'.interior C))).obj
        (productChartInteriorSource h he)) :=
      (productChartInteriorSource h he).isOpen.locallyCompactSpace
    sliceRestrictPullbackIso h he k hn =
      (Opens.pullbackCompSheafRestrictIso (ModuleCat.{w} k) _ _
          (inclusion'_comp_interiorInclusion h he)).app _ ≪≫
        ((TopCat.Sheaf.pullbackComp (ModuleCat.{w} k) _ _).app _).symm ≪≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k) _).mapIso
          ((TopCat.Sheaf.sheafEquivKSheafInversePullbackIso
              (isOpenEmbedding_productChartInteriorSlice h he).injective).app _ ≪≫
            (TopCat.sheafEquivKSheaf _ _).inverse.mapIso
              (productChartKSheafPullbackIso h he k hn) ≪≫
            ((TopCat.Sheaf.sheafEquivKSheafInversePullbackIso
              (productChartInteriorSource h he).isOpenEmbedding.injective).app _).symm) ≪≫
        (TopCat.Sheaf.pullbackComp (ModuleCat.{w} k) _ _).app _ ≪≫
        ((Opens.pullbackCompSheafRestrictIso (ModuleCat.{w} k) _ _
          (zeroSectionInteriorSlice_comp_inclusion' h he).symm).app _).symm :=
  (rfl)

/-- **The twisted slice isomorphism over the source of a normal slice chart.** Let `ν` be a
normal coordinate of a slice `C ⊆ T`, with `C` charted by `IsNormalCoordinate.chartedSpace`, let
`e` be a normal slice chart of `(ν, C)`, and suppose `dim E = dim F + dim E'` (true as soon as the
source of `e` is nonempty, `IsNormalSliceChart.finrank_eq_add`). Write `G` and `G_C` for the
sheaves of the orientation K-sheaves of `T°` and `C°`, `i° : C° → T°` for the inclusion,
`L = k ⊗ o_F`, and `V_e` for the points of `C°` in the source of `e`. Then the restriction to
`V_e` of `Hom_k(L, i°^* G)` is isomorphic to the restriction to `V_e` of `G_C`.

It moves the twist past the restriction (`Opens.sheafComposeSheafRestrictIso`), identifies
`(i°^* G)|_{V_e}` with `(z^* P)|_{V_e}` (`sliceRestrictPullbackIso`), and restricts to `V_e` the
cross product with the orientation line of `F` along the zero section
(`orientationLineCrossSheafIso`); see `twistedSliceIso_def`. -/
def twistedSliceIso (hn : finrank ℝ E = finrank ℝ F + finrank ℝ E') :
    letI := h.chartedSpace
    haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
    haveI := ChartedSpace.locallyCompactSpace E' (I'.interior C)
    (h.interiorSliceSource e).sheafRestrict.obj
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).obj
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom h.interiorInclusion)).obj
            ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
              (orientationKSheaf (ModuleCat.of k k) (I.interior T) E)))) ≅
      (h.interiorSliceSource e).sheafRestrict.obj
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I'.interior C))).inverse.obj
          (orientationKSheaf (ModuleCat.of k k) (I'.interior C) E')) :=
  letI := h.chartedSpace
  haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
  haveI := ChartedSpace.locallyCompactSpace E' (I'.interior C)
  ((Opens.sheafComposeSheafRestrictIso _ _).app _).symm ≪≫
    (sheafCompose _ _).mapIso (sliceRestrictPullbackIso h he k hn) ≪≫
    (Opens.sheafComposeSheafRestrictIso _ _).app _ ≪≫
    (h.interiorSliceSource e).sheafRestrict.mapIso
      (orientationLineCrossSheafIso k F (I'.interior C) E')

theorem twistedSliceIso_def (hn : finrank ℝ E = finrank ℝ F + finrank ℝ E') :
    letI := h.chartedSpace
    haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
    haveI := ChartedSpace.locallyCompactSpace E' (I'.interior C)
    twistedSliceIso h he k hn =
      ((Opens.sheafComposeSheafRestrictIso _ _).app _).symm ≪≫
        (sheafCompose _ _).mapIso (sliceRestrictPullbackIso h he k hn) ≪≫
        (Opens.sheafComposeSheafRestrictIso _ _).app _ ≪≫
        (h.interiorSliceSource e).sheafRestrict.mapIso
          (orientationLineCrossSheafIso k F (I'.interior C) E') :=
  (rfl)

end Sheaves

end IsNormalSliceChart

end SymplecticGeometry

end
