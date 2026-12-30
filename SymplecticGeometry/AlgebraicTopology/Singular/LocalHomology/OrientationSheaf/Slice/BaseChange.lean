/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.LocallyConstant
public import SymplecticGeometry.Topology.Sheaves.BaseChange
import TauCeti.Algebra.Category.FGModuleCat.Basic
import SymplecticGeometry.Topology.Sheaves.LocallyConstant.StalkMap

/-!
# The orientation sheaf on a slice is a base change

Let `T` be a Hausdorff space charted with corners `I` on a finite-dimensional real normed space
`E`, and let `ν : T → F` be a normal coordinate of a slice `C ⊆ T`
(`SymplecticGeometry.IsNormalCoordinate`), with `I'` a model with corners on a finite-dimensional
`E'` and `C` charted by `SymplecticGeometry.IsNormalCoordinate.chartedSpace`. Write `T°` and `C°`
for the manifold interiors, `j : T° → T` and `j' : C° → C` for the inclusions, `i : C → T` for
the inclusion of the slice and `i° : C° → T°` for
`SymplecticGeometry.IsNormalCoordinate.interiorInclusion`, where `j` and `j'` are
`ContinuousMap.subtypeVal` of the interiors; the square `i° ≫ j = j' ≫ i` commutes
(`SymplecticGeometry.IsNormalCoordinate.ofHom_interiorInclusion_comp_subtypeVal`). Let `G` be the
sheaf on `T°` of the orientation K-sheaf of `T°`, so that `orientationSheaf k T I` is `j_* G`
(`SymplecticGeometry.orientationSheaf_def`).

This file shows that the base change morphism `i^* j_* G ⟶ j'_* i°^* G` of the square
(`TopCat.Sheaf.pullbackPushforwardBaseChange`) is an isomorphism at `G`
(`SymplecticGeometry.IsNormalCoordinate.isIso_pullbackPushforwardBaseChange_app_orientationSheaf`),
and so builds the isomorphism

`i^* (orientationSheaf k T I) ≅ j'_* i°^* G`

(`SymplecticGeometry.IsNormalCoordinate.pullbackOrientationSheafIso`), with its action on the
stalks at the points of `C°`
(`SymplecticGeometry.IsNormalCoordinate.stalkFunctor_map_pullbackOrientationSheafIso_hom`), also
read in the local homology of `T°` through `SymplecticGeometry.orientationSheafInteriorStalkIso`
(the same name followed by `_comp_orientationKSheafStalkIso_hom`).

At the points of `C°` the stalk maps of the base change morphism are isomorphisms for any sheaf
`G`, since `j` and `j'` are open embeddings
(`TopCat.Sheaf.isIso_stalkFunctor_map_pullbackPushforwardBaseChange_app`). At the boundary points
of `C` the charts enter: both sides are locally constant with value `k`
(`SymplecticGeometry.isLocallyConstantIn_pullback_orientationSheaf` and
`SymplecticGeometry.IsNormalCoordinate.isLocallyConstantIn_pushforward_pullback_orientationSheaf`,
which use that the boundary of `C` is the trace of that of `T` in each normal slice chart), and a
morphism of locally constant sheaves of finite type whose stalk maps are isomorphisms on a dense
set, here `C°` (`ModelWithCorners.dense_interior_of_finiteDimensional`), is an isomorphism
(`CategoryTheory.Sheaf.IsLocallyConstantIn.isIso_of_dense`).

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

open CategoryTheory Topology Manifold TopologicalSpace

universe w

namespace SymplecticGeometry.IsNormalCoordinate

variable {k : Type w} [Ring k]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {T : Type w} [TopologicalSpace T] [T2Space T] [ChartedSpace H T]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F : Type*} [TopologicalSpace F] [Zero F]
  {ν : T → F} {C : Set T} (h : IsNormalCoordinate I I' ν C)

omit [FiniteDimensional ℝ E] [T2Space T] [FiniteDimensional ℝ E'] in
/-- The square of inclusions `C° → T° → T` and `C° → C → T` commutes, for the charts
`chartedSpace` of the slice. -/
theorem ofHom_interiorInclusion_comp_subtypeVal :
    letI := h.chartedSpace
    TopCat.ofHom h.interiorInclusion ≫ TopCat.ofHom (ContinuousMap.subtypeVal (I.interior T)) =
      TopCat.ofHom (ContinuousMap.subtypeVal (I'.interior C)) ≫
        TopCat.ofHom (ContinuousMap.subtypeVal C) := by
  ext x
  -- both composites send a point of `C°` to itself, as a point of `T`
  rfl

variable (k) in
/-- **The base change to a slice of the orientation sheaf is an isomorphism.** For a normal
coordinate `ν` of a slice `C ⊆ T`, with `C` charted by `chartedSpace`, the base change morphism
`i^* j_* G ⟶ j'_* i°^* G` of the square `ofHom_interiorInclusion_comp_subtypeVal` is an
isomorphism at the sheaf `G` of the orientation K-sheaf of `T°`, of which `orientationSheaf k T I`
is the pushforward `j_* G`. -/
theorem isIso_pullbackPushforwardBaseChange_app_orientationSheaf :
    letI := h.chartedSpace
    haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
    IsIso ((TopCat.Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
      h.ofHom_interiorInclusion_comp_subtypeVal).app
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
          (TauCeti.orientationKSheaf (ModuleCat.of k k) (I.interior T) E))) := by
  let := h.chartedSpace
  have := ChartedSpace.locallyCompactSpace E (I.interior T)
  have hfin : (ObjectProperty.singleton (ModuleCat.of k k)).isoClosure ≤ ModuleCat.isFG k :=
    (ObjectProperty.isoClosure_le_iff _ _).2
      (ObjectProperty.singleton_le_iff.2 ((ModuleCat.isFG_iff _).2 (.self k)))
  have hF := isLocallyConstantIn_pullback_orientationSheaf k I C
  rw [orientationSheaf_def] at hF
  refine Sheaf.IsLocallyConstantIn.isIso_of_dense (hF.mono hfin)
    (h.isLocallyConstantIn_pushforward_pullback_orientationSheaf.mono hfin) _
    (I'.dense_interior_of_finiteDimensional (M := C)) fun y hy ↦ ?_
  exact TopCat.Sheaf.isIso_stalkFunctor_map_pullbackPushforwardBaseChange_app _ _
    (TopCat.isInducing_ofHom_subtypeVal _) (TopCat.isInducing_ofHom_subtypeVal _) _ ⟨y, hy⟩

variable (k) in
/-- **The pullback of the orientation sheaf to a slice.** For a normal coordinate `ν` of a slice
`C ⊆ T`, with `C` charted by `chartedSpace`, the pullback of `orientationSheaf k T I` along the
inclusion `i : C → T` is isomorphic to the pushforward along `j' : C° → C` of the pullback along
`i° : C° → T°` of the sheaf `G` of the orientation K-sheaf of `T°`. Its `hom` is the base change
morphism (`pullbackOrientationSheafIso_hom`). -/
def pullbackOrientationSheafIso :
    letI := h.chartedSpace
    haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
        (orientationSheaf k T I) ≅
      (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal (I'.interior C)))).obj
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom h.interiorInclusion)).obj
          ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
            (TauCeti.orientationKSheaf (ModuleCat.of k k) (I.interior T) E))) :=
  letI := h.chartedSpace
  haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
  (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).mapIso
      (eqToIso (orientationSheaf_def k T I)) ≪≫
    @asIso _ _ _ _ _ (h.isIso_pullbackPushforwardBaseChange_app_orientationSheaf k)

/-- The isomorphism `pullbackOrientationSheafIso` is the identification of `orientationSheaf k T I`
with `j_* G`, followed by the base change morphism of the square
`ofHom_interiorInclusion_comp_subtypeVal`. -/
@[simp]
theorem pullbackOrientationSheafIso_hom :
    letI := h.chartedSpace
    haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
    (h.pullbackOrientationSheafIso k).hom =
      (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).map
          (eqToHom (orientationSheaf_def k T I)) ≫
        (TopCat.Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k)
          h.ofHom_interiorInclusion_comp_subtypeVal).app
          ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
            (TauCeti.orientationKSheaf (ModuleCat.of k k) (I.interior T) E)) :=
  (rfl)

/-- **The stalks of `pullbackOrientationSheafIso` at interior points of the slice.** At a point
`x` of `C°`, the stalk map of `pullbackOrientationSheafIso`, followed by the comparison map
`TopCat.Presheaf.stalkPushforward` for `j'` and the identification
`TopCat.Sheaf.stalkPullbackIso` of the stalk of `i°^* G` at `x` with that of `G`, is the
identification of `orientationSheaf k T I` with `j_* G`, then `TopCat.Sheaf.stalkPullbackIso`
for `i`, then the comparison map `TopCat.Presheaf.stalkPushforward` for `j`. Both sides go from
the stalk of `i^* (orientationSheaf k T I)` at `x` to the stalk of `G` at `x`. -/
theorem stalkFunctor_map_pullbackOrientationSheafIso_hom
    (x : letI := h.chartedSpace; I'.interior C) :
    letI := h.chartedSpace
    haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (x : C)).map
          (h.pullbackOrientationSheafIso k).hom.hom ≫
        TopCat.Presheaf.stalkPushforward (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal (I'.interior C)))
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom h.interiorInclusion)).obj
            ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
              (TauCeti.orientationKSheaf (ModuleCat.of k k) (I.interior T) E))).presheaf x ≫
        (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom h.interiorInclusion) _ x).inv =
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (x : C)).map
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).map
            (eqToHom (orientationSheaf_def k T I))).hom ≫
        (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (ContinuousMap.subtypeVal C)) _ x).inv ≫
        TopCat.Presheaf.stalkPushforward (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal (I.interior T)))
          ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
            (TauCeti.orientationKSheaf (ModuleCat.of k k) (I.interior T) E)).presheaf
          (h.interiorInclusion x) := by
  let := h.chartedSpace
  have := ChartedSpace.locallyCompactSpace E (I.interior T)
  rw [pullbackOrientationSheafIso_hom]
  have e := TopCat.Sheaf.stalkFunctor_map_pullbackPushforwardBaseChange_app (ModuleCat.{w} k)
    h.ofHom_interiorInclusion_comp_subtypeVal
    ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
      (TauCeti.orientationKSheaf (ModuleCat.of k k) (I.interior T) E)) x
  -- the stalks of the pushforward sheaves are those of the presheaf pushforwards only by
  -- unfolding, and the points `x : C` and `j' x` agree only by unfolding, so `rw` does not
  -- find these patterns
  erw [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, Category.assoc]
  erw [TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp] at e
  exact congrArg _ e

/-- `stalkFunctor_map_pullbackOrientationSheafIso_hom`
composed on the right with a morphism `ψ`. -/
-- Written out, not generated by `@[reassoc]`: an object at which two of the composites meet is
-- spelled differently on the two sides of the junction, and the spellings agree only by
-- unfolding, so the generated form keeps a nested composite `(_ ≫ _) ≫ _`.
theorem stalkFunctor_map_pullbackOrientationSheafIso_hom_assoc
    (x : letI := h.chartedSpace; I'.interior C)
    {Z : ModuleCat.{w} k}
    (ψ : letI := h.chartedSpace
      haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
      ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
        (TauCeti.orientationKSheaf (ModuleCat.of k k) (I.interior T) E)).presheaf.stalk
          (h.interiorInclusion x) ⟶ Z) :
    letI := h.chartedSpace
    haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (x : C)).map
          (h.pullbackOrientationSheafIso k).hom.hom ≫
        TopCat.Presheaf.stalkPushforward (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal (I'.interior C)))
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom h.interiorInclusion)).obj
            ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
              (TauCeti.orientationKSheaf (ModuleCat.of k k) (I.interior T) E))).presheaf x ≫
        (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom h.interiorInclusion) _ x).inv ≫ ψ =
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (x : C)).map
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).map
            (eqToHom (orientationSheaf_def k T I))).hom ≫
        (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (ContinuousMap.subtypeVal C)) _ x).inv ≫
        TopCat.Presheaf.stalkPushforward (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal (I.interior T)))
          ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
            (TauCeti.orientationKSheaf (ModuleCat.of k k) (I.interior T) E)).presheaf
          (h.interiorInclusion x) ≫ ψ :=
  (whisker_eq _ (Category.assoc _ _ _)).symm.trans
    (((reassoc_of% h.stalkFunctor_map_pullbackOrientationSheafIso_hom (k := k) x) ψ).trans
      (whisker_eq _ (Category.assoc _ _ _)))

variable (k) in
/-- **The stalks of `pullbackOrientationSheafIso` at interior points, in local homology.** At a
point `x` of `C°`, the left side of `stalkFunctor_map_pullbackOrientationSheafIso_hom`, followed
by `orientationKSheafStalkIso` for `T°` at `i° x`, is the inverse of
`TopCat.Sheaf.stalkPullbackIso` for `i` at `x`, followed by `orientationSheafInteriorStalkIso`
for `T` at `i° x`. Both sides go from the stalk of `i^* (orientationSheaf k T I)` at `x` to
`Hₙ(T°, T° ∖ {i° x}; k)`. -/
theorem stalkFunctor_map_pullbackOrientationSheafIso_hom_comp_orientationKSheafStalkIso_hom
    (x : letI := h.chartedSpace; I'.interior C) :
    letI := h.chartedSpace
    haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (x : C)).map
          (h.pullbackOrientationSheafIso k).hom.hom ≫
        TopCat.Presheaf.stalkPushforward (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal (I'.interior C)))
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom h.interiorInclusion)).obj
            ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
              (TauCeti.orientationKSheaf (ModuleCat.of k k) (I.interior T) E))).presheaf x ≫
        (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom h.interiorInclusion) _ x).inv ≫
        (orientationKSheafStalkIso k (I.interior T) (h.interiorInclusion x)).hom =
      (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.subtypeVal C)) (orientationSheaf k T I) (x : C)).inv ≫
        (orientationSheafInteriorStalkIso k T I (h.interiorInclusion x)).hom := by
  let := h.chartedSpace
  have := ChartedSpace.locallyCompactSpace E (I.interior T)
  have n := TopCat.Sheaf.stalkPullbackIso_inv_naturality (A := ModuleCat.{w} k)
    (TopCat.ofHom (ContinuousMap.subtypeVal C)) (eqToHom (orientationSheaf_def k T I)) (x : C)
  rw [TopCat.Sheaf.stalkFunctor_map_eqToHom_hom] at n
  rw [orientationSheafInteriorStalkIso_def, Iso.trans_hom, eqToIso.hom]
  -- terms, not `rw`: the two sides write the point as `i x` and as `j (i° x)`, which agree only
  -- by unfolding, so `rw` does not find the patterns
  refine ((Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _))).symm.trans ?_
  refine (h.stalkFunctor_map_pullbackOrientationSheafIso_hom (k := k) x =≫ _).trans
    ((Category.assoc _ _ _).trans ((whisker_eq _ (Category.assoc _ _ _)).trans ?_))
  refine ((reassoc_of% n) _).trans (whisker_eq _ (whisker_eq _ ?_))
  exact ((Iso.trans_hom _ _).trans ((TopCat.Presheaf.stalkPushforwardIso_hom _ _ _) =≫ _)).symm

variable (k) in
/-- `stalkFunctor_map_pullbackOrientationSheafIso_hom_comp_orientationKSheafStalkIso_hom`
composed on the right with a morphism `ψ`. -/
-- Written out, not generated by `@[reassoc]`: an object at which two of the composites meet is
-- spelled differently on the two sides of the junction, and the spellings agree only by
-- unfolding, so the generated form keeps a nested composite `(_ ≫ _) ≫ _`.
theorem stalkFunctor_map_pullbackOrientationSheafIso_hom_comp_orientationKSheafStalkIso_hom_assoc
    (x : letI := h.chartedSpace; I'.interior C)
    {Z : ModuleCat.{w} k}
    (ψ : TauCeti.localHomology (ModuleCat.of k k) ({h.interiorInclusion x} : Set (I.interior T))
      (Module.finrank ℝ E) ⟶ Z) :
    letI := h.chartedSpace
    haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (x : C)).map
          (h.pullbackOrientationSheafIso k).hom.hom ≫
        TopCat.Presheaf.stalkPushforward (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal (I'.interior C)))
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom h.interiorInclusion)).obj
            ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
              (TauCeti.orientationKSheaf (ModuleCat.of k k) (I.interior T) E))).presheaf x ≫
        (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom h.interiorInclusion) _ x).inv ≫
        (orientationKSheafStalkIso k (I.interior T) (h.interiorInclusion x)).hom ≫ ψ =
      (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.subtypeVal C)) (orientationSheaf k T I) (x : C)).inv ≫
        (orientationSheafInteriorStalkIso k T I (h.interiorInclusion x)).hom ≫ ψ :=
  (whisker_eq _ (whisker_eq _ (Category.assoc _ _ _))).symm.trans
    (((reassoc_of%
      h.stalkFunctor_map_pullbackOrientationSheafIso_hom_comp_orientationKSheafStalkIso_hom
      k x) ψ).trans (Category.assoc _ _ _))

end SymplecticGeometry.IsNormalCoordinate

end
