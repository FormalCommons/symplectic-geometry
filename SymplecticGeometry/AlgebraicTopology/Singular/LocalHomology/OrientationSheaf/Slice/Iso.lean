/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.BaseChange

/-!
# The slice isomorphism of orientation sheaves

Let `T` be a Hausdorff space charted with corners `I` on a finite-dimensional real normed space
`E`, and let `ν : T → F` be a normal coordinate of a slice `C ⊆ T`
(`SymplecticGeometry.IsNormalCoordinate`), with `F` finite-dimensional and `C` charted by
`SymplecticGeometry.IsNormalCoordinate.chartedSpace` on a model with corners `I'` on a
finite-dimensional `E'`. Write `i : C → T` for the inclusion, `L = k ⊗ o_F` with `o_F` the
integral orientation line of `F`, and `Hom_k(L, -)` for the twist
`sheafCompose _ (ihom (ModuleCat.of k L))`.

This file builds the isomorphism of sheaves of `k`-modules on `C`

`Hom_k(L, i^* (orientationSheaf k T I)) ≅ orientationSheaf k C I'`

(`SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso`), as the composite of four
steps (`SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso_def`). Write `T°` and
`C°` for the manifold interiors, `j' : C° → C` and `i° : C° → T°` for the inclusions, and `G`,
`G_C` for the sheaves of the orientation K-sheaves of `T°` and `C°`, so that
`orientationSheaf k C I'` is `j'_* G_C` (`SymplecticGeometry.orientationSheaf_def`).

* `Hom_k(L, -)` applied to the base change isomorphism
  `i^* (orientationSheaf k T I) ≅ j'_* i°^* G`
  (`SymplecticGeometry.IsNormalCoordinate.pullbackOrientationSheafIso`); this is where the
  boundary points of `C` are handled;
* moving the twist past the pushforward along `j'`
  (`CategoryTheory.Functor.sheafPushforwardContinuousCompSheafComposeIso`);
* `j'_*` applied to the isomorphism `Hom_k(L, i°^* G) ≅ G_C` on `C°` glued from the normal slice
  charts (`SymplecticGeometry.IsNormalCoordinate.twistedSliceIso`);
* the identification of `j'_* G_C` with `orientationSheaf k C I'`.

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
  {ν : T → F} {C : Set T} (h : IsNormalCoordinate I I' ν C)
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [T2Space T]

namespace IsNormalCoordinate

variable (k : Type w) [CommRing k]

/-- **The slice isomorphism of orientation sheaves.** Let `ν : T → F` be a normal coordinate of a
slice `C ⊆ T`, with `C` charted by `IsNormalCoordinate.chartedSpace`, and let `L = k ⊗ o_F`.
Then the pullback of `orientationSheaf k T I` along the inclusion `C → T`, twisted by
`Hom_k(L, -)`, is isomorphic to `orientationSheaf k C I'`, as sheaves of `k`-modules on `C`.

It is `IsNormalCoordinate.twistedSliceIso` on the interior `C°`, pushed forward to `C` and
composed with `IsNormalCoordinate.pullbackOrientationSheafIso`
(`IsNormalCoordinate.sliceOrientationSheafIso_def`). -/
def sliceOrientationSheafIso :
    letI := h.chartedSpace
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).obj
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
          (orientationSheaf k T I)) ≅
      orientationSheaf k C I' :=
  letI := h.chartedSpace
  haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
  haveI := ChartedSpace.locallyCompactSpace E' (I'.interior C)
  (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).mapIso
      (h.pullbackOrientationSheafIso k) ≪≫
    (Functor.sheafPushforwardContinuousCompSheafComposeIso
      (Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal (I'.interior C))))
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))) _ _).app _ ≪≫
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
      (TopCat.ofHom (ContinuousMap.subtypeVal (I'.interior C)))).mapIso (h.twistedSliceIso k) ≪≫
    eqToIso (orientationSheaf_def k C I').symm

theorem sliceOrientationSheafIso_def :
    letI := h.chartedSpace
    haveI := ChartedSpace.locallyCompactSpace E (I.interior T)
    haveI := ChartedSpace.locallyCompactSpace E' (I'.interior C)
    h.sliceOrientationSheafIso k =
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).mapIso
          (h.pullbackOrientationSheafIso k) ≪≫
        (Functor.sheafPushforwardContinuousCompSheafComposeIso
          (Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal (I'.interior C))))
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))) _ _).app _ ≪≫
        (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal (I'.interior C)))).mapIso (h.twistedSliceIso k) ≪≫
        eqToIso (orientationSheaf_def k C I').symm :=
  (rfl)

/-- **The stalks of the slice isomorphism at interior points.** Let `y` be a point of `C` in the
manifold interior of `C`. Read a germ `s` at `y` of `Hom_k(L, i^* (orientationSheaf k T I))` as
a linear map `L → (orientationSheaf k T I)_y`, through `TopCat.Presheaf.stalkCompIso` and the
inverse of `TopCat.Sheaf.stalkPullbackIso` along `i`. Then the image of `s` under the stalk map
of `IsNormalCoordinate.sliceOrientationSheafIso` at `y` is the element of
`(orientationSheaf k C I')_y` that `Module.Invertible.linearMapEquivOfEquivTensor` attaches to that
linear map through the normal factor of the slice on stalks,
`IsNormalCoordinate.orientationSheafStalkEquiv` at `y`. -/
theorem stalkFunctor_map_sliceOrientationSheafIso_hom
    (y : @ModelWithCorners.interior _ _ _ _ _ _ _ I' C _ h.chartedSpace)
    (s : letI := h.chartedSpace
      ↑(TopCat.Presheaf.stalk (X := TopCat.of C)
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).obj
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj (orientationSheaf k T I))).obj
        (y : C))) :
    letI := h.chartedSpace
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C) (y : C)).map
        (h.sliceOrientationSheafIso k).hom.hom s =
      Module.Invertible.linearMapEquivOfEquivTensor
        (h.orientationSheafStalkEquiv k (y : C) ((h.mem_interior_iff _).1 y.property)
          y.property)
        (((TopCat.Presheaf.stalkCompIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))
            (X := TopCat.of C) (y : C)
            ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
              (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
                (orientationSheaf k T I)).presheaf).hom s ≫
          (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C)) (orientationSheaf k T I) (y : C)).inv).hom) := by
  let := h.chartedSpace
  have := ChartedSpace.locallyCompactSpace E (I.interior T)
  have := ChartedSpace.locallyCompactSpace E' (I'.interior C)
  have hyT : (y : T) ∈ I.interior T := (h.mem_interior_iff _).1 y.property
  -- the side of `T`: the base change isomorphism on stalks, read in the stalks of
  -- `orientationSheaf k T I`
  have hT : ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C) (y : C)).map
          (h.pullbackOrientationSheafIso k).hom.hom ≫
        TopCat.Presheaf.stalkPushforward (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal (I'.interior C)))
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom h.interiorInclusion)).obj
            ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
              (orientationKSheaf (ModuleCat.of k k) (I.interior T) E))).presheaf y ≫
        (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom h.interiorInclusion) _ y).inv) ≫
        (orientationKSheafStalkIso k (I.interior T) (h.interiorInclusion y)).hom =
      (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.subtypeVal C)) (orientationSheaf k T I) (y : C)).inv ≫
        (orientationSheafInteriorStalkIso k T I (h.interiorInclusion y)).hom := by
    have key : ∀ (G' : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of T)) (p : orientationSheaf k T I = G'),
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C) (y : C)).map
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).map
            (eqToHom p)).hom ≫
          (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (ContinuousMap.subtypeVal C)) G' (y : C)).inv =
        (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (ContinuousMap.subtypeVal C))
          (orientationSheaf k T I) (y : C)).inv ≫
          eqToHom (congrArg (fun G ↦ G.presheaf.stalk (y : T)) p) := by
      rintro _ rfl
      simp
      exact (Category.comp_id _).symm
    rw [h.stalkFunctor_map_pullbackOrientationSheafIso_hom (k := k) y, orientationSheafInteriorStalkIso_def]
    simp only [Iso.trans_hom, eqToIso.hom, Category.assoc]
    have e := key _ (orientationSheaf_def k T I) =≫
      (TopCat.Presheaf.stalkPushforward (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.subtypeVal (I.interior T)))
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior T))).inverse.obj
          (orientationKSheaf (ModuleCat.of k k) (I.interior T) E)).presheaf
        (h.interiorInclusion y) ≫
        (orientationKSheafStalkIso k (I.interior T) (h.interiorInclusion y)).hom)
    erw [Iso.trans_hom, TopCat.Presheaf.stalkPushforwardIso_hom, Category.assoc]
    exact e.trans (Category.assoc _ _ _)
  sorry



end IsNormalCoordinate

end SymplecticGeometry

end
