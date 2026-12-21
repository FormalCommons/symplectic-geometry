/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Basic
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Pullback

/-!
# Pulling orientation sheaves back along a map that is an open embedding on an open set

Let `M` and `N` be Hausdorff spaces charted on a finite-dimensional real normed space `E`,
manifolds without boundary, and write `O_M`, `O_N` for the sheaves of their orientation K-sheaves
`TauCeti.orientationKSheaf`. Let `f : M → N` be continuous and let `U ⊆ M` be an open set on which
`f` is an open embedding. Then `SymplecticGeometry.orientationSheafPullbackRestrictIso`
identifies the restriction to `U` of the sheaf pullback `f^* O_N` with the restriction of `O_M`
to `U`. It is the composite of

* `TopologicalSpace.Opens.pullbackCompSheafRestrictIso`: the restriction to `U` of `f^* O_N` is
  the pullback of `O_N` along `g : U → M → N`;
* `TopCat.Sheaf.sheafEquivKSheafInversePullbackIso`: since `g` is injective, that pullback is the
  sheaf of the K-sheaf pullback `g^* (orientation K-sheaf of N)`;
* `TauCeti.orientationKSheafPullbackIso`: since `g` is an open embedding, excision identifies that
  K-sheaf with the orientation K-sheaf of `U`;
* the inverse of `SymplecticGeometry.orientationSheafRestrictIso`: the sheaf of the orientation
  K-sheaf of `U` is the restriction of `O_M` to `U`, again by excision.

`SymplecticGeometry.orientationSheafRestrictIso_inv_app_kRestrict_singleton` reads the inverse of
`orientationSheafRestrictIso` on a point `x` of `U`: the component on `{x}` of the image of a
section, in `Hₙ(M, M ∖ {x})`, `n = dim E`, is its component in `Hₙ(U, U ∖ {x})` carried by the
excision isomorphism `TauCeti.localHomologyIsoOfIsOpenEmbedding` of the inclusion `U → M`.

## Main definitions

* `SymplecticGeometry.orientationSheafPullbackRestrictIso`: on an open set `U` on which `f` is an
  open embedding, the restriction of `f^* O_N` to `U` is the restriction of `O_M` to `U`.

## Main results

* `SymplecticGeometry.orientationSheafRestrictIso_inv_app_kRestrict_singleton`: the inverse of
  `orientationSheafRestrictIso` on a point, through excision.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition A.6.2.
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace Topology Manifold Module

universe w

namespace SymplecticGeometry

variable (k : Type w) [Ring k] {M N : Type w} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N] {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M] [ChartedSpace E N]

/-- For Hausdorff spaces `M` and `N` charted on a finite-dimensional real normed space `E`, a
continuous map `f : M → N`, and an open `U ⊆ M` on which `f` is an open embedding, the restriction
to `U` of the sheaf pullback along `f` of the sheaf of the orientation K-sheaf of `N` is
isomorphic to the restriction to `U` of the sheaf of the orientation K-sheaf of `M`. It goes
through the pullback along `U → N`, the sheaf of the K-sheaf pullback, and excision twice
(`orientationSheafPullbackRestrictIso_def`). -/
def orientationSheafPullbackRestrictIso (f : C(M, N)) (U : Opens (TopCat.of M))
    (hU : IsOpenEmbedding (f ∘ (Subtype.val : U → M))) :
    haveI := ChartedSpace.locallyCompactSpace E M
    haveI := ChartedSpace.locallyCompactSpace E N
    U.sheafRestrict.obj ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom f)).obj
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of N)).inverse.obj
          (TauCeti.orientationKSheaf (ModuleCat.of k k) N E))) ≅
      U.sheafRestrict.obj ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of M)).inverse.obj
        (TauCeti.orientationKSheaf (ModuleCat.of k k) M E)) :=
  haveI := ChartedSpace.locallyCompactSpace E M
  haveI := ChartedSpace.locallyCompactSpace E N
  haveI := ChartedSpace.locallyCompactSpace E U
  haveI : LocallyCompactSpace ((Opens.toTopCat (TopCat.of M)).obj U) :=
    ChartedSpace.locallyCompactSpace E U
  (U.pullbackCompSheafRestrictIso _ (TopCat.ofHom f)
      (g := TopCat.ofHom (f.comp (ContinuousMap.subtypeVal _))) rfl).app _ ≪≫
    (TopCat.Sheaf.sheafEquivKSheafInversePullbackIso
      (f := TopCat.ofHom (f.comp (ContinuousMap.subtypeVal _))) hU.injective).app _ ≪≫
    (TopCat.sheafEquivKSheaf _ _).inverse.mapIso
      (TauCeti.orientationKSheafPullbackIso (M := U) (N := N) (ModuleCat.of k k) E
        (j := f.comp (ContinuousMap.subtypeVal _)) hU) ≪≫
    (orientationSheafRestrictIso k U (E := E)).symm

theorem orientationSheafPullbackRestrictIso_def (f : C(M, N)) (U : Opens (TopCat.of M))
    (hU : IsOpenEmbedding (f ∘ (Subtype.val : U → M))) :
    orientationSheafPullbackRestrictIso k f U hU (E := E) =
      haveI := ChartedSpace.locallyCompactSpace E M
      haveI := ChartedSpace.locallyCompactSpace E N
      haveI := ChartedSpace.locallyCompactSpace E U
      haveI : LocallyCompactSpace ((Opens.toTopCat (TopCat.of M)).obj U) :=
        ChartedSpace.locallyCompactSpace E U
      (U.pullbackCompSheafRestrictIso _ (TopCat.ofHom f)
          (g := TopCat.ofHom (f.comp (ContinuousMap.subtypeVal _))) rfl).app _ ≪≫
        (TopCat.Sheaf.sheafEquivKSheafInversePullbackIso
          (f := TopCat.ofHom (f.comp (ContinuousMap.subtypeVal _))) hU.injective).app _ ≪≫
        (TopCat.sheafEquivKSheaf _ _).inverse.mapIso
          (TauCeti.orientationKSheafPullbackIso (M := U) (N := N) (ModuleCat.of k k) E
            (j := f.comp (ContinuousMap.subtypeVal _)) hU) ≪≫
        (orientationSheafRestrictIso k U (E := E)).symm :=
  (rfl)

/-- The isomorphisms that `orientationSheafPullbackRestrictIso` composes on the side of `N`, read
on a compact `L ⊆ U`. Let `g : U → N` be `f` on `U`, and `s` a section of the sheaf of the
orientation K-sheaf of `N` over an open `V`. Take the image of `s` in the sheaf pullback along `g`
over `g⁻¹(V)`, carry it to the sheaf of the orientation K-sheaf of `U` by
`TopCat.Sheaf.sheafEquivKSheafInversePullbackIso` and excision, and read its component on a
compact `L ⊆ g⁻¹(V)` in `Hₙ(N, N ∖ g(L))`, `n = dim E`, through the map that `g` induces: this is
the component of `s` on `g(L)`. -/
theorem sheafEquivKSheafInversePullbackIso_hom_app_comp_orientationKSheafPullbackIso_kRestrict
    (f : C(M, N)) (U : Opens (TopCat.of M)) (hU : IsOpenEmbedding (f ∘ (Subtype.val : U → M)))
    (V : Opens (TopCat.of N)) (L : Compacts U)
    (hL : (L : Set U) ⊆
      (Opens.map (TopCat.ofHom (f.comp (ContinuousMap.subtypeVal (U : Set M))))).obj V) :
    haveI := ChartedSpace.locallyCompactSpace E N
    haveI := ChartedSpace.locallyCompactSpace E U
    (TopCat.Sheaf.pullbackPushforwardUnit
        (TopCat.ofHom (f.comp (ContinuousMap.subtypeVal (U : Set M))))
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of N)).inverse.obj
          (TauCeti.orientationKSheaf (ModuleCat.of k k) N E))).app (Opposite.op V) ≫
      ((TopCat.Sheaf.sheafEquivKSheafInversePullbackIso
          (f := TopCat.ofHom (f.comp (ContinuousMap.subtypeVal (U : Set M))))
          hU.injective).hom.app _ ≫
        (TopCat.sheafEquivKSheaf _ _).inverse.map
          (TauCeti.orientationKSheafPullbackIso (M := U) (N := N) (ModuleCat.of k k) E
            (j := f.comp (ContinuousMap.subtypeVal (U : Set M))) hU).hom).hom.app
        (Opposite.op
          ((Opens.map (TopCat.ofHom (f.comp (ContinuousMap.subtypeVal (U : Set M))))).obj V)) ≫
      (TauCeti.orientationKSheaf (ModuleCat.of k k) U E).obj.kRestrict _ L hL ≫
      CategoryStruct.comp
        (Y := (TauCeti.localHomologyKPresheaf (ModuleCat.of k k) U (finrank ℝ E)).obj
          (Opposite.op L))
        (eqToHom (congrArg (fun P ↦ P.obj (Opposite.op L))
          (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) U E)))
        (TauCeti.localHomologyMap (ModuleCat.of k k)
          (f.comp (ContinuousMap.subtypeVal (U : Set M)))
          (T := (f.comp (ContinuousMap.subtypeVal (U : Set M))) '' (L : Set U))
          (hU.injective.preimage_image _).subset (finrank ℝ E)) =
      CategoryStruct.comp
        (Z := (TauCeti.localHomologyKPresheaf (ModuleCat.of k k) N (finrank ℝ E)).obj
          (Opposite.op (L.map _ (f.comp (ContinuousMap.subtypeVal (U : Set M))).continuous)))
        ((TauCeti.orientationKSheaf (ModuleCat.of k k) N E).obj.kRestrict V
          (L.map _ (f.comp (ContinuousMap.subtypeVal (U : Set M))).continuous)
          (by rw [Compacts.coe_map]; exact Set.image_subset_iff.2 hL))
        (eqToHom (congrArg (fun P ↦ P.obj
          (Opposite.op (L.map _ (f.comp (ContinuousMap.subtypeVal (U : Set M))).continuous)))
          (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) N E))) := by
  have := ChartedSpace.locallyCompactSpace E N
  have := ChartedSpace.locallyCompactSpace E U
  -- the goal is well typed only up to unfolding the inverse of `sheafEquivKSheaf`, so the steps
  -- are chained by hand
  refine (TopCat.Sheaf.sheafEquivKSheafInversePullbackIso_hom_app_comp_map_app_kRestrict_assoc
    (X := TopCat.of U) (f := TopCat.ofHom (f.comp (ContinuousMap.subtypeVal (U : Set M))))
    hU.injective (TauCeti.orientationKSheaf (ModuleCat.of k k) N E)
    (TauCeti.orientationKSheafPullbackIso (M := U) (N := N) (ModuleCat.of k k) E
      (j := f.comp (ContinuousMap.subtypeVal (U : Set M))) hU).hom V L hL _).trans ?_
  refine (whisker_eq _ (TauCeti.orientationKSheafPullbackIso_hom_hom_app_comp_localHomologyMap
    (M := U) (N := N) (ModuleCat.of k k) E (j := f.comp (ContinuousMap.subtypeVal (U : Set M))) hU
    (Opposite.op L))).trans ?_
  -- both sides are `eqToHom`s between the same objects, up to `TopCat.KSheaf.pullback_obj_obj`
  rfl


/-- The inverse of `orientationSheafRestrictIso` read on `{x}`, for a point `x` of an open `V ⊆ U`.
The component on `{x}` of the image of a section of the sheaf of `U` under the inverse, read in
`Hₙ(M, M ∖ {x})`, `n = dim E`, is its component on `{x}` in `Hₙ(U, U ∖ {x})` carried to
`Hₙ(M, M ∖ {x})` by the excision isomorphism of the inclusion `U → M`. -/
theorem orientationSheafRestrictIso_inv_app_kRestrict_singleton (U : Opens (TopCat.of M))
    (V : Opens U) (x : U) (hx : x ∈ V) :
    haveI := ChartedSpace.locallyCompactSpace E M
    haveI := ChartedSpace.locallyCompactSpace E U
    (orientationSheafRestrictIso k U (E := E)).inv.hom.app (Opposite.op V) ≫
        CategoryStruct.comp
          (Z := (TauCeti.localHomologyKPresheaf (ModuleCat.of k k) M (finrank ℝ E)).obj
            (Opposite.op ({(x : M)} : Compacts (TopCat.of M))))
          ((TauCeti.orientationKSheaf (ModuleCat.of k k) M E).obj.kRestrict
            (U.isOpenEmbedding_ofHom_val.isOpenMap.functor.obj V) {(x : M)}
            (Set.singleton_subset_iff.2 ((IsOpenMap.apply_mem_functor_obj_iff
            U.isOpenEmbedding_ofHom_val.isOpenMap U.isOpenEmbedding_ofHom_val.injective).2 hx)))
          (eqToHom (congrArg (fun P ↦ P.obj (Opposite.op ({(x : M)} : Compacts (TopCat.of M))))
            (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) M E))) =
      (TauCeti.orientationKSheaf (ModuleCat.of k k) U E).obj.kRestrict V {x}
          (Set.singleton_subset_iff.2 hx) ≫
        CategoryStruct.comp
          (Y := (TauCeti.localHomologyKPresheaf (ModuleCat.of k k) U (finrank ℝ E)).obj
            (Opposite.op ({x} : Compacts U)))
          (eqToHom (congrArg (fun P ↦ P.obj (Opposite.op ({x} : Compacts U)))
            (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) U E)))
          (TauCeti.localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
            U.isOpenEmbedding' x (finrank ℝ E)).hom := by
  have := ChartedSpace.locallyCompactSpace E M
  have := ChartedSpace.locallyCompactSpace E U
  have h := orientationSheafRestrictIso_hom_app_kRestrict k U (E := E) V {x}
    (Set.singleton_subset_iff.2 hx)
  have key : ∀ (K : Compacts (TopCat.of M)) (hK : K = {(x : M)})
      (hKV : (K : Set M) ⊆ U.isOpenEmbedding_ofHom_val.isOpenMap.functor.obj V),
      CategoryStruct.comp
          (Z := (TauCeti.localHomologyKPresheaf (ModuleCat.of k k) M (finrank ℝ E)).obj
            (Opposite.op K))
          ((TauCeti.orientationKSheaf (ModuleCat.of k k) M E).obj.kRestrict _ K hKV)
          (eqToHom (congrArg (fun P ↦ P.obj (Opposite.op K))
            (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) M E))) ≫
        eqToHom (congrArg (fun K ↦
          (TauCeti.localHomologyKPresheaf (ModuleCat.of k k) M (finrank ℝ E)).obj
            (Opposite.op K)) hK) =
      (TauCeti.orientationKSheaf (ModuleCat.of k k) M E).obj.kRestrict
          (U.isOpenEmbedding_ofHom_val.isOpenMap.functor.obj V) {(x : M)}
          (Set.singleton_subset_iff.2 ((IsOpenMap.apply_mem_functor_obj_iff
            U.isOpenEmbedding_ofHom_val.isOpenMap U.isOpenEmbedding_ofHom_val.injective).2 hx)) ≫
        eqToHom (congrArg (fun P ↦ P.obj (Opposite.op ({(x : M)} : Compacts (TopCat.of M))))
          (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) M E)) := by
    rintro K rfl hKV
    simp
  refine (cancel_epi ((orientationSheafRestrictIso k U (E := E)).hom.hom.app (Opposite.op V))).1 ?_
  rw [← Category.assoc, ← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom,
    Iso.hom_inv_id]
  erw [Category.id_comp]
  erw [← key _ (Compacts.map_singleton continuous_subtypeVal x)
    (Set.image_mono (Set.singleton_subset_iff.2 hx)), Category.assoc]
  rw [← Category.assoc]
  refine Eq.trans (h.symm =≫ eqToHom _) ?_
  rw [TauCeti.localHomologyIsoOfIsOpenEmbedding_hom]
  erw [Category.assoc, Category.assoc, Category.assoc, TauCeti.localHomologyMap_comp_eqToHom]
  · rfl
  · exact Set.image_singleton


end SymplecticGeometry

end
