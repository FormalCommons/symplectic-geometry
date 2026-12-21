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

When `f` is moreover a local homeomorphism,
`SymplecticGeometry.orientationSheafPullbackRestrictIso_stalk` computes its map on the stalks at
a point `x` of `U`. Read the stalk of the restriction of `f^* O_N` at `x` as the stalk of `O_N` at
`f x` (`TopologicalSpace.Opens.sheafRestrictStalkIso`, `TopCat.Sheaf.stalkPullbackIso`), hence as
`Hₙ(N, N ∖ {f x})`, `n = dim E` (`TopCat.KSheaf.stalkIso`), and the stalk of the restriction of
`O_M` as `Hₙ(M, M ∖ {x})` in the same way. Then the map on stalks, followed by Tau Ceti's
isomorphism `TauCeti.localHomologyIsoOfIsLocalHomeomorph` of `f` at `x`, is that reading of the
stalk of `f^* O_N`: the map on stalks is the inverse of the local homology isomorphism of `f`. This
form does not mention `U`, so that the isomorphisms for the open sets of a cover agree on stalks.

## Main definitions

* `SymplecticGeometry.orientationSheafPullbackRestrictIso`: on an open set `U` on which `f` is an
  open embedding, the restriction of `f^* O_N` to `U` is the restriction of `O_M` to `U`.

## Main results

* `SymplecticGeometry.orientationSheafPullbackRestrictIso_stalk`: for a local homeomorphism `f`,
  its map on the stalks at `x` is the inverse of the local homology isomorphism of `f` at `x`.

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
  (U.pullbackCompSheafRestrictIso _ (TopCat.ofHom f)).app _ ≪≫
    (TopCat.Sheaf.sheafEquivKSheafInversePullbackIso (f := U.inclusion' ≫ TopCat.ofHom f)
      hU.injective).app _ ≪≫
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
      (U.pullbackCompSheafRestrictIso _ (TopCat.ofHom f)).app _ ≪≫
        (TopCat.Sheaf.sheafEquivKSheafInversePullbackIso (f := U.inclusion' ≫ TopCat.ofHom f)
          hU.injective).app _ ≪≫
        (TopCat.sheafEquivKSheaf _ _).inverse.mapIso
          (TauCeti.orientationKSheafPullbackIso (M := U) (N := N) (ModuleCat.of k k) E
            (j := f.comp (ContinuousMap.subtypeVal _)) hU) ≪≫
        (orientationSheafRestrictIso k U (E := E)).symm :=
  (rfl)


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
