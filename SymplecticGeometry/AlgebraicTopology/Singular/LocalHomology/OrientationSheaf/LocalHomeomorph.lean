/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Basic
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Pullback
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalHomeomorph

/-!
# Pulling orientation sheaves back along a map that is an open embedding on an open set

Let `M` and `N` be Hausdorff spaces charted on a finite-dimensional real normed space `E`,
manifolds without boundary, and write `O_M`, `O_N` for the sheaves of their orientation K-sheaves
`TauCeti.orientationKSheaf`. Let `f : M → N` be continuous and let `U ⊆ M` be an open set on which
`f` is an open embedding. Then `SymplecticGeometry.orientationSheafPullbackRestrictIso`
identifies the restriction to `U` of the sheaf pullback `f^* O_N` with the restriction of `O_M`
to `U`. It is the composite of

* `TopologicalSpace.Opens.pullbackCompSheafRestrictIso`: the restriction to `U` of `f^* O_N` is
  the pullback of `O_N` along `g : U → M → N`, written as Tau Ceti's map
  `TopCat.ofHom (f.comp (ContinuousMap.subtypeVal U))` so that excision applies to it as it is;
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
`SymplecticGeometry.pullbackPushforwardUnit_app_comp_orientationKSheafPullbackIso_kRestrict`
reads the first three steps on a compact set, and together they give
`SymplecticGeometry.orientationSheafPullbackRestrictIso_hom_app_kRestrict_singleton`, the whole
isomorphism on a point.

When `f` is a local homeomorphism, `SymplecticGeometry.orientationSheafPullbackRestrictIso_stalk`
computes the map on stalks: read through `TopCat.Sheaf.stalkPullbackIso`,
`TopologicalSpace.Opens.sheafRestrictStalkIso` and `TopCat.KSheaf.stalkIso`, it is the inverse of
Tau Ceti's local homology isomorphism `TauCeti.localHomologyIsoOfIsLocalHomeomorph` at `x`, which
does not depend on `U` (`TauCeti.localHomologyIsoOfIsLocalHomeomorph_eq_symm_trans`). So these
isomorphisms, over the open sets on which `f` is an open embedding, agree on stalks.

## Main definitions

* `SymplecticGeometry.orientationSheafPullbackRestrictIso`: on an open set `U` on which `f` is an
  open embedding, the restriction of `f^* O_N` to `U` is the restriction of `O_M` to `U`.

## Main results

* `SymplecticGeometry.orientationSheafRestrictIso_inv_app_kRestrict_singleton`: the inverse of
  `orientationSheafRestrictIso` on a point, through excision.
* `SymplecticGeometry.orientationSheafPullbackRestrictIso_hom_app_kRestrict_singleton`:
  `orientationSheafPullbackRestrictIso` on a point, through excision.
* `SymplecticGeometry.orientationSheafPullbackRestrictIso_stalk`: for a local homeomorphism, the
  map on stalks is the inverse of the local homology isomorphism of `f`.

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
theorem pullbackPushforwardUnit_app_comp_orientationKSheafPullbackIso_kRestrict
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

/-- `orientationSheafPullbackRestrictIso` read on a point `x` of `U`. Let `s` be a section of the
sheaf of the orientation K-sheaf of `N` over an open `V ∋ f x`. Take its image in the sheaf
pullback along `f`, restrict it to the image in `M` of the preimage of `V` in `U`, and carry it
by the isomorphism: its component on `{x}`, in `Hₙ(M, M ∖ {x})`, `n = dim E`, is the component of
`s` on `{f x}`, in `Hₙ(N, N ∖ {f x})`, carried to `Hₙ(U, U ∖ {x})` by the inverse of the excision
isomorphism of `U → N` and then to `Hₙ(M, M ∖ {x})` by that of `U → M`. -/
theorem orientationSheafPullbackRestrictIso_hom_app_kRestrict_singleton (f : C(M, N))
    (U : Opens (TopCat.of M)) (hU : IsOpenEmbedding (f ∘ (Subtype.val : U → M)))
    (V : Opens (TopCat.of N)) (x : U) (hx : f x ∈ V) :
    haveI := ChartedSpace.locallyCompactSpace E M
    haveI := ChartedSpace.locallyCompactSpace E N
    (TopCat.Sheaf.pullbackPushforwardUnit (TopCat.ofHom f)
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of N)).inverse.obj
          (TauCeti.orientationKSheaf (ModuleCat.of k k) N E))).app (Opposite.op V) ≫
      ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom f)).obj
          ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of N)).inverse.obj
            (TauCeti.orientationKSheaf (ModuleCat.of k k) N E))).presheaf.map
        (homOfLE (by rintro _ ⟨_, hy, rfl⟩; exact hy) :
          U.isOpenEmbedding.isOpenMap.functor.obj
            ((Opens.map (TopCat.ofHom (f.comp (ContinuousMap.subtypeVal (U : Set M))))).obj V) ⟶
          (Opens.map (TopCat.ofHom f)).obj V).op ≫
      (orientationSheafPullbackRestrictIso k f U hU (E := E)).hom.hom.app
        (Opposite.op
          ((Opens.map (TopCat.ofHom (f.comp (ContinuousMap.subtypeVal (U : Set M))))).obj V)) ≫
      CategoryStruct.comp
        (Z := (TauCeti.localHomologyKPresheaf (ModuleCat.of k k) M (finrank ℝ E)).obj
          (Opposite.op ({(x : M)} : Compacts (TopCat.of M))))
        ((TauCeti.orientationKSheaf (ModuleCat.of k k) M E).obj.kRestrict
          (U.isOpenEmbedding_ofHom_val.isOpenMap.functor.obj
            ((Opens.map (TopCat.ofHom (f.comp (ContinuousMap.subtypeVal (U : Set M))))).obj V))
          {(x : M)} (Set.singleton_subset_iff.2 ⟨x, hx, rfl⟩))
        (eqToHom (congrArg (fun P ↦ P.obj (Opposite.op ({(x : M)} : Compacts (TopCat.of M))))
          (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) M E))) =
      CategoryStruct.comp
        (Z := (TauCeti.localHomologyKPresheaf (ModuleCat.of k k) N (finrank ℝ E)).obj
          (Opposite.op ({f x} : Compacts (TopCat.of N))))
        ((TauCeti.orientationKSheaf (ModuleCat.of k k) N E).obj.kRestrict V {f x}
          (Set.singleton_subset_iff.2 hx))
        (eqToHom (congrArg (fun P ↦ P.obj (Opposite.op ({f x} : Compacts (TopCat.of N))))
          (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) N E))) ≫
        (TauCeti.localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k) hU x (finrank ℝ E)).inv ≫
        (TauCeti.localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
          U.isOpenEmbedding' x (finrank ℝ E)).hom := by
  have := ChartedSpace.locallyCompactSpace E M
  have := ChartedSpace.locallyCompactSpace E N
  simp only [orientationSheafPullbackRestrictIso_def, Iso.trans_hom, Iso.app_hom,
    Functor.mapIso_hom, Iso.symm_hom, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
  erw [Category.assoc, Category.assoc, Category.assoc,
    orientationSheafRestrictIso_inv_app_kRestrict_singleton k U
      ((Opens.map (TopCat.ofHom (f.comp (ContinuousMap.subtypeVal (U : Set M))))).obj V) x hx]
  have hu := Opens.pullbackPushforwardUnit_app_comp_pullbackCompSheafRestrictIso_hom_app
      (C := ModuleCat.{w} k) (f := TopCat.ofHom f) (U := U)
      (g := TopCat.ofHom (f.comp (ContinuousMap.subtypeVal (U : Set M)))) rfl
      ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of N)).inverse.obj
        (TauCeti.orientationKSheaf (ModuleCat.of k k) N E)) V
  rw [← TopCat.Sheaf.pullbackPushforwardUnit_def, ← TopCat.Sheaf.pullbackPushforwardUnit_def]
    at hu
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (eq_whisker ((Category.assoc _ _ _).trans hu) _).trans ?_
  have h2 := pullbackPushforwardUnit_app_comp_orientationKSheafPullbackIso_kRestrict
    k f U hU V {x} (Set.singleton_subset_iff.2 hx) (E := E)
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc] at h2
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine eq_whisker ?_ _
  refine (Iso.eq_comp_inv _).2 ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  have key : ∀ (K : Compacts (TopCat.of N)) (hK : (K : Set N) = {f x}) (hKV : (K : Set N) ⊆ V),
      CategoryStruct.comp
          (Z := (TauCeti.localHomologyKPresheaf (ModuleCat.of k k) N (finrank ℝ E)).obj
            (Opposite.op K))
          ((TauCeti.orientationKSheaf (ModuleCat.of k k) N E).obj.kRestrict V K hKV)
          (eqToHom (congrArg (fun P ↦ P.obj (Opposite.op K))
            (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) N E))) ≫
        eqToHom (congrArg (TauCeti.localHomology (ModuleCat.of k k) · (finrank ℝ E)) hK) =
      (TauCeti.orientationKSheaf (ModuleCat.of k k) N E).obj.kRestrict V {f x}
          (Set.singleton_subset_iff.2 hx) ≫
        eqToHom (congrArg (fun P ↦ P.obj (Opposite.op ({f x} : Compacts (TopCat.of N))))
          (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) N E)) := by
    intro K hK hKV
    obtain rfl : K = {f x} := Compacts.ext (by simpa using hK)
    exact (Category.assoc _ _ _).trans (whisker_eq _ (eqToHom_trans _ _))
  erw [TauCeti.localHomologyIsoOfIsOpenEmbedding_hom,
    ← TauCeti.localHomologyMap_comp_eqToHom (ModuleCat.of k k)
      (f := f.comp (ContinuousMap.subtypeVal (U : Set M))) (S := {x})
      (hU.injective.preimage_image _).subset
      (Set.image_singleton (f := f.comp (ContinuousMap.subtypeVal (U : Set M))) (a := x))]
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans
    (key (Compacts.map _ (f.comp (ContinuousMap.subtypeVal (U : Set M))).continuous {x})
      (by simp; rfl) (by
        rw [Compacts.coe_map]; exact Set.image_subset_iff.2 (Set.singleton_subset_iff.2 hx))))
  refine Eq.trans ?_ (eq_whisker h2 _)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine whisker_eq _ ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine whisker_eq _ ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine whisker_eq _ ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine whisker_eq _ ?_
  exact (Category.assoc _ _ _).symm

/-- The map on stalks of `orientationSheafPullbackRestrictIso`, for a local homeomorphism `f`. At a
point `x` of `U`, read the stalk of `f^* O_N` at `x` as the stalk of `O_N` at `f x`
(`TopCat.Sheaf.stalkPullbackIso`), the stalks of the restrictions to `U` as the stalks on `M`
(`TopologicalSpace.Opens.sheafRestrictStalkIso`), and the stalks of the sheaves of orientation
K-sheaves as their values on points (`TopCat.KSheaf.stalkIso`): the map
`Hₙ(N, N ∖ {f x}) → Hₙ(M, M ∖ {x})`, `n = dim E`, that it gives is the inverse of the local
homology isomorphism `TauCeti.localHomologyIsoOfIsLocalHomeomorph` of `f` at `x`. It does not
depend on `U`. -/
theorem orientationSheafPullbackRestrictIso_stalk (f : C(M, N)) (hf : IsLocalHomeomorph f)
    (U : Opens (TopCat.of M)) (hU : IsOpenEmbedding (f ∘ (Subtype.val : U → M))) (x : U) :
    haveI := ChartedSpace.locallyCompactSpace E M
    haveI := ChartedSpace.locallyCompactSpace E N
    (TopCat.Sheaf.stalkPullbackIso (TopCat.ofHom f)
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of N)).inverse.obj
          (TauCeti.orientationKSheaf (ModuleCat.of k k) N E)) x).inv ≫
      (U.sheafRestrictStalkIso _ x).inv ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of U) x).map
        (orientationSheafPullbackRestrictIso k f U hU (E := E)).hom.hom ≫
      (U.sheafRestrictStalkIso _ x).hom ≫
      CategoryStruct.comp
        (Z := (TauCeti.localHomologyKPresheaf (ModuleCat.of k k) M (finrank ℝ E)).obj
          (Opposite.op ({(x : M)} : Compacts (TopCat.of M))))
        (TopCat.KSheaf.stalkIso (TauCeti.orientationKSheaf (ModuleCat.of k k) M E) x).hom
        (eqToHom (congrArg (fun P ↦ P.obj (Opposite.op ({(x : M)} : Compacts (TopCat.of M))))
          (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) M E))) ≫
      (TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k) hf x (finrank ℝ E)).hom =
      CategoryStruct.comp
        (Z := (TauCeti.localHomologyKPresheaf (ModuleCat.of k k) N (finrank ℝ E)).obj
          (Opposite.op ({f x} : Compacts (TopCat.of N))))
        (TopCat.KSheaf.stalkIso (TauCeti.orientationKSheaf (ModuleCat.of k k) N E) (f x)).hom
        (eqToHom (congrArg (fun P ↦ P.obj (Opposite.op ({f x} : Compacts (TopCat.of N))))
          (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) N E))) := by
  have := ChartedSpace.locallyCompactSpace E M
  have := ChartedSpace.locallyCompactSpace E N
  refine TopCat.Presheaf.stalk_hom_ext _ fun V hV ↦ ?_
  have hxW :
      x ∈ (Opens.map (TopCat.ofHom (f.comp (ContinuousMap.subtypeVal (U : Set M))))).obj V :=
    hV
  erw [TopCat.KSheaf.germ_stalkIso_hom_assoc, TopCat.Sheaf.germ_stalkPullbackIso_inv_assoc,
    ← TopCat.Presheaf.germ_res_assoc _
      (homOfLE (by rintro _ ⟨_, hy, rfl⟩; exact hy) :
        U.isOpenEmbedding.isOpenMap.functor.obj
          ((Opens.map (TopCat.ofHom (f.comp (ContinuousMap.subtypeVal (U : Set M))))).obj V) ⟶
        (Opens.map (TopCat.ofHom f)).obj V) (x : M) ⟨x, hxW, rfl⟩,
    Opens.germ_sheafRestrictStalkIso_inv_assoc, TopCat.Presheaf.stalkFunctor_map_germ_assoc,
    Opens.germ_sheafRestrictStalkIso_hom_assoc]
  have h3 := eq_whisker (orientationSheafPullbackRestrictIso_hom_app_kRestrict_singleton k f U hU
    V x hV (E := E)) (TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k) hf x
      (finrank ℝ E)).hom
  refine Eq.trans ?_ (h3.trans ?_)
  · refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine whisker_eq _ ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine whisker_eq _ ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine whisker_eq _ ?_
    refine (Category.assoc _ _ _).symm.trans (eq_whisker ?_ _)
    exact (Category.assoc _ _ _).symm.trans (eq_whisker (TopCat.KSheaf.germ_stalkIso_hom _ _ _ _) _)
  rw [TauCeti.localHomologyIsoOfIsLocalHomeomorph_eq_symm_trans (ModuleCat.of k k) hf U.isOpen hU
    x.property]
  simp only [Iso.trans_hom, Iso.symm_hom]
  refine (Category.assoc _ _ _).trans ((whisker_eq _ ?_).trans (Category.comp_id _))
  exact (Category.assoc _ _ _).trans ((whisker_eq _ (Iso.hom_inv_id_assoc _ _)).trans
    (Iso.inv_hom_id _))


end SymplecticGeometry

end
