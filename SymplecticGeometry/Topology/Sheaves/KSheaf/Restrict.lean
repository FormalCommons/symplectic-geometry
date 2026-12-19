/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import SymplecticGeometry.Topology.Category.TopCat.Opens
public import TauCeti.Topology.Category.TopCat.Opens
public import TauCeti.Topology.Sets.Opens
public import TauCeti.Topology.Sheaves.KSheaf.Equivalence
public import TauCeti.Topology.Sheaves.KSheaf.Pullback

/-!
# Restricting the sheaf of a K-sheaf to an open subset

Let `f : Y ⟶ X` be an open embedding. For an open `V ⊆ Y`, the compact subsets of `V` and the
compact subsets of `X` inside `f(V)` correspond, by images and preimages along `f`
(`Topology.IsOpenEmbedding.compactsInsideOrderIso`). So for a K-presheaf `F` on `X`, the sections
over `f(V)` of the presheaf `F.toPresheaf`, a limit of the values of `F` on the compact subsets of
`f(V)`, are the sections over `V` of the presheaf of the pullback `f^* F`, a limit of the values
`F(f(L))` on the compact subsets `L` of `V`: the two limits are taken over equivalent index
categories, and the diagrams agree under this equivalence
(`TopCat.KPresheaf.toPresheafPullbackIso`, from Mathlib's
`CategoryTheory.Limits.IsLimit.conePointsIsoOfEquivalence`). This is natural in `F`
(`TopCat.KPresheaf.pullbackToPresheafFunctorIso`) and holds with no separation hypothesis.

On a locally compact Hausdorff space, for the inclusion `j` of an open subset `U ⊆ X`, this says
that restricting sheaves to `U` and pulling back K-sheaves along `j` correspond under Tau Ceti's
equivalence of sheaves and K-sheaves `TopCat.sheafEquivKSheaf` (Pardon, Lemma A.1.8):
`TopCat.Sheaf.sheafEquivKSheafInverseSheafRestrictIso` identifies the restriction to `U` of the
sheaf of a K-sheaf `F` with the sheaf of `j^* F`, naturally in `F`.

The results are arranged as Tau Ceti arranges `TopCat.Presheaf.pushforwardToKPresheafFunctorIso`
and `TopCat.Sheaf.pushforwardSheafEquivKSheafFunctorIso`
(`TauCeti/Topology/Sheaves/KSheaf/Pushforward.lean`), which compare pushforward of sheaves with
pushforward of K-sheaves: an isomorphism of presheaves, natural in the K-presheaf, that then gives
the isomorphism of functors on sheaves. The comparison here is on the side of the inverse
equivalence.

## Main definitions

* `TopCat.KPresheaf.toPresheafPullbackIso`: for a K-presheaf `F` on `X` and an open embedding
  `f : Y ⟶ X`, the presheaf `F.toPresheaf` read on the images of the opens of `Y` is the presheaf
  of the pullback of `F` along `f`.
* `TopCat.KPresheaf.pullbackToPresheafFunctorIso`: the same, naturally in `F`.
* `TopCat.Sheaf.sheafEquivKSheafInverseSheafRestrictIso`: restricting to an open `U` the sheaf of
  a K-sheaf is, naturally, taking the sheaf of its pullback to `U`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.1, Lemma A.1.8, and Appendix A.3,
  Definition A.3.6.
-/

public section

universe w v u

open CategoryTheory Limits Opposite TopologicalSpace Topology

namespace TopCat

namespace KPresheaf

variable {C : Type u} [Category.{v} C] [HasLimitsOfSize.{w, w} C] {X Y : TopCat.{w}}
  {f : Y ⟶ X} (hf : IsOpenEmbedding f) (F : KPresheaf C X)

/-- The component on an open `V ⊆ Y` of `toPresheafPullbackIso`: the comparison of the two limits
over the compact subsets of `f(V)` and of `V`, reindexed along
`Topology.IsOpenEmbedding.compactsInsideOrderIso`, under which the two diagrams agree. -/
private noncomputable abbrev toPresheafPullbackIsoApp (V : Opens Y) :
    F.toPresheaf.obj (op (hf.isOpenMap.functor.obj V)) ≅
      ((pullback f).obj F).toPresheaf.obj (op V) :=
  (IsLimit.conePointsIsoOfEquivalence (((pullback f).obj F).isLimitKRestrictCone V)
    (F.isLimitKRestrictCone (hf.isOpenMap.functor.obj V))
    (hf.compactsInsideOrderIso V).equivalence.op
    (Iso.refl _)).symm

private lemma toPresheafPullbackIsoApp_hom_kRestrict (V : Opens Y) (L : Compacts Y)
    (hL : (L : Set Y) ⊆ V) :
    (toPresheafPullbackIsoApp hf F V).hom ≫ ((pullback f).obj F).kRestrict V L hL =
      F.kRestrict (hf.isOpenMap.functor.obj V) (L.map f f.hom.continuous) (Set.image_mono hL) :=
  (congrArg (· ≫ ((pullback f).obj F).kRestrict V L hL)
    (IsLimit.conePointsIsoOfEquivalence_inv (((pullback f).obj F).isLimitKRestrictCone V)
      (F.isLimitKRestrictCone (hf.isOpenMap.functor.obj V))
      (hf.compactsInsideOrderIso V).equivalence.op (Iso.refl _))).trans <|
      -- the leg of the reindexed cone at `L` is, by the definition of the order isomorphism,
      -- the component of `F.kRestrictCone` at `f(L)` followed by an identity
      ((((pullback f).obj F).isLimitKRestrictCone V).fac _ (op ⟨L, hL⟩)).trans
        (Category.comp_id _)

/-- **Restriction of the presheaf of a K-presheaf along an open embedding.** For a K-presheaf `F`
on `X` and an open embedding `f : Y ⟶ X`, the presheaf `F.toPresheaf` read on the images of the
opens of `Y` is the presheaf of the pullback `f^* F`: on an open `V ⊆ Y`, both are limits of the
values of `F` on the compact subsets of `X` inside `f(V)`, indexed through
`Topology.IsOpenEmbedding.compactsInsideOrderIso`. -/
noncomputable def toPresheafPullbackIso :
    hf.isOpenMap.functor.op ⋙ F.toPresheaf ≅ ((pullback f).obj F).toPresheaf :=
  NatIso.ofComponents (fun V ↦ toPresheafPullbackIsoApp hf F V.unop)
    fun _ ↦ ((pullback f).obj F).toPresheaf_hom_ext fun L hL ↦ by
      simp only [Functor.comp_map, Functor.op_map, toPresheaf_map, Quiver.Hom.unop_op,
        Category.assoc, toPresheaf_map_kRestrict, toPresheafPullbackIsoApp_hom_kRestrict]
      exact F.toPresheaf_map_kRestrict _ _ _

/-- `toPresheafPullbackIso` sends a section over `f(V)` to the section of the pullback whose
component on a compact `L ⊆ V` is its component on `f(L)`. -/
@[reassoc (attr := simp)]
theorem toPresheafPullbackIso_hom_app_kRestrict (V : Opens Y) (L : Compacts Y)
    (hL : (L : Set Y) ⊆ V) :
    (toPresheafPullbackIso hf F).hom.app (op V) ≫ ((pullback f).obj F).kRestrict V L hL =
      F.kRestrict (hf.isOpenMap.functor.obj V) (L.map f f.hom.continuous) (Set.image_mono hL) := by
  simp only [toPresheafPullbackIso, NatIso.ofComponents_hom_app]
  exact toPresheafPullbackIsoApp_hom_kRestrict hf F V L hL

/-- The inverse of `toPresheafPullbackIso` sends a section of the pullback over `V` to the section
over `f(V)` whose component on `f(L)`, for a compact `L ⊆ V`, is the component of the given
section on `L`. -/
@[reassoc]
theorem toPresheafPullbackIso_inv_app_kRestrict (V : Opens Y) (L : Compacts Y)
    (hL : (L : Set Y) ⊆ V) :
    (toPresheafPullbackIso hf F).inv.app (op V) ≫
        F.kRestrict (hf.isOpenMap.functor.obj V) (L.map f f.hom.continuous) (Set.image_mono hL) =
      ((pullback f).obj F).kRestrict V L hL := by
  rw [← toPresheafPullbackIso_hom_app_kRestrict hf F V L hL]
  exact Iso.inv_hom_id_app_assoc _ _ _

variable (C) in
/-- **Restriction along an open embedding commutes with taking presheaves of K-presheaves.** For
an open embedding `f : Y ⟶ X`, reading on the images of the opens of `Y` the presheaf of a
K-presheaf `F` on `X` is, naturally in `F`, taking the presheaf of the pullback `f^* F`. -/
noncomputable def pullbackToPresheafFunctorIso :
    toPresheafFunctor ⋙ (Functor.whiskeringLeft _ _ C).obj hf.isOpenMap.functor.op ≅
      pullback f ⋙ toPresheafFunctor :=
  NatIso.ofComponents (fun F ↦ toPresheafPullbackIso hf F) fun {F G} φ ↦
    NatTrans.ext <| funext fun ⟨V⟩ ↦
      ((pullback f).obj G).toPresheaf_hom_ext fun L hL ↦ by
        simp only [Functor.comp_map, Functor.whiskeringLeft_obj_map, toPresheafFunctor_map,
          NatTrans.comp_app, Functor.whiskerLeft_app, Functor.op_obj, toPresheafFunctorMap_app,
          Category.assoc, toPresheafPullbackIso_hom_app_kRestrict, pullback_map_app,
          toPresheafFunctorMap_app_kRestrict]
        exact (toPresheafFunctorMap_app_kRestrict _ _ _ _).trans
          (toPresheafPullbackIso_hom_app_kRestrict_assoc hf F V L hL _).symm

@[simp]
theorem pullbackToPresheafFunctorIso_hom_app :
    (pullbackToPresheafFunctorIso C hf).hom.app F = (toPresheafPullbackIso hf F).hom :=
  (rfl)

@[simp]
theorem pullbackToPresheafFunctorIso_inv_app :
    (pullbackToPresheafFunctorIso C hf).inv.app F = (toPresheafPullbackIso hf F).inv :=
  (rfl)

end KPresheaf

namespace Sheaf

variable {C : Type u} [Category.{v} C] [HasLimitsOfSize.{w, w} C] [HasColimitsOfSize.{w, w} C]
  {FC : C → C → Type*} {CC : C → Type w} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  [ConcreteCategory C FC] [(CategoryTheory.forget C).ReflectsIsomorphisms]
  [PreservesLimitsOfSize.{w, w} (CategoryTheory.forget C)]
  [PreservesFilteredColimitsOfSize.{w, w} (CategoryTheory.forget C)] {X : TopCat.{w}}
  [T2Space X] [LocallyCompactSpace X] (U : Opens X)

/-- **Restricting the sheaf of a K-sheaf to an open subset.** Let `X` be Hausdorff and locally
compact, and let `j` be the inclusion of an open `U ⊆ X`. Restricting to `U` the sheaf of a
K-sheaf `F` on `X` gives, naturally in `F`, the sheaf of the K-sheaf `j^* F` on `U`. -/
noncomputable def sheafEquivKSheafInverseSheafRestrictIso :
    (sheafEquivKSheaf C X).inverse ⋙ U.sheafRestrict ≅
      KSheaf.pullback (Opens.inclusion' U) Subtype.val_injective ⋙
        (sheafEquivKSheaf C (TopCat.of U)).inverse :=
  NatIso.ofComponents
    (fun F ↦ ObjectProperty.isoMk _ (KPresheaf.toPresheafPullbackIso U.isOpenEmbedding F.obj))
    fun φ ↦ ObjectProperty.hom_ext _
      ((KPresheaf.pullbackToPresheafFunctorIso C U.isOpenEmbedding).hom.naturality φ.hom)

@[simp]
theorem sheafEquivKSheafInverseSheafRestrictIso_hom_app_hom (F : KSheaf C X) :
    ((sheafEquivKSheafInverseSheafRestrictIso U).hom.app F).hom =
      (KPresheaf.toPresheafPullbackIso U.isOpenEmbedding F.obj).hom :=
  (rfl)

@[simp]
theorem sheafEquivKSheafInverseSheafRestrictIso_inv_app_hom (F : KSheaf C X) :
    ((sheafEquivKSheafInverseSheafRestrictIso U).inv.app F).hom =
      (KPresheaf.toPresheafPullbackIso U.isOpenEmbedding F.obj).inv :=
  (rfl)

variable {F : KSheaf C X} {G : KSheaf C (TopCat.of U)} (V : Opens U) (L : Compacts U)
  (hL : (L : Set U) ⊆ V)

/-- Let `φ : j^* F ⟶ G` be a morphism of K-sheaves on `U`, `j` the inclusion of `U`. Composing
the comparison `sheafEquivKSheafInverseSheafRestrictIso` with the morphism of sheaves that `φ`
gives sends a section over an open `V ⊆ U` to a section of the sheaf of `G` whose component on a
compact `L ⊆ V` is the component of the given section on `j(L)` followed by `φ` on `L`.

The source of the composite is a sheaf on `(Opens.toTopCat X).obj U` and its target one on
`TopCat.of U`, and the two spaces agree only up to unfolding. Once `simp` splits the composite
into its two factors, the result is well typed only up to that unfolding and no lemma about it
applies, so this lemma is not a `simp` lemma: rewrite with it before splitting. -/
theorem sheafEquivKSheafInverseSheafRestrictIso_hom_app_comp_map_app_kRestrict
    (φ : (KSheaf.pullback (Opens.inclusion' U) Subtype.val_injective).obj F ⟶ G) :
    ((sheafEquivKSheafInverseSheafRestrictIso U).hom.app F ≫
        (sheafEquivKSheaf C (TopCat.of U)).inverse.map φ).hom.app (op V) ≫
        G.obj.kRestrict V L hL =
      F.obj.kRestrict (U.isOpenEmbedding.isOpenMap.functor.obj V)
        (L.map _ continuous_subtypeVal) (Set.image_mono hL) ≫ φ.hom.app (op L) := by
  rw [ObjectProperty.FullSubcategory.comp_hom, sheafEquivKSheafInverseSheafRestrictIso_hom_app_hom]
  -- past this point the goal is well typed only up to unfolding the two forms of the subspace,
  -- which `rw` does not do, so the steps are chained by hand
  refine (congrArg (· ≫ G.obj.kRestrict V L hL) (NatTrans.comp_app _ _ (op V))).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (whisker_eq _ ((congrArg (fun ψ ↦ ψ.app (op V) ≫ G.obj.kRestrict V L hL)
    (sheafEquivKSheaf_inverse_map_hom C _ φ)).trans
    (KPresheaf.toPresheafFunctorMap_app_kRestrict φ.hom V L hL))).trans ?_
  exact KPresheaf.toPresheafPullbackIso_hom_app_kRestrict_assoc _ _ _ _ _ _

-- `reassoc` cannot reassociate the composite of morphisms of sheaves on the two forms of the
-- subspace, so the `_assoc` forms are stated by hand
theorem sheafEquivKSheafInverseSheafRestrictIso_hom_app_comp_map_app_kRestrict_assoc
    (φ : (KSheaf.pullback (Opens.inclusion' U) Subtype.val_injective).obj F ⟶ G) {Z : C}
    (h : G.obj.obj (op L) ⟶ Z) :
    ((sheafEquivKSheafInverseSheafRestrictIso U).hom.app F ≫
        (sheafEquivKSheaf C (TopCat.of U)).inverse.map φ).hom.app (op V) ≫
        G.obj.kRestrict V L hL ≫ h =
      F.obj.kRestrict (U.isOpenEmbedding.isOpenMap.functor.obj V)
        (L.map _ continuous_subtypeVal) (Set.image_mono hL) ≫ φ.hom.app (op L) ≫ h :=
  (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ h)
    (sheafEquivKSheafInverseSheafRestrictIso_hom_app_comp_map_app_kRestrict U V L hL φ)).trans
    (Category.assoc _ _ _)

/-- The form of `sheafEquivKSheafInverseSheafRestrictIso_hom_app_comp_map_app_kRestrict` for
an isomorphism `φ : j^* F ≅ G` of K-sheaves on `U`: the component on a compact `L ⊆ V` of the image
of a section over `V` under the isomorphism of sheaves `sheafEquivKSheafInverseSheafRestrictIso`
followed by the one that `φ` gives is the component of the section on `j(L)` followed by `φ` on
`L`. -/
theorem sheafEquivKSheafInverseSheafRestrictIso_app_trans_mapIso_app_kRestrict
    (φ : (KSheaf.pullback (Opens.inclusion' U) Subtype.val_injective).obj F ≅ G) :
    ((sheafEquivKSheafInverseSheafRestrictIso U).app F ≪≫
        (sheafEquivKSheaf C (TopCat.of U)).inverse.mapIso φ).hom.hom.app (op V) ≫
        G.obj.kRestrict V L hL =
      F.obj.kRestrict (U.isOpenEmbedding.isOpenMap.functor.obj V)
        (L.map _ continuous_subtypeVal) (Set.image_mono hL) ≫ φ.hom.hom.app (op L) := by
  rw [Iso.trans_hom, Iso.app_hom]
  -- `(F.mapIso φ).hom` is `F.map φ.hom` (`Functor.mapIso_hom`), which `rw` cannot rewrite inside
  -- this composite of morphisms of sheaves on the two forms of the subspace
  exact sheafEquivKSheafInverseSheafRestrictIso_hom_app_comp_map_app_kRestrict U V L hL φ.hom

theorem sheafEquivKSheafInverseSheafRestrictIso_app_trans_mapIso_app_kRestrict_assoc
    (φ : (KSheaf.pullback (Opens.inclusion' U) Subtype.val_injective).obj F ≅ G) {Z : C}
    (h : G.obj.obj (op L) ⟶ Z) :
    ((sheafEquivKSheafInverseSheafRestrictIso U).app F ≪≫
        (sheafEquivKSheaf C (TopCat.of U)).inverse.mapIso φ).hom.hom.app (op V) ≫
        G.obj.kRestrict V L hL ≫ h =
      F.obj.kRestrict (U.isOpenEmbedding.isOpenMap.functor.obj V)
        (L.map _ continuous_subtypeVal) (Set.image_mono hL) ≫ φ.hom.hom.app (op L) ≫ h :=
  (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ h)
    (sheafEquivKSheafInverseSheafRestrictIso_app_trans_mapIso_app_kRestrict U V L hL
      φ)).trans
    (Category.assoc _ _ _)

end Sheaf

end TopCat
