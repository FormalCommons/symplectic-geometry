/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Restrict.Basic

/-!
# Restricting sheaves along an inclusion of opens

For opens `V ≤ U` of a topological space `X`, Tau Ceti's
`TopologicalSpace.Opens.restrictAlongInclusion` restricts sheaves on `U` to `V`, and Tau Ceti's
`TopologicalSpace.Opens.sheafRestrictionCompositionIso` identifies restricting a sheaf on `X` to `U`
and then to `V` with restricting it to `V`. This file gives the components of both, and of the
inverse of the second, in forms that let composites of them be rewritten, and compares restricting
in two steps along `V' ≤ V ≤ U` with restricting at once.

## Main declarations

* `TopologicalSpace.Opens.restrictAlongInclusion_map_hom_app'`,
  `TopologicalSpace.Opens.sheafRestrictionCompositionIso_hom_app_hom_app'` and
  `TopologicalSpace.Opens.sheafRestrictionCompositionIso_inv_app_hom_app'`: the components, with
  the `eqToHom`s of `TopologicalSpace.Opens.restrictAlongInclusion_obj_obj` and
  `TopologicalSpace.Opens.sheafRestrict_obj_obj_obj'` around them, so that composites of them
  type-check without unfolding `restrictAlongInclusion`.
* `TopologicalSpace.Opens.sheafRestrictionCompositionIso_inv_app_hom_app`: the components of the
  inverse of `sheafRestrictionCompositionIso`, of which Tau Ceti states the forward direction.
* `TopologicalSpace.Opens.sheafRestrictionCompositionIso_hom_app_inv_app_naturality`: for an
  open `W'` inside opens `U` and `W`, the isomorphism of the restrictions to `W'` of `F|_U` and
  `F|_W` made of `sheafRestrictionCompositionIso` and its inverse is natural in the sheaf `F`.
* `TopologicalSpace.Opens.restrictAlongInclusionCompIso`: for opens `V' ≤ V ≤ U`, restricting a
  sheaf on `U` to `V` and then to `V'` is restricting it to `V'`, with its components.
* `TopologicalSpace.Opens.functor_obj_inclusionSites_obj`,
  `TopologicalSpace.Opens.inclusionSites_obj_inclusionSites_obj` and
  `TopologicalSpace.Opens.inclusionSites_obj_map_obj_le`: the equalities and inclusions of opens
  along which these components are restriction maps.

`restrictAlongInclusionCompIso` is built, like `sheafRestrictionCompositionIso`, from Mathlib's
`CategoryTheory.Functor.sheafPushforwardContinuousComp'`.
-/

public section

universe u v w

open CategoryTheory Opposite TopologicalSpace

namespace TopologicalSpace.Opens

variable {X : TopCat.{u}} {A : Type v} [Category.{w} A] {V U : Opens X}


/-- For opens `V ≤ U` of `X` and an open `D` of `U`, the preimage of `D` in `V`, seen again in
`U`, lies in `D`. -/
lemma inclusionSites_obj_map_obj_le (h : V ≤ U) (D : Opens U) :
    (inclusionSites h).obj ((Opens.map ((Opens.toTopCat X).map (homOfLE h))).obj D) ≤ D := by
  rintro x ⟨y, hy, rfl⟩
  exact hy

/-- For opens `V ≤ U` of `X`, the image in `X` of an open `D` of `V`, seen as an open of `U`, is
the image of `D`. -/
lemma functor_obj_inclusionSites_obj (h : V ≤ U) (D : Opens V) :
    U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj ((inclusionSites h).obj D) =
      V.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj D :=
  ((inclusionSitesCompIso h).app D).to_eq

/-- On an open `D` of `V`, the restriction to `V` of a morphism `φ` of sheaves on `U` is the
component of `φ` on `D` seen in `U`. This is Tau Ceti's `restrictAlongInclusion_map_hom_app` with
the `eqToHom`s of `restrictAlongInclusion_obj_obj` around it, so that both sides have the same type
without unfolding `restrictAlongInclusion`. -/
lemma restrictAlongInclusion_map_hom_app' (h : V ≤ U) {F G : (TopCat.of U).Sheaf A} (φ : F ⟶ G)
    (D : Opens V) :
    ((restrictAlongInclusion h).map φ).hom.app (op D) =
      eqToHom (restrictAlongInclusion_obj_obj h F D) ≫ φ.hom.app (op ((inclusionSites h).obj D)) ≫
        eqToHom (restrictAlongInclusion_obj_obj h G D).symm :=
  ((Category.comp_id _).symm.trans (_ ≫= eqToHom_refl _ _).symm).trans
    ((Category.id_comp _).symm.trans (eqToHom_refl _ _ =≫ _).symm)

/-- On an open `D` of `V`, the component of `sheafRestrictionCompositionIso` at a sheaf `F` on `X`
is the restriction map of `F` along the equality `functor_obj_inclusionSites_obj` of the images of
`D` in `X`. This is Tau Ceti's `sheafRestrictionCompositionIso_hom_app_hom_app`, with the
`eqToHom`s of `restrictAlongInclusion_obj_obj` and `Opens.sheafRestrict_obj_obj_obj'` around it. -/
lemma sheafRestrictionCompositionIso_hom_app_hom_app' (h : V ≤ U) (F : X.Sheaf A) (D : Opens V) :
    ((sheafRestrictionCompositionIso h).hom.app F).hom.app (op D) =
      eqToHom (restrictAlongInclusion_obj_obj h (U.sheafRestrict.obj F) D) ≫
        eqToHom (U.sheafRestrict_obj_obj_obj' F _) ≫
        F.obj.map (eqToHom (congrArg op (functor_obj_inclusionSites_obj h D))) ≫
        eqToHom (V.sheafRestrict_obj_obj_obj' F D).symm := by
  refine (sheafRestrictionCompositionIso_hom_app_hom_app h F D).trans ?_
  -- the `eqToHom`s are identities, which `rw` cannot remove: the composite type-checks only
  -- after unfolding `restrictAlongInclusion`
  symm
  exact (eqToHom_refl _ _ =≫ _).trans <| (Category.id_comp _).trans <|
    (eqToHom_refl _ _ =≫ _).trans <| (Category.id_comp _).trans <|
    (_ ≫= eqToHom_refl _ _).trans <| (Category.comp_id _).trans <|
    congrArg F.obj.map (Subsingleton.elim _ _)

/-- The components of the inverse of `sheafRestrictionCompositionIso` are the restriction maps
along the equality of the two image opens, as Tau Ceti's
`sheafRestrictionCompositionIso_hom_app_hom_app` says for the isomorphism itself. -/
lemma sheafRestrictionCompositionIso_inv_app_hom_app (h : V ≤ U) (F : X.Sheaf A) (D : Opens V) :
    ((sheafRestrictionCompositionIso h).inv.app F).hom.app (op D) =
      F.obj.map ((inclusionSitesCompIso h).hom.app D).op := by
  have e := congrArg (fun φ ↦ φ.hom.app (op D))
    ((sheafRestrictionCompositionIso h).hom_inv_id_app F)
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app] at e
  rw [sheafRestrictionCompositionIso_hom_app_hom_app] at e
  -- the identity of `(U.sheafRestrict ⋙ restrictAlongInclusion h).obj F` on `D`, read as the
  -- identity of the sections of `F` over the image of `D`
  have e' : F.obj.map ((inclusionSitesCompIso h).inv.app D).op ≫
      ((sheafRestrictionCompositionIso h).inv.app F).hom.app (op D) = 𝟙 _ := e
  have i : F.obj.map ((inclusionSitesCompIso h).hom.app D).op ≫
      F.obj.map ((inclusionSitesCompIso h).inv.app D).op = 𝟙 _ :=
    (F.obj.map_comp _ _).symm.trans ((congrArg F.obj.map (Subsingleton.elim _ _)).trans
      (F.obj.map_id _))
  exact (Category.id_comp _).symm.trans <| (i =≫ _).symm.trans <| (Category.assoc _ _ _).trans <|
    (_ ≫= e').trans (Category.comp_id _)

/-- `sheafRestrictionCompositionIso_inv_app_hom_app`, with the restriction map written along the
equality `functor_obj_inclusionSites_obj` and the `eqToHom`s of `Opens.sheafRestrict_obj_obj_obj'`
and `restrictAlongInclusion_obj_obj` around it, as in
`sheafRestrictionCompositionIso_hom_app_hom_app'`. -/
lemma sheafRestrictionCompositionIso_inv_app_hom_app' (h : V ≤ U) (F : X.Sheaf A) (D : Opens V) :
    ((sheafRestrictionCompositionIso h).inv.app F).hom.app (op D) =
      eqToHom (V.sheafRestrict_obj_obj_obj' F D) ≫
        F.obj.map (eqToHom (congrArg op (functor_obj_inclusionSites_obj h D).symm)) ≫
        eqToHom (U.sheafRestrict_obj_obj_obj' F _).symm ≫
        eqToHom (restrictAlongInclusion_obj_obj h (U.sheafRestrict.obj F) D).symm := by
  refine (sheafRestrictionCompositionIso_inv_app_hom_app h F D).trans ?_
  -- as in `sheafRestrictionCompositionIso_hom_app_hom_app'`
  symm
  exact (eqToHom_refl _ _ =≫ _).trans <| (Category.id_comp _).trans <|
    (_ ≫= ((eqToHom_refl _ _ =≫ _).trans (Category.id_comp _))).trans <|
    (_ ≫= eqToHom_refl _ _).trans <| (Category.comp_id _).trans <|
    congrArg F.obj.map (Subsingleton.elim _ _)

/-- For opens `W'`, `U` and `W` of `X` with `W'` inside `U` and `W`, the isomorphism of the
restriction to `W'` of `F|_U` with that of `F|_W`, made of two components of Tau Ceti's
`sheafRestrictionCompositionIso`, is natural in the sheaf `F` on `X`. -/
@[reassoc]
lemma sheafRestrictionCompositionIso_hom_app_inv_app_naturality {W W' : Opens X}
    (h₁ : W' ≤ U) (h₂ : W' ≤ W) {F F' : X.Sheaf A} (f : F ⟶ F') :
    (restrictAlongInclusion h₁).map (U.sheafRestrict.map f) ≫
        (sheafRestrictionCompositionIso h₁).hom.app F' ≫
        (sheafRestrictionCompositionIso h₂).inv.app F' =
      (sheafRestrictionCompositionIso h₁).hom.app F ≫
        (sheafRestrictionCompositionIso h₂).inv.app F ≫
        (restrictAlongInclusion h₂).map (W.sheafRestrict.map f) := by
  simpa using ((sheafRestrictionCompositionIso h₁) ≪≫
    (sheafRestrictionCompositionIso h₂).symm).hom.naturality f

/-- For opens `V' ≤ V ≤ U` of `X`, an open of `V'` seen in `V` and then in `U` is the open of `V'`
seen in `U`. -/
lemma inclusionSites_obj_inclusionSites_obj {V' : Opens X} (h₁ : V ≤ U) (h₂ : V' ≤ V)
    (D : Opens V') :
    (inclusionSites h₁).obj ((inclusionSites h₂).obj D) = (inclusionSites (h₂.trans h₁)).obj D := by
  apply Opens.ext
  rw [coe_inclusionSites_obj, coe_inclusionSites_obj, coe_inclusionSites_obj, Set.image_image]

variable (A) in
/-- For opens `V' ≤ V ≤ U` of `X`, restricting a sheaf on `U` to `V` and then to `V'` is
restricting it to `V'`. -/
noncomputable def restrictAlongInclusionCompIso {V' : Opens X} (h₁ : V ≤ U) (h₂ : V' ≤ V) :
    restrictAlongInclusion (A := A) h₁ ⋙ restrictAlongInclusion h₂ ≅
      restrictAlongInclusion (h₂.trans h₁) :=
  Functor.sheafPushforwardContinuousComp'
    (NatIso.ofComponents (F := inclusionSites h₂ ⋙ inclusionSites h₁)
      (G := inclusionSites (h₂.trans h₁))
      (fun D ↦ eqToIso (inclusionSites_obj_inclusionSites_obj h₁ h₂ D))
      (fun _ ↦ Subsingleton.elim _ _)) A _ _ _

/-- On an open `D` of `V'`, the component of `restrictAlongInclusionCompIso` at a sheaf `F` on `U`
is the restriction map of `F` along the equality `inclusionSites_obj_inclusionSites_obj`, between
the `eqToHom`s of `restrictAlongInclusion_obj_obj`. -/
lemma restrictAlongInclusionCompIso_hom_app_hom_app {V' : Opens X} (h₁ : V ≤ U) (h₂ : V' ≤ V)
    (F : (TopCat.of U).Sheaf A) (D : Opens V') :
    ((restrictAlongInclusionCompIso A h₁ h₂).hom.app F).hom.app (op D) =
      eqToHom (restrictAlongInclusion_obj_obj h₂ _ D) ≫
        eqToHom (restrictAlongInclusion_obj_obj h₁ F _) ≫
        F.obj.map (eqToHom (congrArg op (inclusionSites_obj_inclusionSites_obj h₁ h₂ D))) ≫
        eqToHom (restrictAlongInclusion_obj_obj (h₂.trans h₁) F D).symm := by
  refine (Functor.sheafPushforwardContinuousComp'_hom_app_hom_app _ _ _ _ _ F (op D)).trans ?_
  -- as in `sheafRestrictionCompositionIso_hom_app_hom_app'`
  symm
  exact (eqToHom_refl _ _ =≫ _).trans <| (Category.id_comp _).trans <|
    (eqToHom_refl _ _ =≫ _).trans <| (Category.id_comp _).trans <|
    (_ ≫= eqToHom_refl _ _).trans <| (Category.comp_id _).trans <|
    congrArg F.obj.map (Subsingleton.elim _ _)

/-- On an open `D` of `V'`, the component of the inverse of `restrictAlongInclusionCompIso` at a
sheaf `F` on `U` is the restriction map of `F` along the equality
`inclusionSites_obj_inclusionSites_obj`, read backwards, between the `eqToHom`s of
`restrictAlongInclusion_obj_obj`. -/
lemma restrictAlongInclusionCompIso_inv_app_hom_app {V' : Opens X} (h₁ : V ≤ U) (h₂ : V' ≤ V)
    (F : (TopCat.of U).Sheaf A) (D : Opens V') :
    ((restrictAlongInclusionCompIso A h₁ h₂).inv.app F).hom.app (op D) =
      eqToHom (restrictAlongInclusion_obj_obj (h₂.trans h₁) F D) ≫
        F.obj.map (eqToHom (congrArg op (inclusionSites_obj_inclusionSites_obj h₁ h₂ D).symm)) ≫
        eqToHom (restrictAlongInclusion_obj_obj h₁ F _).symm ≫
        eqToHom (restrictAlongInclusion_obj_obj h₂ _ D).symm := by
  refine (Functor.sheafPushforwardContinuousComp'_inv_app_hom_app _ _ _ _ _ F (op D)).trans ?_
  -- as in `sheafRestrictionCompositionIso_hom_app_hom_app'`
  symm
  exact (eqToHom_refl _ _ =≫ _).trans <| (Category.id_comp _).trans <|
    (_ ≫= ((eqToHom_refl _ _ =≫ _).trans (Category.id_comp _))).trans <|
    (_ ≫= eqToHom_refl _ _).trans <| (Category.comp_id _).trans <|
    congrArg F.obj.map (Subsingleton.elim _ _)


end TopologicalSpace.Opens

end
