/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Restrict.Basic

/-!
# Morphisms into the restriction of a pushforward from an open

Let `W` and `U` be opens of a topological space `X`, and `G` a sheaf on `W`. The sections of the
restriction to `U` of the pushforward `ι_* G` along the inclusion `ι : W → X`, over an open `D` of
`U`, are the sections of `G` over `W ∩ D`; they only depend on `D ∩ W`. So a morphism from a sheaf
on `U` into this restriction is determined by its restriction to `W ⊓ U`
(`TopologicalSpace.Opens.sheafRestrict_pushforward_hom_ext`), the restriction from `U` to `W ⊓ U`
being Tau Ceti's `TopologicalSpace.Opens.restrictAlongInclusion`.

The restriction to `W ⊓ U` of `(ι_* G)|_U` is the restriction of `G` from `W` to `W ⊓ U`, through
Tau Ceti's `TopologicalSpace.Opens.sheafRestrictionCompositionIso` and by
`TopologicalSpace.Opens.sheafRestrictPushforwardIso`. Read through these isomorphisms, the
morphism `F ⟶ ι_* G` that `TopologicalSpace.Opens.sheafRestrictPushforwardAdjunction` attaches to
`x : F|_W ⟶ G`, restricted to `U` and then to `W ⊓ U`, is the restriction of `x` to `W ⊓ U`
(`TopologicalSpace.Opens.restrictAlongInclusion_map_sheafRestrict_map_homEquiv`), and the unit of
the adjunction becomes an isomorphism of restrictions of `F`
(`TopologicalSpace.Opens.restrictAlongInclusion_map_sheafRestrict_map_unit_app`).

Conversely, every morphism `y` from the restriction of a sheaf `F` on `U` to `W ⊓ U` to that of
`G` is the restriction to `W ⊓ U` of a morphism `F ⟶ (ι_* G)|_U`,
`TopologicalSpace.Opens.sheafRestrictPushforwardLift y`: on an open `D` of `U`, it is the
restriction map of `F` from `D` to `D ∩ W` followed by the component of `y` there. Its
restriction to `W ⊓ U` is `y`
(`TopologicalSpace.Opens.restrictAlongInclusion_map_sheafRestrictPushforwardLift`),
and its restriction to an open inside `W ⊓ U` is that of `y`
(`TopologicalSpace.Opens.restrictAlongInclusion_map_sheafRestrictPushforwardLift_of_le`). The lift
is natural in `F` and in `G`, and with the uniqueness above it is a bijection
(`TopologicalSpace.Opens.sheafRestrictPushforwardLift_restrictAlongInclusion_map`).

On the way, the file gives the components of Tau Ceti's
`TopologicalSpace.Opens.restrictAlongInclusion` and
`TopologicalSpace.Opens.sheafRestrictionCompositionIso`, and of its inverse, with `eqToHom`s that
let composites of them be rewritten, and the isomorphism
`TopologicalSpace.Opens.restrictAlongInclusionCompIso` between restricting a sheaf on `U` to
`V ≤ U` and then to `V' ≤ V`, and restricting it to `V'`.
-/

public section

universe u v w

open CategoryTheory Opposite TopologicalSpace

namespace TopologicalSpace.Opens

variable {X : TopCat.{u}} {A : Type v} [Category.{w} A]

/-- For opens `V ≤ U` of `X` and an open `D` of `U`, the preimage of `D` in `V`, seen again in
`U`, lies in `D`. -/
lemma inclusionSites_obj_map_obj_le {V U : Opens X} (h : V ≤ U) (D : Opens U) :
    (inclusionSites h).obj ((Opens.map ((Opens.toTopCat X).map (homOfLE h))).obj D) ≤ D := by
  rintro x ⟨y, hy, rfl⟩
  exact hy

/-- For opens `W` and `U` of `X` and an open `D` of `U`, the preimage in `W` of the image of `D` in
`X` is the preimage of `D` in `W ⊓ U`, seen in `W`. -/
lemma map_obj_functor_obj_eq_inclusionSites_obj {W U : Opens X} (D : Opens U) :
    (Opens.map W.ofHomVal).obj (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj D) =
      (inclusionSites (inf_le_left : W ⊓ U ≤ W)).obj
        ((Opens.map ((Opens.toTopCat X).map (homOfLE (inf_le_right : W ⊓ U ≤ U)))).obj D) := by
  refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨z, hz, hzx⟩ := hx
    exact ⟨⟨z.val, (show (z : X) = x from hzx) ▸ x.property, z.property⟩, hz, Subtype.ext hzx⟩
  · obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨_, hz, rfl⟩

/-- For opens `W` and `U` of `X` and an open `P` of `W ⊓ U`, the preimage in `W` of the image in
`X` of `P`, seen in `U`, is `P` seen in `W`. -/
lemma map_obj_functor_obj_inclusionSites_obj {W U : Opens X} (P : Opens (W ⊓ U : Opens X)) :
    (Opens.map W.ofHomVal).obj (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj
        ((inclusionSites (inf_le_right : W ⊓ U ≤ U)).obj P)) =
      (inclusionSites (inf_le_left : W ⊓ U ≤ W)).obj P :=
  (map_obj_functor_obj_eq_inclusionSites_obj _).trans (congrArg (inclusionSites inf_le_left).obj
    (map_functor_eq' ((Opens.toTopCat X).map (homOfLE _)) (isOpenEmbedding_of_le inf_le_right) P))

/-- For opens `W` and `U` of `X` and a sheaf `G` on `W`, two morphisms from a sheaf on `U` to the
restriction to `U` of the pushforward of `G` along the inclusion `W → X` are equal when their
restrictions to `W ⊓ U` are. -/
theorem sheafRestrict_pushforward_hom_ext {W U : Opens X}
    {F : (TopCat.of U).Sheaf A} {G : (TopCat.of W).Sheaf A}
    {a a' : F ⟶ U.sheafRestrict.obj ((TopCat.Sheaf.pushforward A W.ofHomVal).obj G)}
    (h : (restrictAlongInclusion (inf_le_right : W ⊓ U ≤ U)).map a =
      (restrictAlongInclusion inf_le_right).map a') :
    a = a' := by
  ext D : 3
  induction D using Opposite.rec with | op D => ?_
  -- the preimage `E` of `D` in `W ⊓ U`, seen again in `U`, has the same intersection with `W`
  let E : Opens (W ⊓ U : Opens X) :=
    (Opens.map ((Opens.toTopCat X).map (homOfLE (inf_le_right : W ⊓ U ≤ U)))).obj D
  have hle : (inclusionSites (inf_le_right : W ⊓ U ≤ U)).obj E ≤ D :=
    inclusionSites_obj_map_obj_le _ D
  have e : (Opens.map W.ofHomVal).obj (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj
        ((inclusionSites (inf_le_right : W ⊓ U ≤ U)).obj E)) =
      (Opens.map W.ofHomVal).obj (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj D) :=
    (map_obj_functor_obj_inclusionSites_obj E).trans
      (map_obj_functor_obj_eq_inclusionSites_obj D).symm
  -- so the restriction map of the target from `D` to that open is invertible
  have hi : (U.sheafRestrict.obj ((TopCat.Sheaf.pushforward A W.ofHomVal).obj G)).obj.map
      (homOfLE hle).op = G.obj.map (eqToHom e).op := by
    -- the restriction maps of the restricted pushforward are those of `G` only after unfolding
    -- `Opens.sheafRestrict` and the pushforward
    change G.obj.map _ = _
    exact congrArg (fun f ↦ G.obj.map (Quiver.Hom.op f)) (Subsingleton.elim _ _)
  have : IsIso ((U.sheafRestrict.obj ((TopCat.Sheaf.pushforward A W.ofHomVal).obj G)).obj.map
      (homOfLE hle).op) := by
    rw [hi]
    exact (G.obj.mapIso (eqToIso e).op).isIso_hom
  refine (cancel_mono _).1 ((a.hom.naturality (homOfLE hle).op).symm.trans
    (Eq.trans ?_ (a'.hom.naturality (homOfLE hle).op)))
  exact congrArg (fun f ↦ F.obj.map (homOfLE hle).op ≫ f.hom.app (op E)) h

variable (A) in
/-- For opens `W` and `U` of `X`, a sheaf `F` on `X`, a sheaf `G` on `W` and `x : F|_W ⟶ G`, let
`x'` be the morphism `F ⟶ ι_* G` that `sheafRestrictPushforwardAdjunction` attaches to `x`, `ι`
being the inclusion `W → X`. The restriction to `W ⊓ U` of the restriction of `x'` to `U`, followed
by the isomorphism of the restriction to `W ⊓ U` of `(ι_* G)|_U` with that of `G`, is the
isomorphism of the restriction to `W ⊓ U` of `F|_U` with that of `F|_W`, followed by the
restriction of `x` to `W ⊓ U`. -/
@[reassoc]
theorem restrictAlongInclusion_map_sheafRestrict_map_homEquiv {W U : Opens X}
    {F : X.Sheaf A} {G : (TopCat.of W).Sheaf A} (x : W.sheafRestrict.obj F ⟶ G) :
    (restrictAlongInclusion (inf_le_right : W ⊓ U ≤ U)).map
        (U.sheafRestrict.map ((W.sheafRestrictPushforwardAdjunction A).homEquiv F G x)) ≫
        (sheafRestrictionCompositionIso inf_le_right).hom.app _ ≫
        (sheafRestrictionCompositionIso inf_le_left).inv.app _ ≫
        (restrictAlongInclusion inf_le_left).map (W.sheafRestrictPushforwardIso G).hom =
      (sheafRestrictionCompositionIso inf_le_right).hom.app F ≫
        (sheafRestrictionCompositionIso inf_le_left).inv.app F ≫
        (restrictAlongInclusion inf_le_left).map x := by
  have hx := ((W.sheafRestrictPushforwardAdjunction A).homEquiv_counit
    (g := (W.sheafRestrictPushforwardAdjunction A).homEquiv F G x)).symm
  rw [Equiv.symm_apply_apply, sheafRestrictPushforwardAdjunction_counit_app] at hx
  have n₁ : (restrictAlongInclusion (inf_le_right : W ⊓ U ≤ U)).map
        (U.sheafRestrict.map ((W.sheafRestrictPushforwardAdjunction A).homEquiv F G x)) ≫
        (sheafRestrictionCompositionIso inf_le_right).hom.app _ =
      (sheafRestrictionCompositionIso inf_le_right).hom.app F ≫
        (W ⊓ U).sheafRestrict.map ((W.sheafRestrictPushforwardAdjunction A).homEquiv F G x) :=
    (sheafRestrictionCompositionIso inf_le_right).hom.naturality _
  have n₂ : (W ⊓ U).sheafRestrict.map ((W.sheafRestrictPushforwardAdjunction A).homEquiv F G x) ≫
        (sheafRestrictionCompositionIso inf_le_left).inv.app _ =
      (sheafRestrictionCompositionIso inf_le_left).inv.app F ≫
        (restrictAlongInclusion (inf_le_left : W ⊓ U ≤ W)).map
          (W.sheafRestrict.map ((W.sheafRestrictPushforwardAdjunction A).homEquiv F G x)) :=
    (sheafRestrictionCompositionIso inf_le_left).inv.naturality _
  rw [reassoc_of% n₁, reassoc_of% n₂, ← Functor.map_comp, hx]

variable (A) in
/-- For opens `W` and `U` of `X` and a sheaf `F` on `X`, the restriction to `W ⊓ U` of the
restriction to `U` of the unit `F ⟶ ι_* F|_W` of `sheafRestrictPushforwardAdjunction`, followed by
the isomorphism of the restriction to `W ⊓ U` of `(ι_* F|_W)|_U` with that of `F|_W`, is the
isomorphism of the restriction to `W ⊓ U` of `F|_U` with that of `F|_W`. -/
@[reassoc]
theorem restrictAlongInclusion_map_sheafRestrict_map_unit_app {W U : Opens X} (F : X.Sheaf A) :
    (restrictAlongInclusion (inf_le_right : W ⊓ U ≤ U)).map
        (U.sheafRestrict.map ((W.sheafRestrictPushforwardAdjunction A).unit.app F)) ≫
        (sheafRestrictionCompositionIso inf_le_right).hom.app _ ≫
        (sheafRestrictionCompositionIso inf_le_left).inv.app _ ≫
        (restrictAlongInclusion inf_le_left).map
          (W.sheafRestrictPushforwardIso (W.sheafRestrict.obj F)).hom =
      (sheafRestrictionCompositionIso inf_le_right).hom.app F ≫
        (sheafRestrictionCompositionIso inf_le_left).inv.app F := by
  rw [← Adjunction.homEquiv_id]
  exact (restrictAlongInclusion_map_sheafRestrict_map_homEquiv A (𝟙 _)).trans
    (by rw [CategoryTheory.Functor.map_id]; exact _ ≫= Category.comp_id _)

/-! ### Nested opens

Components of Tau Ceti's `TopologicalSpace.Opens.restrictAlongInclusion` and
`TopologicalSpace.Opens.sheafRestrictionCompositionIso`, written with the `eqToHom`s of
`TopologicalSpace.Opens.restrictAlongInclusion_obj_obj` and `Opens.sheafRestrict_obj_obj_obj'`, so
that composites of them meet without unfolding `restrictAlongInclusion`, and the isomorphism that
compares restricting in two steps with restricting at once. -/

section Nested

variable {V U : Opens X}

/-- For opens `V ≤ U` of `X`, the image in `X` of an open `D` of `V`, seen as an open of `U`, is
the image of `D`. -/
lemma functor_obj_inclusionSites_obj (h : V ≤ U) (D : Opens V) :
    U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj ((inclusionSites h).obj D) =
      V.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj D :=
  le_antisymm ((inclusionSitesCompIso h).hom.app D).le ((inclusionSitesCompIso h).inv.app D).le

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

end Nested

/-! ### Lifting a morphism on `W ⊓ U` -/

section Lift

variable {W U : Opens X} {F : (TopCat.of U).Sheaf A} {G : (TopCat.of W).Sheaf A}

/-- **Lifting a morphism on `W ⊓ U`.** For opens `W` and `U` of `X`, a sheaf `F` on `U` and a sheaf
`G` on `W`, the morphism from `F` to the restriction to `U` of the pushforward `ι_* G` along the
inclusion `ι : W → X` attached to a morphism `y` from the restriction of `F` to `W ⊓ U` to that of
`G`. On an open `D` of `U`, it is the restriction map of `F` from `D` to `D ∩ W`, followed by the
component of `y` there; the sections of `(ι_* G)|_U` over `D` are those of `G` over `D ∩ W`.

Its restriction to `W ⊓ U` is `y` (`restrictAlongInclusion_map_sheafRestrictPushforwardLift`), and
it is the only such morphism (`sheafRestrict_pushforward_hom_ext`). -/
noncomputable def sheafRestrictPushforwardLift
    (y : (restrictAlongInclusion (inf_le_right : W ⊓ U ≤ U)).obj F ⟶
      (restrictAlongInclusion (inf_le_left : W ⊓ U ≤ W)).obj G) :
    F ⟶ U.sheafRestrict.obj ((TopCat.Sheaf.pushforward A W.ofHomVal).obj G) :=
  ObjectProperty.homMk
  { app D := F.obj.map (homOfLE (inclusionSites_obj_map_obj_le _ D.unop)).op ≫
      y.hom.app (op ((Opens.map ((Opens.toTopCat X).map (homOfLE inf_le_right))).obj D.unop)) ≫
      G.obj.map (eqToHom (map_obj_functor_obj_eq_inclusionSites_obj D.unop)).op
    naturality := by
      rintro ⟨D⟩ ⟨D'⟩ ⟨⟨⟨f⟩⟩⟩
      have hle : (Opens.map ((Opens.toTopCat X).map (homOfLE (inf_le_right : W ⊓ U ≤ U)))).obj D' ≤
          (Opens.map ((Opens.toTopCat X).map (homOfLE (inf_le_right : W ⊓ U ≤ U)))).obj D :=
        (Opens.map _).monotone f
      have hy : F.obj.map ((inclusionSites inf_le_right).map (homOfLE hle)).op ≫ y.hom.app _ =
          y.hom.app _ ≫ G.obj.map ((inclusionSites inf_le_left).map (homOfLE hle)).op :=
        y.hom.naturality (homOfLE hle).op
      have h1 : F.obj.map (op (homOfLE f)) ≫
            F.obj.map (homOfLE (inclusionSites_obj_map_obj_le _ D')).op =
          F.obj.map (homOfLE (inclusionSites_obj_map_obj_le _ D)).op ≫
            F.obj.map ((inclusionSites inf_le_right).map (homOfLE hle)).op := by
        rw [← F.obj.map_comp, ← F.obj.map_comp]
        -- two morphisms between the same opens, equal by proof irrelevance
        rfl
      have h2 : G.obj.map ((inclusionSites inf_le_left).map (homOfLE hle)).op ≫
            G.obj.map (eqToHom (map_obj_functor_obj_eq_inclusionSites_obj D')).op =
          G.obj.map (eqToHom (map_obj_functor_obj_eq_inclusionSites_obj D)).op ≫
            (U.sheafRestrict.obj ((TopCat.Sheaf.pushforward A W.ofHomVal).obj G)).obj.map
              (op (homOfLE f)) := by
        rw [← G.obj.map_comp]
        exact (congrArg G.obj.map (Subsingleton.elim _ _)).trans (G.obj.map_comp _ _)
      -- `rw` cannot reassociate here: the composite of a restriction map of `F` with a component
      -- of `y` type-checks only after unfolding `restrictAlongInclusion`
      exact ((Category.assoc _ _ _).symm.trans (h1 =≫ _)).trans <|
        (Category.assoc _ _ _).trans <| (_ ≫= (Category.assoc _ _ _).symm).trans <|
        (_ ≫= (hy =≫ _)).trans <| (_ ≫= Category.assoc _ _ _).trans <| (_ ≫= _ ≫= h2).trans <|
        (_ ≫= (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm }

/-- On an open `D` of `U`, `sheafRestrictPushforwardLift y` is the restriction map of `F` from `D`
to the image of the preimage of `D` in `W ⊓ U`, followed by the component of `y` on that preimage
and a restriction map of `G` along an equality of opens. The `eqToHom`s of
`restrictAlongInclusion_obj_obj`, `TopCat.Sheaf.pushforward_obj_obj_obj` and
`Opens.sheafRestrict_obj_obj_obj'` make each factor meet the next without unfolding. -/
lemma sheafRestrictPushforwardLift_hom_app
    (y : (restrictAlongInclusion (inf_le_right : W ⊓ U ≤ U)).obj F ⟶
      (restrictAlongInclusion (inf_le_left : W ⊓ U ≤ W)).obj G) (D : Opens U) :
    (sheafRestrictPushforwardLift y).hom.app (op D) =
      F.obj.map (homOfLE (inclusionSites_obj_map_obj_le _ D)).op ≫
        eqToHom (restrictAlongInclusion_obj_obj _ F _).symm ≫
        y.hom.app (op ((Opens.map ((Opens.toTopCat X).map (homOfLE inf_le_right))).obj D)) ≫
        eqToHom (restrictAlongInclusion_obj_obj _ G _) ≫
        G.obj.map (eqToHom (map_obj_functor_obj_eq_inclusionSites_obj D)).op ≫
        eqToHom (TopCat.Sheaf.pushforward_obj_obj_obj W.ofHomVal G _).symm ≫
        eqToHom (U.sheafRestrict_obj_obj_obj' _ D).symm := by
  -- the `eqToHom`s are identities, which `rw` cannot remove, as in
  -- `sheafRestrictionCompositionIso_hom_app_hom_app'`
  symm
  refine _ ≫= (eqToHom_refl _ _ =≫ _).trans ((Category.id_comp _).trans (_ ≫= ?_))
  exact (eqToHom_refl _ _ =≫ _).trans <| (Category.id_comp _).trans <|
    (_ ≫= (eqToHom_refl _ _ =≫ _).trans (Category.id_comp _)).trans <|
    (_ ≫= eqToHom_refl _ _).trans (Category.comp_id _)

/-- The composites of the form of `sheafRestrictPushforwardLift_hom_app`, through a component of
`y` on equal opens `P = Q` of `W ⊓ U`, agree. -/
private lemma map_comp_app_comp_map_eq
    (y : (restrictAlongInclusion (inf_le_right : W ⊓ U ≤ U)).obj F ⟶
      (restrictAlongInclusion (inf_le_left : W ⊓ U ≤ W)).obj G) {P Q : Opens (W ⊓ U : Opens X)}
    (hPQ : P = Q) {D : Opens U} {E : Opens W} {Z : A}
    (a : op D ⟶ op ((inclusionSites (inf_le_right : W ⊓ U ≤ U)).obj P))
    (b : op ((inclusionSites (inf_le_left : W ⊓ U ≤ W)).obj P) ⟶ op E)
    (a' : op D ⟶ op ((inclusionSites (inf_le_right : W ⊓ U ≤ U)).obj Q))
    (b' : op ((inclusionSites (inf_le_left : W ⊓ U ≤ W)).obj Q) ⟶ op E)
    (t : G.obj.obj (op E) ⟶ Z) :
    F.obj.map a ≫ eqToHom (restrictAlongInclusion_obj_obj _ F P).symm ≫ y.hom.app (op P) ≫
        eqToHom (restrictAlongInclusion_obj_obj _ G P) ≫ G.obj.map b ≫ t =
      F.obj.map a' ≫ eqToHom (restrictAlongInclusion_obj_obj _ F Q).symm ≫ y.hom.app (op Q) ≫
        eqToHom (restrictAlongInclusion_obj_obj _ G Q) ≫ G.obj.map b' ≫ t := by
  subst hPQ
  obtain rfl := Subsingleton.elim a a'
  obtain rfl := Subsingleton.elim b b'
  rfl

/-- On an open `D` of `U` that is the image of an open `P` of `W ⊓ U`, `sheafRestrictPushforwardLift
y` is the component of `y` on `P`, between restriction maps of `F` and `G` along equalities of
opens and the `eqToHom`s of `sheafRestrictPushforwardLift_hom_app`. -/
lemma sheafRestrictPushforwardLift_hom_app_of_eq
    (y : (restrictAlongInclusion (inf_le_right : W ⊓ U ≤ U)).obj F ⟶
      (restrictAlongInclusion (inf_le_left : W ⊓ U ≤ W)).obj G) {D : Opens U}
    {P : Opens (W ⊓ U : Opens X)} (hP : (inclusionSites inf_le_right).obj P = D)
    (h : (Opens.map W.ofHomVal).obj (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj D) =
      (inclusionSites (inf_le_left : W ⊓ U ≤ W)).obj P) :
    (sheafRestrictPushforwardLift y).hom.app (op D) =
      F.obj.map (eqToHom (congrArg op hP.symm)) ≫
        eqToHom (restrictAlongInclusion_obj_obj _ F P).symm ≫ y.hom.app (op P) ≫
        eqToHom (restrictAlongInclusion_obj_obj _ G P) ≫ G.obj.map (eqToHom (congrArg op h.symm)) ≫
        eqToHom (TopCat.Sheaf.pushforward_obj_obj_obj W.ofHomVal G _).symm ≫
        eqToHom (U.sheafRestrict_obj_obj_obj' _ D).symm := by
  subst hP
  rw [sheafRestrictPushforwardLift_hom_app]
  exact map_comp_app_comp_map_eq y
    (map_functor_eq' ((Opens.toTopCat X).map (homOfLE _)) (isOpenEmbedding_of_le inf_le_right) P)
    _ _ _ _ _

/-- **The lift restricts to `y` on `W ⊓ U`.** The restriction to `W ⊓ U` of
`sheafRestrictPushforwardLift y`, read as a morphism to the restriction of `G` to `W ⊓ U` through
Tau Ceti's `sheafRestrictionCompositionIso` and by `sheafRestrictPushforwardIso`, is `y`. With
`sheafRestrict_pushforward_hom_ext`, `sheafRestrictPushforwardLift` is a bijection, with inverse
this restriction (`sheafRestrictPushforwardLift_restrictAlongInclusion_map`). -/
@[reassoc]
theorem restrictAlongInclusion_map_sheafRestrictPushforwardLift
    (y : (restrictAlongInclusion (inf_le_right : W ⊓ U ≤ U)).obj F ⟶
      (restrictAlongInclusion (inf_le_left : W ⊓ U ≤ W)).obj G) :
    (restrictAlongInclusion (inf_le_right : W ⊓ U ≤ U)).map (sheafRestrictPushforwardLift y) ≫
        (sheafRestrictionCompositionIso inf_le_right).hom.app _ ≫
        (sheafRestrictionCompositionIso inf_le_left).inv.app _ ≫
        (restrictAlongInclusion inf_le_left).map (W.sheafRestrictPushforwardIso G).hom = y := by
  ext P : 3
  induction P using Opposite.rec with | op P => ?_
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    restrictAlongInclusion_map_hom_app', restrictAlongInclusion_map_hom_app',
    sheafRestrictionCompositionIso_hom_app_hom_app', sheafRestrictPushforwardIso_hom_hom_app,
    sheafRestrictionCompositionIso_inv_app_hom_app',
    sheafRestrictPushforwardLift_hom_app_of_eq y rfl (map_obj_functor_obj_inclusionSites_obj P)]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_op, eqToHom_map, eqToHom_refl,
    CategoryTheory.Functor.map_id, eqToHom_trans, Category.id_comp, Category.comp_id]

/-- **The lift restricts to `y` on every open inside `W ⊓ U`.** For an open `W' ≤ W ⊓ U`, the
restriction to `W'` of `sheafRestrictPushforwardLift y`, read as a morphism to the restriction of
`G` to `W'` as in `restrictAlongInclusion_map_sheafRestrictPushforwardLift`, is the restriction of
`y` from `W ⊓ U` to `W'`, the restrictions in two steps being identified with those at once by
`restrictAlongInclusionCompIso`. -/
theorem restrictAlongInclusion_map_sheafRestrictPushforwardLift_of_le {W' : Opens X}
    (h : W' ≤ W ⊓ U)
    (y : (restrictAlongInclusion (inf_le_right : W ⊓ U ≤ U)).obj F ⟶
      (restrictAlongInclusion (inf_le_left : W ⊓ U ≤ W)).obj G) :
    (restrictAlongInclusion (h.trans inf_le_right)).map (sheafRestrictPushforwardLift y) ≫
        (sheafRestrictionCompositionIso (h.trans inf_le_right)).hom.app _ ≫
        (sheafRestrictionCompositionIso (h.trans inf_le_left)).inv.app _ ≫
        (restrictAlongInclusion (h.trans inf_le_left)).map (W.sheafRestrictPushforwardIso G).hom =
      (restrictAlongInclusionCompIso A inf_le_right h).inv.app F ≫
        (restrictAlongInclusion h).map y ≫
        (restrictAlongInclusionCompIso A inf_le_left h).hom.app G := by
  ext D : 3
  induction D using Opposite.rec with | op D => ?_
  have hP := inclusionSites_obj_inclusionSites_obj (inf_le_right : W ⊓ U ≤ U) h D
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    restrictAlongInclusion_map_hom_app', restrictAlongInclusion_map_hom_app',
    restrictAlongInclusion_map_hom_app',
    sheafRestrictionCompositionIso_hom_app_hom_app', sheafRestrictPushforwardIso_hom_hom_app,
    sheafRestrictionCompositionIso_inv_app_hom_app', restrictAlongInclusionCompIso_hom_app_hom_app,
    restrictAlongInclusionCompIso_inv_app_hom_app,
    sheafRestrictPushforwardLift_hom_app_of_eq y hP
      (by rw [← hP]; exact map_obj_functor_obj_inclusionSites_obj _)]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_op, eqToHom_map, eqToHom_trans]

/-- `sheafRestrictPushforwardLift` is natural in the sheaf on `U`: precomposing the lift of `y`
with `φ : F' ⟶ F` lifts the restriction of `φ` to `W ⊓ U` followed by `y`. -/
lemma comp_sheafRestrictPushforwardLift {F' : (TopCat.of U).Sheaf A} (φ : F' ⟶ F)
    (y : (restrictAlongInclusion (inf_le_right : W ⊓ U ≤ U)).obj F ⟶
      (restrictAlongInclusion (inf_le_left : W ⊓ U ≤ W)).obj G) :
    φ ≫ sheafRestrictPushforwardLift y =
      sheafRestrictPushforwardLift ((restrictAlongInclusion inf_le_right).map φ ≫ y) := by
  refine sheafRestrict_pushforward_hom_ext ((cancel_mono ((sheafRestrictionCompositionIso
    inf_le_right).app _ ≪≫ ((sheafRestrictionCompositionIso inf_le_left).app _).symm ≪≫
    (restrictAlongInclusion inf_le_left).mapIso (W.sheafRestrictPushforwardIso G)).hom).1 ?_)
  simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc, restrictAlongInclusion_map_sheafRestrictPushforwardLift]

/-- `sheafRestrictPushforwardLift` is natural in the sheaf on `W`: the lift of `y` followed by the
restriction to `U` of the pushforward of `g : G ⟶ G'` lifts `y` followed by the restriction of `g`
to `W ⊓ U`. -/
lemma sheafRestrictPushforwardLift_comp {G' : (TopCat.of W).Sheaf A}
    (y : (restrictAlongInclusion (inf_le_right : W ⊓ U ≤ U)).obj F ⟶
      (restrictAlongInclusion (inf_le_left : W ⊓ U ≤ W)).obj G) (g : G ⟶ G') :
    sheafRestrictPushforwardLift y ≫
        U.sheafRestrict.map ((TopCat.Sheaf.pushforward A W.ofHomVal).map g) =
      sheafRestrictPushforwardLift (y ≫ (restrictAlongInclusion inf_le_left).map g) := by
  refine sheafRestrict_pushforward_hom_ext ((cancel_mono ((sheafRestrictionCompositionIso
    inf_le_right).app _ ≪≫ ((sheafRestrictionCompositionIso inf_le_left).app _).symm ≪≫
    (restrictAlongInclusion inf_le_left).mapIso (W.sheafRestrictPushforwardIso G')).hom).1 ?_)
  simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc, restrictAlongInclusion_map_sheafRestrictPushforwardLift]
  have n₁ : (restrictAlongInclusion (inf_le_right : W ⊓ U ≤ U)).map
        (U.sheafRestrict.map ((TopCat.Sheaf.pushforward A W.ofHomVal).map g)) ≫
        (sheafRestrictionCompositionIso inf_le_right).hom.app _ =
      (sheafRestrictionCompositionIso inf_le_right).hom.app _ ≫
        (W ⊓ U).sheafRestrict.map ((TopCat.Sheaf.pushforward A W.ofHomVal).map g) :=
    (sheafRestrictionCompositionIso inf_le_right).hom.naturality _
  have n₂ : (W ⊓ U).sheafRestrict.map ((TopCat.Sheaf.pushforward A W.ofHomVal).map g) ≫
        (sheafRestrictionCompositionIso inf_le_left).inv.app _ =
      (sheafRestrictionCompositionIso inf_le_left).inv.app _ ≫
        (restrictAlongInclusion (inf_le_left : W ⊓ U ≤ W)).map
          (W.sheafRestrict.map ((TopCat.Sheaf.pushforward A W.ofHomVal).map g)) :=
    (sheafRestrictionCompositionIso inf_le_left).inv.naturality _
  rw [reassoc_of% n₁, reassoc_of% n₂, ← Functor.map_comp,
    sheafRestrictPushforwardIso_hom_naturality, Functor.map_comp,
    restrictAlongInclusion_map_sheafRestrictPushforwardLift_assoc]

/-- Every morphism `a` from a sheaf on `U` to the restriction to `U` of the pushforward of `G` is
the lift of its restriction to `W ⊓ U`, read as in
`restrictAlongInclusion_map_sheafRestrictPushforwardLift`. -/
lemma sheafRestrictPushforwardLift_restrictAlongInclusion_map
    (a : F ⟶ U.sheafRestrict.obj ((TopCat.Sheaf.pushforward A W.ofHomVal).obj G)) :
    sheafRestrictPushforwardLift ((restrictAlongInclusion (inf_le_right : W ⊓ U ≤ U)).map a ≫
        (sheafRestrictionCompositionIso inf_le_right).hom.app _ ≫
        (sheafRestrictionCompositionIso inf_le_left).inv.app _ ≫
        (restrictAlongInclusion inf_le_left).map (W.sheafRestrictPushforwardIso G).hom) = a := by
  refine sheafRestrict_pushforward_hom_ext ((cancel_mono ((sheafRestrictionCompositionIso
    inf_le_right).app _ ≪≫ ((sheafRestrictionCompositionIso inf_le_left).app _).symm ≪≫
    (restrictAlongInclusion inf_le_left).mapIso (W.sheafRestrictPushforwardIso G)).hom).1 ?_)
  simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom,
    restrictAlongInclusion_map_sheafRestrictPushforwardLift]

end Lift

end TopologicalSpace.Opens

end
