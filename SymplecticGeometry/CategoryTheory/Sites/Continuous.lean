/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.Whiskering

/-!
# Composing a sheaf with a functor commutes with the pushforward along a continuous functor

Let `F : C ⥤ D` be a functor that is continuous for Grothendieck topologies `J` on `C` and `K` on
`D`, and let `G : A ⥤ B` be a functor that sends sheaves to sheaves for both topologies. For a
sheaf `P` on `D` with values in `A`, both `G ∘ F_* P` and `F_* (G ∘ P)` are the presheaf
`F.op ⋙ P.obj ⋙ G` on `C`, with the same restriction maps. This file names the resulting
isomorphism between the functors `F.sheafPushforwardContinuous A J K ⋙ sheafCompose J G` and
`sheafCompose K G ⋙ F.sheafPushforwardContinuous B J K`, which is the identity on sections.

Mathlib's `TopCat.Sheaf.pushforward` along a continuous map `f` is the functor
`sheafPushforwardContinuous` of `TopologicalSpace.Opens.map f`, and Mathlib's
`TopologicalSpace.Opens.sheafRestrict` to an open set `U` is that of the functor
`IsOpenMap.functor` of the inclusion of `U`, so this isomorphism covers both cases;
`SymplecticGeometry.Topology.Sheaves.Compose.Basic` reads it on the sections of a pushforward and on
the stalks of a restriction. Mathlib's
`CategoryTheory.Functor.sheafPushforwardContinuousCompSheafToPresheafIso` is the analogous
identity for the forgetful functor `sheafToPresheaf` in place of `sheafCompose`.

## Main declarations

* `CategoryTheory.Functor.sheafPushforwardContinuousCompSheafComposeIso`: the isomorphism
  `G ∘ F_* P ≅ F_* (G ∘ P)`, natural in `P`, with its components on sections
  (`CategoryTheory.Functor.sheafPushforwardContinuousCompSheafComposeIso_hom_app_hom_app`,
  `CategoryTheory.Functor.sheafPushforwardContinuousCompSheafComposeIso_inv_app_hom_app`), and
  the forms of these that cancel it against a following morphism
  (`CategoryTheory.Functor.sheafPushforwardContinuousCompSheafComposeIso_hom_app_hom_app_comp`,
  `CategoryTheory.Functor.sheafPushforwardContinuousCompSheafComposeIso_inv_app_hom_app_comp`).
-/

public section

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {A : Type u₃} [Category.{v₃} A] {B : Type u₄} [Category.{v₄} B]
  (F : C ⥤ D) (G : A ⥤ B) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [F.IsContinuous J K] [J.HasSheafCompose G] [K.HasSheafCompose G]

/-- Composing a sheaf with a functor `G` commutes with the pushforward along a continuous functor
`F`: for a sheaf `P` on `D`, the sheaves `G ∘ F_* P` and `F_* (G ∘ P)` on `C` both have the
sections `G(P(F X))` over `X`, and the isomorphism is the identity on them
(`sheafPushforwardContinuousCompSheafComposeIso_hom_app_hom_app`). -/
noncomputable def sheafPushforwardContinuousCompSheafComposeIso :
    F.sheafPushforwardContinuous A J K ⋙ sheafCompose J G ≅
      sheafCompose K G ⋙ F.sheafPushforwardContinuous B J K :=
  -- Both composites send a morphism `α` to the morphism `G(α_{F X})` on sections over `X`.
  Iso.refl _

/-- The isomorphism `sheafPushforwardContinuousCompSheafComposeIso` is the identity of the functor
`P ↦ G ∘ F_* P`. -/
theorem sheafPushforwardContinuousCompSheafComposeIso_def :
    F.sheafPushforwardContinuousCompSheafComposeIso G J K = Iso.refl _ :=
  (rfl)

/-- On sections over `X`, the isomorphism `sheafPushforwardContinuousCompSheafComposeIso` at a
sheaf `P` is the identity of `G(P(F X))`. -/
@[simp]
theorem sheafPushforwardContinuousCompSheafComposeIso_hom_app_hom_app (P : Sheaf K A)
    (X : Cᵒᵖ) :
    ((F.sheafPushforwardContinuousCompSheafComposeIso G J K).hom.app P).hom.app X =
      𝟙 (G.obj (P.obj.obj (Opposite.op (F.obj X.unop)))) := by
  rw [sheafPushforwardContinuousCompSheafComposeIso_def]
  -- `rfl`: the right side names the object `G(P(F X))` in the form `simp` puts it in, while the
  -- left side reaches that object through the sections of `F.sheafPushforwardContinuous A J K`.
  rfl

/-- On sections over `X`, the inverse of the isomorphism
`sheafPushforwardContinuousCompSheafComposeIso` at a sheaf `P` is the identity of `G(P(F X))`. -/
@[simp]
theorem sheafPushforwardContinuousCompSheafComposeIso_inv_app_hom_app (P : Sheaf K A)
    (X : Cᵒᵖ) :
    ((F.sheafPushforwardContinuousCompSheafComposeIso G J K).inv.app P).hom.app X =
      𝟙 (G.obj (P.obj.obj (Opposite.op (F.obj X.unop)))) := by
  rw [sheafPushforwardContinuousCompSheafComposeIso_def]
  -- `rfl`: as in `sheafPushforwardContinuousCompSheafComposeIso_hom_app_hom_app`.
  rfl

/-- Precomposing a morphism out of the sections over `X` of `F_* (G ∘ P)` with the isomorphism
`sheafPushforwardContinuousCompSheafComposeIso` at a sheaf `P`, on those sections, leaves it
unchanged. -/
theorem sheafPushforwardContinuousCompSheafComposeIso_hom_app_hom_app_comp (P : Sheaf K A)
    (X : Cᵒᵖ) {Z : B}
    (g : ((sheafCompose K G ⋙ F.sheafPushforwardContinuous B J K).obj P).obj.obj X ⟶ Z) :
    ((F.sheafPushforwardContinuousCompSheafComposeIso G J K).hom.app P).hom.app X ≫ g = g := by
  rw [sheafPushforwardContinuousCompSheafComposeIso_def, Iso.refl_hom, NatTrans.id_app,
    ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app]
  -- `exact`: the identity left here is that of the sections of the source of the isomorphism,
  -- which are those of the target, `g`'s domain, only up to unfolding the two composites.
  exact Category.id_comp g

/-- Precomposing a morphism out of the sections over `X` of `G ∘ F_* P` with the inverse of the
isomorphism `sheafPushforwardContinuousCompSheafComposeIso` at a sheaf `P`, on those sections,
leaves it unchanged. -/
theorem sheafPushforwardContinuousCompSheafComposeIso_inv_app_hom_app_comp (P : Sheaf K A)
    (X : Cᵒᵖ) {Z : B}
    (g : ((F.sheafPushforwardContinuous A J K ⋙ sheafCompose J G).obj P).obj.obj X ⟶ Z) :
    ((F.sheafPushforwardContinuousCompSheafComposeIso G J K).inv.app P).hom.app X ≫ g = g := by
  rw [sheafPushforwardContinuousCompSheafComposeIso_def, Iso.refl_inv, NatTrans.id_app,
    ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app]
  -- `exact`: as in `sheafPushforwardContinuousCompSheafComposeIso_hom_app_hom_app_comp`.
  exact Category.id_comp g

end CategoryTheory.Functor

end
