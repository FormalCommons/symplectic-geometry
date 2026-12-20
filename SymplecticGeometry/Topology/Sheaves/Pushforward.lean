/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Sheaves.Functors
import Mathlib.CategoryTheory.Sites.Equivalence
import TauCeti.Topology.Sheaves.Homeomorph

/-!
# Sections of the pushforward of a sheaf

For a continuous map `f : X ⟶ Y` and a sheaf `F` on `X`, the sections of the pushforward `f_* F`
over an open set `U` of `Y` are, by definition, the sections of `F` over `f⁻¹ U`. This file names
that identification, and that of the underlying presheaves, so that statements which mix the two
objects typecheck without unfolding `TopCat.Sheaf.pushforward`. Through it, it also gives the
identifications of pushforwards along equal maps, along the identity, and along a composite.

## Main declarations

* `TopCat.Sheaf.pushforwardObjObjIso`: the identification of the sections of `f_* F` over `U` with
  those of `F` over `f⁻¹ U`, whose two components are identities
  (`TopCat.Sheaf.pushforwardObjObjIso_hom_def`, `TopCat.Sheaf.pushforwardObjObjIso_inv_def`), and
  its naturality in `U` (`TopCat.Sheaf.pushforwardObjObjIso_hom_naturality`) and in the sheaf
  (`TopCat.Sheaf.pushforward_map_hom_app_comp_pushforwardObjObjIso_hom`).
* `TopCat.Sheaf.pushforwardObjIso`: the identification of the underlying presheaf of `f_* F` with
  the pushforward of the underlying presheaf of `F`.
* `TopCat.Sheaf.pushforwardEq`, `TopCat.Sheaf.pushforwardId` and `TopCat.Sheaf.pushforwardComp`:
  the identifications `f_* F ≅ g_* F` for `f = g`, `(𝟙 X)_* F ≅ F` and `(f ≫ g)_* F ≅ g_* f_* F`,
  sheaf versions of Mathlib's `TopCat.Presheaf.pushforwardEq`, `TopCat.Presheaf.Pushforward.id`
  and `TopCat.Presheaf.Pushforward.comp`. Their components, read through
  `TopCat.Sheaf.pushforwardObjObjIso`, are restrictions of `F`; unlike Mathlib's component
  lemmas, these statements typecheck without unfolding `TopCat.Sheaf.pushforward`.
* `TopCat.Sheaf.pushforwardCompPushforwardIso`: for a commutative square
  `f₁ ≫ g₁ = f₂ ≫ g₂` of continuous maps, the natural isomorphism between the composites
  `g₁_* ∘ f₁_*` and `g₂_* ∘ f₂_*` of pushforward functors, given by Mathlib's
  `CategoryTheory.Functor.sheafPushforwardContinuousIso`; its components, read through
  `TopCat.Sheaf.pushforwardObjObjIso`, are restrictions.
* `TopCat.Sheaf.sheafEquivOfIso`: the equivalence of sheaf categories given by an isomorphism of
  spaces, the sheaf version of Mathlib's `TopCat.Presheaf.presheafEquivOfIso`. Its functor is the
  pushforward (`TopCat.Sheaf.sheafEquivOfIso_functor`), which is therefore an equivalence, and
  its inverse the pushforward along the inverse (`TopCat.Sheaf.sheafEquivOfIso_inverse`). It is
  Mathlib's `CategoryTheory.Equivalence.sheafCongr` for the equivalence of the categories of open
  subsets given by the homeomorphism, which Tau Ceti's instance
  `Homeomorph.opensCongr_isDenseSubsite` makes available.
-/

public section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace TopCat.Sheaf

section Pushforward

variable {C : Type*} [Category* C] {X Y : TopCat.{u}}

/-- The sections of the pushforward `f_* F` of a sheaf over `U` are the sections of `F` over
`f⁻¹ U`. The two objects are equal by definition; the isomorphism names the identification, so
that statements that mix them typecheck without unfolding `TopCat.Sheaf.pushforward`. -/
def pushforwardObjObjIso (f : X ⟶ Y) (F : X.Sheaf C) (U : Opens Y) :
    ((pushforward C f).obj F).obj.obj (op U) ≅ F.obj.obj (op ((Opens.map f).obj U)) :=
  Iso.refl _

/-- The identification `pushforwardObjObjIso` is the identity of the sections of `F` over
`f⁻¹ U`. -/
theorem pushforwardObjObjIso_hom_def (f : X ⟶ Y) (F : X.Sheaf C) (U : Opens Y) :
    (pushforwardObjObjIso f F U).hom = 𝟙 (F.obj.obj (op ((Opens.map f).obj U))) := (rfl)

/-- The inverse of the identification `pushforwardObjObjIso` is the identity of the sections of
`F` over `f⁻¹ U`. -/
theorem pushforwardObjObjIso_inv_def (f : X ⟶ Y) (F : X.Sheaf C) (U : Opens Y) :
    (pushforwardObjObjIso f F U).inv = 𝟙 (F.obj.obj (op ((Opens.map f).obj U))) := (rfl)

/-- The underlying presheaf of the pushforward `f_* F` of a sheaf is the pushforward of the
underlying presheaf of `F`. The two are equal by definition; the isomorphism names the
identification, so that a morphism into the sheaf `f_* F` can be composed into a morphism of
presheaves into `f_* F.obj` without unfolding `TopCat.Sheaf.pushforward`. -/
def pushforwardObjIso (f : X ⟶ Y) (F : X.Sheaf C) :
    ((pushforward C f).obj F).obj ≅ (Presheaf.pushforward C f).obj F.obj :=
  Iso.refl _

/-- The identification `pushforwardObjIso` is the identity of the presheaf `f_* F.obj`. -/
theorem pushforwardObjIso_hom_def (f : X ⟶ Y) (F : X.Sheaf C) :
    (pushforwardObjIso f F).hom = 𝟙 ((Presheaf.pushforward C f).obj F.obj) := (rfl)

/-- The inverse of the identification `pushforwardObjIso` is the identity of the presheaf
`f_* F.obj`. -/
theorem pushforwardObjIso_inv_def (f : X ⟶ Y) (F : X.Sheaf C) :
    (pushforwardObjIso f F).inv = 𝟙 ((Presheaf.pushforward C f).obj F.obj) := (rfl)

/-- On sections over `U`, the identification `TopCat.Sheaf.pushforwardObjIso` is
`TopCat.Sheaf.pushforwardObjObjIso`. -/
theorem pushforwardObjIso_hom_app (f : X ⟶ Y) (F : X.Sheaf C) (U : Opens Y) :
    (pushforwardObjIso f F).hom.app (op U) = (pushforwardObjObjIso f F U).hom :=
  (rfl)

/-- The identification of the sections of `f_* F` over `U` with those of `F` over `f⁻¹ U` is
natural: it takes the restriction maps of `f_* F` to those of `F`. -/
@[reassoc]
theorem pushforwardObjObjIso_hom_naturality (f : X ⟶ Y) (F : X.Sheaf C) {U V : Opens Y}
    (i : op U ⟶ op V) :
    ((pushforward C f).obj F).obj.map i ≫ (pushforwardObjObjIso f F V).hom =
      (pushforwardObjObjIso f F U).hom ≫ F.obj.map ((Opens.map f).op.map i) := by
  simp [pushforwardObjObjIso_hom_def]

/-- The identification `TopCat.Sheaf.pushforwardObjObjIso` is natural in the sheaf: it takes the
component over `U` of the pushforward of a morphism `α` to the component of `α` over `f⁻¹ U`. -/
@[reassoc]
theorem pushforward_map_hom_app_comp_pushforwardObjObjIso_hom (f : X ⟶ Y) {F F' : X.Sheaf C}
    (α : F ⟶ F') (U : Opens Y) :
    ((pushforward C f).map α).hom.app (op U) ≫ (pushforwardObjObjIso f F' U).hom =
      (pushforwardObjObjIso f F U).hom ≫ α.hom.app (op ((Opens.map f).obj U)) :=
  -- both sides are the component of `α` over `f⁻¹ U`, up to identities that hold only after
  -- unfolding the pushforward
  (Category.comp_id _).trans (Category.id_comp _).symm

/-- An equality `f = g` of continuous maps identifies the pushforwards `f_* F` and `g_* F` of a
sheaf: on sections over `U`, it is the restriction of `F` along `g⁻¹ U = f⁻¹ U`, read through
`TopCat.Sheaf.pushforwardObjObjIso`. This is the sheaf version of Mathlib's
`TopCat.Presheaf.pushforwardEq`. -/
def pushforwardEq {f g : X ⟶ Y} (h : f = g) (F : X.Sheaf C) :
    (pushforward C f).obj F ≅ (pushforward C g).obj F :=
  ObjectProperty.isoMk _ <| NatIso.ofComponents
    (fun (U : (Opens Y)ᵒᵖ) ↦ pushforwardObjObjIso f F U.unop ≪≫
      F.obj.mapIso (eqToIso (congrArg op (congrArg (fun k ↦ (Opens.map k).obj U.unop) h))) ≪≫
        (pushforwardObjObjIso g F U.unop).symm)
    fun {U V} i ↦ by
      rw [← cancel_mono (pushforwardObjObjIso g F V.unop).hom]
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, eqToIso.hom, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, pushforwardObjObjIso_hom_naturality_assoc,
        pushforwardObjObjIso_hom_naturality, Iso.inv_hom_id_assoc, ← Functor.map_comp]
      exact congrArg (_ ≫ ·) (congrArg _ (Subsingleton.elim _ _))

/-- On sections over `U`, read through `TopCat.Sheaf.pushforwardObjObjIso`, the identification
`pushforwardEq h F : f_* F ≅ g_* F` is the restriction of `F` along `g⁻¹ U = f⁻¹ U`. -/
@[reassoc]
theorem pushforwardEq_hom_hom_app_comp_pushforwardObjObjIso_hom {f g : X ⟶ Y} (h : f = g)
    (F : X.Sheaf C) (U : Opens Y) :
    (pushforwardEq h F).hom.hom.app (op U) ≫ (pushforwardObjObjIso g F U).hom =
      (pushforwardObjObjIso f F U).hom ≫
        F.obj.map (eqToHom (congrArg op (congrArg (fun k ↦ (Opens.map k).obj U) h))) := by
  rw [pushforwardEq, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom]
  simp only [NatIso.ofComponents_hom_app, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    eqToIso.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- On sections over `U`, read through `TopCat.Sheaf.pushforwardObjObjIso`, the inverse of the
identification `pushforwardEq h F : f_* F ≅ g_* F` is the restriction of `F` along
`f⁻¹ U = g⁻¹ U`. -/
@[reassoc]
theorem pushforwardEq_inv_hom_app_comp_pushforwardObjObjIso_hom {f g : X ⟶ Y} (h : f = g)
    (F : X.Sheaf C) (U : Opens Y) :
    (pushforwardEq h F).inv.hom.app (op U) ≫ (pushforwardObjObjIso f F U).hom =
      (pushforwardObjObjIso g F U).hom ≫
        F.obj.map (eqToHom (congrArg op (congrArg (fun k ↦ (Opens.map k).obj U) h.symm))) := by
  rw [pushforwardEq, ObjectProperty.isoMk_inv, ObjectProperty.homMk_hom]
  simp only [NatIso.ofComponents_inv_app, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv,
    eqToIso.inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The pushforward `(𝟙 X)_* F` of a sheaf along the identity is `F`: on sections over `U`, the
identification is the restriction of `F` along `U = (𝟙 X)⁻¹ U`, read through
`TopCat.Sheaf.pushforwardObjObjIso`. This is the sheaf version of Mathlib's
`TopCat.Presheaf.Pushforward.id`. -/
def pushforwardId (F : X.Sheaf C) : (pushforward C (𝟙 X)).obj F ≅ F :=
  ObjectProperty.isoMk _ <| NatIso.ofComponents
    (fun (U : (Opens X)ᵒᵖ) ↦ pushforwardObjObjIso (𝟙 X) F U.unop ≪≫
      F.obj.mapIso (eqToIso (congrArg op (Opens.map_id_obj U.unop))))
    fun {U V} i ↦ by
      simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Category.assoc,
        pushforwardObjObjIso_hom_naturality_assoc, ← Functor.map_comp]
      exact congrArg (_ ≫ ·) (congrArg _ (Subsingleton.elim _ _))

/-- On sections over `U`, read through `TopCat.Sheaf.pushforwardObjObjIso`, the identification
`pushforwardId F : (𝟙 X)_* F ≅ F` is the restriction of `F` along `U = (𝟙 X)⁻¹ U`. -/
theorem pushforwardId_hom_hom_app (F : X.Sheaf C) (U : Opens X) :
    (pushforwardId F).hom.hom.app (op U) =
      (pushforwardObjObjIso (𝟙 X) F U).hom ≫
        F.obj.map (eqToHom (congrArg op (Opens.map_id_obj U))) := by
  rw [pushforwardId, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom]
  simp only [NatIso.ofComponents_hom_app, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]

/-- On sections over `U`, read through `TopCat.Sheaf.pushforwardObjObjIso`, the inverse of the
identification `pushforwardId F : (𝟙 X)_* F ≅ F` is the restriction of `F` along
`(𝟙 X)⁻¹ U = U`. -/
@[reassoc]
theorem pushforwardId_inv_hom_app_comp_pushforwardObjObjIso_hom (F : X.Sheaf C) (U : Opens X) :
    (pushforwardId F).inv.hom.app (op U) ≫ (pushforwardObjObjIso (𝟙 X) F U).hom =
      F.obj.map (eqToHom (congrArg op (Opens.map_id_obj U).symm)) := by
  rw [pushforwardId, ObjectProperty.isoMk_inv, ObjectProperty.homMk_hom]
  simp only [NatIso.ofComponents_inv_app, Iso.trans_inv, Functor.mapIso_inv, eqToIso.inv,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable {Z : TopCat.{u}}

/-- The pushforward `(f ≫ g)_* F` of a sheaf along a composite is the pushforward along `g` of
the pushforward along `f`: on sections over `U`, the identification is the restriction of `F`
along `f⁻¹ (g⁻¹ U) = (f ≫ g)⁻¹ U`, read through `TopCat.Sheaf.pushforwardObjObjIso`. This is the
sheaf version of Mathlib's `TopCat.Presheaf.Pushforward.comp`. -/
def pushforwardComp (f : X ⟶ Y) (g : Y ⟶ Z) (F : X.Sheaf C) :
    (pushforward C (f ≫ g)).obj F ≅ (pushforward C g).obj ((pushforward C f).obj F) :=
  ObjectProperty.isoMk _ <| NatIso.ofComponents
    (fun (U : (Opens Z)ᵒᵖ) ↦ pushforwardObjObjIso (f ≫ g) F U.unop ≪≫
      F.obj.mapIso (eqToIso (congrArg op (Opens.map_comp_obj f g U.unop))) ≪≫
        (pushforwardObjObjIso f F ((Opens.map g).obj U.unop)).symm ≪≫
          (pushforwardObjObjIso g _ U.unop).symm)
    fun {U V} i ↦ by
      rw [← cancel_mono (pushforwardObjObjIso g _ V.unop).hom,
        ← cancel_mono (pushforwardObjObjIso f F ((Opens.map g).obj V.unop)).hom]
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, eqToIso.hom, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, pushforwardObjObjIso_hom_naturality_assoc,
        pushforwardObjObjIso_hom_naturality, Iso.inv_hom_id_assoc, ← Functor.map_comp]
      exact congrArg (_ ≫ ·) (congrArg _ (Subsingleton.elim _ _))

/-- On sections over `U`, read through `TopCat.Sheaf.pushforwardObjObjIso`, the identification
`pushforwardComp f g F : (f ≫ g)_* F ≅ g_* f_* F` is the restriction of `F` along
`f⁻¹ (g⁻¹ U) = (f ≫ g)⁻¹ U`. -/
@[reassoc]
theorem pushforwardComp_hom_hom_app_comp_pushforwardObjObjIso_hom (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : X.Sheaf C) (U : Opens Z) :
    (pushforwardComp f g F).hom.hom.app (op U) ≫ (pushforwardObjObjIso g _ U).hom ≫
        (pushforwardObjObjIso f F ((Opens.map g).obj U)).hom =
      (pushforwardObjObjIso (f ≫ g) F U).hom ≫
        F.obj.map (eqToHom (congrArg op (Opens.map_comp_obj f g U))) := by
  rw [pushforwardComp, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom]
  simp only [NatIso.ofComponents_hom_app, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    eqToIso.hom, Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id]

/-- On sections over `U`, read through `TopCat.Sheaf.pushforwardObjObjIso`, the inverse of the
identification `pushforwardComp f g F : (f ≫ g)_* F ≅ g_* f_* F` is the restriction of `F` along
`(f ≫ g)⁻¹ U = f⁻¹ (g⁻¹ U)`. -/
@[reassoc]
theorem pushforwardComp_inv_hom_app_comp_pushforwardObjObjIso_hom (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : X.Sheaf C) (U : Opens Z) :
    (pushforwardComp f g F).inv.hom.app (op U) ≫ (pushforwardObjObjIso (f ≫ g) F U).hom =
      (pushforwardObjObjIso g _ U).hom ≫ (pushforwardObjObjIso f F ((Opens.map g).obj U)).hom ≫
        F.obj.map (eqToHom (congrArg op (Opens.map_comp_obj f g U).symm)) := by
  rw [pushforwardComp, ObjectProperty.isoMk_inv, ObjectProperty.homMk_hom]
  simp only [NatIso.ofComponents_inv_app, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv,
    eqToIso.inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- On sections over `U`, read through `TopCat.Sheaf.pushforwardObjObjIso`, the pushforward along
`g` of a morphism `α : F ⟶ f_* H`, followed by the inverse of the identification
`pushforwardComp f g H : (f ≫ g)_* H ≅ g_* f_* H`, is the component of `α` over `g⁻¹ U`. -/
@[reassoc]
theorem pushforward_map_comp_pushforwardComp_inv_hom_app_comp_pushforwardObjObjIso_hom
    (f : X ⟶ Y) (g : Y ⟶ Z) {F : Y.Sheaf C} {H : X.Sheaf C} (α : F ⟶ (pushforward C f).obj H)
    (U : Opens Z) :
    ((pushforward C g).map α ≫ (pushforwardComp f g H).inv).hom.app (op U) ≫
        (pushforwardObjObjIso (f ≫ g) H U).hom =
      (pushforwardObjObjIso g F U).hom ≫ α.hom.app (op ((Opens.map g).obj U)) ≫
        (pushforwardObjObjIso f H ((Opens.map g).obj U)).hom := by
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc,
    pushforwardComp_inv_hom_app_comp_pushforwardObjObjIso_hom,
    pushforward_map_hom_app_comp_pushforwardObjObjIso_hom_assoc]
  -- `f⁻¹ (g⁻¹ U) = (f ≫ g)⁻¹ U` holds by definition, so the restriction is an identity
  exact congrArg (_ ≫ _ ≫ ·) ((congrArg (_ ≫ ·) (H.obj.map_id _)).trans (Category.comp_id _))

variable {Y' : TopCat.{u}}

variable (C) in
/-- For a commutative square `f₁ ≫ g₁ = f₂ ≫ g₂` of continuous maps out of `X` into `Z`, pushing
a sheaf forward along `f₁` and then `g₁` is the same as pushing it forward along `f₂` and then
`g₂`, naturally in the sheaf. It is Mathlib's `CategoryTheory.Functor.sheafPushforwardContinuousIso`
for the isomorphism `TopologicalSpace.Opens.mapIso` of preimage functors; on sections, it is a
restriction of the sheaf
(`TopCat.Sheaf.pushforwardCompPushforwardIso_hom_app_hom_app_comp_pushforwardObjObjIso_hom`). -/
def pushforwardCompPushforwardIso {f₁ : X ⟶ Y} {g₁ : Y ⟶ Z} {f₂ : X ⟶ Y'} {g₂ : Y' ⟶ Z}
    (h : f₁ ≫ g₁ = f₂ ≫ g₂) :
    pushforward C f₁ ⋙ pushforward C g₁ ≅ pushforward C f₂ ⋙ pushforward C g₂ :=
  Functor.sheafPushforwardContinuousIso (Opens.mapIso _ _ h) _ _ _

variable (C) in
theorem pushforwardCompPushforwardIso_def {f₁ : X ⟶ Y} {g₁ : Y ⟶ Z} {f₂ : X ⟶ Y'}
    {g₂ : Y' ⟶ Z} (h : f₁ ≫ g₁ = f₂ ≫ g₂) :
    pushforwardCompPushforwardIso C h =
      Functor.sheafPushforwardContinuousIso (Opens.mapIso _ _ h) _ _ _ :=
  (rfl)

/-- On sections over `W`, read through `TopCat.Sheaf.pushforwardObjObjIso`, the identification
`pushforwardCompPushforwardIso C h` at a sheaf `F` is the restriction of `F` along
`f₁⁻¹ (g₁⁻¹ W) = f₂⁻¹ (g₂⁻¹ W)`. -/
@[reassoc]
theorem pushforwardCompPushforwardIso_hom_app_hom_app_comp_pushforwardObjObjIso_hom
    {f₁ : X ⟶ Y} {g₁ : Y ⟶ Z} {f₂ : X ⟶ Y'}
    {g₂ : Y' ⟶ Z} (h : f₁ ≫ g₁ = f₂ ≫ g₂) (F : X.Sheaf C) (W : Opens Z) :
    ((pushforwardCompPushforwardIso C h).hom.app F).hom.app (op W) ≫
        (pushforwardObjObjIso g₂ _ W).hom ≫ (pushforwardObjObjIso f₂ F _).hom =
      (pushforwardObjObjIso g₁ _ W).hom ≫ (pushforwardObjObjIso f₁ F _).hom ≫
        F.obj.map (eqToHom (by rw [← Opens.map_comp_obj, ← Opens.map_comp_obj, h])) := by
  -- the component is the restriction along `Opens.mapIso`; any two morphisms of opens agree
  have e : ((Opens.mapIso _ _ h).inv.app W).op = eqToHom (by rw [h]) :=
    Subsingleton.elim _ _
  rw [pushforwardCompPushforwardIso_def, Functor.sheafPushforwardContinuousIso_hom,
    Functor.sheafPushforwardContinuousNatTrans_app_hom, Functor.whiskerRight_app, NatTrans.op_app,
    e]
  simp [pushforwardObjObjIso_hom_def]

/-- On sections over `W`, read through `TopCat.Sheaf.pushforwardObjObjIso`, the inverse of the
identification `pushforwardCompPushforwardIso C h` at a sheaf `F` is the restriction of `F` along
`f₂⁻¹ (g₂⁻¹ W) = f₁⁻¹ (g₁⁻¹ W)`. -/
@[reassoc]
theorem pushforwardCompPushforwardIso_inv_app_hom_app_comp_pushforwardObjObjIso_hom
    {f₁ : X ⟶ Y} {g₁ : Y ⟶ Z} {f₂ : X ⟶ Y'}
    {g₂ : Y' ⟶ Z} (h : f₁ ≫ g₁ = f₂ ≫ g₂) (F : X.Sheaf C) (W : Opens Z) :
    ((pushforwardCompPushforwardIso C h).inv.app F).hom.app (op W) ≫
        (pushforwardObjObjIso g₁ _ W).hom ≫ (pushforwardObjObjIso f₁ F _).hom =
      (pushforwardObjObjIso g₂ _ W).hom ≫ (pushforwardObjObjIso f₂ F _).hom ≫
        F.obj.map (eqToHom (by rw [← Opens.map_comp_obj, ← Opens.map_comp_obj, h])) := by
  -- the component is the restriction along `Opens.mapIso`; any two morphisms of opens agree
  have e : ((Opens.mapIso _ _ h).hom.app W).op = eqToHom (by rw [h]) :=
    Subsingleton.elim _ _
  rw [pushforwardCompPushforwardIso_def, Functor.sheafPushforwardContinuousIso_inv,
    Functor.sheafPushforwardContinuousNatTrans_app_hom, Functor.whiskerRight_app, NatTrans.op_app,
    e]
  simp [pushforwardObjObjIso_hom_def]

end Pushforward

variable {X Y : TopCat.{u}}

/-- The equivalence `X.Sheaf C ≌ Y.Sheaf C` of categories of sheaves given by an isomorphism
`H : X ≅ Y` of topological spaces. Its functor is the pushforward along `H.hom`
(`TopCat.Sheaf.sheafEquivOfIso_functor`). This is the sheaf version of Mathlib's
`TopCat.Presheaf.presheafEquivOfIso`. -/
noncomputable def sheafEquivOfIso (H : X ≅ Y) (C : Type*) [Category* C] :
    X.Sheaf C ≌ Y.Sheaf C :=
  (homeoOfIso H).opensCongr.equivalence.sheafCongr (Opens.grothendieckTopology X)
    (Opens.grothendieckTopology Y) C

/-- The functor of `TopCat.Sheaf.sheafEquivOfIso H C` is the pushforward along `H.hom`. -/
@[simp]
theorem sheafEquivOfIso_functor (H : X ≅ Y) (C : Type*) [Category* C] :
    (sheafEquivOfIso H C).functor = pushforward C H.hom :=
  (rfl)

/-- The inverse of `TopCat.Sheaf.sheafEquivOfIso H C` is the pushforward along `H.inv`. -/
@[simp]
theorem sheafEquivOfIso_inverse (H : X ≅ Y) (C : Type*) [Category* C] :
    (sheafEquivOfIso H C).inverse = pushforward C H.inv :=
  (rfl)

/-- The pushforward of sheaves along an isomorphism of topological spaces is an equivalence.

The spaces are written `TopCat.of X` and `TopCat.of Y` so that instance search finds this for
any two spaces: `TopCat.of X` unifies with every `X : TopCat`, while a space written `TopCat.of Z`
does not match an instance stated for `X Y : TopCat`, whose key records the carrier of a space
as a projection. -/
instance isEquivalence_pushforward_of_isIso {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (f : TopCat.of X ⟶ TopCat.of Y) [IsIso f] (C : Type*) [Category* C] :
    (pushforward C f).IsEquivalence :=
  sheafEquivOfIso_functor (asIso f) C ▸ (sheafEquivOfIso (asIso f) C).isEquivalence_functor

end TopCat.Sheaf

end
