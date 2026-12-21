/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Sites.Whiskering
public import Mathlib.Topology.Sheaves.Stalks
public import SymplecticGeometry.CategoryTheory.Sites.Continuous
public import SymplecticGeometry.Topology.Sheaves.Pushforward
public import SymplecticGeometry.Topology.Sheaves.Restrict

/-!
# Stalks, pushforwards and restrictions of a sheaf composed with a functor

For a functor `G : A ⥤ B` and a presheaf `F` on a space `X` with values in `A`, the presheaf
`F ⋙ G` has the stalk `G(F_x)` at `x` whenever `G` preserves the colimits that define stalks at
`x`, for instance when `G` preserves filtered colimits: the stalk of `F ⋙ G` is the colimit of
`G` applied to the diagram whose colimit is `F_x`, and the isomorphism is Mathlib's
`CategoryTheory.Limits.preservesColimitIso`. This file names it, with its germ lemma and its
naturality in the presheaf. For a sheaf `F`, the underlying presheaf of Mathlib's composite
`(CategoryTheory.sheafCompose _ G).obj F` is `F.obj ⋙ G`, so the same isomorphism gives its
stalks.

The main example is the twist `Hom(L, F)` of a sheaf `F` of modules over a commutative ring `k`
by a `k`-module `L`, the sheaf `(sheafCompose _ (ihom (ModuleCat.of k L))).obj F` whose sections
over `U` are the linear maps `L ⟶ F(U)`. When `L` is finitely presented, for instance finite and
free, `ihom L` preserves filtered colimits (`ModuleCat.preservesFilteredColimits_ihom`), so the
stalk of `Hom(L, F)` at `x` is `Hom(L, F_x)`, the germ of `φ : L ⟶ F(U)` going to the map
`l ↦ germ_x (φ l)`.

Composing a sheaf with `G` also commutes with the pushforward along a continuous map `f`: both
`G ∘ f_* F` and `f_* (G ∘ F)` have the sections `G(F(f⁻¹ U))` over `U`, with the same
restriction maps, and the isomorphism is the identity on sections. The same holds for the
restriction to an open set `U` of `X`: `G ∘ F|_U` and `(G ∘ F)|_U` both have the sections
`G(F(V))` over an open `V` of `U`. At a point `x` of `U`, both stalks are `G(F_x)`, through
`stalkCompIso` and `TopologicalSpace.Opens.sheafRestrictStalkIso`, and the isomorphism is the
identity there too.

Both isomorphisms are instances of
`CategoryTheory.Functor.sheafPushforwardContinuousCompSheafComposeIso`, from
`SymplecticGeometry.CategoryTheory.Sites.Continuous`: Mathlib's pushforward along `f` is the
`sheafPushforwardContinuous` of `Opens.map f`, and its restriction to `U` is that of the functor
`IsOpenMap.functor` of the inclusion of `U`. This file states them, with their lemmas on
sections, in terms of `TopCat.Sheaf.pushforward` and `TopologicalSpace.Opens.sheafRestrict`.

## Main declarations

* `TopCat.Presheaf.stalkCompIso`: the isomorphism `(F ⋙ G)_x ≅ G(F_x)`, with its germ lemma
  `TopCat.Presheaf.germ_stalkCompIso_hom` and its naturality.
* `TopCat.Presheaf.stalkCompIso_ihom_hom_germ_apply`: the isomorphism on germs for the twist
  `F ⋙ ihom L` of a presheaf of modules by a module.
* `TopCat.Sheaf.sheafComposePushforwardIso`: the isomorphism `G ∘ f_* F ≅ f_* (G ∘ F)`, natural
  in `F`, which is the identity on sections
  (`TopCat.Sheaf.sheafComposePushforwardIso_hom_app_hom_app_comp_pushforwardObjObjIso_hom`).
* `TopologicalSpace.Opens.sheafComposeSheafRestrictIso`: the isomorphism `G ∘ F|_U ≅ (G ∘ F)|_U`,
  natural in `F`, which is the identity on sections
  (`TopologicalSpace.Opens.sheafComposeSheafRestrictIso_hom_app_hom_app`,
  `TopologicalSpace.Opens.sheafComposeSheafRestrictIso_inv_app_hom_app`) and on stalks
  (`TopologicalSpace.Opens.stalkFunctor_map_sheafComposeSheafRestrictIso_hom_app_hom`, and its
  form for the twist by a module,
  `TopologicalSpace.Opens.stalkFunctor_map_sheafComposeSheafRestrictIso_ihom_germ_apply`).
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite

universe v w u

namespace TopCat

section Stalk

variable {X : TopCat.{u}} {A : Type v} {B : Type w} [Category.{u} A] [Category.{u} B]
  [HasColimits A] [HasColimits B] (G : A ⥤ B) (x : X)
  [PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]

namespace Presheaf

/-- For a functor `G` that preserves the colimits defining stalks at `x`, the stalk at `x` of the
composite presheaf `F ⋙ G` is `G` applied to the stalk of `F`. -/
noncomputable def stalkCompIso (F : X.Presheaf A) : stalk (F ⋙ G) x ≅ G.obj (F.stalk x) :=
  (preservesColimitIso G ((OpenNhds.inclusion x).op ⋙ F)).symm

/-- The isomorphism `stalkCompIso` is the inverse of Mathlib's `preservesColimitIso` for the
diagram whose colimit is the stalk of `F` at `x`. -/
theorem stalkCompIso_def (F : X.Presheaf A) :
    stalkCompIso G x F = (preservesColimitIso G ((OpenNhds.inclusion x).op ⋙ F)).symm :=
  (rfl)

/-- The germ map of `F ⋙ G` over `U`, followed by `stalkCompIso`, is `G` applied to the germ map
of `F` over `U`. -/
@[reassoc (attr := simp)]
theorem germ_stalkCompIso_hom (F : X.Presheaf A) (U : Opens X) (hx : x ∈ U) :
    germ (F ⋙ G) U x hx ≫ (stalkCompIso G x F).hom = G.map (F.germ U x hx) := by
  rw [stalkCompIso_def, Iso.symm_hom]
  exact ι_preservesColimitIso_inv G ((OpenNhds.inclusion x).op ⋙ F) (op ⟨U, hx⟩)

/-- `G` applied to the germ map of `F` over `U`, followed by the inverse of `stalkCompIso`, is
the germ map of `F ⋙ G` over `U`. -/
@[reassoc (attr := simp)]
theorem germ_stalkCompIso_inv (F : X.Presheaf A) (U : Opens X) (hx : x ∈ U) :
    G.map (F.germ U x hx) ≫ (stalkCompIso G x F).inv = germ (F ⋙ G) U x hx := by
  rw [Iso.comp_inv_eq, germ_stalkCompIso_hom]

/-- The isomorphism `stalkCompIso` is natural in the presheaf. -/
@[reassoc]
theorem stalkCompIso_hom_naturality {F F' : X.Presheaf A} (α : F ⟶ F') :
    (stalkFunctor B x).map (Functor.whiskerRight α G) ≫ (stalkCompIso G x F').hom =
      (stalkCompIso G x F).hom ≫ G.map ((stalkFunctor A x).map α) := by
  refine stalk_hom_ext (F ⋙ G) fun U hx ↦ ?_
  rw [stalkFunctor_map_germ_assoc, Functor.whiskerRight_app, germ_stalkCompIso_hom,
    germ_stalkCompIso_hom_assoc, ← G.map_comp, ← G.map_comp, stalkFunctor_map_germ]

section Ihom

variable {k : Type u} [CommRing k] (L : ModuleCat.{u} k)
  [PreservesColimitsOfShape (OpenNhds x)ᵒᵖ (ihom L)]

/-- For the presheaf `Hom(L, F) = F ⋙ ihom L` of a presheaf `F` of `k`-modules and a `k`-module
`L`, the isomorphism `stalkCompIso` maps the germ at `x` of a section `φ : L ⟶ F(U)` to the
linear map `L ⟶ F_x`, `l ↦ germ_x (φ l)`. Its hypothesis holds for every finitely presented `L`,
by `ModuleCat.preservesFilteredColimits_ihom`. -/
theorem stalkCompIso_ihom_hom_germ_apply (F : X.Presheaf (ModuleCat.{u} k)) (U : Opens X)
    (hx : x ∈ U) (φ : (F ⋙ ihom L).obj (op U)) (l : L) :
    ((stalkCompIso (ihom L) x F).hom (germ (F ⋙ ihom L) U x hx φ)).hom l =
      F.germ U x hx ((φ : L ⟶ F.obj (op U)).hom l) := by
  rw [← ConcreteCategory.comp_apply, germ_stalkCompIso_hom]
  -- `ihom L` maps a morphism `g` to postcomposition with `g` (`ModuleCat.ihom_map_apply`).
  exact congrArg (fun ψ : L ⟶ F.stalk x ↦ ψ.hom l) (ModuleCat.ihom_map_apply _ φ)

end Ihom

end Presheaf

end Stalk

namespace Sheaf

section Pushforward

variable {A : Type v} {B : Type w} [Category* A] [Category* B] (G : A ⥤ B)
  {X Y : TopCat.{u}} (f : X ⟶ Y)
  [(Opens.grothendieckTopology X).HasSheafCompose G]
  [(Opens.grothendieckTopology Y).HasSheafCompose G]

/-- Composing a sheaf with a functor `G` commutes with the pushforward along a continuous map
`f`: the sheaves `G ∘ f_* F` and `f_* (G ∘ F)` both have the sections `G(F(f⁻¹ U))` over `U`, and
the isomorphism is the identity on them
(`sheafComposePushforwardIso_hom_app_hom_app_comp_pushforwardObjObjIso_hom`). -/
noncomputable def sheafComposePushforwardIso :
    pushforward A f ⋙ sheafCompose _ G ≅ sheafCompose _ G ⋙ pushforward B f :=
  (Opens.map f).sheafPushforwardContinuousCompSheafComposeIso G _ _

/-- The isomorphism `sheafComposePushforwardIso` is
`Functor.sheafPushforwardContinuousCompSheafComposeIso` for the functor `Opens.map f`, whose
`sheafPushforwardContinuous` is the pushforward along `f`. -/
theorem sheafComposePushforwardIso_def :
    sheafComposePushforwardIso G f =
      (Opens.map f).sheafPushforwardContinuousCompSheafComposeIso G _ _ :=
  (rfl)

/-- On sections over `U`, read through the identifications `pushforwardObjObjIso` of the
sections of a pushforward, the isomorphism `sheafComposePushforwardIso` at a sheaf `F` is the
identity of `G(F(f⁻¹ U))`. -/
@[reassoc]
theorem sheafComposePushforwardIso_hom_app_hom_app_comp_pushforwardObjObjIso_hom
    (F : X.Sheaf A) (U : Opens Y) :
    ((sheafComposePushforwardIso G f).hom.app F).hom.app (op U) ≫
        (pushforwardObjObjIso f ((sheafCompose _ G).obj F) U).hom =
      G.map (pushforwardObjObjIso f F U).hom := by
  rw [sheafComposePushforwardIso_def, pushforwardObjObjIso_hom_def, pushforwardObjObjIso_hom_def,
    Functor.sheafPushforwardContinuousCompSheafComposeIso_hom_app_hom_app]
  -- The two identities are those of `G(F(f⁻¹ U))`, written once through the pushforward
  -- `(Opens.map f).sheafPushforwardContinuous` and once without it, so `Category.id_comp` and
  -- `Functor.map_id` apply only up to unfolding the pushforward's sections, which `rw` and `simp`
  -- do not do; the steps are chained as terms.
  exact (Category.id_comp (𝟙 (G.obj (F.obj.obj (op ((Opens.map f).obj U)))))).trans
    (G.map_id _).symm

/-- On sections over `U`, read through the identifications `pushforwardObjObjIso` of the
sections of a pushforward, the inverse of the isomorphism `sheafComposePushforwardIso` at a sheaf
`F` is the identity of `G(F(f⁻¹ U))`. -/
@[reassoc]
theorem sheafComposePushforwardIso_inv_app_hom_app_comp_map_pushforwardObjObjIso_hom
    (F : X.Sheaf A) (U : Opens Y) :
    ((sheafComposePushforwardIso G f).inv.app F).hom.app (op U) ≫
        G.map (pushforwardObjObjIso f F U).hom =
      (pushforwardObjObjIso f ((sheafCompose _ G).obj F) U).hom := by
  rw [sheafComposePushforwardIso_def, pushforwardObjObjIso_hom_def, pushforwardObjObjIso_hom_def,
    Functor.sheafPushforwardContinuousCompSheafComposeIso_inv_app_hom_app]
  -- The two identities are those of `G(F(f⁻¹ U))`, written once through the pushforward
  -- `(Opens.map f).sheafPushforwardContinuous` and once without it, so `Category.id_comp` and
  -- `Functor.map_id` apply only up to unfolding the pushforward's sections, which `rw` and `simp`
  -- do not do; the steps are chained as terms.
  exact (Category.id_comp (G.map (𝟙 (F.obj.obj (op ((Opens.map f).obj U)))))).trans
    (G.map_id _)

end Pushforward

end Sheaf

end TopCat

namespace TopologicalSpace.Opens

section Restrict

variable {A : Type v} {B : Type w} [Category* A] [Category* B] (G : A ⥤ B)
  {X : TopCat.{u}} (U : Opens X)
  [(Opens.grothendieckTopology X).HasSheafCompose G]
  [(Opens.grothendieckTopology (TopCat.of U)).HasSheafCompose G]

/-- Composing a sheaf with a functor `G` commutes with restriction to an open set `U`: the
sheaves `G ∘ F|_U` and `(G ∘ F)|_U` both have the sections `G(F(V))` over an open `V` of `U`,
seen as an open of `X`, and the isomorphism is the identity on them
(`sheafComposeSheafRestrictIso_hom_app_hom_app`). -/
noncomputable def sheafComposeSheafRestrictIso :
    U.sheafRestrict ⋙ sheafCompose _ G ≅ sheafCompose _ G ⋙ U.sheafRestrict :=
  U.isOpenEmbedding_ofHom_val.functor.sheafPushforwardContinuousCompSheafComposeIso G _ _

/-- The isomorphism `sheafComposeSheafRestrictIso` is
`Functor.sheafPushforwardContinuousCompSheafComposeIso` for the functor `IsOpenMap.functor` of the
inclusion of `U`, whose `sheafPushforwardContinuous` is the restriction to `U`. -/
theorem sheafComposeSheafRestrictIso_def :
    sheafComposeSheafRestrictIso G U =
      U.isOpenEmbedding_ofHom_val.functor.sheafPushforwardContinuousCompSheafComposeIso G _ _ :=
  (rfl)

/-- On sections over an open `V` of `U`, the isomorphism `sheafComposeSheafRestrictIso` at a sheaf
`F` is the identity of `G(F|_U(V))`, which is `G(F(V))` with `V` seen as an open of `X`. -/
@[simp]
theorem sheafComposeSheafRestrictIso_hom_app_hom_app (F : X.Sheaf A) (V : Opens U) :
    ((sheafComposeSheafRestrictIso G U).hom.app F).hom.app (op V) = 𝟙 _ := by
  rw [sheafComposeSheafRestrictIso_def,
    Functor.sheafPushforwardContinuousCompSheafComposeIso_hom_app_hom_app]
  -- `rfl`: both sides are the identity of `G(F(V))`, written on the left through the functor
  -- `IsOpenMap.functor` of the inclusion of `U` and on the right through `U.sheafRestrict`, which
  -- is its `sheafPushforwardContinuous`; `rw` cannot pass between the two inside the type of the
  -- equation
  rfl

/-- On sections over an open `V` of `U`, the inverse of the isomorphism
`sheafComposeSheafRestrictIso` at a sheaf `F` is the identity of `(G ∘ F)|_U(V)`, which is
`G(F(V))` with `V` seen as an open of `X`. -/
@[simp]
theorem sheafComposeSheafRestrictIso_inv_app_hom_app (F : X.Sheaf A) (V : Opens U) :
    ((sheafComposeSheafRestrictIso G U).inv.app F).hom.app (op V) = 𝟙 _ := by
  rw [sheafComposeSheafRestrictIso_def,
    Functor.sheafPushforwardContinuousCompSheafComposeIso_inv_app_hom_app]
  -- `rfl`: both sides are the identity of `G(F(V))`, written on the left through the functor
  -- `IsOpenMap.functor` of the inclusion of `U` and on the right through `U.sheafRestrict`, which
  -- is its `sheafPushforwardContinuous`; `rw` cannot pass between the two inside the type of the
  -- equation
  rfl

end Restrict

section Stalk

variable {A : Type v} {B : Type w} [Category.{u} A] [Category.{u} B] [HasColimits A]
  [HasColimits B] (G : A ⥤ B) {X : TopCat.{u}} (U : Opens X)
  [(Opens.grothendieckTopology X).HasSheafCompose G]
  [(Opens.grothendieckTopology (TopCat.of U)).HasSheafCompose G] (x : U)
  [PreservesColimitsOfShape (OpenNhds (X := TopCat.of U) x)ᵒᵖ G]
  [PreservesColimitsOfShape (OpenNhds (x : X))ᵒᵖ G]

/-- At a point `x` of `U`, read the stalks of the restrictions to `U` as stalks on `X` through
`sheafRestrictStalkIso`, and the stalks of the composites with `G` as `G` applied to stalks
through `TopCat.Presheaf.stalkCompIso`: then the stalk map at `x` of the isomorphism
`sheafComposeSheafRestrictIso` at a sheaf `F` is the identity of `G(F_x)`. -/
@[reassoc]
theorem stalkFunctor_map_sheafComposeSheafRestrictIso_hom_app_hom (F : X.Sheaf A) :
    (TopCat.Presheaf.stalkFunctor B (X := TopCat.of U) x).map
        ((sheafComposeSheafRestrictIso G U).hom.app F).hom ≫
        (U.sheafRestrictStalkIso ((sheafCompose _ G).obj F) x).hom ≫
          (TopCat.Presheaf.stalkCompIso G (x : X) F.presheaf).hom =
      (TopCat.Presheaf.stalkCompIso G (X := TopCat.of U) x (U.sheafRestrict.obj F).obj).hom ≫
        G.map (U.sheafRestrictStalkIso F x).hom := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun W hx ↦ ?_
  rw [TopCat.Presheaf.stalkFunctor_map_germ_assoc, sheafComposeSheafRestrictIso_hom_app_hom_app]
  -- The composites with `sheafCompose` and `U.sheafRestrict`, in either order, have the same
  -- sections, but `rw` cannot pass from one to the other inside the types of the morphisms, so the
  -- steps are chained as terms.
  refine (Category.id_comp _).trans <|
    ((germ_sheafRestrictStalkIso_hom_assoc U ((sheafCompose _ G).obj F) W x hx _).trans
      (TopCat.Presheaf.germ_stalkCompIso_hom G (x : X) F.presheaf _ _)).trans <|
    ((TopCat.Presheaf.germ_stalkCompIso_hom_assoc G (X := TopCat.of U) x
      (U.sheafRestrict.obj F).obj W hx _).trans <|
      (G.map_comp _ _).symm.trans (congrArg G.map (germ_sheafRestrictStalkIso_hom U F W x hx))).symm

end Stalk

section Ihom

variable {X : TopCat.{u}} (U : Opens X) (x : U) {k : Type u} [CommRing k] (L : ModuleCat.{u} k)
  [(Opens.grothendieckTopology X).HasSheafCompose (ihom L)]
  [(Opens.grothendieckTopology (TopCat.of U)).HasSheafCompose (ihom L)]
  [PreservesColimitsOfShape (OpenNhds (X := TopCat.of U) x)ᵒᵖ (ihom L)]
  [PreservesColimitsOfShape (OpenNhds (x : X))ᵒᵖ (ihom L)]

/-- For the twist `Hom(L, F)` of a sheaf `F` of `k`-modules by a `k`-module `L`, read the stalks
at a point `x` of `U` as in `stalkFunctor_map_sheafComposeSheafRestrictIso_hom_app_hom`: the
stalk map at `x` of `sheafComposeSheafRestrictIso` sends the germ of a section
`φ : L ⟶ F(V)` over an open `V` of `U` to the linear map `L ⟶ F_x`, `l ↦ germ_x (φ l)`. -/
theorem stalkFunctor_map_sheafComposeSheafRestrictIso_ihom_germ_apply
    (F : X.Sheaf (ModuleCat.{u} k)) (V : Opens U) (hx : x ∈ V)
    (φ : ((sheafCompose _ (ihom L)).obj (U.sheafRestrict.obj F)).obj.obj (op V)) (l : L) :
    ((TopCat.Presheaf.stalkCompIso (ihom L) (x : X) F.presheaf).hom
        ((U.sheafRestrictStalkIso ((sheafCompose _ (ihom L)).obj F) x).hom
          ((TopCat.Presheaf.stalkFunctor _ (X := TopCat.of U) x).map
            ((sheafComposeSheafRestrictIso (ihom L) U).hom.app F).hom
            (TopCat.Presheaf.germ (X := TopCat.of U)
              ((sheafCompose _ (ihom L)).obj (U.sheafRestrict.obj F)).obj V x hx φ)))).hom l =
      F.presheaf.germ (U.isOpenEmbedding_ofHom_val.functor.obj V) x
        ((IsOpenMap.apply_mem_functor_obj_iff U.isOpenEmbedding_ofHom_val.isOpenMap
          U.isOpenEmbedding_ofHom_val.injective).2 hx)
        ((φ : L ⟶ (U.sheafRestrict.obj F).obj.obj (op V)).hom l) := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply, stalkFunctor_map_sheafComposeSheafRestrictIso_hom_app_hom]
  -- As in `stalkFunctor_map_sheafComposeSheafRestrictIso_hom_app_hom`, the steps are chained as
  -- terms, since `rw` cannot rewrite the germ of the composite inside the types of the morphisms.
  -- The last step is that `ihom L` maps a morphism `g` to postcomposition with `g`
  -- (`ModuleCat.ihom_map_apply`).
  exact (congrArg (fun m ↦ (m φ).hom l)
    ((TopCat.Presheaf.germ_stalkCompIso_hom_assoc (ihom L) (X := TopCat.of U) x
      (U.sheafRestrict.obj F).obj V hx _).trans <|
      ((ihom L).map_comp _ _).symm.trans
        (congrArg (ihom L).map (germ_sheafRestrictStalkIso_hom U F V x hx)))).trans
    (congrArg (fun ψ : L ⟶ F.presheaf.stalk x ↦ ψ.hom l) (ModuleCat.ihom_map_apply _ φ))

end Ihom

end TopologicalSpace.Opens

end
