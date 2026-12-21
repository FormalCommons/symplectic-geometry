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
public import SymplecticGeometry.Topology.Sheaves.Pushforward

/-!
# Stalks and pushforwards of a sheaf composed with a functor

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
restriction maps, and the isomorphism is the identity on sections.

## Main declarations

* `TopCat.Presheaf.stalkCompIso`: the isomorphism `(F ⋙ G)_x ≅ G(F_x)`, with its germ lemma
  `TopCat.Presheaf.germ_stalkCompIso_hom` and its naturality.
* `TopCat.Presheaf.stalkCompIso_ihom_hom_germ_apply`: the isomorphism on germs for the twist
  `F ⋙ ihom L` of a presheaf of modules by a module.
* `TopCat.Sheaf.sheafComposePushforwardIso`: the isomorphism `G ∘ f_* F ≅ f_* (G ∘ F)`, natural
  in `F`, which is the identity on sections
  (`TopCat.Sheaf.sheafComposePushforwardIso_hom_app_hom_app_comp_pushforwardObjObjIso_hom`).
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
  -- Both composites send a morphism `α` to the morphism `G(α_{f⁻¹ U})` on sections over `U`.
  Iso.refl _

/-- The isomorphism `sheafComposePushforwardIso` is the identity of the functor
`F ↦ G ∘ f_* F`. -/
theorem sheafComposePushforwardIso_def : sheafComposePushforwardIso G f = Iso.refl _ :=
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
  rw [sheafComposePushforwardIso_def, pushforwardObjObjIso_hom_def, pushforwardObjObjIso_hom_def]
  simp

/-- On sections over `U`, read through the identifications `pushforwardObjObjIso` of the
sections of a pushforward, the inverse of the isomorphism `sheafComposePushforwardIso` at a sheaf
`F` is the identity of `G(F(f⁻¹ U))`. -/
@[reassoc]
theorem sheafComposePushforwardIso_inv_app_hom_app_comp_map_pushforwardObjObjIso_hom
    (F : X.Sheaf A) (U : Opens Y) :
    ((sheafComposePushforwardIso G f).inv.app F).hom.app (op U) ≫
        G.map (pushforwardObjObjIso f F U).hom =
      (pushforwardObjObjIso f ((sheafCompose _ G).obj F) U).hom := by
  rw [sheafComposePushforwardIso_def, pushforwardObjObjIso_hom_def, pushforwardObjObjIso_hom_def]
  simp

end Pushforward

end Sheaf

end TopCat

end
