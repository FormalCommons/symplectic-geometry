/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Sites.Whiskering

/-!
# Composing a sheaf with a functor: whiskering, and the internal hom out of the unit

For a natural transformation `η : G ⟶ G'`, the morphism of sheaves
`(sheafCompose_map J η).app F` is, on presheaves, `η` whiskered by `F`; Mathlib defines it so but
states no lemma for it, and this file gives one.

For a closed monoidal category `A` and a sheaf `F` with values in `A`, composing `F` with the
internal hom functor `ihom (𝟙_ A)` gives `F` back, by Mathlib's natural isomorphism
`MonoidalClosed.unitNatIso : 𝟭 A ≅ ihom (𝟙_ A)`. For sheaves of modules over a commutative ring
`R`, this identifies the sheaf `Hom(R, F)` with `F`, a section `φ : R ⟶ F(U)` going to `φ 1`.

## Main declarations

* `CategoryTheory.sheafCompose_map_app_hom`: the presheaf morphism underlying
  `(sheafCompose_map J η).app F` is `Functor.whiskerLeft F.obj η`.
* `CategoryTheory.Sheaf.sheafComposeIhomUnitIso`: the isomorphism
  `(sheafCompose J (ihom (𝟙_ A))).obj F ≅ F`, with its action on sections of a sheaf of modules
  (`CategoryTheory.Sheaf.sheafComposeIhomUnitIso_hom_hom_app_apply`).
-/

public section

universe v u w

namespace CategoryTheory

/-- The morphism of sheaves `(sheafCompose_map J η).app F`, from `F` composed with `G` to `F`
composed with `G'`, is `η` whiskered by the presheaf of `F`. -/
@[simp]
theorem sheafCompose_map_app_hom {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    {A B : Type*} [Category A] [Category B] {G G' : A ⥤ B} [J.HasSheafCompose G]
    [J.HasSheafCompose G'] (η : G ⟶ G') (F : Sheaf J A) :
    ((sheafCompose_map J η).app F).hom = Functor.whiskerLeft F.obj η :=
  (rfl)

end CategoryTheory

namespace CategoryTheory.Sheaf

open MonoidalCategory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

section General

variable {A : Type*} [Category A] [MonoidalCategory A] [MonoidalClosed A]
  [J.HasSheafCompose (ihom (𝟙_ A))]

/-- Composing a sheaf `F` with the internal hom out of the unit gives `F` back, by
`MonoidalClosed.unitNatIso`. -/
def sheafComposeIhomUnitIso (F : Sheaf J A) : (sheafCompose J (ihom (𝟙_ A))).obj F ≅ F :=
  ObjectProperty.isoMk _ (Functor.isoWhiskerLeft F.obj MonoidalClosed.unitNatIso.symm)

@[simp]
theorem sheafComposeIhomUnitIso_hom_hom_app (F : Sheaf J A) (U : Cᵒᵖ) :
    (sheafComposeIhomUnitIso F).hom.hom.app U = MonoidalClosed.unitNatIso.inv.app (F.obj.obj U) :=
  (rfl)

end General

section ModuleCat

variable {R : Type w} [CommRing R] [J.HasSheafCompose (ihom (𝟙_ (ModuleCat.{w} R)))]

/-- For a sheaf of `R`-modules, the identification of `Hom(R, F)` with `F` maps a section
`φ : R ⟶ F(U)` to `φ 1`. -/
theorem sheafComposeIhomUnitIso_hom_hom_app_apply (F : Sheaf J (ModuleCat.{w} R)) (U : Cᵒᵖ)
    (φ : ((sheafCompose J (ihom (𝟙_ (ModuleCat.{w} R)))).obj F).obj.obj U) :
    (sheafComposeIhomUnitIso F).hom.hom.app U φ =
      (φ : ModuleCat.of R R ⟶ F.obj.obj U).hom 1 :=
  (rfl)

end ModuleCat

end CategoryTheory.Sheaf

end
