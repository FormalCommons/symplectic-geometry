/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Sites.Whiskering
import SymplecticGeometry.CategoryTheory.Sites.Whiskering.Basic

/-!
# Composing sheaves with integer multiples of a natural transformation

For functors `G G' : A ⥤ B` into a preadditive category that preserve sheaves, Mathlib's
`CategoryTheory.sheafCompose_map J η : sheafCompose J G ⟶ sheafCompose J G'` sends a natural
transformation `η : G ⟶ G'` to a natural transformation between the functors of composition with
`G` and `G'`, and the identity to the identity (`CategoryTheory.sheafCompose_id`). This file shows
that it commutes with integer multiples (`CategoryTheory.sheafCompose_map_zsmul`), by checking it
on sections, where `sheafCompose_map J η` is `η` whiskered by the sheaf
(`CategoryTheory.sheafCompose_map_app_hom`).
-/

public section

namespace CategoryTheory

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} {A B : Type*} [Category* A]
  [Category* B] [Preadditive B]

/-- Composing sheaves with an integer multiple `n • η` of a natural transformation into a
preadditive category is `n` times composing them with `η`. -/
theorem sheafCompose_map_zsmul {G G' : A ⥤ B} [J.HasSheafCompose G] [J.HasSheafCompose G']
    (n : ℤ) (η : G ⟶ G') :
    sheafCompose_map J (n • η) = n • sheafCompose_map J η := by
  ext F : 2
  refine ObjectProperty.hom_ext _ ?_
  -- the morphism of presheaves of `n • f` is `n • f.hom`, since `sheafToPresheaf` is additive
  rw [NatTrans.app_zsmul, show ∀ {P Q : Sheaf J B} (f : P ⟶ Q), (n • f).hom = n • f.hom
      from fun f ↦ (sheafToPresheaf _ _).map_zsmul (f := f) (r := n)]
  ext U
  rw [sheafCompose_map_app_hom, Functor.whiskerLeft_app, NatTrans.app_zsmul, NatTrans.app_zsmul,
    sheafCompose_map_app_hom, Functor.whiskerLeft_app]

end CategoryTheory

end
