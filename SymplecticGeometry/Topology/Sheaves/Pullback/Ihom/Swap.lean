/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Compose.Basic

/-!
# Swapping two twists of a sheaf past a pullback

Let `A` be a braided closed monoidal category and `x y : A`. For sheaves with values in `A`, the
two twists `Hom(x, -) = ihom x` and `Hom(y, -) = ihom y` can be applied in either order, and
`CategoryTheory.Sheaf.sheafComposeIhomCompIhomIso x y` swaps them: it identifies
`Hom(y, Hom(x, F))` with `Hom(x, Hom(y, F))`. A twist can also be moved past the pullback `f^*`
along a continuous map `f`, by the comparison morphism
`TopCat.Sheaf.pullbackSheafComposeComparison`, an isomorphism `TopCat.Sheaf.pullbackSheafComposeIso`
when the twist preserves the colimits that define stalks. This file shows that the swap commutes
with moving both twists past `f^*`. The same statement for the pushforward `f_*`,
`TopCat.Sheaf.sheafComposeIhomCompIhomIso_hom_app_comp_pushforwardSheafComposeIso_hom`, is in
`SymplecticGeometry.Topology.Sheaves.Compose.Basic`.

## Main declarations

In the namespace `TopCat.Sheaf`:

* `pullbackSheafComposeComparison_comp_sheafComposeIhomCompIhomIso_hom_app`: moving `Hom(y, -)`
  and then `Hom(x, -)` past `f^*` with the comparison morphisms, followed by the swap at `f^* F`,
  is the pullback of the swap at `F` followed by moving `Hom(x, -)` and then `Hom(y, -)` past
  `f^*`;
* `sheafComposeIhomCompIhomIso_hom_app_comp_pullbackSheafComposeIso_inv_app`: the same square for
  the inverses of `pullbackSheafComposeIso`, which move the twists back inside the pullback;
* `pullback_map_sheafCompose_map_comp_sheafComposeIhomCompIhomIso_hom_app_comp_map`: the pullback
  of the swap, between a twisted morphism into it and one out of it, written with the swap at
  `f^* F` and the moves of the twists past `f^*`;
* `sheafComposeIhomCompIhomIso_hom_app_comp_map_of_pullback_map_comp`: the swap followed by a
  twisted morphism `Hom(x, N')` on the source of `f`, when `Hom(y, -)` of a section of a morphism
  `q`, followed by `N'`, is known as the pullback of a morphism on the target of `f`: it is then
  written with the pullback of the swap.

The first proof follows that of `TopCat.Sheaf.pullbackSheafComposeComparison_ihom_tensor_app`,
the corresponding statement for the currying `CategoryTheory.Sheaf.sheafComposeIhomTensorIso`.
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite MonoidalCategory

universe v u

namespace TopCat.Sheaf

section Pullback

variable {A : Type v} [Category.{u} A] [MonoidalCategory A] [MonoidalClosed A] [BraidedCategory A]
  {FA : A → A → Type*} {CA : A → Type u} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)]
  [ConcreteCategory.{u} A FA] [HasColimits A] [HasLimits A]
  [PreservesLimits (CategoryTheory.forget A)] [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  {X Y : TopCat.{u}} (f : X ⟶ Y) (x y : A)
  [(Opens.grothendieckTopology X).HasSheafCompose (ihom x)]
  [(Opens.grothendieckTopology Y).HasSheafCompose (ihom x)]
  [(Opens.grothendieckTopology X).HasSheafCompose (ihom y)]
  [(Opens.grothendieckTopology Y).HasSheafCompose (ihom y)]

/-- The swap of twists `CategoryTheory.Sheaf.sheafComposeIhomCompIhomIso x y` commutes with the
comparison morphisms `f^* (G ∘ F) ⟶ G ∘ f^* F` of `pullbackSheafComposeComparison`: moving
`Hom(y, -)` and then `Hom(x, -)` past `f^*`, followed by the swap
`Hom(y, Hom(x, f^* F)) ≅ Hom(x, Hom(y, f^* F))`, is the pullback of the swap at `F` followed by
moving `Hom(x, -)` and then `Hom(y, -)` past `f^*`. -/
@[reassoc]
theorem pullbackSheafComposeComparison_comp_sheafComposeIhomCompIhomIso_hom_app (F : Y.Sheaf A) :
    (pullbackSheafComposeComparison (ihom y) f).app ((sheafCompose _ (ihom x)).obj F) ≫
        (sheafCompose _ (ihom y)).map ((pullbackSheafComposeComparison (ihom x) f).app F) ≫
          (CategoryTheory.Sheaf.sheafComposeIhomCompIhomIso x y).hom.app ((pullback A f).obj F) =
      (pullback A f).map ((CategoryTheory.Sheaf.sheafComposeIhomCompIhomIso x y).hom.app F) ≫
        (pullbackSheafComposeComparison (ihom x) f).app ((sheafCompose _ (ihom y)).obj F) ≫
          (sheafCompose _ (ihom x)).map ((pullbackSheafComposeComparison (ihom y) f).app F) := by
  rw [← cancel_epi ((pullback A f).map ((sheafComposeCompIso _ (ihom x) (ihom y)).hom.app F)),
    ← pullbackSheafComposeComparison_comp_app_assoc]
  simp only [CategoryTheory.Sheaf.sheafComposeIhomCompIhomIso_def, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, sheafComposeMapIso_hom, Iso.hom_inv_id_app_assoc]
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id_app_assoc,
    ← pullbackSheafComposeComparison_naturality_app_assoc, pullbackSheafComposeComparison_comp_app,
    ← Functor.map_comp_assoc]

/-- The form of `pullbackSheafComposeComparison_comp_sheafComposeIhomCompIhomIso_hom_app` for the
inverses `G ∘ f^* F ≅ f^* (G ∘ F)` of `pullbackSheafComposeIso`: the swap at `f^* F`, followed by
moving `Hom(y, -)` and then `Hom(x, -)` back inside the pullback, is moving `Hom(x, -)` and then
`Hom(y, -)` back inside the pullback, followed by the pullback of the swap at `F`. -/
@[reassoc]
theorem sheafComposeIhomCompIhomIso_hom_app_comp_pullbackSheafComposeIso_inv_app
    [∀ p : X, PreservesColimitsOfShape (OpenNhds p)ᵒᵖ (ihom x)]
    [∀ q : Y, PreservesColimitsOfShape (OpenNhds q)ᵒᵖ (ihom x)]
    [∀ p : X, PreservesColimitsOfShape (OpenNhds p)ᵒᵖ (ihom y)]
    [∀ q : Y, PreservesColimitsOfShape (OpenNhds q)ᵒᵖ (ihom y)] (F : Y.Sheaf A) :
    (CategoryTheory.Sheaf.sheafComposeIhomCompIhomIso x y).hom.app ((pullback A f).obj F) ≫
        (sheafCompose _ (ihom x)).map ((pullbackSheafComposeIso (ihom y) f).inv.app F) ≫
          (pullbackSheafComposeIso (ihom x) f).inv.app ((sheafCompose _ (ihom y)).obj F) =
      (sheafCompose _ (ihom y)).map ((pullbackSheafComposeIso (ihom x) f).inv.app F) ≫
        (pullbackSheafComposeIso (ihom y) f).inv.app ((sheafCompose _ (ihom x)).obj F) ≫
          (pullback A f).map
            ((CategoryTheory.Sheaf.sheafComposeIhomCompIhomIso x y).hom.app F) := by
  rw [← cancel_epi ((sheafCompose _ (ihom y)).map ((pullbackSheafComposeIso (ihom x) f).hom.app F)),
    ← cancel_epi ((pullbackSheafComposeIso (ihom y) f).hom.app ((sheafCompose _ (ihom x)).obj F)),
    ← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp, Iso.hom_inv_id_app_assoc]
  simp only [pullbackSheafComposeIso_hom]
  rw [pullbackSheafComposeComparison_comp_sheafComposeIhomCompIhomIso_hom_app_assoc,
    ← pullbackSheafComposeIso_hom, ← pullbackSheafComposeIso_hom, ← Functor.map_comp_assoc,
    Iso.hom_inv_id_app]
  simp [-pullbackSheafComposeIso_hom]

/-- The swap of twists, between a twisted morphism into it and a twisted morphism out of it,
pulled back along `f`: for `g : G ⟶ Hom(x, F)` and `φ : Hom(y, F) ⟶ H`, the pullback of
`Hom(y, g)`, the swap at `F` and `Hom(x, φ)` is the move of `Hom(y, -)` past `f^*`, then
`Hom(y, -)` of `f^* g` followed by the move of `Hom(x, -)` past `f^*`, the swap at `f^* F`,
`Hom(x, -)` of the move of `Hom(y, -)` back inside the pullback followed by `f^* φ`, and the move
of `Hom(x, -)` back inside the pullback. -/
@[reassoc]
theorem pullback_map_sheafCompose_map_comp_sheafComposeIhomCompIhomIso_hom_app_comp_map
    [∀ p : X, PreservesColimitsOfShape (OpenNhds p)ᵒᵖ (ihom x)]
    [∀ q : Y, PreservesColimitsOfShape (OpenNhds q)ᵒᵖ (ihom x)]
    [∀ p : X, PreservesColimitsOfShape (OpenNhds p)ᵒᵖ (ihom y)]
    [∀ q : Y, PreservesColimitsOfShape (OpenNhds q)ᵒᵖ (ihom y)] {F G H : Y.Sheaf A}
    (g : G ⟶ (sheafCompose _ (ihom x)).obj F) (φ : (sheafCompose _ (ihom y)).obj F ⟶ H) :
    (pullback A f).map ((sheafCompose _ (ihom y)).map g ≫
        (CategoryTheory.Sheaf.sheafComposeIhomCompIhomIso x y).hom.app F ≫
        (sheafCompose _ (ihom x)).map φ) =
      (pullbackSheafComposeIso (ihom y) f).hom.app G ≫
        (sheafCompose _ (ihom y)).map
          ((pullback A f).map g ≫ (pullbackSheafComposeIso (ihom x) f).hom.app F) ≫
        (CategoryTheory.Sheaf.sheafComposeIhomCompIhomIso x y).hom.app ((pullback A f).obj F) ≫
        (sheafCompose _ (ihom x)).map
          ((pullbackSheafComposeIso (ihom y) f).inv.app F ≫ (pullback A f).map φ) ≫
        (pullbackSheafComposeIso (ihom x) f).inv.app H := by
  rw [← cancel_epi ((pullbackSheafComposeIso (ihom y) f).inv.app G), Iso.inv_hom_id_app_assoc]
  simp only [Functor.map_comp, Category.assoc, pullbackSheafComposeIso_inv_naturality_assoc]
  rw [← pullbackSheafComposeIso_inv_naturality,
    sheafComposeIhomCompIhomIso_hom_app_comp_pullbackSheafComposeIso_inv_app_assoc,
    ← Functor.map_comp_assoc (sheafCompose _ (ihom y))
      ((pullbackSheafComposeIso (ihom x) f).hom.app F),
    Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp]

/-- The swap of twists after a twisted morphism `Hom(x, N')` out of `Hom(y, F')` on `X`, when `N'`
is known through a morphism `N : Hom(y, G) ⟶ H` on `Y` pulled back along `f`: if `q' : F' ⟶ f^* G`
is a section of `q : f^* G ⟶ F'` and `f^* N ≫ P` is the move of `Hom(y, -)` past `f^*`, followed
by `Hom(y, q)` and `N'`, then the swap at `F'` followed by `Hom(x, N')` is `Hom(y, Hom(x, q'))`,
the moves of `Hom(x, -)` and then `Hom(y, -)` into the pullback, the pullback of the swap at `G`
followed by `Hom(x, N)`, the move of `Hom(x, -)` out of the pullback, and `Hom(x, P)`. -/
theorem sheafComposeIhomCompIhomIso_hom_app_comp_map_of_pullback_map_comp
    [∀ p : X, PreservesColimitsOfShape (OpenNhds p)ᵒᵖ (ihom x)]
    [∀ q : Y, PreservesColimitsOfShape (OpenNhds q)ᵒᵖ (ihom x)]
    [∀ p : X, PreservesColimitsOfShape (OpenNhds p)ᵒᵖ (ihom y)]
    [∀ q : Y, PreservesColimitsOfShape (OpenNhds q)ᵒᵖ (ihom y)] {F' K : X.Sheaf A}
    {G H : Y.Sheaf A} {q : (pullback A f).obj G ⟶ F'} {q' : F' ⟶ (pullback A f).obj G}
    (hq : q' ≫ q = 𝟙 F') {N : (sheafCompose _ (ihom y)).obj G ⟶ H}
    {P : (pullback A f).obj H ⟶ K} {N' : (sheafCompose _ (ihom y)).obj F' ⟶ K}
    (hN : (pullback A f).map N ≫ P =
      (pullbackSheafComposeIso (ihom y) f).hom.app G ≫ (sheafCompose _ (ihom y)).map q ≫ N') :
    (CategoryTheory.Sheaf.sheafComposeIhomCompIhomIso x y).hom.app F' ≫
        (sheafCompose _ (ihom x)).map N' =
      (sheafCompose _ (ihom y)).map ((sheafCompose _ (ihom x)).map q' ≫
          (pullbackSheafComposeIso (ihom x) f).inv.app G) ≫
        (pullbackSheafComposeIso (ihom y) f).inv.app ((sheafCompose _ (ihom x)).obj G) ≫
        (pullback A f).map ((CategoryTheory.Sheaf.sheafComposeIhomCompIhomIso x y).hom.app G ≫
          (sheafCompose _ (ihom x)).map N) ≫
        (pullbackSheafComposeIso (ihom x) f).hom.app H ≫ (sheafCompose _ (ihom x)).map P := by
  simp only [Functor.map_comp, Category.assoc]
  rw [← sheafComposeIhomCompIhomIso_hom_app_comp_pullbackSheafComposeIso_inv_app_assoc,
    pullbackSheafComposeIso_inv_naturality_assoc, Iso.inv_hom_id_app_assoc,
    ← Functor.map_comp, ← Functor.map_comp, hN, Iso.inv_hom_id_app_assoc]
  have hs := (CategoryTheory.Sheaf.sheafComposeIhomCompIhomIso (J := Opens.grothendieckTopology X)
      x y).hom.naturality_assoc q'
      ((sheafCompose _ (ihom x)).map ((sheafCompose _ (ihom y)).map q ≫ N'))
  simp only [Functor.comp_map] at hs
  rw [hs, ← Functor.map_comp, ← Functor.map_comp_assoc, hq, CategoryTheory.Functor.map_id,
    Category.id_comp]

end Pullback

end TopCat.Sheaf

end
