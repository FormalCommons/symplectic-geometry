/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Compose
public import SymplecticGeometry.Topology.Sheaves.PullbackComp

/-!
# Coherence of the isomorphism `f^* (G ∘ F) ≅ G ∘ f^* F`, read backwards

For a functor `G` that preserves the colimits that define stalks,
`TopCat.Sheaf.pullbackSheafComposeIso` identifies the pullback `f^* (G ∘ F)` of a sheaf composed
with `G` with `G ∘ f^* F`. The file `SymplecticGeometry.Topology.Sheaves.Compose` states its
coherence for the forward direction, the comparison morphism. Composites that move a twist from
outside a pullback to inside it use the inverse, and this file states the same coherence for it:

* `TopCat.Sheaf.pullbackSheafComposeIso_inv_app_comp_pullback_map_sheafCompose_map_app`: the
  inverse is natural in the functor `G`;
* `TopCat.Sheaf.pullbackSheafComposeIso_inv_app_comp_sheafComposeIhomTensorIso_hom_app`:
  a natural transformation into a twist `Hom(L₁ ⊗ L₂, -)`, followed by its currying, commutes with
  the inverse, the currying side moving the twists by `L₁` and by `L₂` one at a time;
* `TopCat.Sheaf.pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfEq_hom_app`:
  the inverse along a composite `h = f ≫ g` is the inverse along `f` followed by the pullback of
  the inverse along `g`, read through Tau Ceti's `TopCat.Sheaf.pullbackCompIsoOfEq`, with
  `TopCat.Sheaf.pullbackSheafComposeIso_inv_app_comp_pullback_map_inv_app`, the same solved for
  the first two morphisms.

These follow from their forward forms, `pullbackSheafComposeComparison_naturality_app`,
`pullbackSheafComposeComparison_ihom_tensor_app` and
`pullbackCompIsoOfEq_hom_app_comp_pullbackSheafComposeIso_hom_app`.

The file also states the naturality in the sheaf of the inverse of `pullbackSheafComposeIso` and
of `pullbackCompIsoOfEq` with the composite functors unfolded
(`TopCat.Sheaf.pullbackSheafComposeIso_inv_naturality`,
`TopCat.Sheaf.pullbackCompIsoOfEq_hom_naturality`,
`TopCat.Sheaf.pullbackCompIsoOfEq_inv_naturality`),
the form in which `rw` finds them in composites of pullbacks.
-/

public section

open CategoryTheory Limits TopologicalSpace MonoidalCategory

universe w v u

namespace TopCat.Sheaf

section Functor

variable {A : Type v} {B : Type w} [Category.{u} A] [Category.{u} B]
  {FA : A → A → Type*} {CA : A → Type u} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)]
  [ConcreteCategory.{u} A FA] [HasColimits A] [HasLimits A]
  [PreservesLimits (CategoryTheory.forget A)] [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  {FB : B → B → Type*} {CB : B → Type u} [∀ X Y, FunLike (FB X Y) (CB X) (CB Y)]
  [ConcreteCategory.{u} B FB] [HasColimits B] [HasLimits B]
  [PreservesLimits (CategoryTheory.forget B)] [PreservesFilteredColimits (CategoryTheory.forget B)]
  [(CategoryTheory.forget B).ReflectsIsomorphisms]
  {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- The inverse `G ∘ f^* F ≅ f^* (G ∘ F)` of `pullbackSheafComposeIso` is natural in the functor
`G`: for `η : G ⟶ G'`, `η` at `f^* F` followed by the inverse for `G'` is the inverse for `G`
followed by the pullback of `η` at `F`. -/
@[reassoc]
theorem pullbackSheafComposeIso_inv_app_comp_pullback_map_sheafCompose_map_app {G G' : A ⥤ B}
    (η : G ⟶ G') [(Opens.grothendieckTopology X).HasSheafCompose G]
    [(Opens.grothendieckTopology Y).HasSheafCompose G]
    [(Opens.grothendieckTopology X).HasSheafCompose G']
    [(Opens.grothendieckTopology Y).HasSheafCompose G']
    [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]
    [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ G]
    [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G']
    [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ G'] (F : Y.Sheaf A) :
    (pullbackSheafComposeIso G f).inv.app F ≫ (pullback B f).map ((sheafCompose_map _ η).app F) =
      (sheafCompose_map _ η).app ((pullback A f).obj F) ≫
        (pullbackSheafComposeIso G' f).inv.app F := by
  rw [← cancel_epi ((pullbackSheafComposeIso G f).hom.app F), Iso.hom_inv_id_app_assoc,
    pullbackSheafComposeIso_hom, ← pullbackSheafComposeComparison_naturality_app_assoc f η F,
    ← pullbackSheafComposeIso_hom, Iso.hom_inv_id_app]
  exact (Category.comp_id _).symm

/-- The inverse `G ∘ f^* F ≅ f^* (G ∘ F)` of `pullbackSheafComposeIso` is natural in the sheaf
`F`, written with the composite functors unfolded. -/
@[reassoc]
theorem pullbackSheafComposeIso_inv_naturality (G : A ⥤ B)
    [(Opens.grothendieckTopology X).HasSheafCompose G]
    [(Opens.grothendieckTopology Y).HasSheafCompose G]
    [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]
    [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ G] {F F' : Y.Sheaf A} (φ : F ⟶ F') :
    (pullbackSheafComposeIso G f).inv.app F ≫ (pullback B f).map ((sheafCompose _ G).map φ) =
      (sheafCompose _ G).map ((pullback A f).map φ) ≫ (pullbackSheafComposeIso G f).inv.app F' :=
  ((pullbackSheafComposeIso G f).inv.naturality φ).symm

end Functor

section PullbackComp

variable {A : Type v} {B : Type w} [Category.{u} A] [Category.{u} B]
  {FA : A → A → Type*} {CA : A → Type u} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)]
  [ConcreteCategory.{u} A FA] [HasColimits A] [HasLimits A]
  [PreservesLimits (CategoryTheory.forget A)] [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  {FB : B → B → Type*} {CB : B → Type u} [∀ X Y, FunLike (FB X Y) (CB X) (CB Y)]
  [ConcreteCategory.{u} B FB] [HasColimits B] [HasLimits B]
  [PreservesLimits (CategoryTheory.forget B)] [PreservesFilteredColimits (CategoryTheory.forget B)]
  [(CategoryTheory.forget B).ReflectsIsomorphisms]
  (G : A ⥤ B) {X Y Z : TopCat.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (e : f ≫ g = h)
  [(Opens.grothendieckTopology X).HasSheafCompose G]
  [(Opens.grothendieckTopology Y).HasSheafCompose G]
  [(Opens.grothendieckTopology Z).HasSheafCompose G]
  [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]
  [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ G]
  [∀ z : Z, PreservesColimitsOfShape (OpenNhds z)ᵒᵖ G]

/-- The identification `f^* g^* F ≅ h^* F` of Tau Ceti's `TopCat.Sheaf.pullbackCompIsoOfEq`, for
`f ≫ g = h`, is natural in the sheaf `F`, written with the composite functors unfolded. -/
@[reassoc]
theorem pullbackCompIsoOfEq_hom_naturality {F F' : Z.Sheaf A} (φ : F ⟶ F') :
    (pullback A f).map ((pullback A g).map φ) ≫ (pullbackCompIsoOfEq A e).hom.app F' =
      (pullbackCompIsoOfEq A e).hom.app F ≫ (pullback A h).map φ :=
  (pullbackCompIsoOfEq A e).hom.naturality φ

/-- The inverse of `pullbackCompIsoOfEq_hom_naturality`. -/
@[reassoc]
theorem pullbackCompIsoOfEq_inv_naturality {F F' : Z.Sheaf A} (φ : F ⟶ F') :
    (pullback A h).map φ ≫ (pullbackCompIsoOfEq A e).inv.app F' =
      (pullbackCompIsoOfEq A e).inv.app F ≫ (pullback A f).map ((pullback A g).map φ) :=
  (pullbackCompIsoOfEq A e).inv.naturality φ

/-- The inverse `G ∘ h^* F ≅ h^* (G ∘ F)` of `pullbackSheafComposeIso` along a composite
`h = f ≫ g`: `G` applied to the identification `f^* g^* F ≅ h^* F` of Tau Ceti's
`TopCat.Sheaf.pullbackCompIsoOfEq`, followed by the inverse along `h`, is the inverse along `f`
at `g^* F`, then the pullback by `f` of the inverse along `g`, then the identification
`f^* g^* (G ∘ F) ≅ h^* (G ∘ F)`. -/
@[reassoc]
theorem pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfEq_hom_app
    (F : Z.Sheaf A) :
    (pullbackSheafComposeIso G f).inv.app ((pullback A g).obj F) ≫
        (pullback B f).map ((pullbackSheafComposeIso G g).inv.app F) ≫
          (pullbackCompIsoOfEq B e).hom.app ((sheafCompose _ G).obj F) =
      (sheafCompose _ G).map ((pullbackCompIsoOfEq A e).hom.app F) ≫
        (pullbackSheafComposeIso G h).inv.app F := by
  rw [← cancel_mono ((pullbackSheafComposeIso G h).hom.app F), Category.assoc, Category.assoc,
    pullbackCompIsoOfEq_hom_app_comp_pullbackSheafComposeIso_hom_app, ← Functor.map_comp_assoc,
    Iso.inv_hom_id_app]
  simp [-pullbackSheafComposeIso_hom]

/-- `pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfEq_hom_app` solved for the first two
morphisms: the inverse along `f` at `g^* F` followed by the pullback by `f` of the inverse along
`g` is `G` applied to the identification `f^* g^* F ≅ h^* F`, then the inverse along `h`, then
the identification `h^* (G ∘ F) ≅ f^* g^* (G ∘ F)`. -/
@[reassoc]
theorem pullbackSheafComposeIso_inv_app_comp_pullback_map_inv_app (F : Z.Sheaf A) :
    (pullbackSheafComposeIso G f).inv.app ((pullback A g).obj F) ≫
        (pullback B f).map ((pullbackSheafComposeIso G g).inv.app F) =
      (sheafCompose _ G).map ((pullbackCompIsoOfEq A e).hom.app F) ≫
        (pullbackSheafComposeIso G h).inv.app F ≫
          (pullbackCompIsoOfEq B e).inv.app ((sheafCompose _ G).obj F) := by
  rw [← pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfEq_hom_app_assoc G e,
    Iso.hom_inv_id_app]
  simp [-pullbackSheafComposeIso_hom]

end PullbackComp

section IhomTensor

variable {A : Type v} [Category.{u} A] [MonoidalCategory A] [MonoidalClosed A]
  {FA : A → A → Type*} {CA : A → Type u} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)]
  [ConcreteCategory.{u} A FA] [HasColimits A] [HasLimits A]
  [PreservesLimits (CategoryTheory.forget A)] [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  {X Y : TopCat.{u}} (f : X ⟶ Y) (L₁ L₂ : A)
  [(Opens.grothendieckTopology X).HasSheafCompose (ihom L₁)]
  [(Opens.grothendieckTopology Y).HasSheafCompose (ihom L₁)]
  [(Opens.grothendieckTopology X).HasSheafCompose (ihom L₂)]
  [(Opens.grothendieckTopology Y).HasSheafCompose (ihom L₂)]
  [(Opens.grothendieckTopology X).HasSheafCompose (ihom (L₁ ⊗ L₂))]
  [(Opens.grothendieckTopology Y).HasSheafCompose (ihom (L₁ ⊗ L₂))]
  [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ (ihom L₁)]
  [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ (ihom L₁)]
  [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ (ihom L₂)]
  [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ (ihom L₂)]

/-- For a natural transformation `η : G ⟶ Hom(L₁ ⊗ L₂, -)` into a twist, `η` followed by the
currying `Hom(L₁ ⊗ L₂, -) ≅ Hom(L₂, Hom(L₁, -))` of
`CategoryTheory.Sheaf.sheafComposeIhomTensorIso` commutes with the inverses of
`pullbackSheafComposeIso`: at `f^* F`, it is followed by `Hom(L₂, -)` of the inverse for
`Hom(L₁, -)` and then by the inverse for `Hom(L₂, -)`, on one side; on the other it is preceded
by the inverse for `G` and pulled back by `f`. The twist `Hom(L₁ ⊗ L₂, -)` itself need not
preserve the colimits that define stalks. -/
@[reassoc]
theorem pullbackSheafComposeIso_inv_app_comp_sheafComposeIhomTensorIso_hom_app
    {G : A ⥤ A} (η : G ⟶ ihom (L₁ ⊗ L₂)) [(Opens.grothendieckTopology X).HasSheafCompose G]
    [(Opens.grothendieckTopology Y).HasSheafCompose G]
    [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]
    [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ G] (F : Y.Sheaf A) :
    (pullbackSheafComposeIso G f).inv.app F ≫
        (pullback A f).map ((sheafCompose_map _ η).app F) ≫
          (pullback A f).map ((CategoryTheory.Sheaf.sheafComposeIhomTensorIso L₁ L₂).hom.app F) =
      (sheafCompose_map _ η).app ((pullback A f).obj F) ≫
        (CategoryTheory.Sheaf.sheafComposeIhomTensorIso L₁ L₂).hom.app ((pullback A f).obj F) ≫
          (sheafCompose _ (ihom L₂)).map ((pullbackSheafComposeIso (ihom L₁) f).inv.app F) ≫
            (pullbackSheafComposeIso (ihom L₂) f).inv.app ((sheafCompose _ (ihom L₁)).obj F) := by
  rw [← cancel_epi ((pullbackSheafComposeIso G f).hom.app F), Iso.hom_inv_id_app_assoc]
  simp only [pullbackSheafComposeIso_hom]
  rw [← pullbackSheafComposeComparison_naturality_app_assoc,
    pullbackSheafComposeComparison_ihom_tensor_app_assoc]
  congr 2
  rw [← pullbackSheafComposeIso_hom, ← pullbackSheafComposeIso_hom, ← Functor.map_comp_assoc,
    Iso.hom_inv_id_app]
  simp [-pullbackSheafComposeIso_hom]

end IhomTensor

end TopCat.Sheaf

end
