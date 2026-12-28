/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.BaseChange
public import SymplecticGeometry.Topology.Sheaves.Compose

/-!
# Base change morphisms of sheaves and composition with a functor

For a commutative square `f' ≫ i = i' ≫ f` of continuous maps, with `f : X ⟶ Y`, `i : Y' ⟶ Y`,
`f' : X' ⟶ Y'` and `i' : X' ⟶ X`, the base change morphism `f^* i_* F ⟶ i'_* f'^* F` of
`TopCat.Sheaf.pullbackPushforwardBaseChange` is defined for sheaves with values in any concrete
category satisfying the usual hypotheses. This file relates it to composition with a functor.

For a functor `G : A ⥤ B`, composing a sheaf with `G` can be moved past a sheaf pullback by the
comparison morphism `f^* (G ∘ F) ⟶ G ∘ f^* F` of
`TopCat.Sheaf.pullbackSheafComposeComparison`, an isomorphism `TopCat.Sheaf.pullbackSheafComposeIso`
when `G` preserves the colimits that define stalks, and past a sheaf pushforward by the
isomorphism `G ∘ i_* F ≅ i_* (G ∘ F)` of `TopCat.Sheaf.pushforwardSheafComposeIso`. The base
change morphism for `A` and the one for `B` then agree through these moves: the two composites
`f^* (G ∘ i_* F) ⟶ i'_* (G ∘ f'^* F)` that they give are equal
(`TopCat.Sheaf.pullbackSheafComposeComparison_comp_pullbackPushforwardBaseChange_app`).
For such a `G`, the form
`sheafCompose_map_pullbackPushforwardBaseChange_app_comp_pushforwardSheafComposeIso_hom`, in the
namespace `TopCat.Sheaf`, writes `G` applied to the base change morphism through the base
change morphism for `B`; its main example
is the twist `Hom(L, -) = ihom L` by a finitely presented module.

The proof compares the composites of both sides with the unit `G ∘ i_* F ⟶ f_* f^* (G ∘ i_* F)`
(`TopCat.Sheaf.pullback_hom_ext`), on sections over each open of `Y`. There both sides come down
to `G` applied to the unit of `f'^* ⊣ f'_*` at `F` and a restriction, by the description of the
base change morphism through units
(`TopCat.Sheaf.pullbackPushforwardUnit_app_comp_pullbackPushforwardBaseChange_app_hom_app`) and
the same description of the comparison morphism
(`TopCat.Sheaf.pullbackPushforwardUnit_app_comp_pullbackSheafComposeComparison_app_hom_app`).

## Main declarations

* `TopCat.Sheaf.pullbackSheafComposeComparison_comp_pullbackPushforwardBaseChange_app`:
  the base change morphism commutes with composition by a functor.
* `sheafCompose_map_pullbackPushforwardBaseChange_app_comp_pushforwardSheafComposeIso_hom`,
  in `TopCat.Sheaf`: the same with the isomorphism `TopCat.Sheaf.pullbackSheafComposeIso`.
* `TopCat.Sheaf.pullbackSheafComposeIso_inv_app_comp_pullbackPushforwardBaseChange_app`:
  the same, solved for the base change morphism for `B`.

## References

* [R. Hartshorne, *Algebraic Geometry*, Proposition III.9.3][Hartshorne1977]
* [The Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
-/

public section

open CategoryTheory TopologicalSpace Opposite Limits Topology

universe u v w

namespace TopCat.Sheaf

section Compose

variable {A : Type v} {B : Type w} [Category.{u} A] [Category.{u} B]
  {FA : A → A → Type*} {CA : A → Type u} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)]
  [ConcreteCategory.{u} A FA] [HasColimits A] [HasLimits A]
  [PreservesLimits (CategoryTheory.forget A)] [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  {FB : B → B → Type*} {CB : B → Type u} [∀ X Y, FunLike (FB X Y) (CB X) (CB Y)]
  [ConcreteCategory.{u} B FB] [HasColimits B] [HasLimits B]
  [PreservesLimits (CategoryTheory.forget B)] [PreservesFilteredColimits (CategoryTheory.forget B)]
  [(CategoryTheory.forget B).ReflectsIsomorphisms]
  (G : A ⥤ B) {X X' Y Y' : TopCat.{u}}
  {f' : X' ⟶ Y'} {i : Y' ⟶ Y} {i' : X' ⟶ X} {f : X ⟶ Y}
  [(Opens.grothendieckTopology X).HasSheafCompose G]
  [(Opens.grothendieckTopology X').HasSheafCompose G]
  [(Opens.grothendieckTopology Y).HasSheafCompose G]
  [(Opens.grothendieckTopology Y').HasSheafCompose G]

/-- **The base change morphism commutes with composition by a functor.** For a commutative square
`f' ≫ i = i' ≫ f`, a functor `G : A ⥤ B` and a sheaf `F` on `Y'`, the two morphisms
`f^* (G ∘ i_* F) ⟶ i'_* (G ∘ f'^* F)` agree: the comparison `f^* (G ∘ i_* F) ⟶ G ∘ f^* i_* F`,
followed by `G` applied to the base change morphism at `F` and by the isomorphism
`G ∘ i'_* f'^* F ≅ i'_* (G ∘ f'^* F)`; and the pullback along `f` of the isomorphism
`G ∘ i_* F ≅ i_* (G ∘ F)`, followed by the base change morphism at `G ∘ F` and by `i'_*` of the
comparison `f'^* (G ∘ F) ⟶ G ∘ f'^* F`. -/
@[reassoc]
theorem pullbackSheafComposeComparison_comp_pullbackPushforwardBaseChange_app
    (h : f' ≫ i = i' ≫ f) (F : Y'.Sheaf A) :
    (pullbackSheafComposeComparison G f).app ((pushforward A i).obj F) ≫
        (sheafCompose _ G).map ((pullbackPushforwardBaseChange A h).app F) ≫
        (pushforwardSheafComposeIso G i' ((pullback A f').obj F)).hom =
      (pullback B f).map (pushforwardSheafComposeIso G i F).hom ≫
        (pullbackPushforwardBaseChange B h).app ((sheafCompose _ G).obj F) ≫
        (pushforward B i').map ((pullbackSheafComposeComparison G f').app F) := by
  -- compare the composites with the unit of `f^* ⊣ f_*`, on sections over each open `W` of `Y`,
  -- read in the sections of `G ∘ f'^* F` over `i'⁻¹ (f⁻¹ W)`
  refine pullback_hom_ext f _ ?_
  rw [← TopCat.Sheaf.pullbackPushforwardUnit_def]
  refine NatTrans.ext (funext fun W ↦ ?_)
  induction W with | op W => ?_
  simp only [NatTrans.comp_app, ObjectProperty.FullSubcategory.comp_hom,
    Presheaf.pushforward_map_app]
  rw [← cancel_mono (pushforwardObjObjIso i' ((sheafCompose _ G).obj ((pullback A f').obj F))
      ((Opens.map f).obj W)).hom]
  simp only [Category.assoc]
  -- the left side is `G` applied to the unit of `f'` at `F` and a restriction of `f'^* F`
  rw [pullbackPushforwardUnit_app_comp_pullbackSheafComposeComparison_app_hom_app_assoc,
    pushforwardSheafComposeIso_hom_hom_app_comp_pushforwardObjObjIso_hom, sheafCompose_map_hom,
    Functor.whiskerRight_app, ← G.map_comp, ← G.map_comp,
    pullbackPushforwardUnit_app_comp_pullbackPushforwardBaseChange_app_hom_app,
    ← pullbackPushforwardUnit_naturality_app_assoc]
  -- `erw`: the target of the base change morphism is written as the image of a composite functor
  erw [pushforward_map_hom_app_comp_pushforwardObjObjIso_hom]
  rw [pullbackPushforwardUnit_app_comp_pullbackPushforwardBaseChange_app_hom_app_assoc]
  -- `erw`: the restriction is stated for the presheaf of `f'^* (G ∘ F)`, and the component of
  -- the comparison over `f'⁻¹ (i⁻¹ W)` with `Opens.map f'` applied to the opposite open
  erw [((pullbackSheafComposeComparison G f').app F).hom.naturality,
    pullbackPushforwardUnit_app_comp_pullbackSheafComposeComparison_app_hom_app_assoc]
  rw [pushforwardSheafComposeIso_hom_hom_app_comp_pushforwardObjObjIso_hom_assoc]
  simp only [G.map_comp, Functor.comp_obj, sheafCompose_obj_obj, Functor.comp_map]

/-- **`G` applied to the base change morphism.** For a commutative square `f' ≫ i = i' ≫ f`, a
functor `G : A ⥤ B` that preserves the colimits that define the stalks at every point of the four
spaces, and a sheaf `F` on `Y'`: `G` applied to the base change morphism at `F`, followed by the
isomorphism `G ∘ i'_* f'^* F ≅ i'_* (G ∘ f'^* F)`, is the isomorphism
`G ∘ f^* i_* F ≅ f^* (G ∘ i_* F)` of `TopCat.Sheaf.pullbackSheafComposeIso`, followed by the
pullback along `f` of `G ∘ i_* F ≅ i_* (G ∘ F)`, the base change morphism at `G ∘ F`, and `i'_*`
of the isomorphism `f'^* (G ∘ F) ≅ G ∘ f'^* F`. -/
@[reassoc]
theorem sheafCompose_map_pullbackPushforwardBaseChange_app_comp_pushforwardSheafComposeIso_hom
    [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]
    [∀ x' : X', PreservesColimitsOfShape (OpenNhds x')ᵒᵖ G]
    [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ G]
    [∀ y' : Y', PreservesColimitsOfShape (OpenNhds y')ᵒᵖ G]
    (h : f' ≫ i = i' ≫ f) (F : Y'.Sheaf A) :
    (sheafCompose _ G).map ((pullbackPushforwardBaseChange A h).app F) ≫
        (pushforwardSheafComposeIso G i' ((pullback A f').obj F)).hom =
      (pullbackSheafComposeIso G f).inv.app ((pushforward A i).obj F) ≫
        (pullback B f).map (pushforwardSheafComposeIso G i F).hom ≫
        (pullbackPushforwardBaseChange B h).app ((sheafCompose _ G).obj F) ≫
        (pushforward B i').map ((pullbackSheafComposeIso G f').hom.app F) := by
  rw [← Iso.app_inv, Iso.eq_inv_comp, Iso.app_hom, pullbackSheafComposeIso_hom,
    pullbackSheafComposeIso_hom]
  exact pullbackSheafComposeComparison_comp_pullbackPushforwardBaseChange_app
    G h F

/-- **The base change morphism for `B` at `G ∘ F`, through `G`.** For a commutative square
`f' ≫ i = i' ≫ f`, a functor `G : A ⥤ B` that preserves the colimits that define the stalks at
every point of the four spaces, and a sheaf `F` on `Y'`: the inverse of the isomorphism
`f^* (G ∘ i_* F) ≅ G ∘ f^* i_* F` of `TopCat.Sheaf.pullbackSheafComposeIso`, followed by the
pullback along `f` of `G ∘ i_* F ≅ i_* (G ∘ F)` and by the base change morphism at `G ∘ F`, is
`G` applied to the base change morphism at `F`, followed by the isomorphism
`G ∘ i'_* f'^* F ≅ i'_* (G ∘ f'^* F)` and by `i'_*` of the inverse of the isomorphism
`f'^* (G ∘ F) ≅ G ∘ f'^* F`. -/
@[reassoc]
theorem pullbackSheafComposeIso_inv_app_comp_pullbackPushforwardBaseChange_app
    [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]
    [∀ x' : X', PreservesColimitsOfShape (OpenNhds x')ᵒᵖ G]
    [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ G]
    [∀ y' : Y', PreservesColimitsOfShape (OpenNhds y')ᵒᵖ G]
    (h : f' ≫ i = i' ≫ f) (F : Y'.Sheaf A) :
    (pullbackSheafComposeIso G f).inv.app ((pushforward A i).obj F) ≫
        (pullback B f).map (pushforwardSheafComposeIso G i F).hom ≫
        (pullbackPushforwardBaseChange B h).app ((sheafCompose _ G).obj F) =
      (sheafCompose _ G).map ((pullbackPushforwardBaseChange A h).app F) ≫
        (pushforwardSheafComposeIso G i' ((pullback A f').obj F)).hom ≫
        (pushforward B i').map ((pullbackSheafComposeIso G f').inv.app F) := by
  rw [sheafCompose_map_pullbackPushforwardBaseChange_app_comp_pushforwardSheafComposeIso_hom_assoc,
    ← Functor.map_comp (pushforward B i'), Iso.hom_inv_id_app]
  simp only [Functor.comp_obj, CategoryTheory.Functor.map_id, Category.comp_id]

end Compose

end TopCat.Sheaf

end
