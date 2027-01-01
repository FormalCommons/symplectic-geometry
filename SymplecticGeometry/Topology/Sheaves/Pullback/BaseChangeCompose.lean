/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.BaseChange.Comp
public import SymplecticGeometry.Topology.Sheaves.Compose.Basic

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
* The lemma
`pushforward_map_pullbackSheafComposeIso_inv_app_comp_pullbackPushforwardBaseChangeIsoOfIso_inv_app`
  in `TopCat.Sheaf`: `G` moved past the inverse base change isomorphism of a square of
  homeomorphisms, and `TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso_inv_app_sheafCompose`,
  the same solved for `G` applied to that isomorphism.
* `TopCat.Sheaf.pushforwardSheafComposeIso_inv_comp_pullbackPushforwardBaseChangeIsoOfIso_inv_app`:
  the base change isomorphisms of three squares of homeomorphisms, pasted through `G`.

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
  refine pullback_hom_ext' ?_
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

section ComposeIso

variable {A : Type v} {B : Type w} [Category.{u} A] [Category.{u} B]
  {FA : A → A → Type*} {CA : A → Type u} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)]
  [ConcreteCategory.{u} A FA] [HasColimits A] [HasLimits A]
  [PreservesLimits (CategoryTheory.forget A)] [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  {FB : B → B → Type*} {CB : B → Type u} [∀ X Y, FunLike (FB X Y) (CB X) (CB Y)]
  [ConcreteCategory.{u} B FB] [HasColimits B] [HasLimits B]
  [PreservesLimits (CategoryTheory.forget B)] [PreservesFilteredColimits (CategoryTheory.forget B)]
  [(CategoryTheory.forget B).ReflectsIsomorphisms]
  (G : A ⥤ B) {X X' Y Y' : TopCat.{u}} (H : Y' ≅ Y) (H' : X' ≅ X) {f' : X' ⟶ Y'} {f : X ⟶ Y}
  [(Opens.grothendieckTopology X).HasSheafCompose G]
  [(Opens.grothendieckTopology X').HasSheafCompose G]
  [(Opens.grothendieckTopology Y).HasSheafCompose G]
  [(Opens.grothendieckTopology Y').HasSheafCompose G]
  [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]
  [∀ x' : X', PreservesColimitsOfShape (OpenNhds x')ᵒᵖ G]
  [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ G]
  [∀ y' : Y', PreservesColimitsOfShape (OpenNhds y')ᵒᵖ G]

/-- **`G` moved past the inverse base change isomorphism of a square of homeomorphisms.** For
homeomorphisms `H : Y' ≅ Y` and `H' : X' ≅ X` and maps `f' : X' ⟶ Y'`, `f : X ⟶ Y` with
`f' ≫ H = H' ≫ f`, a functor `G : A ⥤ B` that preserves the colimits that define the stalks at
every point of the four spaces, and a sheaf `F` on `Y'`: the pushforward along `H'` of the
isomorphism `G ∘ f'^* F ≅ f'^* (G ∘ F)`, followed by the inverse base change isomorphism
`H'_* f'^* (G ∘ F) ≅ f^* H_* (G ∘ F)`, is the move of `G` past `H'_*`, then `G` applied to the
inverse base change isomorphism at `F`, the isomorphism `G ∘ f^* H_* F ≅ f^* (G ∘ H_* F)`, and
the pullback along `f` of `G ∘ H_* F ≅ H_* (G ∘ F)`. -/
@[reassoc]
theorem
  pushforward_map_pullbackSheafComposeIso_inv_app_comp_pullbackPushforwardBaseChangeIsoOfIso_inv_app
    (h : f' ≫ H.hom = H'.hom ≫ f) (F : Y'.Sheaf A) :
    (pushforward B H'.hom).map ((pullbackSheafComposeIso G f').inv.app F) ≫
        (pullbackPushforwardBaseChangeIsoOfIso B H H' h).inv.app ((sheafCompose _ G).obj F) =
      (pushforwardSheafComposeIso G H'.hom ((pullback A f').obj F)).inv ≫
        (sheafCompose _ G).map ((pullbackPushforwardBaseChangeIsoOfIso A H H' h).inv.app F) ≫
        (pullbackSheafComposeIso G f).inv.app ((pushforward A H.hom).obj F) ≫
        (pullback B f).map (pushforwardSheafComposeIso G H.hom F).hom := by
  rw [Iso.eq_inv_comp, ← cancel_mono ((pullbackPushforwardBaseChangeIsoOfIso B H H' h).hom.app _)]
  simp only [Category.assoc, Iso.inv_hom_id_app]
  -- `erw`: the identity sits at an object written through a composite functor
  erw [Category.comp_id]
  rw [pullbackPushforwardBaseChangeIsoOfIso_hom,
    pullbackSheafComposeIso_inv_app_comp_pullbackPushforwardBaseChange_app,
    ← Functor.map_comp_assoc, ← pullbackPushforwardBaseChangeIsoOfIso_hom A H H' h,
    Iso.inv_hom_id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]

/-- **`G` moved past the inverse base change isomorphism, solved for `G` applied to it.** For
homeomorphisms `H : Y' ≅ Y` and `H' : X' ≅ X`, maps `f' : X' ⟶ Y'` and `f : X ⟶ Y` with
`f' ≫ H = H' ≫ f`, a functor `G` as in the lemma above and a sheaf `F` on `Y'`: the pushforward
along `H'` of `G ∘ f'^* F ≅ f'^* (G ∘ F)`, the inverse base change isomorphism
`H'_* f'^* (G ∘ F) ≅ f^* H_* (G ∘ F)` and the pullback along `f` of `H_* (G ∘ F) ≅ G ∘ H_* F`
compose to the move of `G` past `H'_*`, `G` applied to the inverse base change isomorphism at
`F`, and the isomorphism `G ∘ f^* H_* F ≅ f^* (G ∘ H_* F)`. -/
@[reassoc]
theorem pullbackPushforwardBaseChangeIsoOfIso_inv_app_sheafCompose
    (h : f' ≫ H.hom = H'.hom ≫ f) (F : Y'.Sheaf A) :
    (pushforward B H'.hom).map ((pullbackSheafComposeIso G f').inv.app F) ≫
        (pullbackPushforwardBaseChangeIsoOfIso B H H' h).inv.app ((sheafCompose _ G).obj F) ≫
        (pullback B f).map (pushforwardSheafComposeIso G H.hom F).inv =
      (pushforwardSheafComposeIso G H'.hom ((pullback A f').obj F)).inv ≫
        (sheafCompose _ G).map ((pullbackPushforwardBaseChangeIsoOfIso A H H' h).inv.app F) ≫
        (pullbackSheafComposeIso G f).inv.app ((pushforward A H.hom).obj F) := by
  rw [reassoc_of% (
  pushforward_map_pullbackSheafComposeIso_inv_app_comp_pullbackPushforwardBaseChangeIsoOfIso_inv_app
      G H H' h), ← Functor.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

end ComposeIso

section PasteIso

variable {A : Type v} {B : Type w} [Category.{u} A] [Category.{u} B]
  {FA : A → A → Type*} {CA : A → Type u} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)]
  [ConcreteCategory.{u} A FA] [HasColimits A] [HasLimits A]
  [PreservesLimits (CategoryTheory.forget A)] [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  {FB : B → B → Type*} {CB : B → Type u} [∀ X Y, FunLike (FB X Y) (CB X) (CB Y)]
  [ConcreteCategory.{u} B FB] [HasColimits B] [HasLimits B]
  [PreservesLimits (CategoryTheory.forget B)] [PreservesFilteredColimits (CategoryTheory.forget B)]
  [(CategoryTheory.forget B).ReflectsIsomorphisms]
  (G : A ⥤ B) {R' U W W' V V' : TopCat.{u}} (Ψ : R' ≅ U) (Φ : W' ≅ W) (Φ' : V' ≅ V)
  {jW' : W' ⟶ R'} {jV' : V' ⟶ R'} {c : W ⟶ U} {b : V ⟶ U} {a : W ⟶ V} {a' : W' ⟶ V'}
  (hc : jW' ≫ Ψ.hom = Φ.hom ≫ c) (hb : jV' ≫ Ψ.hom = Φ'.hom ≫ b)
  (ha : a' ≫ Φ'.hom = Φ.hom ≫ a) (e : a ≫ b = c) (e' : a' ≫ jV' = jW')
  [(Opens.grothendieckTopology W).HasSheafCompose G]
  [(Opens.grothendieckTopology W').HasSheafCompose G]
  [(Opens.grothendieckTopology V).HasSheafCompose G]
  [(Opens.grothendieckTopology V').HasSheafCompose G]
  [∀ x : W, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]
  [∀ x : W', PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]
  [∀ y : V, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ G]
  [∀ y : V', PreservesColimitsOfShape (OpenNhds y)ᵒᵖ G]

/-- **Pasting base change squares through a twist.** Let `Ψ : R' ≅ U`, `Φ : W' ≅ W` and
`Φ' : V' ≅ V` be homeomorphisms, with maps `jW' : W' ⟶ R'`, `jV' : V' ⟶ R'`, `c : W ⟶ U`,
`b : V ⟶ U`, `a' : W' ⟶ V'` and `a : W ⟶ V` forming the commutative squares `hc`, `hb` and
`ha`, with `a ≫ b = c` and `a' ≫ jV' = jW'`. For a sheaf `F` on `R'` and a functor `G`, the
two isomorphisms `Φ_* (G ∘ jW'^* F) ≅ a^* (G ∘ b^* Ψ_* F)` agree: one moves `G` past `Φ_*`,
applies the base change of `hc` and the identification `c^* ≅ a^* b^*`, and moves `G` past
`a^*`; the other identifies `jW'^*` with `a'^* jV'^*`, moves `G` past `a'^*`, applies the base
change of `ha`, moves `G` past `Φ'_*`, and applies the base change of `hb` under `a^*`. -/
theorem pushforwardSheafComposeIso_inv_comp_pullbackPushforwardBaseChangeIsoOfIso_inv_app
    (F : R'.Sheaf A) :
    (pushforwardSheafComposeIso G Φ.hom ((pullback A jW').obj F)).inv ≫
      (sheafCompose _ G).map ((pullbackPushforwardBaseChangeIsoOfIso A Ψ Φ hc).inv.app F) ≫
      (sheafCompose _ G).map ((pullbackCompIsoOfEq A e).inv.app ((pushforward A Ψ.hom).obj F)) ≫
      (pullbackSheafComposeIso G a).inv.app ((pullback A b).obj ((pushforward A Ψ.hom).obj F)) =
    (pushforward B Φ.hom).map ((sheafCompose _ G).map ((pullbackCompIsoOfEq A e').inv.app F)) ≫
      (pushforward B Φ.hom).map ((pullbackSheafComposeIso G a').inv.app ((pullback A jV').obj F)) ≫
      (pullbackPushforwardBaseChangeIsoOfIso B Φ' Φ ha).inv.app
        ((sheafCompose _ G).obj ((pullback A jV').obj F)) ≫
      (pullback B a).map (pushforwardSheafComposeIso G Φ'.hom ((pullback A jV').obj F)).inv ≫
      (pullback B a).map ((sheafCompose _ G).map
        ((pullbackPushforwardBaseChangeIsoOfIso A Ψ Φ' hb).inv.app F)) := by
  have hBC := pullbackPushforwardBaseChange_app_of_comp_eq A ha hb e e' hc F
  have key : (pullbackPushforwardBaseChangeIsoOfIso A Ψ Φ hc).inv.app F ≫
      (pullbackCompIsoOfEq A e).inv.app ((pushforward A Ψ.hom).obj F) =
      (pushforward A Φ.hom).map ((pullbackCompIsoOfEq A e').inv.app F) ≫
        (pullbackPushforwardBaseChangeIsoOfIso A Φ' Φ ha).inv.app ((pullback A jV').obj F) ≫
        (pullback A a).map ((pullbackPushforwardBaseChangeIsoOfIso A Ψ Φ' hb).inv.app F) := by
    rw [← cancel_epi ((pullbackPushforwardBaseChangeIsoOfIso A Ψ Φ hc).hom.app F),
      Iso.hom_inv_id_app_assoc, pullbackPushforwardBaseChangeIsoOfIso_hom, hBC]
    simp only [Functor.comp_obj, Category.assoc, Iso.hom_inv_id_app_map_assoc,
      pullbackPushforwardBaseChange_app_comp_pullbackPushforwardBaseChangeIsoOfIso_inv_app_assoc]
    rw [← Functor.map_comp,
      pullbackPushforwardBaseChange_app_comp_pullbackPushforwardBaseChangeIsoOfIso_inv_app]
    -- `erw`: the identities sit at objects written through composite functors, `(F ⋙ G).obj X`,
    -- which `rw` does not unfold
    erw [CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm
  rw [← Functor.map_comp_assoc, key]
  simp only [Functor.map_comp, Category.assoc]
  have hN := pullbackSheafComposeIso_inv_naturality G (f := a)
    ((pullbackPushforwardBaseChangeIsoOfIso A Ψ Φ' hb).inv.app F)
  -- `erw`: the goal writes `Φ'_* jV'^* F` as `(jV'^* ⋙ Φ'_*).obj F`
  erw [← hN]
  rw [pushforwardSheafComposeIso_inv_naturality_assoc,
    pullbackPushforwardBaseChangeIsoOfIso_inv_app_sheafCompose_assoc]
  -- the two sides differ only in objects written through composite functors
  rfl

end PasteIso

end TopCat.Sheaf

end
