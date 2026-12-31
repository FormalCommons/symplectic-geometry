/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Pullback.BaseChangeCompose
public import SymplecticGeometry.Topology.Sheaves.Pullback.InvIsoPushforward

/-!
# Pulling back along a pasted square of homeomorphisms

Let `Φ : P' ≅ P` and `Φ' : Q' ≅ Q` be homeomorphisms over a map `j : W ⟶ Z`, through squares
`ι₁' ≫ j = Φ ≫ ι₁` and `ι₂' ≫ j = Φ' ≫ ι₂`, where `ι₁` and `ι₁'` factor through `ι₂` and
`ι₂'` by maps `i : P ⟶ Q` and `i' : P' ⟶ Q'` with `i' ≫ Φ' = Φ ≫ i`. For a sheaf `F` on `Z`,
this file writes the isomorphism `Φ_* ι₁'^* j^* F ≅ ι₁^* F` of
`TopCat.Sheaf.pullbackCompPushforwardIsoOfComm` through that of the square of `ι₂`:

* `TopCat.Sheaf.pullbackCompPushforwardIsoOfComm_hom_app_of_comp_eq`: it is the pullback along `i`
  of the isomorphism for `ι₂`, read through the inverse base change isomorphism of the square of
  `i'` and `i` and the identifications of iterated pullbacks `TopCat.Sheaf.pullbackCompIsoOfEq`;
* `TopCat.Sheaf.sheafCompose_map_pullbackCompPushforwardIsoOfComm_hom_app_of_comp_eq`: the same
  after composing with a functor `G` of the coefficients that preserves the colimits that define
  stalks, with `G` moved past the pullbacks and pushforwards.

The first proof writes both base change isomorphisms through
`TopCat.Sheaf.pullbackInvIsoPushforwardHom`
(`TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso_inv_app_eq_pullbackInvIsoPushforwardHom`)
and compares the identifications that are left by their associativity,
`TopCat.Sheaf.pullbackCompIsoOfEq_hom_app_comp`. The second follows from the first and
`TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso_inv_app_sheafCompose`.
-/

public section

open CategoryTheory Limits TopologicalSpace

universe u v w

namespace TopCat.Sheaf

section Paste

variable {A : Type v} [Category.{u} A] {FA : A → A → Type*} {CA : A → Type u}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA] [HasColimits A]
  [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
  [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  {W Z P P' Q Q' : TopCat.{u}} (Φ : P' ≅ P) (Φ' : Q' ≅ Q) {j : W ⟶ Z}
  {ι₁' : P' ⟶ W} {ι₂' : Q' ⟶ W} {ι₁ : P ⟶ Z} {ι₂ : Q ⟶ Z} {i' : P' ⟶ Q'} {i : P ⟶ Q}
  (w₁ : ι₁' ≫ j = Φ.hom ≫ ι₁) (w₂ : ι₂' ≫ j = Φ'.hom ≫ ι₂) (ha : i' ≫ Φ'.hom = Φ.hom ≫ i)
  (e : i ≫ ι₂ = ι₁) (e' : i' ≫ ι₂' = ι₁')

/-- **`pullbackCompPushforwardIsoOfComm` of a pasted square.** Let `Φ : P' ≅ P` and
`Φ' : Q' ≅ Q` be homeomorphisms, `i' : P' ⟶ Q'` and `i : P ⟶ Q` maps with
`i' ≫ Φ' = Φ ≫ i`, and `ι₂' : Q' ⟶ W`, `ι₂ : Q ⟶ Z`, `j : W ⟶ Z` with
`ι₂' ≫ j = Φ' ≫ ι₂`, and `ι₁' : P' ⟶ W`, `ι₁ : P ⟶ Z` with `i' ≫ ι₂' = ι₁'`, `i ≫ ι₂ = ι₁` and
`ι₁' ≫ j = Φ ≫ ι₁` (which follows from the others; it is an argument so that any proof of it may
be given).
For a sheaf `F` on `Z`, the isomorphism `Φ_* ι₁'^* j^* F ≅ ι₁^* F` of
`TopCat.Sheaf.pullbackCompPushforwardIsoOfComm` is the identification `ι₁'^* ≅ i'^* ι₂'^*`
under `Φ_*`, the inverse base change isomorphism `Φ_* i'^* ≅ i^* Φ'_*` of the square of `i'`
and `i`, the pullback along `i` of the isomorphism `Φ'_* ι₂'^* j^* F ≅ ι₂^* F`, and the
identification `i^* ι₂^* ≅ ι₁^*`. -/
theorem pullbackCompPushforwardIsoOfComm_hom_app_of_comp_eq (F : Z.Sheaf A) :
    (pullbackCompPushforwardIsoOfComm A Φ w₁).hom.app F =
      (pushforward A Φ.hom).map ((pullbackCompIsoOfEq A e').inv.app ((pullback A j).obj F)) ≫
        (pullbackPushforwardBaseChangeIsoOfIso A Φ' Φ ha).inv.app
          ((pullback A ι₂').obj ((pullback A j).obj F)) ≫
        (pullback A i).map ((pullbackCompPushforwardIsoOfComm A Φ' w₂).hom.app F) ≫
        (pullbackCompIsoOfEq A e).hom.app F := by
  rw [pullbackPushforwardBaseChangeIsoOfIso_inv_app_eq_pullbackInvIsoPushforwardHom,
    pullbackCompPushforwardIsoOfComm_hom_app, pullbackCompPushforwardIsoOfComm_hom_app]
  simp only [Functor.map_comp, Category.assoc]
  -- `i^*` of `PIPH(Φ').hom ≫ Φ'_* m ≫ PIPH(Φ').inv` is `i^* Φ'.inv^* m`
  have hn := (pullbackInvIsoPushforwardHom A Φ').hom.naturality
    ((pullbackCompIsoOfEq A (f := ι₂') (g := j) rfl).hom.app F)
  have hn2 : (pullbackInvIsoPushforwardHom A Φ').hom.app
        ((pullback A ι₂').obj ((pullback A j).obj F)) ≫
      (pushforward A Φ'.hom).map ((pullbackCompIsoOfEq A (f := ι₂') (g := j) rfl).hom.app F) ≫
      (pullbackInvIsoPushforwardHom A Φ').inv.app ((pullback A (ι₂' ≫ j)).obj F) =
      (pullback A Φ'.inv).map ((pullbackCompIsoOfEq A (f := ι₂') (g := j) rfl).hom.app F) := by
    rw [← Category.assoc, ← Iso.app_inv, Iso.comp_inv_eq, Iso.app_hom]
    exact hn.symm
  simp only [← Functor.map_comp_assoc (pullback A i)]
  rw [reassoc_of% hn2]
  -- move `Φ_*` past `PIPH(Φ).inv` on both sides
  have hL := (pullbackInvIsoPushforwardHom A Φ).inv.naturality
    ((pullbackCompIsoOfEq A (f := ι₁') (g := j) rfl).hom.app F)
  have hR := (pullbackInvIsoPushforwardHom A Φ).inv.naturality
    ((pullbackCompIsoOfEq A e').inv.app ((pullback A j).obj F))
  rw [reassoc_of% hL, reassoc_of% hR]
  congr 1
  simp only [pullback_map_pullbackCompIsoOfEq_hom_app_comp_hom_app]
  have hq : (Φ'.inv ≫ ι₂') ≫ j = ι₂ := by
    rw [Category.assoc, w₂, Iso.inv_hom_id_assoc]
  have hp : (i ≫ Φ'.inv ≫ ι₂') ≫ j = ι₁ := by
    rw [Category.assoc, hq, e]
  rw [pullbackCompCompIsoOfEq_hom_app (f := Φ'.inv) (g := ι₂') (h := j), Functor.map_comp,
    Category.assoc, pullbackCompIsoOfEq_hom_app_comp (f := i) (g := Φ'.inv ≫ ι₂') (h := j)
      (k := ι₂) (l := ι₁) (m := i ≫ Φ'.inv ≫ ι₂') hq e rfl hp,
    ← Category.assoc ((pullback A i).map _),
    pullbackCompIsoOfEq_hom_app_comp (f := i) (g := Φ'.inv) (h := ι₂') (k := Φ'.inv ≫ ι₂')
      (l := i ≫ Φ'.inv ≫ ι₂') (m := i ≫ Φ'.inv) rfl rfl rfl (Category.assoc _ _ _),
    Category.assoc, Iso.inv_hom_id_app_assoc]
  have hs : Φ.inv ≫ i' = i ≫ Φ'.inv := (CommSq.mk ha.symm).horiz_inv.w
  have hl : Φ.inv ≫ ι₁' = i ≫ Φ'.inv ≫ ι₂' := by
    rw [← e', ← Category.assoc, hs, Category.assoc]
  rw [← reassoc_of% (pullbackCompIsoOfEq_hom_app_comp (A := A) (f := Φ.inv) (g := i') (h := ι₂')
      (k := ι₁') (l := i ≫ Φ'.inv ≫ ι₂') (m := i ≫ Φ'.inv) e' hl hs (Category.assoc _ _ _)
      ((pullback A j).obj F)),
    ← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    pullbackCompIsoOfEq_hom_app_comp_hom_app]

variable {B : Type w} [Category.{u} B] {FB : B → B → Type*} {CB : B → Type u}
  [∀ X Y, FunLike (FB X Y) (CB X) (CB Y)] [ConcreteCategory.{u} B FB] [HasColimits B]
  [HasLimits B] [PreservesLimits (CategoryTheory.forget B)]
  [PreservesFilteredColimits (CategoryTheory.forget B)]
  [(CategoryTheory.forget B).ReflectsIsomorphisms]
  (G : A ⥤ B)
  [(Opens.grothendieckTopology P).HasSheafCompose G]
  [(Opens.grothendieckTopology P').HasSheafCompose G]
  [(Opens.grothendieckTopology Q).HasSheafCompose G]
  [(Opens.grothendieckTopology Q').HasSheafCompose G]
  [∀ x : P, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]
  [∀ x : P', PreservesColimitsOfShape (OpenNhds x)ᵒᵖ G]
  [∀ y : Q, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ G]
  [∀ y : Q', PreservesColimitsOfShape (OpenNhds y)ᵒᵖ G]

/-- **`pullbackCompPushforwardIsoOfComm` of a pasted square, through a functor.** In the
setting of `pullbackCompPushforwardIsoOfComm_hom_app_of_comp_eq`, let `G` be a functor that
preserves the colimits that define the stalks at every point of `P`, `P'`, `Q` and `Q'`. For a
sheaf `F` on `Z`, the two morphisms `Φ_* (G ∘ ι₁'^* j^* F) ⟶ i^* (G ∘ ι₂^* F)` agree: one moves
`G` past `Φ_*`, applies `G` to the isomorphism `Φ_* ι₁'^* j^* F ≅ ι₁^* F` and to the
identification `ι₁^* ≅ i^* ι₂^*`, and moves `G` past `i^*`; the other identifies `ι₁'^*` with
`i'^* ι₂'^*`, moves `G` past `i'^*`, applies the inverse base change isomorphism of the square
of `i'` and `i`, and then, under `i^*`, moves `G` past `Φ'_*` and applies `G` to
`Φ'_* ι₂'^* j^* F ≅ ι₂^* F`. -/
theorem sheafCompose_map_pullbackCompPushforwardIsoOfComm_hom_app_of_comp_eq (F : Z.Sheaf A) :
    (pushforwardSheafComposeIso G Φ.hom _).inv ≫
      (sheafCompose _ G).map ((pullbackCompPushforwardIsoOfComm A Φ w₁).hom.app F) ≫
      (sheafCompose _ G).map ((pullbackCompIsoOfEq A e).inv.app F) ≫
      (pullbackSheafComposeIso G i).inv.app ((pullback A ι₂).obj F) =
    (pushforward B Φ.hom).map
        ((sheafCompose _ G).map ((pullbackCompIsoOfEq A e').inv.app ((pullback A j).obj F))) ≫
      (pushforward B Φ.hom).map
        ((pullbackSheafComposeIso G i').inv.app ((pullback A ι₂').obj ((pullback A j).obj F))) ≫
      (pullbackPushforwardBaseChangeIsoOfIso B Φ' Φ ha).inv.app
        ((sheafCompose _ G).obj ((pullback A ι₂').obj ((pullback A j).obj F))) ≫
      (pullback B i).map (pushforwardSheafComposeIso G Φ'.hom _).inv ≫
      (pullback B i).map ((sheafCompose _ G).map
        ((pullbackCompPushforwardIsoOfComm A Φ' w₂).hom.app F)) := by
  rw [pullbackCompPushforwardIsoOfComm_hom_app_of_comp_eq Φ Φ' w₁ w₂ ha e e']
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc (sheafCompose _ G) ((pullbackCompIsoOfEq A e).hom.app F),
    Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    ← pullbackSheafComposeIso_inv_naturality,
    pullbackPushforwardBaseChangeIsoOfIso_inv_app_sheafCompose_assoc,
    pushforwardSheafComposeIso_inv_naturality_assoc]
  -- the two sides differ only in an object written through a composite functor
  rfl

end Paste

end TopCat.Sheaf

end
