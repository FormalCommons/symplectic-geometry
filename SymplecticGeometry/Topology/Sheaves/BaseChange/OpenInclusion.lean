/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.BaseChange.Basic
public import SymplecticGeometry.Topology.Homeomorph.RestrictAction
public import TauCeti.Topology.Category.TopCat.Subspace
import Mathlib.Data.Set.Restrict
import SymplecticGeometry.CategoryTheory.Sites.Sheaf

/-!
# Restricting a pushforward to an open set

For a continuous map `j : Y₁ ⟶ Y` and an open subset `Z` of `Y`, consider Tau Ceti's square
`TopCat.ofHom_subtypeVal_comp j (Set.mapsTo_preimage j Z)`:
```
  j⁻¹ Z --ι₁--> Y₁
    |           |
   j_Z          j
    v           v
    Z  ---ι---> Y
```
where `ι` and `ι₁` are the inclusions and `j_Z` is the restriction of `j`. For a sheaf `G` on
`Y₁`, its base change morphism `TopCat.Sheaf.pullbackPushforwardBaseChange` is a morphism
`ι^* j_* G ⟶ (j_Z)_* ι₁^* G` from the restriction to `Z` of the pushforward of `G` to the
pushforward of the restriction of `G` to `j⁻¹ Z`. This file shows that it is an isomorphism, for
every continuous `j` and every sheaf `G`: restricting to an open set commutes with pushing
forward. This is the case of an open inclusion of flat base change, which the sources below prove
for quasi-coherent sheaves on schemes; for an open inclusion it holds for all sheaves on spaces.

The proof works on sections. For any commutative square `f' ≫ i = i' ≫ f`, an open `W` of `Y`
and an open `O ⊆ f⁻¹ W` of `X`, the unit of `f` over `W` restricted to `O`, followed by the base
change morphism over `O`, is the unit of `f'` over `i⁻¹ W` restricted to `i'⁻¹ O`
(`pullbackPushforwardUnit_app_comp_map_comp_pullbackPushforwardBaseChange_app_hom_app` in
`TopCat.Sheaf`, from `SymplecticGeometry.Topology.Sheaves.BaseChange.Basic`). In the square
above, take any open `O` of `Z` and its image `W` in `Y`. Then `ι` is an
open embedding on `O` with image `W`, and `ι₁` is one on `j_Z⁻¹ O` with image `j⁻¹ W`, so both
restricted units are isomorphisms (`TopCat.Sheaf.isIso_pullbackPushforwardUnit_app_comp_map`), and
so is the base change morphism over `O`. The same comparison of restricted units proves
`isIso_stalkFunctor_map_pullbackPushforwardBaseChange_app_of_isLocalHomeomorph` in
`TopologicalSpace.Opens`,
where the open inclusions are the horizontal maps of the square; here it applies over every open,
and no stalks are needed.

## Main declarations

* `IsOpen.pullbackPushforwardBaseChange_app_hom_app_eq`: over an open `O` of `Z`, with image `W`
  in `Y`, the base change morphism `ι^* j_* G ⟶ (j_Z)_* ι₁^* G` is the identity of the sections
  of `G` over `j⁻¹ W`, through the restricted units of `ι` and `ι₁`.
* `IsOpen.isIso_pullbackPushforwardBaseChange_app_ofHom_subtypeVal_comp`: the base change
  morphism `ι^* j_* G ⟶ (j_Z)_* ι₁^* G` is an isomorphism, and
  `IsOpen.pullbackPushforwardBaseChangeIso` is the natural isomorphism whose `hom` is it
  (`IsOpen.pullbackPushforwardBaseChangeIso_hom`).
* `TopologicalSpace.Opens.isIso_pullbackPushforwardBaseChange_app_ofHomVal_comp`: the same for
  an open `W` of `Y`, with the inclusions written `Opens.ofHomVal` and the restriction of `j`
  written `W.ofHomRestrictPreimage j`.

## References

* [R. Hartshorne, *Algebraic Geometry*, Proposition III.9.3][Hartshorne1977]
* [The Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
-/

public section

open CategoryTheory TopologicalSpace Opposite Limits Topology

universe u v

namespace IsOpen

variable (A : Type u) [Category.{v} A] {FA : A → A → Type*} {CA : A → Type v}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{v} A FA] [HasColimits A]
  [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
  [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms] {Y₁ Y : TopCat.{v}} (j : Y₁ ⟶ Y) {Z : Set Y}

open TopCat.Sheaf in
/-- On sections over an open `O` of an open subset `Z` of `Y`, with `W` the image of `O` in `Y`:
the base change morphism `ι^* j_* G ⟶ (j_Z)_* ι₁^* G` of the square
`TopCat.ofHom_subtypeVal_comp j (Set.mapsTo_preimage j Z)`, formed by the inclusions `ι` of `Z`
and `ι₁` of `j⁻¹ Z` and the restriction `j_Z : j⁻¹ Z → Z` of `j`, is the identity of the sections
of `G` over `j⁻¹ W`. On the source, these are identified with the sections of `ι^* j_* G` over `O`
by the unit of `ι` over `W` restricted to `O`, an isomorphism since `ι` is an open embedding on
`O` with image `W` (`TopCat.Sheaf.isIso_pullbackPushforwardUnit_app_comp_map`), and by
`TopCat.Sheaf.pushforwardObjObjIso` for `j`. On the target, they are identified with the
sections of `ι₁^* G` over `j_Z⁻¹ O`, by the unit of `ι₁` over `j⁻¹ W` restricted to
`j_Z⁻¹ O`, then with those of `(j_Z)_* ι₁^* G` over `O` by `TopCat.Sheaf.pushforwardObjObjIso`
for `j_Z`. -/
theorem pullbackPushforwardBaseChange_app_hom_app_eq (hZ : IsOpen Z) (G : Y₁.Sheaf A)
    {O : Opens (TopCat.of Z)} {W : Opens Y} (hW : (W : Set Y) = (↑) '' (O : Set Z))
    (e : O ⟶ (Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal Z))).obj W)
    (e' : (Opens.map (TopCat.ofHom ⟨(Set.mapsTo_preimage j Z).restrict,
      j.hom.continuous.restrict (Set.mapsTo_preimage j Z)⟩)).obj O ⟶
        (Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal (j ⁻¹' Z)))).obj
          ((Opens.map j).obj W)) :
    ((TopCat.Sheaf.pullbackPushforwardBaseChange A
      (TopCat.ofHom_subtypeVal_comp j (Set.mapsTo_preimage j Z))).app G).hom.app (op O) =
      inv (I := TopCat.Sheaf.isIso_pullbackPushforwardUnit_app_comp_map _
          (hZ.isOpenEmbedding_subtypeVal.comp O.isOpen.isOpenEmbedding_subtypeVal) hW e)
        ((TopCat.Sheaf.pullbackPushforwardUnit (TopCat.ofHom (ContinuousMap.subtypeVal Z))
          ((TopCat.Sheaf.pushforward A j).obj G)).app (op W) ≫
          ((TopCat.Sheaf.pullback A (TopCat.ofHom (ContinuousMap.subtypeVal Z))).obj
            ((TopCat.Sheaf.pushforward A j).obj G)).presheaf.map e.op) ≫
        (TopCat.Sheaf.pushforwardObjObjIso j G W).hom ≫
        (TopCat.Sheaf.pullbackPushforwardUnit
          (TopCat.ofHom (ContinuousMap.subtypeVal (j ⁻¹' Z))) G).app (op ((Opens.map j).obj W)) ≫
        ((TopCat.Sheaf.pullback A (TopCat.ofHom (ContinuousMap.subtypeVal (j ⁻¹' Z)))).obj
          G).presheaf.map e'.op ≫
        (TopCat.Sheaf.pushforwardObjObjIso _
          ((TopCat.Sheaf.pullback A (TopCat.ofHom (ContinuousMap.subtypeVal (j ⁻¹' Z)))).obj G)
          O).inv := by
  rw [IsIso.eq_inv_comp]
  simp only [← Category.assoc]
  rw [Iso.eq_comp_inv]
  simp only [Category.assoc]
  exact pullbackPushforwardUnit_app_comp_map_comp_pullbackPushforwardBaseChange_app_hom_app
    A _ G e e'

/-- For a continuous `j : Y₁ ⟶ Y`, an open subset `Z` of `Y` and a sheaf `G` on `Y₁`, the base
change morphism `ι^* j_* G ⟶ (j_Z)_* ι₁^* G` of the square
`TopCat.ofHom_subtypeVal_comp j (Set.mapsTo_preimage j Z)`, formed by the inclusions `ι` of `Z`
and `ι₁` of `j⁻¹ Z` and the restriction `j_Z : j⁻¹ Z → Z` of `j`, is an isomorphism over every
open `O` of `Z`. -/
theorem isIso_pullbackPushforwardBaseChange_app_hom_app_ofHom_subtypeVal_comp (hZ : IsOpen Z)
    (G : Y₁.Sheaf A) (O : Opens (TopCat.of Z)) :
    IsIso (((TopCat.Sheaf.pullbackPushforwardBaseChange A
      (TopCat.ofHom_subtypeVal_comp j (Set.mapsTo_preimage j Z))).app G).hom.app (op O)) := by
  set W : Opens Y := ⟨(↑) '' (O : Set Z), hZ.isOpenMap_subtypeVal _ O.isOpen⟩
  -- `j⁻¹ W` is the image in `Y₁` of `j_Z⁻¹ O`, as sets
  have hW' : ((Opens.map j).obj W : Set Y₁) =
      TopCat.ofHom (ContinuousMap.subtypeVal (j ⁻¹' Z)) ''
        (Opens.map (TopCat.ofHom ⟨(Set.mapsTo_preimage j Z).restrict,
          j.hom.continuous.restrict (Set.mapsTo_preimage j Z)⟩)).obj O :=
    (Set.image_val_preimage_restrictPreimage (f := j) (t := Z)).symm
  have := TopCat.Sheaf.isIso_pullbackPushforwardUnit_app_comp_map G
    ((hZ.preimage j.hom.continuous).isOpenEmbedding_subtypeVal.comp
      (Opens.isOpen _).isOpenEmbedding_subtypeVal) hW'
      (homOfLE fun x hx ↦ hW'.superset ⟨x, hx, rfl⟩)
  rw [pullbackPushforwardBaseChange_app_hom_app_eq A j hZ G (W := W) rfl
    (homOfLE fun z hz ↦ ⟨z, hz, rfl⟩) (homOfLE fun x hx ↦ hW'.superset ⟨x, hx, rfl⟩)]
  -- `inv` of the restricted unit of `ι`, `pushforwardObjObjIso`, the restricted unit of `ι₁`
  -- are isomorphisms, the restricted units by `isIso_pullbackPushforwardUnit_app_comp_map`
  have := TopCat.Sheaf.isIso_pullbackPushforwardUnit_app_comp_map
    ((TopCat.Sheaf.pushforward A j).obj G)
    (hZ.isOpenEmbedding_subtypeVal.comp O.isOpen.isOpenEmbedding_subtypeVal) rfl
    (homOfLE fun z hz ↦ ⟨z, hz, rfl⟩ :
      O ⟶ (Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal Z))).obj W)
  refine IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' inferInstance ?_)
  rw [← Category.assoc]
  infer_instance

/-- For a continuous `j : Y₁ ⟶ Y`, an open subset `Z` of `Y` and a sheaf `G` on `Y₁`, the base
change morphism `ι^* j_* G ⟶ (j_Z)_* ι₁^* G` of the square
`TopCat.ofHom_subtypeVal_comp j (Set.mapsTo_preimage j Z)`, formed by the inclusions `ι` of `Z`
and `ι₁` of `j⁻¹ Z` and the restriction `j_Z : j⁻¹ Z → Z` of `j`, is an isomorphism: restricting
to an open set commutes with pushing forward. -/
theorem isIso_pullbackPushforwardBaseChange_app_ofHom_subtypeVal_comp (hZ : IsOpen Z)
    (G : Y₁.Sheaf A) :
    IsIso ((TopCat.Sheaf.pullbackPushforwardBaseChange A
      (TopCat.ofHom_subtypeVal_comp j (Set.mapsTo_preimage j Z))).app G) :=
  (Sheaf.isIso_iff_isIso_app _).2 fun O ↦
    isIso_pullbackPushforwardBaseChange_app_hom_app_ofHom_subtypeVal_comp A j hZ G O.unop

/-- For a continuous `j : Y₁ ⟶ Y` and an open subset `Z` of `Y`, the isomorphism
`ι^* j_* ≅ (j_Z)_* ι₁^*`, natural in the sheaf on `Y₁`, whose `hom` is the base change
morphism of the square `TopCat.ofHom_subtypeVal_comp j (Set.mapsTo_preimage j Z)`, formed by the
inclusions `ι` of `Z` and `ι₁` of `j⁻¹ Z` and the restriction `j_Z : j⁻¹ Z → Z` of `j`. -/
noncomputable def pullbackPushforwardBaseChangeIso (hZ : IsOpen Z) :
    TopCat.Sheaf.pushforward A j ⋙
        TopCat.Sheaf.pullback A (TopCat.ofHom (ContinuousMap.subtypeVal Z)) ≅
      TopCat.Sheaf.pullback A (TopCat.ofHom (ContinuousMap.subtypeVal (j ⁻¹' Z))) ⋙
        TopCat.Sheaf.pushforward A (TopCat.ofHom ⟨(Set.mapsTo_preimage j Z).restrict,
          j.hom.continuous.restrict (Set.mapsTo_preimage j Z)⟩) :=
  have := isIso_pullbackPushforwardBaseChange_app_ofHom_subtypeVal_comp A j hZ
  have := NatIso.isIso_of_isIso_app (TopCat.Sheaf.pullbackPushforwardBaseChange A
    (TopCat.ofHom_subtypeVal_comp j (Set.mapsTo_preimage j Z)))
  asIso (TopCat.Sheaf.pullbackPushforwardBaseChange A
    (TopCat.ofHom_subtypeVal_comp j (Set.mapsTo_preimage j Z)))

@[simp]
theorem pullbackPushforwardBaseChangeIso_hom (hZ : IsOpen Z) :
    (pullbackPushforwardBaseChangeIso A j hZ).hom = TopCat.Sheaf.pullbackPushforwardBaseChange A
      (TopCat.ofHom_subtypeVal_comp j (Set.mapsTo_preimage j Z)) :=
  (rfl)

end IsOpen

namespace TopologicalSpace.Opens

variable (A : Type u) [Category.{v} A] {FA : A → A → Type*} {CA : A → Type v}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{v} A FA] [HasColimits A]
  [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
  [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms] {Y₁ Y : TopCat.{v}} (j : Y₁ ⟶ Y)

/-- For a continuous `j : Y₁ ⟶ Y`, an open `W` of `Y` and a sheaf `G` on `Y₁`, the base change
morphism `ι^* j_* G ⟶ (j_W)_* ι₁^* G` of the square
`TopologicalSpace.Opens.ofHomVal_comp_eq_ofHomRestrictPreimage_comp j W`, formed by the
inclusions `ι = W.ofHomVal` and `ι₁` of `j⁻¹ W` and the restriction
`j_W = W.ofHomRestrictPreimage j` of `j`, is an isomorphism. -/
theorem isIso_pullbackPushforwardBaseChange_app_ofHomVal_comp (W : Opens Y) (G : Y₁.Sheaf A) :
    IsIso ((TopCat.Sheaf.pullbackPushforwardBaseChange A
      (ofHomVal_comp_eq_ofHomRestrictPreimage_comp j W)).app G) :=
  -- this is the square `TopCat.ofHom_subtypeVal_comp j (Set.mapsTo_preimage j W)` by definition:
  -- `Opens.ofHomVal` and `Opens.ofHomRestrictPreimage` are reducible, and their sources are the
  -- subtypes of `W` and of `j ⁻¹' W`
  IsOpen.isIso_pullbackPushforwardBaseChange_app_ofHom_subtypeVal_comp A j W.isOpen G

end TopologicalSpace.Opens

end
