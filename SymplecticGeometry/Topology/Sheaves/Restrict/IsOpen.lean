/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Restrict.Pushforward
public import SymplecticGeometry.Topology.Sheaves.Restrict.Stalks

/-!
# Restricting sheaves to an open subset given as a set

The declarations of `SymplecticGeometry.Topology.Sheaves.Restrict.Basic`,
`SymplecticGeometry.Topology.Sheaves.Restrict.Stalks` and
`SymplecticGeometry.Topology.Sheaves.Restrict.Pushforward` for an open subset `s` of `X`, given as a
set with `hs : IsOpen s`, with the inclusion written as `ContinuousMap.subtypeVal s`.

## Main declarations

* `IsOpen.sheafRestrictPushforwardIso`, `IsOpen.sheafRestrictPushforwardAdjunction` and
  `IsOpen.sheafRestrictPushforwardIsoPushforwardInclusion`, with the lemmas about them: the
  same for an open subset `s` given as a set with `hs : IsOpen s`, restricting to the open
  `⟨s, hs⟩` and pushing forward along `TopCat.ofHom (ContinuousMap.subtypeVal s)` in place of
  `TopCat.ofHom` of `Subtype.val` on `⟨s, hs⟩`. The first two are the declarations for `⟨s, hs⟩`,
  as their `_def` lemmas say; the third, like the one for opens, is `sheafRestrictPushforwardIso`
  of `V` at the pushforward along `s → V`, as its `_def` lemma says.
  On an open `W` of `X`, the morphism that `IsOpen.sheafRestrictPushforwardAdjunction` attaches to
  `α : F|_s ⟶ G` is a restriction map of `F` followed by a component of `α`
  (`IsOpen.sheafRestrictPushforwardAdjunction_homEquiv_apply_hom_app`), written with the
  `eqToHom`s of `TopologicalSpace.Opens.sheafRestrict_obj_obj_obj'` and
  `TopCat.Sheaf.pushforward_obj_obj_obj` (from `Pushforward.lean`), so that composites with it
  reassociate without unfolding.
  The unit is written the same way, as a restriction map of `F` followed by these two
  `eqToHom`s (`IsOpen.sheafRestrictPushforwardAdjunction_unit_app_hom_app`), as for opens.
* `IsOpen.sheafRestrictPushforwardLift`, with
  `IsOpen.restrictAlongInclusion_map_sheafRestrictPushforwardLift`,
  `IsOpen.restrictAlongInclusion_map_sheafRestrictPushforwardLift_of_le`,
  `IsOpen.comp_sheafRestrictPushforwardLift` and
  `IsOpen.sheafRestrictPushforwardLift_restrictAlongInclusion_map`: the lift of
  `SymplecticGeometry.Topology.Sheaves.Restrict.Pushforward` of a morphism on `s ⊓ U`, for the
  open `⟨s, hs⟩`, as its `_def` lemma says. It is unique by
  `IsOpen.sheafRestrict_pushforward_hom_ext`, and its restrictions are read through
  `IsOpen.restrictAlongInclusionSheafRestrictPushforwardIso`, the forms for `⟨s, hs⟩` of the
  declarations of `Pushforward.lean`, stated for `ContinuousMap.subtypeVal s`.
* `IsOpen.sheafRestrictPushforwardExtend`: for a sheaf `F` on `X`, a sheaf `G` on `s` and an open
  `U` of `X`, the extension to `U` of a morphism between the restrictions to `s ⊓ U` of `F` and of
  the pushforward `ι_* G`. Its restriction to every open `W ≤ U` inside `s` is the restriction of
  the morphism (`IsOpen.restrictAlongInclusion_map_sheafRestrictPushforwardExtend`); it is natural
  in `F` (`IsOpen.sheafRestrict_map_comp_sheafRestrictPushforwardExtend`), the extension of the
  identity is the identity (`IsOpen.sheafRestrictPushforwardExtend_id`), and the extension of a
  restriction to `s ⊓ U` is the restriction to `U`
  (`IsOpen.sheafRestrictPushforwardExtend_sheafRestrict_map`).
* `IsOpen.isIso_stalkFunctor_map_sheafRestrictPushforwardAdjunction_unit_app_of_mem`: the unit
  `F ⟶ ι_* ι^* F` of `IsOpen.sheafRestrictPushforwardAdjunction` is an isomorphism on stalks at
  every point of `s`. Read through `TopCat.Presheaf.stalkPushforward` and
  `TopologicalSpace.Opens.sheafRestrictStalkIso`, its stalk map at a point of `s` is the identity
  (`IsOpen.stalkFunctor_map_unit_comp_stalkPushforward_comp_sheafRestrictStalkIso_hom`).
-/

public section

universe u v w

open CategoryTheory Opposite TopologicalSpace Topology

namespace IsOpen

/-! ### The inclusion of an open subset, as `ContinuousMap.subtypeVal`

The isomorphisms and the adjunction of `Restrict.Basic`, for an open subset `s` of `X` given as a
set with `hs : IsOpen s`, with the pushforward along `TopCat.ofHom (ContinuousMap.subtypeVal s)`
in place of the pushforward along `TopCat.ofHom` of `Subtype.val` on the open `⟨s, hs⟩`. The two
inclusions agree by definition, so `IsOpen.sheafRestrictPushforwardIso` and
`IsOpen.sheafRestrictPushforwardAdjunction` are the ones for `⟨s, hs⟩`, as their `_def` lemmas
say, while `IsOpen.sheafRestrictPushforwardIsoPushforwardInclusion`, like the one for opens, is
`sheafRestrictPushforwardIso` of `V`, as its `_def` lemma says. Each lemma is the one for
`⟨s, hs⟩`, whose statement Lean matches with this one by unfolding `ContinuousMap.subtypeVal`.
Stated for `ContinuousMap.subtypeVal`, they can be rewritten with in goals about a sheaf pushed
forward along it, where `rw` does not unfold it. -/

variable {X : TopCat.{u}} {s : Set X} (hs : IsOpen s) {A : Type v} [Category.{w} A]

/-- For an open subset `s` of `X`, the restriction to `s` of the pushforward of a sheaf `G` on `s`
along the inclusion `ContinuousMap.subtypeVal s` is isomorphic to `G`. -/
noncomputable def sheafRestrictPushforwardIso (G : (TopCat.of s).Sheaf A) :
    -- `@Iso` with the category of sheaves on `TopCat.of s`, that of `G`, rather than the one
    -- on `⟨s, hs⟩` in which the restriction lands, so that it composes with isomorphisms of
    -- sheaves on `TopCat.of s`
    @Iso ((TopCat.of s).Sheaf A) _ ((⟨s, hs⟩ : Opens X).sheafRestrict.obj
        ((TopCat.Sheaf.pushforward A (TopCat.ofHom (ContinuousMap.subtypeVal s))).obj G)) G :=
  Opens.sheafRestrictPushforwardIso ⟨s, hs⟩ G

/-- The isomorphism `IsOpen.sheafRestrictPushforwardIso` is
`TopologicalSpace.Opens.sheafRestrictPushforwardIso` of the open `⟨s, hs⟩`. -/
lemma sheafRestrictPushforwardIso_def (G : (TopCat.of s).Sheaf A) :
    hs.sheafRestrictPushforwardIso G = Opens.sheafRestrictPushforwardIso ⟨s, hs⟩ G :=
  (rfl)

/-- On an open `V` of `s`, the isomorphism `IsOpen.sheafRestrictPushforwardIso` is the
restriction map of `G` along the equality of `V` with the preimage of its image, after the
`eqToHom`s of `Opens.sheafRestrict_obj_obj_obj'` and `TopCat.Sheaf.pushforward_obj_obj_obj`, as in
`Opens.sheafRestrictPushforwardIso_hom_hom_app`. -/
@[simp]
-- `op V` is typed in `Opens s`, not `Opens (TopCat.of s)`: the keys of a lemma keep the
-- projection `(TopCat.of s).carrier`, which `simp` reduces to `s` in a goal before it tries post
-- lemmas, so the keys would then never match.
lemma sheafRestrictPushforwardIso_hom_hom_app (G : (TopCat.of s).Sheaf A)
    (V : Opens (TopCat.of s)) :
    (hs.sheafRestrictPushforwardIso G).hom.hom.app (op V : (Opens s)ᵒᵖ) =
      eqToHom (Opens.sheafRestrict_obj_obj_obj' ⟨s, hs⟩ _ V) ≫
        eqToHom (TopCat.Sheaf.pushforward_obj_obj_obj (TopCat.ofHom (ContinuousMap.subtypeVal s))
          G (hs.isOpenEmbedding_subtypeVal.isOpenMap.functor.obj V)) ≫
        G.obj.map (eqToHom (Opens.map_functor_eq' (TopCat.ofHom (ContinuousMap.subtypeVal s))
          hs.isOpenEmbedding_subtypeVal V).symm).op :=
  Opens.sheafRestrictPushforwardIso_hom_hom_app ⟨s, hs⟩ G V

/-- On an open `V` of `s`, the inverse of `IsOpen.sheafRestrictPushforwardIso` is the restriction
map of `G` along the equality of the preimage of the image of `V` with `V`, followed by the
`eqToHom`s of `TopCat.Sheaf.pushforward_obj_obj_obj` and `Opens.sheafRestrict_obj_obj_obj'`, as in
`Opens.sheafRestrictPushforwardIso_inv_hom_app`. -/
@[simp]
-- `op V` is typed in `Opens s`, not `Opens (TopCat.of s)`: the keys of a lemma keep the
-- projection `(TopCat.of s).carrier`, which `simp` reduces to `s` in a goal before it tries post
-- lemmas, so the keys would then never match.
lemma sheafRestrictPushforwardIso_inv_hom_app (G : (TopCat.of s).Sheaf A)
    (V : Opens (TopCat.of s)) :
    (hs.sheafRestrictPushforwardIso G).inv.hom.app (op V : (Opens s)ᵒᵖ) =
      G.obj.map (eqToHom (Opens.map_functor_eq' (TopCat.ofHom (ContinuousMap.subtypeVal s))
          hs.isOpenEmbedding_subtypeVal V)).op ≫
        eqToHom (TopCat.Sheaf.pushforward_obj_obj_obj (TopCat.ofHom (ContinuousMap.subtypeVal s))
          G (hs.isOpenEmbedding_subtypeVal.isOpenMap.functor.obj V)).symm ≫
        eqToHom (Opens.sheafRestrict_obj_obj_obj' ⟨s, hs⟩ _ V).symm :=
  Opens.sheafRestrictPushforwardIso_inv_hom_app ⟨s, hs⟩ G V

variable (A) in
/-- For an open subset `s` of `X`, restriction of sheaves to `s` is left adjoint to the
pushforward along the inclusion `ContinuousMap.subtypeVal s`. -/
noncomputable def sheafRestrictPushforwardAdjunction :
    (⟨s, hs⟩ : Opens X).sheafRestrict ⊣
      TopCat.Sheaf.pushforward A (TopCat.ofHom (ContinuousMap.subtypeVal s)) :=
  Opens.sheafRestrictPushforwardAdjunction ⟨s, hs⟩ A

variable (A) in
/-- The adjunction `IsOpen.sheafRestrictPushforwardAdjunction` is
`TopologicalSpace.Opens.sheafRestrictPushforwardAdjunction` of the open `⟨s, hs⟩`. -/
lemma sheafRestrictPushforwardAdjunction_def :
    hs.sheafRestrictPushforwardAdjunction A = Opens.sheafRestrictPushforwardAdjunction ⟨s, hs⟩ A :=
  (rfl)

/-- For an open subset `s` of `X` and an open `W` of `X`, the image in `X` of the preimage of `W`
in `s` lies in `W`. This is `IsOpenMap.functor_obj_map_obj_le`, with the image taken along
`Opens.isOpenEmbedding_ofHomVal` and the preimage along `ContinuousMap.subtypeVal s`, the two forms
of the inclusion of `s` in which `IsOpen.sheafRestrictPushforwardAdjunction` is stated. -/
lemma functor_obj_map_obj_subtypeVal_le (W : Opens X) :
    (Opens.isOpenEmbedding_ofHomVal ⟨s, hs⟩).isOpenMap.functor.obj
      ((Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal s))).obj W) ≤ W :=
  (Opens.isOpenEmbedding_ofHomVal ⟨s, hs⟩).isOpenMap.functor_obj_map_obj_le W

/-- On an open `W` of `X`, the unit of `IsOpen.sheafRestrictPushforwardAdjunction` at a sheaf `F`
is the restriction map of `F` from `W` to `W ∩ s`, the image of the preimage `ι⁻¹(W)` in `s`. The
sections of `F` over that image are those of `F|_s` over `ι⁻¹(W)` by
`Opens.sheafRestrict_obj_obj_obj'`, and these are the sections of `ι_* (F|_s)` over `W` by
`TopCat.Sheaf.pushforward_obj_obj_obj`; the two `eqToHom`s make both sides have the same type
without unfolding `Opens.sheafRestrict` or the pushforward, so that composites with the unit
reassociate after a rewrite. -/
lemma sheafRestrictPushforwardAdjunction_unit_app_hom_app (F : X.Sheaf A) (W : Opens X) :
    ((hs.sheafRestrictPushforwardAdjunction A).unit.app F).hom.app (op W) =
      F.obj.map (homOfLE (hs.functor_obj_map_obj_subtypeVal_le W)).op ≫
        eqToHom (Opens.sheafRestrict_obj_obj_obj' ⟨s, hs⟩ F
          ((Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal s))).obj W)).symm ≫
        eqToHom (TopCat.Sheaf.pushforward_obj_obj_obj (TopCat.ofHom (ContinuousMap.subtypeVal s))
          ((⟨s, hs⟩ : Opens X).sheafRestrict.obj F) W).symm :=
  Opens.sheafRestrictPushforwardAdjunction_unit_app_hom_app ⟨s, hs⟩ F W

/-- At a sheaf `G` on `s`, the counit of `IsOpen.sheafRestrictPushforwardAdjunction` is the
isomorphism `IsOpen.sheafRestrictPushforwardIso G`. -/
@[simp]
lemma sheafRestrictPushforwardAdjunction_counit_app (G : (TopCat.of s).Sheaf A) :
    (hs.sheafRestrictPushforwardAdjunction A).counit.app G =
      (hs.sheafRestrictPushforwardIso G).hom :=
  Opens.sheafRestrictPushforwardAdjunction_counit_app ⟨s, hs⟩ G

/-- On an open `W` of `X`, the morphism `F ⟶ ι_* G` that `IsOpen.sheafRestrictPushforwardAdjunction`
attaches to `α : F|_s ⟶ G` is the restriction map of `F` from `W` to the image of the preimage
`ι⁻¹(W)`, followed by the component of `α` on `ι⁻¹(W)`. The sections of `F|_s` over `ι⁻¹(W)` are
those of `F` over that image by `Opens.sheafRestrict_obj_obj_obj'`, and the sections of `ι_* G`
over `W` are those of `G` over `ι⁻¹(W)` by `TopCat.Sheaf.pushforward_obj_obj_obj`; these give the
two `eqToHom`s, so that each factor meets the next without unfolding `Opens.sheafRestrict` or the
pushforward. -/
lemma sheafRestrictPushforwardAdjunction_homEquiv_apply_hom_app (F : X.Sheaf A)
    (G : (TopCat.of s).Sheaf A) (α : (⟨s, hs⟩ : Opens X).sheafRestrict.obj F ⟶ G) (W : Opens X) :
    ((hs.sheafRestrictPushforwardAdjunction A).homEquiv F G α).hom.app (op W) =
      F.obj.map (homOfLE (hs.functor_obj_map_obj_subtypeVal_le W)).op ≫
        eqToHom (Opens.sheafRestrict_obj_obj_obj' ⟨s, hs⟩ F _).symm ≫
        α.hom.app (op ((Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal s))).obj W)) ≫
        eqToHom (TopCat.Sheaf.pushforward_obj_obj_obj _ G W).symm := by
  rw [Adjunction.homEquiv_unit, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    sheafRestrictPushforwardAdjunction_unit_app_hom_app, TopCat.Sheaf.pushforward_map,
    TopCat.Presheaf.pushforward_map_app']
  simp

/-- The counit of `IsOpen.sheafRestrictPushforwardAdjunction` is an isomorphism, so the
pushforward of sheaves along `ContinuousMap.subtypeVal s` is fully faithful. -/
instance : IsIso (hs.sheafRestrictPushforwardAdjunction A).counit :=
  inferInstanceAs (IsIso (Opens.sheafRestrictPushforwardAdjunction ⟨s, hs⟩ A).counit)

/-- The restriction to `s` of the morphism `F ⟶ ι_* G` that
`IsOpen.sheafRestrictPushforwardAdjunction` attaches to the composite of a morphism
`f : F|_s ⟶ (ι_* G)|_s` with the isomorphism `(ι_* G)|_s ≅ G` is `f`. -/
lemma sheafRestrict_map_homEquiv_comp_sheafRestrictPushforwardIso_hom (F : X.Sheaf A)
    (G : (TopCat.of s).Sheaf A)
    (f : (⟨s, hs⟩ : Opens X).sheafRestrict.obj F ⟶ (⟨s, hs⟩ : Opens X).sheafRestrict.obj
      ((TopCat.Sheaf.pushforward A (TopCat.ofHom (ContinuousMap.subtypeVal s))).obj G)) :
    (⟨s, hs⟩ : Opens X).sheafRestrict.map ((hs.sheafRestrictPushforwardAdjunction A).homEquiv F G
      (f ≫ (hs.sheafRestrictPushforwardIso G).hom)) = f :=
  Opens.sheafRestrict_map_homEquiv_comp_sheafRestrictPushforwardIso_hom ⟨s, hs⟩ F G f

/-! ### Lifting a morphism on `s ⊓ U`

`TopologicalSpace.Opens.sheafRestrictPushforwardLift` and the lemmas about it, for the open
`⟨s, hs⟩` and the pushforward along `TopCat.ofHom (ContinuousMap.subtypeVal s)`. -/

section Lift

variable {U : Opens X} {F : (TopCat.of U).Sheaf A} {G : (TopCat.of s).Sheaf A}

/-- For an open subset `s` of `X`, an open `U` of `X`, an open `W' ≤ U` inside `s` and a sheaf `G`
on `s`, the restriction to `W'` of the restriction to `U` of the pushforward of `G` along
`ContinuousMap.subtypeVal s` is the restriction of `G` to `W'`:
`TopologicalSpace.Opens.restrictAlongInclusionSheafRestrictPushforwardIso` for the open `⟨s, hs⟩`,
as `IsOpen.restrictAlongInclusionSheafRestrictPushforwardIso_hom` says. -/
noncomputable def restrictAlongInclusionSheafRestrictPushforwardIso {W' : Opens X} (h₁ : W' ≤ U)
    (h₂ : W' ≤ ⟨s, hs⟩) (G : (TopCat.of s).Sheaf A) :
    (Opens.restrictAlongInclusion h₁).obj (U.sheafRestrict.obj
        ((TopCat.Sheaf.pushforward A (TopCat.ofHom (ContinuousMap.subtypeVal s))).obj G)) ≅
      (Opens.restrictAlongInclusion h₂).obj G :=
  Opens.restrictAlongInclusionSheafRestrictPushforwardIso h₁ h₂ G

/-- `IsOpen.restrictAlongInclusionSheafRestrictPushforwardIso` is the component of Tau Ceti's
`sheafRestrictionCompositionIso` for `W' ≤ U`, followed by the inverse of that for `W' ≤ s` and by
the restriction to `W'` of `IsOpen.sheafRestrictPushforwardIso`. -/
lemma restrictAlongInclusionSheafRestrictPushforwardIso_hom {W' : Opens X} (h₁ : W' ≤ U)
    (h₂ : W' ≤ ⟨s, hs⟩) (G : (TopCat.of s).Sheaf A) :
    (hs.restrictAlongInclusionSheafRestrictPushforwardIso h₁ h₂ G).hom =
      (Opens.sheafRestrictionCompositionIso h₁).hom.app
          ((TopCat.Sheaf.pushforward A (TopCat.ofHom (ContinuousMap.subtypeVal s))).obj G) ≫
        (Opens.sheafRestrictionCompositionIso h₂).inv.app
          ((TopCat.Sheaf.pushforward A (TopCat.ofHom (ContinuousMap.subtypeVal s))).obj G) ≫
        (Opens.restrictAlongInclusion h₂).map (hs.sheafRestrictPushforwardIso G).hom :=
  Opens.restrictAlongInclusionSheafRestrictPushforwardIso_hom h₁ h₂ G

/-- For an open subset `s` of `X` and an open `U` of `X`, two morphisms from a sheaf on `U` to the
restriction to `U` of the pushforward of a sheaf `G` on `s` along `ContinuousMap.subtypeVal s` are
equal when their restrictions to `s ⊓ U` are. -/
theorem sheafRestrict_pushforward_hom_ext
    {a a' : F ⟶ U.sheafRestrict.obj
      ((TopCat.Sheaf.pushforward A (TopCat.ofHom (ContinuousMap.subtypeVal s))).obj G)}
    (h : (Opens.restrictAlongInclusion (inf_le_right : (⟨s, hs⟩ : Opens X) ⊓ U ≤ U)).map a =
      (Opens.restrictAlongInclusion inf_le_right).map a') :
    a = a' :=
  Opens.sheafRestrict_pushforward_hom_ext (W := ⟨s, hs⟩) h

/-- For an open subset `s` of `X`, an open `U` of `X`, a sheaf `F` on `U` and a sheaf `G` on `s`,
the morphism from `F` to the restriction to `U` of the pushforward of `G` along
`ContinuousMap.subtypeVal s` attached to a morphism `y` from the restriction of `F` to `s ⊓ U` to
that of `G`: `TopologicalSpace.Opens.sheafRestrictPushforwardLift` for the open `⟨s, hs⟩`, as
`IsOpen.sheafRestrictPushforwardLift_def` says. -/
noncomputable def sheafRestrictPushforwardLift
    (y : (Opens.restrictAlongInclusion (inf_le_right : (⟨s, hs⟩ : Opens X) ⊓ U ≤ U)).obj F ⟶
      (Opens.restrictAlongInclusion (inf_le_left : (⟨s, hs⟩ : Opens X) ⊓ U ≤ ⟨s, hs⟩)).obj G) :
    F ⟶ U.sheafRestrict.obj
      ((TopCat.Sheaf.pushforward A (TopCat.ofHom (ContinuousMap.subtypeVal s))).obj G) :=
  Opens.sheafRestrictPushforwardLift (W := ⟨s, hs⟩) y

/-- The morphism `IsOpen.sheafRestrictPushforwardLift` is
`TopologicalSpace.Opens.sheafRestrictPushforwardLift` of the open `⟨s, hs⟩`. -/
lemma sheafRestrictPushforwardLift_def
    (y : (Opens.restrictAlongInclusion (inf_le_right : (⟨s, hs⟩ : Opens X) ⊓ U ≤ U)).obj F ⟶
      (Opens.restrictAlongInclusion (inf_le_left : (⟨s, hs⟩ : Opens X) ⊓ U ≤ ⟨s, hs⟩)).obj G) :
    hs.sheafRestrictPushforwardLift y = Opens.sheafRestrictPushforwardLift (W := ⟨s, hs⟩) y :=
  (rfl)

/-- The restriction to `s ⊓ U` of `IsOpen.sheafRestrictPushforwardLift y`, read as a morphism to
the restriction of `G` to `s ⊓ U` through
`IsOpen.restrictAlongInclusionSheafRestrictPushforwardIso`, is `y`. -/
@[reassoc]
theorem restrictAlongInclusion_map_sheafRestrictPushforwardLift
    (y : (Opens.restrictAlongInclusion (inf_le_right : (⟨s, hs⟩ : Opens X) ⊓ U ≤ U)).obj F ⟶
      (Opens.restrictAlongInclusion (inf_le_left : (⟨s, hs⟩ : Opens X) ⊓ U ≤ ⟨s, hs⟩)).obj G) :
    (Opens.restrictAlongInclusion (inf_le_right : (⟨s, hs⟩ : Opens X) ⊓ U ≤ U)).map
        (hs.sheafRestrictPushforwardLift y) ≫
        (hs.restrictAlongInclusionSheafRestrictPushforwardIso inf_le_right inf_le_left G).hom =
      y :=
  Opens.restrictAlongInclusion_map_sheafRestrictPushforwardLift y

/-- For an open `W' ≤ s ⊓ U`, the restriction to `W'` of `IsOpen.sheafRestrictPushforwardLift y`,
read as in `IsOpen.restrictAlongInclusion_map_sheafRestrictPushforwardLift`, is the restriction of
`y` from `s ⊓ U` to `W'`, the restrictions in two steps being identified with those at once by
`TopologicalSpace.Opens.restrictAlongInclusionCompIso`. -/
theorem restrictAlongInclusion_map_sheafRestrictPushforwardLift_of_le {W' : Opens X}
    (h : W' ≤ (⟨s, hs⟩ : Opens X) ⊓ U)
    (y : (Opens.restrictAlongInclusion (inf_le_right : (⟨s, hs⟩ : Opens X) ⊓ U ≤ U)).obj F ⟶
      (Opens.restrictAlongInclusion (inf_le_left : (⟨s, hs⟩ : Opens X) ⊓ U ≤ ⟨s, hs⟩)).obj G) :
    (Opens.restrictAlongInclusion (h.trans inf_le_right)).map
        (hs.sheafRestrictPushforwardLift y) ≫
        (hs.restrictAlongInclusionSheafRestrictPushforwardIso (h.trans inf_le_right)
          (h.trans inf_le_left) G).hom =
      (Opens.restrictAlongInclusionCompIso A inf_le_right h).inv.app F ≫
        (Opens.restrictAlongInclusion h).map y ≫
        (Opens.restrictAlongInclusionCompIso A inf_le_left h).hom.app G :=
  Opens.restrictAlongInclusion_map_sheafRestrictPushforwardLift_of_le h y

/-- `IsOpen.sheafRestrictPushforwardLift` is natural in the sheaf on `U`: precomposing the lift of
`y` with `φ : F' ⟶ F` lifts the restriction of `φ` to `s ⊓ U` followed by `y`. -/
lemma comp_sheafRestrictPushforwardLift {F' : (TopCat.of U).Sheaf A} (φ : F' ⟶ F)
    (y : (Opens.restrictAlongInclusion (inf_le_right : (⟨s, hs⟩ : Opens X) ⊓ U ≤ U)).obj F ⟶
      (Opens.restrictAlongInclusion (inf_le_left : (⟨s, hs⟩ : Opens X) ⊓ U ≤ ⟨s, hs⟩)).obj G) :
    φ ≫ hs.sheafRestrictPushforwardLift y =
      hs.sheafRestrictPushforwardLift ((Opens.restrictAlongInclusion inf_le_right).map φ ≫ y) :=
  Opens.comp_sheafRestrictPushforwardLift (W := ⟨s, hs⟩) φ y

/-- Every morphism `a` from a sheaf on `U` to the restriction to `U` of the pushforward of `G` along
`ContinuousMap.subtypeVal s` is the lift of its restriction to `s ⊓ U`, read through
`IsOpen.restrictAlongInclusionSheafRestrictPushforwardIso`. -/
@[simp]
lemma sheafRestrictPushforwardLift_restrictAlongInclusion_map
    (a : F ⟶ U.sheafRestrict.obj
      ((TopCat.Sheaf.pushforward A (TopCat.ofHom (ContinuousMap.subtypeVal s))).obj G)) :
    hs.sheafRestrictPushforwardLift
        ((Opens.restrictAlongInclusion (inf_le_right : (⟨s, hs⟩ : Opens X) ⊓ U ≤ U)).map a ≫
          (hs.restrictAlongInclusionSheafRestrictPushforwardIso inf_le_right inf_le_left G).hom) =
      a :=
  Opens.sheafRestrictPushforwardLift_restrictAlongInclusion_map (W := ⟨s, hs⟩) a

end Lift

/-! ### Extending a morphism from `s ⊓ U` to `U`

A morphism between the restrictions to `s ⊓ U` of a sheaf `F` on `X` and of the pushforward `ι_* G`
of a sheaf `G` on `s` extends uniquely to a morphism between their restrictions to `U`, since
`ι_* G` is a pushforward from `s`. -/

section Extend

variable {U : Opens X} {F F' : X.Sheaf A} {G : (TopCat.of s).Sheaf A}

/-- **Extending a morphism from `s ⊓ U` to `U`.** For an open subset `s` of `X`, an open `U` of `X`,
a sheaf `F` on `X` and a sheaf `G` on `s`, the morphism from the restriction of `F` to `U` to that
of the pushforward `ι_* G` of `G` along `ContinuousMap.subtypeVal s`, attached to a morphism `φ`
between their restrictions to `s ⊓ U`. Its restriction to every open `W ≤ U` inside `s` is the
restriction of `φ` (`IsOpen.restrictAlongInclusion_map_sheafRestrictPushforwardExtend`), and it
is `IsOpen.sheafRestrictPushforwardLift` of `φ`, read through Tau Ceti's
`sheafRestrictionCompositionIso` and `IsOpen.sheafRestrictPushforwardIso`
(`IsOpen.sheafRestrictPushforwardExtend_def`). -/
noncomputable def sheafRestrictPushforwardExtend
    (φ : ((⟨s, hs⟩ : Opens X) ⊓ U).sheafRestrict.obj F ⟶ ((⟨s, hs⟩ : Opens X) ⊓ U).sheafRestrict.obj
      ((TopCat.Sheaf.pushforward A (TopCat.ofHom (ContinuousMap.subtypeVal s))).obj G)) :
    U.sheafRestrict.obj F ⟶ U.sheafRestrict.obj
      ((TopCat.Sheaf.pushforward A (TopCat.ofHom (ContinuousMap.subtypeVal s))).obj G) :=
  hs.sheafRestrictPushforwardLift ((Opens.sheafRestrictionCompositionIso inf_le_right).hom.app F ≫
    φ ≫ (Opens.sheafRestrictionCompositionIso inf_le_left).inv.app _ ≫
    (Opens.restrictAlongInclusion inf_le_left).map (hs.sheafRestrictPushforwardIso G).hom)

/-- `IsOpen.sheafRestrictPushforwardExtend φ` is the lift of `φ`, read as a morphism from the
restriction to `s ⊓ U` of `F|_U` to that of `G` through Tau Ceti's `sheafRestrictionCompositionIso`
and `IsOpen.sheafRestrictPushforwardIso`. -/
lemma sheafRestrictPushforwardExtend_def
    (φ : ((⟨s, hs⟩ : Opens X) ⊓ U).sheafRestrict.obj F ⟶ ((⟨s, hs⟩ : Opens X) ⊓ U).sheafRestrict.obj
      ((TopCat.Sheaf.pushforward A (TopCat.ofHom (ContinuousMap.subtypeVal s))).obj G)) :
    hs.sheafRestrictPushforwardExtend φ =
      hs.sheafRestrictPushforwardLift
        ((Opens.sheafRestrictionCompositionIso inf_le_right).hom.app F ≫ φ ≫
          (Opens.sheafRestrictionCompositionIso inf_le_left).inv.app _ ≫
          (Opens.restrictAlongInclusion inf_le_left).map (hs.sheafRestrictPushforwardIso G).hom) :=
  (rfl)

/-- **The extension restricts to the morphism.** For an open `W ≤ U` inside `s`, the restriction to
`W` of `IsOpen.sheafRestrictPushforwardExtend φ` is the restriction of `φ` from `s ⊓ U` to `W`, the
restrictions in two steps being identified with those at once by Tau Ceti's
`sheafRestrictionCompositionIso`. -/
theorem restrictAlongInclusion_map_sheafRestrictPushforwardExtend {W : Opens X} (hWU : W ≤ U)
    (hWs : W ≤ ⟨s, hs⟩)
    (φ : ((⟨s, hs⟩ : Opens X) ⊓ U).sheafRestrict.obj F ⟶ ((⟨s, hs⟩ : Opens X) ⊓ U).sheafRestrict.obj
      ((TopCat.Sheaf.pushforward A (TopCat.ofHom (ContinuousMap.subtypeVal s))).obj G)) :
    (Opens.restrictAlongInclusion hWU).map (hs.sheafRestrictPushforwardExtend φ) ≫
        (Opens.sheafRestrictionCompositionIso hWU).hom.app _ =
      (Opens.sheafRestrictionCompositionIso hWU).hom.app F ≫
        (Opens.sheafRestrictionCompositionIso (le_inf hWs hWU)).inv.app F ≫
        (Opens.restrictAlongInclusion (le_inf hWs hWU)).map φ ≫
        (Opens.sheafRestrictionCompositionIso (le_inf hWs hWU)).hom.app _ := by
  have h : W ≤ (⟨s, hs⟩ : Opens X) ⊓ U := le_inf hWs hWU
  have key := hs.restrictAlongInclusion_map_sheafRestrictPushforwardLift_of_le h
    ((Opens.sheafRestrictionCompositionIso inf_le_right).hom.app F ≫ φ ≫
      (Opens.sheafRestrictionCompositionIso inf_le_left).inv.app _ ≫
      (Opens.restrictAlongInclusion inf_le_left).map (hs.sheafRestrictPushforwardIso G).hom)
  rw [restrictAlongInclusionSheafRestrictPushforwardIso_hom, ← sheafRestrictPushforwardExtend_def,
    Functor.map_comp, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    Category.assoc, Opens.restrictAlongInclusionCompIso_hom_naturality,
    Opens.restrictAlongInclusionCompIso_inv_app_comp_restrictAlongInclusion_map_assoc] at key
  refine (cancel_mono ((Opens.sheafRestrictionCompositionIso hWs).inv.app _ ≫
    (Opens.restrictAlongInclusion hWs).map (hs.sheafRestrictPushforwardIso G).hom)).1 ?_
  refine (Category.assoc _ _ _).trans (key.trans ?_)
  have e : (Opens.restrictAlongInclusion h).map
        ((Opens.sheafRestrictionCompositionIso inf_le_left).inv.app
          ((TopCat.Sheaf.pushforward A (TopCat.ofHom (ContinuousMap.subtypeVal s))).obj G)) ≫
        (Opens.restrictAlongInclusionCompIso A inf_le_left h).hom.app _ =
      (Opens.sheafRestrictionCompositionIso h).hom.app _ ≫
        (Opens.sheafRestrictionCompositionIso hWs).inv.app _ := by
    rw [← cancel_epi ((Opens.sheafRestrictionCompositionIso h).inv.app _),
      Opens.sheafRestrictionCompositionIso_inv_app_comp_restrictAlongInclusion_map_assoc,
      Iso.inv_hom_id_app_assoc]
    simp
  simp only [reassoc_of% e, Category.assoc]

/-- `IsOpen.sheafRestrictPushforwardExtend` is natural in the sheaf on `X`: the restriction to `U`
of `f : F' ⟶ F` followed by the extension of `φ` is the extension of the restriction of `f` to
`s ⊓ U` followed by `φ`. -/
lemma sheafRestrict_map_comp_sheafRestrictPushforwardExtend (f : F' ⟶ F)
    (φ : ((⟨s, hs⟩ : Opens X) ⊓ U).sheafRestrict.obj F ⟶ ((⟨s, hs⟩ : Opens X) ⊓ U).sheafRestrict.obj
      ((TopCat.Sheaf.pushforward A (TopCat.ofHom (ContinuousMap.subtypeVal s))).obj G)) :
    U.sheafRestrict.map f ≫ hs.sheafRestrictPushforwardExtend φ =
      hs.sheafRestrictPushforwardExtend (((⟨s, hs⟩ : Opens X) ⊓ U).sheafRestrict.map f ≫ φ) := by
  rw [sheafRestrictPushforwardExtend_def, sheafRestrictPushforwardExtend_def,
    comp_sheafRestrictPushforwardLift, Opens.sheafRestrictionCompositionIso_hom_naturality_assoc,
    Category.assoc]

/-- The extension of the identity of the restriction to `s ⊓ U` of the pushforward of `G` is the
identity of its restriction to `U`. -/
@[simp]
lemma sheafRestrictPushforwardExtend_id :
    hs.sheafRestrictPushforwardExtend (𝟙 (((⟨s, hs⟩ : Opens X) ⊓ U).sheafRestrict.obj
      ((TopCat.Sheaf.pushforward A (TopCat.ofHom (ContinuousMap.subtypeVal s))).obj G))) =
      𝟙 _ := by
  conv_rhs => rw [← hs.sheafRestrictPushforwardLift_restrictAlongInclusion_map (𝟙 _)]
  rw [sheafRestrictPushforwardExtend_def, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.id_comp, restrictAlongInclusionSheafRestrictPushforwardIso_hom]

/-- The extension of the restriction to `s ⊓ U` of a morphism `g : F ⟶ ι_* G` is the restriction of
`g` to `U`. -/
@[simp]
lemma sheafRestrictPushforwardExtend_sheafRestrict_map
    (g : F ⟶ (TopCat.Sheaf.pushforward A (TopCat.ofHom (ContinuousMap.subtypeVal s))).obj G) :
    hs.sheafRestrictPushforwardExtend (((⟨s, hs⟩ : Opens X) ⊓ U).sheafRestrict.map g) =
      U.sheafRestrict.map g := by
  simpa using (hs.sheafRestrict_map_comp_sheafRestrictPushforwardExtend g (𝟙 _)).symm

end Extend

section Stalks

variable {C : Type*} [Category.{u} C] [Limits.HasColimits C]

/-- Let `F` be a sheaf on `X` and `x` a point of `X`, not necessarily in `s`. If every open
neighbourhood of `x` contains an open neighbourhood `V` of `x` on which the restriction map of `F`
from `V` to `V ⊓ ⟨s, hs⟩` is an isomorphism, then the unit `F ⟶ ι_* ι^* F` of
`IsOpen.sheafRestrictPushforwardAdjunction` induces an isomorphism on the stalks at `x`. -/
theorem isIso_stalkFunctor_map_sheafRestrictPushforwardAdjunction_unit_app (F : TopCat.Sheaf C X)
    {x : X} (h : ∀ W : Opens X, x ∈ W → ∃ V ≤ W, x ∈ V ∧
      IsIso (F.presheaf.map (homOfLE (inf_le_left : V ⊓ ⟨s, hs⟩ ≤ V)).op)) :
    IsIso ((TopCat.Presheaf.stalkFunctor C x).map
      ((hs.sheafRestrictPushforwardAdjunction C).unit.app F).hom) :=
  Opens.isIso_stalkFunctor_map_sheafRestrictPushforwardAdjunction_unit_app ⟨s, hs⟩ F h

/-- For a sheaf `F` on `X` and a point `x ∈ s`, the unit `F ⟶ ι_* ι^* F` of
`IsOpen.sheafRestrictPushforwardAdjunction` induces an isomorphism on the stalks at `x`. -/
theorem isIso_stalkFunctor_map_sheafRestrictPushforwardAdjunction_unit_app_of_mem
    (F : TopCat.Sheaf C X) {x : X} (hx : x ∈ s) :
    IsIso ((TopCat.Presheaf.stalkFunctor C x).map
      ((hs.sheafRestrictPushforwardAdjunction C).unit.app F).hom) :=
  hs.isIso_stalkFunctor_map_sheafRestrictPushforwardAdjunction_unit_app F fun W hW ↦
    ⟨W ⊓ ⟨s, hs⟩, inf_le_left, ⟨hW, hx⟩, by
      have := homOfLE_isIso_of_eq (inf_le_left : W ⊓ ⟨s, hs⟩ ⊓ ⟨s, hs⟩ ≤ W ⊓ ⟨s, hs⟩)
        (inf_right_idem _ _)
      infer_instance⟩

/-- At a point `x` of `s`, the map on stalks of the unit `F ⟶ ι_* ι^* F` of
`IsOpen.sheafRestrictPushforwardAdjunction`, followed by `TopCat.Presheaf.stalkPushforward` for
`ι` and the restriction `ι^* F`, and by `TopologicalSpace.Opens.sheafRestrictStalkIso`, is the
identity of the stalk of `F` at `x`. -/
theorem stalkFunctor_map_unit_comp_stalkPushforward_comp_sheafRestrictStalkIso_hom
    (F : TopCat.Sheaf C X) (x : s) :
    (TopCat.Presheaf.stalkFunctor C (x : X)).map
        ((hs.sheafRestrictPushforwardAdjunction C).unit.app F).hom ≫
      TopCat.Presheaf.stalkPushforward C (TopCat.ofHom (ContinuousMap.subtypeVal s))
        (X := TopCat.of s) ((⟨s, hs⟩ : Opens X).sheafRestrict.obj F).obj x ≫
      ((⟨s, hs⟩ : Opens X).sheafRestrictStalkIso F x).hom = 𝟙 _ :=
  Opens.stalkFunctor_map_unit_comp_stalkPushforward_comp_sheafRestrictStalkIso_hom ⟨s, hs⟩ F x

/-- `IsOpen.stalkFunctor_map_unit_comp_stalkPushforward_comp_sheafRestrictStalkIso_hom` followed
by a further morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: the middle object of the composite is spelled
-- differently as the target of the first morphism and the source of the second, so the
-- generated form keeps the left side as `(_ ≫ _) ≫ h`.
theorem stalkFunctor_map_unit_comp_stalkPushforward_comp_sheafRestrictStalkIso_hom_assoc
    (F : TopCat.Sheaf C X) (x : s) {Z : C} (h : _ ⟶ Z) :
    (TopCat.Presheaf.stalkFunctor C (x : X)).map
        ((hs.sheafRestrictPushforwardAdjunction C).unit.app F).hom ≫
      TopCat.Presheaf.stalkPushforward C (TopCat.ofHom (ContinuousMap.subtypeVal s))
        (X := TopCat.of s) ((⟨s, hs⟩ : Opens X).sheafRestrict.obj F).obj x ≫
      ((⟨s, hs⟩ : Opens X).sheafRestrictStalkIso F x).hom ≫ h = h :=
  Opens.stalkFunctor_map_unit_comp_stalkPushforward_comp_sheafRestrictStalkIso_hom_assoc ⟨s, hs⟩ F
    x h

end Stalks

section Pullback

variable {C : Type v} [Category.{u} C] {FC : C → C → Type*} {CC : C → Type u}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory.{u} C FC] [Limits.HasColimits C]
  [Limits.HasLimits C] [Limits.PreservesLimits (forget C)]
  [Limits.PreservesFilteredColimits (forget C)] [(forget C).ReflectsIsomorphisms]

/-- For the inclusion `ι : s → X` of an open subset, the restriction to `s` of the unit
`F ⟶ ι_* ι^* F` of the pullback, followed by `IsOpen.sheafRestrictPushforwardIso`, is natural in
the sheaf `F`. -/
@[reassoc]
theorem sheafRestrict_map_unit_comp_sheafRestrictPushforwardIso_hom_naturality
    {F F' : X.Sheaf C} (φ : F ⟶ F') :
    (⟨s, hs⟩ : Opens X).sheafRestrict.map φ ≫
        (⟨s, hs⟩ : Opens X).sheafRestrict.map ((TopCat.Sheaf.pullbackPushforwardAdjunction C
          (TopCat.ofHom (ContinuousMap.subtypeVal s))).unit.app F') ≫
        (hs.sheafRestrictPushforwardIso ((TopCat.Sheaf.pullback C
          (TopCat.ofHom (ContinuousMap.subtypeVal s))).obj F')).hom =
      ((⟨s, hs⟩ : Opens X).sheafRestrict.map ((TopCat.Sheaf.pullbackPushforwardAdjunction C
          (TopCat.ofHom (ContinuousMap.subtypeVal s))).unit.app F) ≫
        (hs.sheafRestrictPushforwardIso ((TopCat.Sheaf.pullback C
          (TopCat.ofHom (ContinuousMap.subtypeVal s))).obj F)).hom) ≫
        (TopCat.Sheaf.pullback C (TopCat.ofHom (ContinuousMap.subtypeVal s))).map φ :=
  Opens.sheafRestrict_map_unit_comp_sheafRestrictPushforwardIso_hom_naturality ⟨s, hs⟩ φ

end Pullback

variable {V : Opens X} (h : s ⊆ V)

/-- For an open subset `s` of `X` and an open `V ⊇ s`, restricting to `V` the pushforward of a
sheaf `G` on `s` along the inclusion `s → X` gives the pushforward of `G` along the inclusion
`s → V`. -/
noncomputable def sheafRestrictPushforwardIsoPushforwardInclusion (G : (TopCat.of s).Sheaf A) :
    V.sheafRestrict.obj
        ((TopCat.Sheaf.pushforward A (TopCat.ofHom (ContinuousMap.subtypeVal s))).obj G) ≅
      (TopCat.Sheaf.pushforward A (TopCat.ofHom (ContinuousMap.inclusion h) :
        TopCat.of s ⟶ TopCat.of V)).obj G :=
  Opens.sheafRestrictPushforwardIsoPushforwardInclusion (U := ⟨s, hs⟩) h G

/-- The isomorphism `IsOpen.sheafRestrictPushforwardIsoPushforwardInclusion` is the isomorphism
`TopologicalSpace.Opens.sheafRestrictPushforwardIso` of `V`, at the pushforward of `G` along
`s → V`. -/
lemma sheafRestrictPushforwardIsoPushforwardInclusion_def (G : (TopCat.of s).Sheaf A) :
    hs.sheafRestrictPushforwardIsoPushforwardInclusion h G =
      V.sheafRestrictPushforwardIso ((TopCat.Sheaf.pushforward A
        (TopCat.ofHom (ContinuousMap.inclusion h) : TopCat.of s ⟶ TopCat.of V)).obj G) :=
  Opens.sheafRestrictPushforwardIsoPushforwardInclusion_def (U := ⟨s, hs⟩) h G

/-- The isomorphism `IsOpen.sheafRestrictPushforwardIsoPushforwardInclusion` is natural in the
sheaf on `s`. -/
@[reassoc]
lemma sheafRestrictPushforwardIsoPushforwardInclusion_hom_naturality
    {G G' : (TopCat.of s).Sheaf A} (g : G ⟶ G') :
    V.sheafRestrict.map
          ((TopCat.Sheaf.pushforward A (TopCat.ofHom (ContinuousMap.subtypeVal s))).map g) ≫
        (hs.sheafRestrictPushforwardIsoPushforwardInclusion h G').hom =
      (hs.sheafRestrictPushforwardIsoPushforwardInclusion h G).hom ≫
        (TopCat.Sheaf.pushforward A
          (TopCat.ofHom (ContinuousMap.inclusion h) : TopCat.of s ⟶ TopCat.of V)).map g :=
  Opens.sheafRestrictPushforwardIsoPushforwardInclusion_hom_naturality (U := ⟨s, hs⟩) h g

/-- For an open subset `s` of `X` and an open `V ⊇ s`, the restriction to `V` of the morphism
`F ⟶ ι_* G` that `IsOpen.sheafRestrictPushforwardAdjunction` attaches to a morphism
`g : F|_s ⟶ G`, read on `V` as a morphism to the pushforward of `G` along `κ : s → V`, is the
restriction to `V` of the unit at `F`, read in the same way, followed by the pushforward of `g`
along `κ`. -/
@[reassoc]
lemma sheafRestrict_map_homEquiv_comp_sheafRestrictPushforwardIsoPushforwardInclusion_hom
    (F : X.Sheaf A) (G : (TopCat.of s).Sheaf A) (g : (⟨s, hs⟩ : Opens X).sheafRestrict.obj F ⟶ G) :
    V.sheafRestrict.map ((hs.sheafRestrictPushforwardAdjunction A).homEquiv F G g) ≫
        (hs.sheafRestrictPushforwardIsoPushforwardInclusion h G).hom =
      V.sheafRestrict.map ((hs.sheafRestrictPushforwardAdjunction A).unit.app F) ≫
        (hs.sheafRestrictPushforwardIsoPushforwardInclusion h
          ((⟨s, hs⟩ : Opens X).sheafRestrict.obj F)).hom ≫
        (TopCat.Sheaf.pushforward A
          (TopCat.ofHom (ContinuousMap.inclusion h) : TopCat.of s ⟶ TopCat.of V)).map g :=
  Opens.sheafRestrict_map_homEquiv_comp_sheafRestrictPushforwardIsoPushforwardInclusion_hom
    (U := ⟨s, hs⟩) h F G g

end IsOpen

end
