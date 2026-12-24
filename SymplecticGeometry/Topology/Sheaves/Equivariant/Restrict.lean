/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import SymplecticGeometry.Topology.Sheaves.Equivariant
public import SymplecticGeometry.Topology.Sheaves.Restrict
import SymplecticGeometry.CategoryTheory.Sites.Sheaf

/-!
# Restricting an invariant pushforward to an open subset of the base

Let a group `G` act on a space `Y` through `ρ : G →* (Y ≃ₜ Y)`, let `F` be a `G`-equivariant
sheaf of modules on `Y`, and let `q : Y ⟶ X` satisfy `q ∘ ρ g = q`. For an open `U` of `X`, the
preimage `W = q⁻¹ U` is mapped into itself by every `ρ g` (`EquivariantStructure.mapsTo_map_obj`),
so the restriction `i^* F` of `F` along the inclusion `i : W → Y` is `G`-equivariant
(`EquivariantStructure.restrict`), and `q` restricts to a map `q_U : W → U` with
`q_U ∘ ρ_W g = q_U` (`EquivariantStructure.restrictPreimage_restrictAction_apply`). This file
shows that the restriction to `U` of the sheaf of invariant sections of `q_* F` is the sheaf of
invariant sections of `(q_U)_* i^* F` (`EquivariantStructure.sheafRestrictInvariantPushforwardIso`):
the equivariant counterpart of
`TopologicalSpace.Opens.pushforwardCompSheafRestrictIsoRestrictPreimage`.

Since the sections of the pullback `i^* F` are not explicit, the morphism is built from the
inclusion of the invariant sections into `q_* F`, restricted to `U` and read through
`pushforwardCompSheafRestrictIsoRestrictPreimage` as a morphism to `(q_U)_* (F|_W)`, followed by
the pushforward of the restriction to `W` of the unit `F ⟶ i_* i^* F`
(`EquivariantStructure.sheafRestrictInvariantPushforwardToPushforward`). On sections over an open
`V` of `U`, it sends a section `s` of `F` over `q⁻¹ V` to the image of `s` under the unit,
restricted to `q_U⁻¹ V`. That image is invariant when `s` is
(`EquivariantStructure.map_pullbackPushforwardUnit_app_mem_invariantSubmodule`), by
`EquivariantStructure.pullbackPushforwardUnit_app_comp_pullback_iso_inv_app`, so the morphism lifts
to the invariant sections (`EquivariantStructure.sheafRestrictInvariantPushforwardHom`). Since `i`
is an open embedding that maps `q_U⁻¹ V` onto `q⁻¹ V`, the unit followed by that restriction is a
bijection on sections (`TopCat.Sheaf.bijective_pullbackPushforwardUnit_app_comp_map`), and a section
whose image is invariant is invariant
(`EquivariantStructure.mem_invariantSubmodule_of_map_pullbackPushforwardUnit_app_mem`); so the
lift is bijective on sections, and an isomorphism by `TopCat.Sheaf.isIso_of_bijective_app`.

The construction and the proofs follow those of
`SymplecticGeometry.EquivariantStructure.invariantPushforwardPullbackCompIso`.

## Main results

* `SymplecticGeometry.EquivariantStructure.sheafRestrictInvariantPushforwardIso`: the isomorphism.
* `coe_invariantPushforwardObjEquiv_sheafRestrictInvariantPushforwardIso_hom_app_apply`: on
  sections, read through `invariantPushforwardObjEquiv` on both sides, it sends an invariant
  section of `F` over `q⁻¹ V` to its image under the unit `F ⟶ i_* i^* F`, restricted to the
  preimage of `V` in `q⁻¹ U`.
-/

public section

open CategoryTheory TopologicalSpace Opposite TopCat

universe u

namespace SymplecticGeometry

variable {G : Type*} [Group G] {Y X : TopCat.{u}} {ρ : G →* (Y ≃ₜ Y)} {k : Type u} [Ring k]
  {F : Y.Sheaf (ModuleCat.{u} k)} (e : EquivariantStructure ρ F) (q : Y ⟶ X)
  (hq : ∀ g y, q (ρ g y) = q y) (U : Opens X)

include hq in
/-- The preimage of a subset of `X` under a map `q` with `q ∘ ρ g = q` is mapped into itself by
each `ρ g`. -/
theorem mapsTo_map_obj :
    ∀ g, Set.MapsTo (ρ g) ((Opens.map q).obj U : Set Y) ((Opens.map q).obj U) :=
  fun g y hy ↦ by
    simp only [Opens.map_coe, Set.mem_preimage, SetLike.mem_coe] at hy ⊢
    rwa [hq]

include hq in
/-- The restriction `q⁻¹ U → U` of a map `q` with `q ∘ ρ g = q` is invariant under the restricted
action on `q⁻¹ U`. -/
theorem restrictPreimage_restrictAction_apply :
    ∀ g w, (ofHom (q.hom.restrictPreimage U) : TopCat.of ((Opens.map q).obj U) ⟶ TopCat.of U)
      (restrictAction ρ _ (mapsTo_map_obj q hq U) g w) =
      (ofHom (q.hom.restrictPreimage U) : TopCat.of ((Opens.map q).obj U) ⟶ TopCat.of U) w :=
  fun g w ↦ Subtype.ext ((congrArg q (restrictAction_apply_coe ρ _ _ g w)).trans (hq g w))

/-- The preimage under the restriction `q⁻¹ U → U` of `q` of an open `V` of `U` lies in the
preimage under the inclusion `q⁻¹ U → Y` of `q⁻¹ V`. -/
theorem _root_.TopologicalSpace.Opens.map_restrictPreimage_obj_le (V : Opens U) :
    (Opens.map (ofHom (q.hom.restrictPreimage U) :
        TopCat.of ((Opens.map q).obj U) ⟶ TopCat.of U)).obj V ≤
      (Opens.map (ofHom (ContinuousMap.subtypeVal ((Opens.map q).obj U : Set Y)))).obj
        ((Opens.map q).obj (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V)) :=
  fun _ hw ↦ ⟨_, hw, rfl⟩

/-- The image under the unit `F ⟶ i_* i^* F` of the inclusion `i : q⁻¹ U → Y`, restricted to the
preimage of an open `V` of `U` in `q⁻¹ U`, is a bijection from the sections of `F` over `q⁻¹ V`:
`i` maps that preimage onto `q⁻¹ V` and is an open embedding. -/
theorem _root_.TopCat.Sheaf.bijective_pullbackPushforwardUnit_app_comp_map_restrictPreimage
    (V : Opens U) :
    Function.Bijective ((Sheaf.pullbackPushforwardUnit
        (ofHom (ContinuousMap.subtypeVal ((Opens.map q).obj U : Set Y))) F).app
          (op ((Opens.map q).obj (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V))) ≫
      ((Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal ((Opens.map q).obj U : Set Y)))).obj
          F).presheaf.map (homOfLE (Opens.map_restrictPreimage_obj_le q U V)).op) := by
  refine Sheaf.bijective_pullbackPushforwardUnit_app_comp_map F ?_ ?_ _
  · exact ((Opens.map q).obj U).isOpenEmbedding.comp (Opens.isOpenEmbedding _)
  · ext y
    refine ⟨fun ⟨v, hv, hvy⟩ ↦ ?_, fun ⟨w, hw, hwy⟩ ↦ ⟨_, hw, hwy ▸ rfl⟩⟩
    have hy : q y = v := hvy.symm
    exact ⟨⟨y, show q y ∈ U from hy ▸ v.property⟩,
      (congrArg (· ∈ V) (Subtype.ext hy)).mpr hv, rfl⟩

namespace EquivariantStructure

/-- The inclusion of the sections of `F` over `q⁻¹ V` invariant under the action, restricted to
the open `U` of `X`, followed by the restriction of the unit `F ⟶ i_* i^* F` of the inclusion
`i : q⁻¹ U → Y`: a morphism from the restriction to `U` of the invariant pushforward to the
pushforward along `q⁻¹ U → U` of `i^* F`. -/
noncomputable def sheafRestrictInvariantPushforwardToPushforward :
    U.sheafRestrict.obj (e.invariantPushforward q hq) ⟶
      (Sheaf.pushforward _ (ofHom (q.hom.restrictPreimage U) :
        TopCat.of ((Opens.map q).obj U) ⟶ TopCat.of U)).obj
          ((Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal ((Opens.map q).obj U : Set Y)))).obj
            F) :=
  U.sheafRestrict.map (e.invariantPushforwardι q hq) ≫
    (Opens.pushforwardCompSheafRestrictIsoRestrictPreimage q U _).hom.app F ≫
      (Sheaf.pushforward _ _).map (((Opens.map q).obj U).sheafRestrict.map
        ((Sheaf.pullbackPushforwardAdjunction _ ((Opens.map q).obj U).ofHomVal).unit.app F) ≫
          (((Opens.map q).obj U).sheafRestrictPushforwardIso _).hom)

theorem sheafRestrictInvariantPushforwardToPushforward_def :
    e.sheafRestrictInvariantPushforwardToPushforward q hq U =
      U.sheafRestrict.map (e.invariantPushforwardι q hq) ≫
        (Opens.pushforwardCompSheafRestrictIsoRestrictPreimage q U _).hom.app F ≫
          (Sheaf.pushforward _ _).map (((Opens.map q).obj U).sheafRestrict.map
            ((Sheaf.pullbackPushforwardAdjunction _ ((Opens.map q).obj U).ofHomVal).unit.app F) ≫
              (((Opens.map q).obj U).sheafRestrictPushforwardIso _).hom) := (rfl)

/-- On sections over an open `V` of `U`, `sheafRestrictInvariantPushforwardToPushforward` sends
an invariant section of `F` over `q⁻¹ V` to its image under the unit `F ⟶ i_* i^* F`, restricted
to the preimage of `V` in `q⁻¹ U`. -/
theorem pushforwardObjObjIso_hom_sheafRestrictInvariantPushforwardToPushforward_hom_app_apply
    (V : Opens U) (s : (U.sheafRestrict.obj (e.invariantPushforward q hq)).obj.obj (op V)) :
    (Sheaf.pushforwardObjObjIso (ofHom (q.hom.restrictPreimage U) :
        TopCat.of ((Opens.map q).obj U) ⟶ TopCat.of U)
        ((Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal ((Opens.map q).obj U : Set Y)))).obj
          F) V).hom
        ((e.sheafRestrictInvariantPushforwardToPushforward q hq U).hom.app (op V) s) =
      ((Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal ((Opens.map q).obj U : Set Y)))).obj
          F).presheaf.map (homOfLE (Opens.map_restrictPreimage_obj_le q U V)).op
        ((Sheaf.pullbackPushforwardUnit _ F).app (op ((Opens.map q).obj
            (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V)))
          (e.invariantPushforwardObjEquiv q hq _
            (eqToHom (U.sheafRestrict_obj_obj_obj' (e.invariantPushforward q hq) V) s))) := by
  rw [coe_invariantPushforwardObjEquiv_apply]
  simp only [← ConcreteCategory.comp_apply]
  refine ConcreteCategory.congr_hom ?_ s
  rw [sheafRestrictInvariantPushforwardToPushforward_def, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, NatTrans.comp_app]
  refine ((Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _))).trans ?_
  refine (whisker_eq _ (whisker_eq _
    (Sheaf.pushforward_map_hom_app_comp_pushforwardObjObjIso_hom
      (ofHom (q.hom.restrictPreimage U) : TopCat.of ((Opens.map q).obj U) ⟶ TopCat.of U) _
        V))).trans ?_
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    Opens.sheafRestrictPushforwardIso_hom_hom_app,
    Opens.pushforwardCompSheafRestrictIsoRestrictPreimage_hom_app_hom_app]
  simp only [Category.assoc, Opens.eqToHom_sheafRestrict_obj_obj_obj'_comp,
    Sheaf.eqToHom_pushforward_obj_obj_obj_comp, Sheaf.pushforwardObjObjIso_hom_def]
  -- `erw`: the identities are those of the presheaf category of `F` and of the pushforward,
  -- which `Category.id_comp` sees only up to unfolding
  erw [Category.id_comp, Category.comp_id]
  have hnat := (Sheaf.pullbackPushforwardUnit
    (ofHom (ContinuousMap.subtypeVal ((Opens.map q).obj U : Set Y))) F).naturality
    (homOfLE (by rintro _ ⟨w, hw, rfl⟩; exact ⟨_, hw, rfl⟩) :
      ((Opens.map q).obj U).isOpenEmbedding_ofHomVal.isOpenMap.functor.obj
        ((Opens.map (ofHom (q.hom.restrictPreimage U) :
          TopCat.of ((Opens.map q).obj U) ⟶ TopCat.of U)).obj V) ⟶
      (Opens.map q).obj (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V)).op
  rw [Sheaf.pullbackPushforwardUnit_def] at hnat ⊢
  refine whisker_eq _ ?_
  refine (Category.assoc _ _ _).symm.trans ((eq_whisker hnat _).trans ?_)
  refine (Category.assoc _ _ _).trans (whisker_eq _ ?_)
  refine (whisker_eq _ (Opens.eqToHom_sheafRestrict_obj_obj_obj'_comp
    (A := ModuleCat.{u} k) _ _ _ _)).trans ?_
  refine (((Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal ((Opens.map q).obj U : Set Y)))).obj
    F).presheaf.map_comp _ _).symm.trans ?_
  -- morphisms between two opens are equal by proof irrelevance
  rfl

/-- The image under the unit `F ⟶ i_* i^* F` of the inclusion `i : q⁻¹ U → Y` of an invariant
section of `F` over `q⁻¹ V`, restricted to the preimage of `V` in `q⁻¹ U`, is invariant for the
restricted action. -/
theorem map_pullbackPushforwardUnit_app_mem_invariantSubmodule (V : Opens U)
    {t : F.obj.obj (op ((Opens.map q).obj (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V)))}
    (ht : t ∈ e.invariantSubmodule q hq (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V)) :
    (((Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal ((Opens.map q).obj U : Set Y)))).obj
          F).presheaf.map (homOfLE (Opens.map_restrictPreimage_obj_le q U V)).op
        ((Sheaf.pullbackPushforwardUnit _ F).app (op ((Opens.map q).obj
          (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V))) t) :
        ((Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal ((Opens.map q).obj U : Set Y)))).obj
          F).obj.obj (op ((Opens.map (ofHom (q.hom.restrictPreimage U) :
            TopCat.of ((Opens.map q).obj U) ⟶ TopCat.of U)).obj V))) ∈
      (e.restrict _ (mapsTo_map_obj q hq U)).invariantSubmodule
        (ofHom (q.hom.restrictPreimage U) : TopCat.of ((Opens.map q).obj U) ⟶ TopCat.of U)
        (restrictPreimage_restrictAction_apply q hq U) V := by
  refine (mem_invariantSubmodule_iff_iso_inv _
    (ofHom (q.hom.restrictPreimage U) : TopCat.of ((Opens.map q).obj U) ⟶ TopCat.of U) _ V _).2
    fun g ↦ ?_
  have hu := ConcreteCategory.congr_hom
    (pullbackPushforwardUnit_app_comp_pullback_iso_inv_app e _
      (ofHom_subtypeVal_restrictAction ρ _ (mapsTo_map_obj q hq U)) g
      ((Opens.map q).obj (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V))) t
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    (mem_invariantSubmodule_iff_iso_inv e q hq _ t).1 ht g, NatTrans.naturality_apply,
    Presheaf.pushforward_obj_map] at hu
  rw [restrict_def, NatTrans.naturality_apply, Presheaf.pushforward_obj_map]
  rw [hu, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp, ← ConcreteCategory.comp_apply (((Sheaf.pullback _ _).obj F).presheaf.map _),
    ← Functor.map_comp]
  -- morphisms between two opens are equal by proof irrelevance
  rfl

/-- A section of `F` over `q⁻¹ V` whose image under the unit `F ⟶ i_* i^* F` of the inclusion
`i : q⁻¹ U → Y`, restricted to the preimage of `V` in `q⁻¹ U`, is invariant for the restricted
action is invariant. -/
theorem mem_invariantSubmodule_of_map_pullbackPushforwardUnit_app_mem (V : Opens U)
    {t : F.obj.obj (op ((Opens.map q).obj (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V)))}
    (ht : (((Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal ((Opens.map q).obj U : Set Y)))).obj
          F).presheaf.map (homOfLE (Opens.map_restrictPreimage_obj_le q U V)).op
        ((Sheaf.pullbackPushforwardUnit _ F).app (op ((Opens.map q).obj
          (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V))) t) :
        ((Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal ((Opens.map q).obj U : Set Y)))).obj
          F).obj.obj (op ((Opens.map (ofHom (q.hom.restrictPreimage U) :
            TopCat.of ((Opens.map q).obj U) ⟶ TopCat.of U)).obj V))) ∈
      (e.restrict _ (mapsTo_map_obj q hq U)).invariantSubmodule
        (ofHom (q.hom.restrictPreimage U) : TopCat.of ((Opens.map q).obj U) ⟶ TopCat.of U)
        (restrictPreimage_restrictAction_apply q hq U) V) :
    t ∈ e.invariantSubmodule q hq (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V) := by
  refine (mem_invariantSubmodule_iff_iso_inv e q hq _ t).2 fun g ↦ ?_
  have h := (mem_invariantSubmodule_iff_iso_inv _
    (ofHom (q.hom.restrictPreimage U) : TopCat.of ((Opens.map q).obj U) ⟶ TopCat.of U) _ V _).1
      ht g
  have hu := ConcreteCategory.congr_hom
    (pullbackPushforwardUnit_app_comp_pullback_iso_inv_app e _
      (ofHom_subtypeVal_restrictAction ρ _ (mapsTo_map_obj q hq U)) g
      ((Opens.map q).obj (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V))) t
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hu
  rw [restrict_def, NatTrans.naturality_apply, Presheaf.pushforward_obj_map, hu] at h
  have hsub : (((Opens.map (actionHom ρ g)).obj ((Opens.map q).obj
      (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V)) : Opens Y) : Set Y) ⊆
      ofHom (ContinuousMap.subtypeVal ((Opens.map q).obj U : Set Y)) ''
        ((Opens.map (ofHom (q.hom.restrictPreimage U) :
          TopCat.of ((Opens.map q).obj U) ⟶ TopCat.of U)).obj V : Set _) := by
    rintro y ⟨v, hv, hvy⟩
    have hy : q y = v := (hq g y).symm.trans hvy.symm
    exact ⟨⟨y, show q y ∈ U from hy ▸ v.property⟩,
      (congrArg (· ∈ V) (Subtype.ext hy)).mpr hv, rfl⟩
  apply Sheaf.injective_pullbackPushforwardUnit_app_comp_map F hsub
    (homOfLE fun w hw ↦ ⟨_, hw, (hq g w).symm⟩)
  have h' := congrArg (((Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal
    ((Opens.map q).obj U : Set Y)))).obj F).presheaf.map (eqToHom (congrArg op
      (map_actionHom_obj_map_obj
        (ofHom (q.hom.restrictPreimage U) : TopCat.of ((Opens.map q).obj U) ⟶ TopCat.of U)
        (restrictPreimage_restrictAction_apply q hq U) g V)))) h
  refine Eq.trans ?_ (h'.trans ?_)
  · simp only [← ConcreteCategory.comp_apply]
    refine ConcreteCategory.congr_hom ?_ t
    simp only [Category.assoc, ← Functor.map_comp]
    -- morphisms between two opens are equal by proof irrelevance
    rfl
  · simp only [← ConcreteCategory.comp_apply]
    refine ConcreteCategory.congr_hom ?_ t
    -- `erw`: the restriction map of `F` is written with `F.obj`, the unit with `F.presheaf`
    erw [(Sheaf.pullbackPushforwardUnit _ F).naturality_assoc]
    rw [Presheaf.pushforward_obj_map]
    simp only [Category.assoc, ← Functor.map_comp]
    -- morphisms between two opens are equal by proof irrelevance
    rfl

/-- `sheafRestrictInvariantPushforwardToPushforward` lands in the invariant sections: every `g`
fixes it, for the action on the pushforward along `q⁻¹ U → U` of the restriction of `F`. -/
theorem sheafRestrictInvariantPushforwardToPushforward_hom_comp_pushforwardAction (g : G) :
    (e.sheafRestrictInvariantPushforwardToPushforward q hq U).hom ≫
        (e.restrict _ (mapsTo_map_obj q hq U)).pushforwardAction
          (ofHom (q.hom.restrictPreimage U) : TopCat.of ((Opens.map q).obj U) ⟶ TopCat.of U)
          (restrictPreimage_restrictAction_apply q hq U) g =
      (e.sheafRestrictInvariantPushforwardToPushforward q hq U).hom := by
  ext ⟨V⟩ s
  -- the section is the image under the inclusion of an invariant section
  have hs : (e.sheafRestrictInvariantPushforwardToPushforward q hq U).hom.app (op V) s =
      ((e.restrict _ (mapsTo_map_obj q hq U)).invariantPushforwardι
        (ofHom (q.hom.restrictPreimage U) : TopCat.of ((Opens.map q).obj U) ⟶ TopCat.of U)
        (restrictPreimage_restrictAction_apply q hq U)).hom.app (op V)
        (((e.restrict _ (mapsTo_map_obj q hq U)).invariantPushforwardObjEquiv
          (ofHom (q.hom.restrictPreimage U) : TopCat.of ((Opens.map q).obj U) ⟶ TopCat.of U)
          (restrictPreimage_restrictAction_apply q hq U) V).symm
          ⟨_, map_pullbackPushforwardUnit_app_mem_invariantSubmodule e q hq U V
            (e.invariantPushforwardObjEquiv q hq _
              (eqToHom (U.sheafRestrict_obj_obj_obj' (e.invariantPushforward q hq) V) s)).property⟩)
      := by
    apply (ConcreteCategory.bijective_of_isIso (Sheaf.pushforwardObjObjIso
      (ofHom (q.hom.restrictPreimage U) : TopCat.of ((Opens.map q).obj U) ⟶ TopCat.of U) _
        V).hom).injective
    rw [pushforwardObjObjIso_hom_sheafRestrictInvariantPushforwardToPushforward_hom_app_apply]
    refine Eq.symm ?_
    exact
      pushforwardObjObjIso_hom_invariantPushforwardι_hom_app_invariantPushforwardObjEquiv_symm_apply
        (e := e.restrict _ (mapsTo_map_obj q hq U))
        (ofHom (q.hom.restrictPreimage U) : TopCat.of ((Opens.map q).obj U) ⟶ TopCat.of U)
        (restrictPreimage_restrictAction_apply q hq U) V ⟨_, _⟩
  rw [NatTrans.comp_app_apply, hs, ← NatTrans.comp_app_apply, invariantPushforwardι_hom_comp]

/-- The morphism from the restriction to `U` of the sheaf of invariant sections of `q_* F` to
the sheaf of invariant sections of the pushforward along `q⁻¹ U → U` of the restriction of `F`
to `q⁻¹ U`: the lift of `sheafRestrictInvariantPushforwardToPushforward` into the invariant
sections. -/
noncomputable def sheafRestrictInvariantPushforwardHom :
    U.sheafRestrict.obj (e.invariantPushforward q hq) ⟶
      (e.restrict _ (mapsTo_map_obj q hq U)).invariantPushforward
        (ofHom (q.hom.restrictPreimage U) : TopCat.of ((Opens.map q).obj U) ⟶ TopCat.of U)
        (restrictPreimage_restrictAction_apply q hq U) :=
  Sheaf.fixedPointsLift (e.sheafRestrictInvariantPushforwardToPushforward q hq U)
    (e.sheafRestrictInvariantPushforwardToPushforward_hom_comp_pushforwardAction q hq U)

theorem sheafRestrictInvariantPushforwardHom_def :
    e.sheafRestrictInvariantPushforwardHom q hq U =
      Sheaf.fixedPointsLift (e.sheafRestrictInvariantPushforwardToPushforward q hq U)
        (e.sheafRestrictInvariantPushforwardToPushforward_hom_comp_pushforwardAction q hq U) :=
  (rfl)

/-- Followed by the inclusion of the invariant sections, `sheafRestrictInvariantPushforwardHom`
is `sheafRestrictInvariantPushforwardToPushforward`. -/
@[reassoc]
theorem sheafRestrictInvariantPushforwardHom_comp_invariantPushforwardι :
    e.sheafRestrictInvariantPushforwardHom q hq U ≫
        (e.restrict _ (mapsTo_map_obj q hq U)).invariantPushforwardι
          (ofHom (q.hom.restrictPreimage U) : TopCat.of ((Opens.map q).obj U) ⟶ TopCat.of U)
          (restrictPreimage_restrictAction_apply q hq U) =
      e.sheafRestrictInvariantPushforwardToPushforward q hq U := by
  rw [sheafRestrictInvariantPushforwardHom_def, invariantPushforwardι_def]
  exact Sheaf.fixedPointsLift_comp_fixedPointsι _ _

/-- On sections over an open `V` of `U`, read through `invariantPushforwardObjEquiv` on both
sides, `sheafRestrictInvariantPushforwardHom` sends an invariant section of `F` over `q⁻¹ V` to
its image under the unit `F ⟶ i_* i^* F` of the inclusion `i : q⁻¹ U → Y`, restricted to the
preimage of `V` in `q⁻¹ U`. -/
theorem coe_invariantPushforwardObjEquiv_sheafRestrictInvariantPushforwardHom_hom_app_apply
    (V : Opens U) (s : (U.sheafRestrict.obj (e.invariantPushforward q hq)).obj.obj (op V)) :
    (((e.restrict _ (mapsTo_map_obj q hq U)).invariantPushforwardObjEquiv
        (ofHom (q.hom.restrictPreimage U) : TopCat.of ((Opens.map q).obj U) ⟶ TopCat.of U)
        (restrictPreimage_restrictAction_apply q hq U) V)
        ((e.sheafRestrictInvariantPushforwardHom q hq U).hom.app (op V) s) :
        ((Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal ((Opens.map q).obj U : Set Y)))).obj
          F).obj.obj (op ((Opens.map (ofHom (q.hom.restrictPreimage U) :
            TopCat.of ((Opens.map q).obj U) ⟶ TopCat.of U)).obj V))) =
      ((Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal ((Opens.map q).obj U : Set Y)))).obj
          F).presheaf.map (homOfLE (Opens.map_restrictPreimage_obj_le q U V)).op
        ((Sheaf.pullbackPushforwardUnit _ F).app (op ((Opens.map q).obj
            (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V)))
          (e.invariantPushforwardObjEquiv q hq _
            (eqToHom (U.sheafRestrict_obj_obj_obj' (e.invariantPushforward q hq) V) s))) := by
  rw [coe_invariantPushforwardObjEquiv_apply, ← NatTrans.comp_app_apply,
    ← ObjectProperty.FullSubcategory.comp_hom,
    sheafRestrictInvariantPushforwardHom_comp_invariantPushforwardι]
  exact pushforwardObjObjIso_hom_sheafRestrictInvariantPushforwardToPushforward_hom_app_apply e q
    hq U V s

/-- `sheafRestrictInvariantPushforwardHom` is bijective on sections. -/
theorem sheafRestrictInvariantPushforwardHom_hom_app_bijective (V : Opens U) :
    Function.Bijective ((e.sheafRestrictInvariantPushforwardHom q hq U).hom.app (op V)) := by
  have hid (s : (U.sheafRestrict.obj (e.invariantPushforward q hq)).obj.obj (op V)) :
      eqToHom (U.sheafRestrict_obj_obj_obj' (e.invariantPushforward q hq) V) s = s :=
    (ConcreteCategory.congr_hom (eqToHom_refl _ _) s).trans (ConcreteCategory.id_apply s)
  have hb := Sheaf.bijective_pullbackPushforwardUnit_app_comp_map_restrictPreimage (F := F) q U V
  refine ⟨fun a b h ↦ ?_, fun u ↦ ?_⟩
  · have ha := coe_invariantPushforwardObjEquiv_sheafRestrictInvariantPushforwardHom_hom_app_apply
      e q hq U V a
    have hb' := coe_invariantPushforwardObjEquiv_sheafRestrictInvariantPushforwardHom_hom_app_apply
      e q hq U V b
    rw [h, hb', hid, hid, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply] at ha
    exact (e.invariantPushforwardObjEquiv q hq _).injective (Subtype.ext (hb.injective ha.symm))
  obtain ⟨t, ht⟩ := hb.surjective
    (((e.restrict _ (mapsTo_map_obj q hq U)).invariantPushforwardObjEquiv
      (ofHom (q.hom.restrictPreimage U) : TopCat.of ((Opens.map q).obj U) ⟶ TopCat.of U)
      (restrictPreimage_restrictAction_apply q hq U) V) u)
  rw [ConcreteCategory.comp_apply] at ht
  have htm := mem_invariantSubmodule_of_map_pullbackPushforwardUnit_app_mem e q hq U V
    (ht ▸ Submodule.coe_mem _)
  refine ⟨(e.invariantPushforwardObjEquiv q hq _).symm ⟨t, htm⟩,
    ((e.restrict _ (mapsTo_map_obj q hq U)).invariantPushforwardObjEquiv
      (ofHom (q.hom.restrictPreimage U) : TopCat.of ((Opens.map q).obj U) ⟶ TopCat.of U)
      (restrictPreimage_restrictAction_apply q hq U) V).injective
      (Subtype.ext ?_)⟩
  refine (coe_invariantPushforwardObjEquiv_sheafRestrictInvariantPushforwardHom_hom_app_apply e q
    hq U V _).trans ?_
  -- `erw`: the section is read in the restriction to `U` on one side and in the invariant
  -- pushforward on the other, which agree only by unfolding `Opens.sheafRestrict`
  erw [hid, LinearEquiv.apply_symm_apply]
  exact ht

/-- The restriction to an open `U` of `X` of the sheaf of invariant sections of `q_* F` is the
sheaf of invariant sections of the pushforward along the restriction `q⁻¹ U → U` of `q` of the
restriction of `F` to `q⁻¹ U`, with the restricted action. On sections it is the unit
`F ⟶ i_* i^* F` of the inclusion `i : q⁻¹ U → Y`
(`coe_invariantPushforwardObjEquiv_sheafRestrictInvariantPushforwardIso_hom_app_apply`). It is
the equivariant counterpart of
`TopologicalSpace.Opens.pushforwardCompSheafRestrictIsoRestrictPreimage`. -/
noncomputable def sheafRestrictInvariantPushforwardIso :
    U.sheafRestrict.obj (e.invariantPushforward q hq) ≅
      (e.restrict _ (mapsTo_map_obj q hq U)).invariantPushforward
        (ofHom (q.hom.restrictPreimage U) : TopCat.of ((Opens.map q).obj U) ⟶ TopCat.of U)
        (restrictPreimage_restrictAction_apply q hq U) :=
  have : IsIso (e.sheafRestrictInvariantPushforwardHom q hq U) :=
    Sheaf.isIso_of_bijective_app _ fun V ↦
      e.sheafRestrictInvariantPushforwardHom_hom_app_bijective q hq U V.unop
  asIso (e.sheafRestrictInvariantPushforwardHom q hq U)

/-- The forward map of `sheafRestrictInvariantPushforwardIso` is
`sheafRestrictInvariantPushforwardHom`. -/
@[simp]
theorem sheafRestrictInvariantPushforwardIso_hom :
    (e.sheafRestrictInvariantPushforwardIso q hq U).hom =
      e.sheafRestrictInvariantPushforwardHom q hq U := (rfl)

/-- On sections over an open `V` of `U`, read through `invariantPushforwardObjEquiv` on both
sides, `sheafRestrictInvariantPushforwardIso` sends an invariant section of `F` over `q⁻¹ V` to
its image under the unit `F ⟶ i_* i^* F` of the inclusion `i : q⁻¹ U → Y`, restricted to the
preimage of `V` in `q⁻¹ U`. -/
theorem coe_invariantPushforwardObjEquiv_sheafRestrictInvariantPushforwardIso_hom_app_apply
    (V : Opens U) (s : (U.sheafRestrict.obj (e.invariantPushforward q hq)).obj.obj (op V)) :
    (((e.restrict _ (mapsTo_map_obj q hq U)).invariantPushforwardObjEquiv
        (ofHom (q.hom.restrictPreimage U) : TopCat.of ((Opens.map q).obj U) ⟶ TopCat.of U)
        (restrictPreimage_restrictAction_apply q hq U) V)
        ((e.sheafRestrictInvariantPushforwardIso q hq U).hom.hom.app (op V) s) :
        ((Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal ((Opens.map q).obj U : Set Y)))).obj
          F).obj.obj (op ((Opens.map (ofHom (q.hom.restrictPreimage U) :
            TopCat.of ((Opens.map q).obj U) ⟶ TopCat.of U)).obj V))) =
      ((Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal ((Opens.map q).obj U : Set Y)))).obj
          F).presheaf.map (homOfLE (Opens.map_restrictPreimage_obj_le q U V)).op
        ((Sheaf.pullbackPushforwardUnit _ F).app (op ((Opens.map q).obj
            (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V)))
          (e.invariantPushforwardObjEquiv q hq _
            (eqToHom (U.sheafRestrict_obj_obj_obj' (e.invariantPushforward q hq) V) s))) := by
  rw [sheafRestrictInvariantPushforwardIso_hom]
  exact coe_invariantPushforwardObjEquiv_sheafRestrictInvariantPushforwardHom_hom_app_apply e q hq
    U V s

end EquivariantStructure

end SymplecticGeometry

end
