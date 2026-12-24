/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Equivariant.Restrict.Basic
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Restrict.Nested

/-!
# Restricting an invariant pushforward to an open subset in two steps

Let a group `G` act on a space `Y` through `ρ : G →* (Y ≃ₜ Y)`, let `F` be a `G`-equivariant
sheaf of `k`-modules on `Y`, and let `q : Y ⟶ X` be continuous with `q ∘ ρ g = q`. For opens
`U' ≤ U` of `X`, the restriction to `U'` of the sheaf of invariant sections of `q_* F` can be
identified with an invariant pushforward on `U'` directly, by
`EquivariantStructure.sheafRestrictInvariantPushforwardIso` for `U'`, or in two steps: restrict
to `U` first, then to the open `relativeOpen h` of `U`, using
`sheafRestrictInvariantPushforwardIso` at each step, and come back to `U'` through Tau Ceti's
`TopologicalSpace.Opens.nestedRestrictionIso` on the base and
`EquivariantStructure.invariantPushforwardNestedRestrictIso` upstairs. This file shows that the
two identifications agree.

The proof compares sections upstairs, through `EquivariantStructure.invariantPushforwardObjEquiv`.
On the two-step side, the functor of `relativeSheafEquivalence h` acts on sections as the
pushforward along `(relativeOpenIso h).hom`
(`Opens.relativeSheafEquivalence_functor_map_hom_app_comp_pushforwardObjObjIso_hom`),
and the two restrictions send a section of `F` to its images under the units of the inclusion of
`q⁻¹ U` into `Y` and of the inclusion into `q⁻¹ U`
(`coe_invariantPushforwardObjEquiv_sheafRestrictInvariantPushforwardIso_comp_hom_app_apply`).
On the direct side, after `invariantPushforwardNestedRestrictIso`, the units go through `q⁻¹ U'`;
the two pairs of units correspond under the inverse of `TopCat.Sheaf.pullbackCompIsoOfComm` for
the square of inclusions
(`TopCat.Sheaf.pullbackCompIsoOfComm_inv_app_hom_app_pullbackPushforwardUnit_app_apply`), up to
restrictions that naturality moves past the units. Its last steps follow those of
`EquivariantStructure.sheafRestrict_map_toInvariantPushforwardPullbackComp_comp`.

## Main results

* `coe_invariantPushforwardObjEquiv_sheafRestrictInvariantPushforwardIso_comp_hom_app_apply`:
  on sections, restricting an invariant pushforward to `U` and then to an open of `U`.
* `EquivariantStructure.sheafRestrictInvariantPushforwardIso_trans`: the two identifications
  agree.
-/

public section

open CategoryTheory TopologicalSpace Opposite TopCat

universe u

namespace SymplecticGeometry

namespace EquivariantStructure

variable {G : Type*} [Group G] {Y X : TopCat.{u}} {ρ : G →* (Y ≃ₜ Y)} {k : Type u} [Ring k]
  {F : Y.Sheaf (ModuleCat.{u} k)} (e : EquivariantStructure ρ F) {q : Y ⟶ X}
  (hq : ∀ g y, q (ρ g y) = q y) {U U' : Opens X} (h : U' ≤ U)

variable (U) in
/-- Restricting an invariant pushforward to an open `U` of `X` and then to an open `W` of `U`, on
sections over an open `V` of `W`: read through `invariantPushforwardObjEquiv` on both sides, the
restriction to `W` of `sheafRestrictInvariantPushforwardIso` for `U`, followed by
`sheafRestrictInvariantPushforwardIso` for `W` (applied to the restriction of `F` to `q⁻¹ U`),
sends an invariant section of `F` to its image under the unit of the inclusion of `q⁻¹ U` into
`Y` and then under the unit of the inclusion of the preimage of `W` into `q⁻¹ U`, each followed
by the restriction to the preimage of `V`. -/
theorem
    coe_invariantPushforwardObjEquiv_sheafRestrictInvariantPushforwardIso_comp_hom_app_apply
    (W : Opens (TopCat.of U)) (V : Opens (TopCat.of W))
    (s : (W.sheafRestrict.obj (U.sheafRestrict.obj (e.invariantPushforward q hq))).obj.obj
      (op V)) :
    ((((e.restrict _ (mapsTo_map_obj_of_apply_eq q hq U)).restrict _
        (mapsTo_map_obj_of_apply_eq _ (restrictPreimage_restrictAction_apply q hq U)
          W)).invariantPushforwardObjEquiv (W.ofHomRestrictPreimage (U.ofHomRestrictPreimage q))
        (restrictPreimage_restrictAction_apply _ (restrictPreimage_restrictAction_apply q hq U) W)
        V)
        ((W.sheafRestrict.map (e.sheafRestrictInvariantPushforwardIso q hq U).hom ≫
          ((e.restrict _ (mapsTo_map_obj_of_apply_eq q hq U)).sheafRestrictInvariantPushforwardIso
            (U.ofHomRestrictPreimage q) (restrictPreimage_restrictAction_apply q hq U)
            W).hom).hom.app
          (op V) s)).val =
      ((Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal
          ((Opens.map (U.ofHomRestrictPreimage q)).obj W : Set _)))).obj
          ((Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal ((Opens.map q).obj U : Set Y)))).obj
            F)).presheaf.map (homOfLE (Opens.map_restrictPreimage_obj_le _ W V)).op
        ((Sheaf.pullbackPushforwardUnit (ofHom (ContinuousMap.subtypeVal
            ((Opens.map (U.ofHomRestrictPreimage q)).obj W : Set _)))
            ((Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal
              ((Opens.map q).obj U : Set Y)))).obj F)).app
          (op ((Opens.map (U.ofHomRestrictPreimage q)).obj
            (W.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V)))
          (((Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal
              ((Opens.map q).obj U : Set Y)))).obj F).presheaf.map
            (homOfLE (Opens.map_restrictPreimage_obj_le q U
              (W.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V))).op
            ((Sheaf.pullbackPushforwardUnit (ofHom (ContinuousMap.subtypeVal
                ((Opens.map q).obj U : Set Y))) F).app
              (op ((Opens.map q).obj (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj
                (W.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V))))
              (e.invariantPushforwardObjEquiv q hq _
                (eqToHom (U.sheafRestrict_obj_obj_obj' (e.invariantPushforward q hq)
                  (W.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V)) s)).val))) := by
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, ConcreteCategory.comp_apply,
    coe_invariantPushforwardObjEquiv_sheafRestrictInvariantPushforwardIso_hom_app_apply,
    Opens.eqToHom_sheafRestrict_obj_obj_obj'_apply, Opens.sheafRestrict_map_hom_app]
  -- `s`, a section of the restriction to `W`, is a section of the restriction to `U` over the
  -- image of `V` only up to unfolding `Opens.sheafRestrict`, so `rw` cannot use the section
  -- lemma here
  exact congrArg _ (congrArg _
    (coe_invariantPushforwardObjEquiv_sheafRestrictInvariantPushforwardIso_hom_app_apply e q hq U
      (W.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V) s))

/-- For opens `U' ≤ U` of `X`, the identification `sheafRestrictInvariantPushforwardIso` of the
restriction to `U'` of the invariant pushforward along `q` is the composite of the inverse of
Tau Ceti's `nestedRestrictionIso h`, of the image under the functor of
`relativeSheafEquivalence h` of `sheafRestrictInvariantPushforwardIso` for `U`, restricted to
`relativeOpen h`, followed by `sheafRestrictInvariantPushforwardIso` for the open
`relativeOpen h` of `U`, and of `invariantPushforwardNestedRestrictIso`. -/
@[reassoc]
theorem sheafRestrictInvariantPushforwardIso_trans :
    (Opens.nestedRestrictionIso h).inv.app (e.invariantPushforward q hq) ≫
        (Opens.relativeSheafEquivalence h).functor.map
          ((Opens.relativeOpen h).sheafRestrict.map
              (e.sheafRestrictInvariantPushforwardIso q hq U).hom ≫
            ((e.restrict _ (mapsTo_map_obj_of_apply_eq q hq U)).sheafRestrictInvariantPushforwardIso
              (U.ofHomRestrictPreimage q) (restrictPreimage_restrictAction_apply q hq U)
              (Opens.relativeOpen h)).hom) ≫
        (invariantPushforwardNestedRestrictIso e hq h).hom =
      (e.sheafRestrictInvariantPushforwardIso q hq U').hom := by
  -- move the isomorphisms on the base and upstairs to the right, then compare on sections
  rw [← Category.assoc, ← Iso.eq_comp_inv, ← Iso.app_inv, Iso.inv_comp_eq, Iso.app_hom]
  refine Sheaf.hom_ext (NatTrans.ext (funext fun ⟨D⟩ ↦ ConcreteCategory.ext_apply fun s ↦ ?_))
  -- the left side: the image under the functor of `relativeSheafEquivalence h`, then the two
  -- restrictions
  have hL := (ConcreteCategory.comp_apply _ _ s).symm.trans ((ConcreteCategory.congr_hom
    (Opens.relativeSheafEquivalence_functor_map_hom_app_comp_pushforwardObjObjIso_hom h
      ((Opens.relativeOpen h).sheafRestrict.map
          (e.sheafRestrictInvariantPushforwardIso q hq U).hom ≫
        ((e.restrict _ (mapsTo_map_obj_of_apply_eq q hq U)).sheafRestrictInvariantPushforwardIso
          (U.ofHomRestrictPreimage q) (restrictPreimage_restrictAction_apply q hq U)
          (Opens.relativeOpen h)).hom) D) s).trans (ConcreteCategory.comp_apply _ _ s))
  -- the restriction of `F` to `q⁻¹ U`, restricted again to the preimage of `relativeOpen h`
  set M := (e.restrict _ (mapsTo_map_obj_of_apply_eq q hq U)).restrict _
    (mapsTo_map_obj_of_apply_eq _ (restrictPreimage_restrictAction_apply q hq U)
      (Opens.relativeOpen h))
  -- sections over `D` of the sheaf on `U'` are compared as sections upstairs
  have inj : Function.Injective fun x ↦
      (M.invariantPushforwardObjEquiv
        ((Opens.relativeOpen h).ofHomRestrictPreimage (U.ofHomRestrictPreimage q))
        (restrictPreimage_restrictAction_apply _ (restrictPreimage_restrictAction_apply q hq U)
          (Opens.relativeOpen h)) ((Opens.map (Opens.relativeOpenIso h).hom).obj D)
        ((Sheaf.pushforwardObjObjIso (Opens.relativeOpenIso h).hom
          (M.invariantPushforward
            ((Opens.relativeOpen h).ofHomRestrictPreimage (U.ofHomRestrictPreimage q))
            (restrictPreimage_restrictAction_apply _ (restrictPreimage_restrictAction_apply q hq U)
              (Opens.relativeOpen h))) D).hom x)).val := by
    intro x y hxy
    exact (ConcreteCategory.injective_of_mono_of_preservesPullback
      (Sheaf.pushforwardObjObjIso (Opens.relativeOpenIso h).hom _ D).hom)
      ((M.invariantPushforwardObjEquiv _ _ _).injective (Subtype.ext hxy))
  apply inj
  dsimp only
  -- the sections of the image under the functor are those of the restriction only up to
  -- unfolding `relativeSheafEquivalence`, so `rw` does not match `hL`; `refine` unifies them
  refine (congrArg (fun x ↦ (M.invariantPushforwardObjEquiv _ _ _ x).val) hL).trans ?_
  refine (coe_invariantPushforwardObjEquiv_sheafRestrictInvariantPushforwardIso_comp_hom_app_apply
    e hq U (Opens.relativeOpen h) _ _).trans ?_
  -- the right side: the descriptions on sections of the three isomorphisms
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply]
  rw [coe_invariantPushforwardObjEquiv_invariantPushforwardNestedRestrictIso_inv_app_apply,
    coe_invariantPushforwardObjEquiv_sheafRestrictInvariantPushforwardIso_hom_app_apply,
    Opens.nestedRestrictionIso_hom_app_hom_app]
  simp only [Opens.eqToHom_sheafRestrict_obj_obj_obj'_apply, Sheaf.pushforwardObjObjIso_hom_def]
  -- the restriction map is one of the invariant pushforward on `X`, of which `s` is a section
  -- only up to unfolding the restrictions, so `rw` cannot use
  -- `coe_invariantPushforwardObjEquiv_map_apply`
  refine Eq.trans ?_ (congrArg _ (congrArg _ (congrArg _ (congrArg _ (congrArg _ (congrArg _
    (coe_invariantPushforwardObjEquiv_map_apply e q hq _ s).symm))))))
  simp only [NatTrans.naturality_apply, Presheaf.pushforward_obj_map]
  simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, Category.assoc]
  -- both sides apply a composite of morphisms to `s`, read as a section of `F` over the preimage
  -- of the same open of `X`, written in two ways that agree by unfolding the restrictions
  refine ConcreteCategory.congr_hom ?_ _
  -- the inverse of `pullbackCompIsoOfComm` after the units of the inclusions through `U'`, as a
  -- composite of morphisms
  have key := ConcreteCategory.hom_ext _ _ fun x ↦
    ((ConcreteCategory.comp_apply _ _ x).trans (ConcreteCategory.comp_apply _ _ _)).trans
      ((Sheaf.pullbackCompIsoOfComm_inv_app_hom_app_pullbackPushforwardUnit_app_apply
        (A := ModuleCat.{u} k) (Opens.preimageRelativeOpenIso_hom_comp_ofHom_subtypeVal q h).symm F
        ((Opens.map q).obj (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj
          ((Opens.relativeOpen h).isOpenEmbedding_ofHomVal.isOpenMap.functor.obj
            ((Opens.map (Opens.relativeOpenIso h).hom).obj D)))) x).trans
        ((ConcreteCategory.comp_apply _ _ x).trans (ConcreteCategory.comp_apply _ _ _)).symm)
  -- move the restriction on the right past the inverse of `pullbackCompIsoOfComm`, by
  -- naturality in the open set, then use `key`
  refine Eq.trans ?_ (whisker_eq _ (whisker_eq _ (((Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
    (Opens.preimageRelativeOpenIso_hom_comp_ofHom_subtypeVal q h).symm).inv.app F).hom.naturality
      _))).symm
  refine Eq.trans ?_ ((reassoc_of% key) _).symm
  -- both sides are now the same units followed by restrictions between the same opens
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _))).symm
  refine whisker_eq _ (whisker_eq _ ?_)
  exact (congrArg _ (Subsingleton.elim _ _)).trans (Functor.map_comp _ _ _)

end EquivariantStructure

end SymplecticGeometry

end
