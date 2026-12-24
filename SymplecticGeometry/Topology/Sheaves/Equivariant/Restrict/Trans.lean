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

The proof compares sections upstairs, through `EquivariantStructure.invariantPushforwardObjEquiv`:
on both sides a section of `F` is sent to its images under the units of the inclusions into `Y`,
and these correspond under `TopCat.Sheaf.pullbackCompIsoOfComm` for the square of inclusions
(`TopCat.Sheaf.pullbackCompIsoOfComm_hom_app_hom_app_pullbackPushforwardUnit_app_apply`), up to
restrictions that naturality moves past the units. Its last steps follow those of
`EquivariantStructure.sheafRestrict_map_toInvariantPushforwardPullbackComp_comp`.

## Main results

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

/-- For opens `U' ≤ U` of `X`, the identification `sheafRestrictInvariantPushforwardIso` of the
restriction to `U'` of the invariant pushforward along `q` is the composite of the inverse of
Tau Ceti's `nestedRestrictionIso h`, of the image under the functor of
`relativeSheafEquivalence h` of `sheafRestrictInvariantPushforwardIso` for `U`, restricted to
`relativeOpen h`, followed by `sheafRestrictInvariantPushforwardIso` for the open
`relativeOpen h` of `U`, and of `invariantPushforwardNestedRestrictIso`. -/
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
  ext D s
  obtain ⟨D⟩ := D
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
  -- the right side: the descriptions on sections of the three isomorphisms
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [coe_invariantPushforwardObjEquiv_invariantPushforwardNestedRestrictIso_inv_app_apply,
    coe_invariantPushforwardObjEquiv_sheafRestrictInvariantPushforwardIso_hom_app_apply,
    Opens.nestedRestrictionIso_hom_app_hom_app]
  -- the left side: the functor of `relativeSheafEquivalence h` is the pushforward along
  -- `(relativeOpenIso h).hom` only up to unfolding (`relativeSheafEquivalence_functor`), so the
  -- components and their composites are matched by `erw`
  have hL := ConcreteCategory.congr_hom
    (Sheaf.pushforward_map_hom_app_comp_pushforwardObjObjIso_hom (Opens.relativeOpenIso h).hom
      ((Opens.relativeOpen h).sheafRestrict.map
          (e.sheafRestrictInvariantPushforwardIso q hq U).hom ≫
        ((e.restrict _ (mapsTo_map_obj_of_apply_eq q hq U)).sheafRestrictInvariantPushforwardIso
          (U.ofHomRestrictPreimage q) (restrictPreimage_restrictAction_apply q hq U)
          (Opens.relativeOpen h)).hom) D) s
  erw [hL]
  erw [ConcreteCategory.comp_apply, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply]
  rw [coe_invariantPushforwardObjEquiv_sheafRestrictInvariantPushforwardIso_hom_app_apply,
    Opens.eqToHom_sheafRestrict_obj_obj_obj'_apply]
  -- the restriction to `relativeOpen h` of the isomorphism for `U` is that isomorphism over the
  -- image of an open, which is a section of the restriction only up to unfolding
  -- `Opens.sheafRestrict`
  erw [Opens.sheafRestrict_map_hom_app,
    coe_invariantPushforwardObjEquiv_sheafRestrictInvariantPushforwardIso_hom_app_apply]
  simp only [Opens.eqToHom_sheafRestrict_obj_obj_obj'_apply]
  erw [Sheaf.pushforwardObjObjIso_hom_def, coe_invariantPushforwardObjEquiv_map_apply]
  rw [NatTrans.naturality_apply]
  -- the open of `X` over which `s` is a section of the invariant pushforward, and `s` as a
  -- section of `F` over its preimage
  set A : Opens X := U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj
    ((Opens.relativeOpen h).isOpenEmbedding_ofHomVal.isOpenMap.functor.obj
      ((Opens.map (Opens.relativeOpenIso h).hom).obj D))
  set t : F.obj.obj (op ((Opens.map q).obj A)) :=
    (e.invariantPushforwardObjEquiv q hq A s).val
  -- the images of `t` under the units along the two sides of the square of inclusions into `Y`
  -- correspond under `pullbackCompIsoOfComm`
  have key := Sheaf.pullbackCompIsoOfComm_hom_app_hom_app_pullbackPushforwardUnit_app_apply
    (A := ModuleCat.{u} k) (Opens.preimageRelativeOpenIso_hom_comp_ofHom_subtypeVal q h).symm F
    ((Opens.map q).obj A) t
  have hinv : ∀ (O : Opens ((Opens.map (Opens.ofHomRestrictPreimage q U)).obj
      (Opens.relativeOpen h))) x, ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
        (Opens.preimageRelativeOpenIso_hom_comp_ofHom_subtypeVal q h).symm).inv.app F).hom.app
          (op O) (((Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
        (Opens.preimageRelativeOpenIso_hom_comp_ofHom_subtypeVal q h).symm).hom.app F).hom.app
          (op O) x) = x := fun O x ↦ by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
      ← ObjectProperty.FullSubcategory.comp_hom, Iso.hom_inv_id_app]
    rfl
  have key' := congrArg (((Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
    (Opens.preimageRelativeOpenIso_hom_comp_ofHom_subtypeVal q h).symm).inv.app F).hom.app _) key
  rw [hinv] at key'
  -- the opens over which the units are taken in the goal are those of `key'` only up to
  -- unfolding `Opens.map` of composites, so the rewrites below are `erw`s
  erw [key']
  -- move the restrictions on the left inside the inverse of `pullbackCompIsoOfComm`
  erw [← NatTrans.naturality_apply ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
    (Opens.preimageRelativeOpenIso_hom_comp_ofHom_subtypeVal q h).symm).inv.app F).hom]
  erw [← NatTrans.naturality_apply ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
    (Opens.preimageRelativeOpenIso_hom_comp_ofHom_subtypeVal q h).symm).inv.app F).hom]
  refine congrArg (((Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
    (Opens.preimageRelativeOpenIso_hom_comp_ofHom_subtypeVal q h).symm).inv.app F).hom.app _) ?_
  -- move the restrictions on the right past the units, by naturality in the open set
  erw [NatTrans.naturality_apply (Sheaf.pullbackPushforwardUnit
    (ofHom (ContinuousMap.subtypeVal ((Opens.map q).obj U' : Set Y))) F)]
  erw [NatTrans.naturality_apply (Sheaf.pullbackPushforwardUnit
      (Opens.preimageRelativeOpenIso q h).hom ((Sheaf.pullback (ModuleCat.{u} k)
        (ofHom (ContinuousMap.subtypeVal ((Opens.map q).obj U' : Set Y)))).obj F)),
    NatTrans.naturality_apply (Sheaf.pullbackPushforwardUnit
      (Opens.preimageRelativeOpenIso q h).hom ((Sheaf.pullback (ModuleCat.{u} k)
        (ofHom (ContinuousMap.subtypeVal ((Opens.map q).obj U' : Set Y)))).obj F)),
    NatTrans.naturality_apply (Sheaf.pullbackPushforwardUnit
      (Opens.preimageRelativeOpenIso q h).hom ((Sheaf.pullback (ModuleCat.{u} k)
        (ofHom (ContinuousMap.subtypeVal ((Opens.map q).obj U' : Set Y)))).obj F))]
  -- both sides are now restrictions of the image of `t` under the two units: compare the
  -- composites, whose restriction maps are merged into one on each side
  simp only [← ConcreteCategory.comp_apply]
  erw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply]
  simp only [Category.assoc]
  congr 1
  congr 1
  erw [← Functor.map_comp, ← Functor.map_comp]
  conv_rhs => rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  rw [Presheaf.pushforward_obj_map]
  erw [← Functor.map_comp]
  -- the two merged restrictions are morphisms between the same opens, hence equal
  exact rfl

end EquivariantStructure

end SymplecticGeometry

end
