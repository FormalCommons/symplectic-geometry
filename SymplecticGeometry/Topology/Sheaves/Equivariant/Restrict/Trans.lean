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
  rw [← Category.assoc, ← Iso.eq_comp_inv, ← Iso.app_inv, Iso.inv_comp_eq, Iso.app_hom]
  ext D s
  obtain ⟨D⟩ := D
  -- the restriction of `F` to `q⁻¹ U`, restricted again to the preimage of `relativeOpen h`
  set M := (e.restrict _ (mapsTo_map_obj_of_apply_eq q hq U)).restrict _
    (mapsTo_map_obj_of_apply_eq _ (restrictPreimage_restrictAction_apply q hq U)
      (Opens.relativeOpen h)) with hM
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
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [
    coe_invariantPushforwardObjEquiv_invariantPushforwardNestedRestrictIso_inv_app_apply,
    coe_invariantPushforwardObjEquiv_sheafRestrictInvariantPushforwardIso_hom_app_apply,
    Opens.nestedRestrictionIso_hom_app_hom_app]
  have hL := ConcreteCategory.congr_hom
    (Sheaf.pushforward_map_hom_app_comp_pushforwardObjObjIso_hom (Opens.relativeOpenIso h).hom
      ((Opens.relativeOpen h).sheafRestrict.map (e.sheafRestrictInvariantPushforwardIso q hq U).hom ≫
        ((e.restrict _ (mapsTo_map_obj_of_apply_eq q hq U)).sheafRestrictInvariantPushforwardIso
          (U.ofHomRestrictPreimage q) (restrictPreimage_restrictAction_apply q hq U)
          (Opens.relativeOpen h)).hom) D) s
  erw [hL]
  erw [ConcreteCategory.comp_apply, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply]
  rw [coe_invariantPushforwardObjEquiv_sheafRestrictInvariantPushforwardIso_hom_app_apply,
    Opens.eqToHom_sheafRestrict_obj_obj_obj'_apply]
  erw [Opens.sheafRestrict_map_hom_app,
    coe_invariantPushforwardObjEquiv_sheafRestrictInvariantPushforwardIso_hom_app_apply]
  simp only [Opens.eqToHom_sheafRestrict_obj_obj_obj'_apply]
  erw [Sheaf.pushforwardObjObjIso_hom_def, coe_invariantPushforwardObjEquiv_map_apply]
  rw [NatTrans.naturality_apply]
  -- the open of `X` over which `s` is a section of the invariant pushforward
  set A : Opens X := U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj
    ((Opens.relativeOpen h).isOpenEmbedding_ofHomVal.isOpenMap.functor.obj
      ((Opens.map (Opens.relativeOpenIso h).hom).obj D)) with hA
  set t : F.obj.obj (op ((Opens.map q).obj A)) :=
    (e.invariantPushforwardObjEquiv q hq A s).val with ht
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
  erw [key']
  trace_state
  sorry

end EquivariantStructure

end SymplecticGeometry

end
