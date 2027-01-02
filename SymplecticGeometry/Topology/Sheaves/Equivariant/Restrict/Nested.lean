/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Equivariant.Restrict.RelativeOpen
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Restrict.RelativeSheafEquivalence

/-!
# The invariant pushforward of a nested restriction, over the smaller open

Let a group `G` act on a space `Y` through `ρ : G →* (Y ≃ₜ Y)`, let `F` be a `G`-equivariant
sheaf of `k`-modules on `Y`, and let `q : Y ⟶ X` be continuous with `q ∘ ρ g = q`. For opens
`U' ≤ U` of `X`, write `W = q⁻¹ U`, `W' = q⁻¹ U'`, and `W''` for the preimage of Tau Ceti's
`TopologicalSpace.Opens.relativeOpen h` under the restriction `q_U : W → U` of `q`.

The sheaf of invariant sections of the pushforward, along the restriction
`W'' → relativeOpen h` of `q_U`, of the restriction to `W''` of the restriction of `F` to `W`
is a sheaf on the open `relativeOpen h` of `U`. Tau Ceti's
`TopologicalSpace.Opens.relativeSheafEquivalence h` carries it to a sheaf on `U'`, and this file
identifies that sheaf with the sheaf of invariant sections of the pushforward of the restriction
of `F` to `W'` along `q_{U'} : W' → U'`.

The isomorphism is the composite of the image under the functor of `relativeSheafEquivalence h`
of `EquivariantStructure.invariantPushforwardRestrictRelativeOpenIso`, which works on the
relative open, and of `EquivariantStructure.invariantPushforwardRelativeOpenIso`, which moves the
invariant pushforward along `q_{U'} ≫ (relativeOpenIso h).inv` to the one along `q_{U'}`. Its
inverse on sections is read off from the descriptions on sections of those two isomorphisms.

## Main results

* `EquivariantStructure.invariantPushforwardNestedRestrictIso`: the isomorphism of sheaves
  on `U'`.
* `coe_invariantPushforwardObjEquiv_invariantPushforwardNestedRestrictIso_inv_app_apply`:
  its inverse on sections, through `EquivariantStructure.invariantPushforwardObjEquiv` on both
  sides.
-/

public section

open CategoryTheory TopologicalSpace Opposite TopCat

universe u

namespace SymplecticGeometry

namespace EquivariantStructure

variable {G : Type*} [Group G] {Y X : TopCat.{u}} {ρ : G →* (Y ≃ₜ Y)} {k : Type u} [Ring k]
  {F : Y.Sheaf (ModuleCat.{u} k)} (e : EquivariantStructure ρ F) {q : Y ⟶ X}
  (hq : ∀ g y, q (ρ g y) = q y) {U U' : Opens X} (h : U' ≤ U)

/-- Let `U' ≤ U` be opens of `X` and `q : Y ⟶ X` a `G`-invariant map. Tau Ceti's
`relativeSheafEquivalence h` carries the sheaf of invariant sections of the pushforward, along the
restriction of `q⁻¹ U → U`, of the restriction to the preimage `W''` of `relativeOpen h` of the
restriction of `F` to `q⁻¹ U`, to the sheaf of invariant sections of the pushforward along
`q⁻¹ U' → U'` of the restriction of `F` to `q⁻¹ U'`. It is the image under the functor of
`invariantPushforwardRestrictRelativeOpenIso`, followed by `invariantPushforwardRelativeOpenIso`.
-/
noncomputable def invariantPushforwardNestedRestrictIso :
    (Opens.relativeSheafEquivalence h).functor.obj
        (((e.restrictOpen _ (mapsTo_map_obj_of_apply_eq q hq U)).restrictOpen _
          (mapsTo_map_obj_of_apply_eq _ (Opens.ofHomRestrictPreimage_restrictAction_apply q hq U)
            (Opens.relativeOpen h))).invariantPushforward
          ((Opens.relativeOpen h).ofHomRestrictPreimage (U.ofHomRestrictPreimage q))
          (Opens.ofHomRestrictPreimage_restrictAction_apply _
            (Opens.ofHomRestrictPreimage_restrictAction_apply q hq U)
            (Opens.relativeOpen h))) ≅
      (e.restrictOpen _ (mapsTo_map_obj_of_apply_eq q hq U')).invariantPushforward
        (U'.ofHomRestrictPreimage q) (Opens.ofHomRestrictPreimage_restrictAction_apply q hq U') :=
  (Opens.relativeSheafEquivalence h).functor.mapIso
      (invariantPushforwardRestrictRelativeOpenIso e hq h) ≪≫
    (e.restrictOpen _ (mapsTo_map_obj_of_apply_eq q hq U')).invariantPushforwardRelativeOpenIso h
      (comp_apply_eq_of_apply_eq (Opens.ofHomRestrictPreimage_restrictAction_apply q hq U') _)
      (by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- The isomorphism `invariantPushforwardNestedRestrictIso` is the image under the functor of
`relativeSheafEquivalence h` of `invariantPushforwardRestrictRelativeOpenIso`, followed by
`invariantPushforwardRelativeOpenIso`. -/
theorem invariantPushforwardNestedRestrictIso_def :
    invariantPushforwardNestedRestrictIso e hq h =
      (Opens.relativeSheafEquivalence h).functor.mapIso
          (invariantPushforwardRestrictRelativeOpenIso e hq h) ≪≫
        (e.restrictOpen _
          (mapsTo_map_obj_of_apply_eq q hq U')).invariantPushforwardRelativeOpenIso h
          (comp_apply_eq_of_apply_eq (Opens.ofHomRestrictPreimage_restrictAction_apply q hq U') _)
          (by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]) :=
  (rfl)

/-- On sections over an open `D` of `U'`, read through `invariantPushforwardObjEquiv` on both
sides, the inverse of `invariantPushforwardNestedRestrictIso` sends an invariant section `t` of
the restriction of `F` to `q⁻¹ U'` over `q_{U'}⁻¹ D` to the following section over the
preimage of `D` in `W''`: the restriction of `t` to the preimage of `D` under
`q_{U'} ≫ (relativeOpenIso h).inv ≫ (relativeOpenIso h).hom`, then its image under the unit of
the pullback along `preimageRelativeOpenIso q h`, restricted along the equality of the preimages
of `D` under the two equal maps from `W''` to the relative open, and read in the restriction to
`W''` of the restriction of `F` to `q⁻¹ U` through the inverse of the identification
`TopCat.Sheaf.pullbackCompIsoOfComm`. -/
theorem coe_invariantPushforwardObjEquiv_invariantPushforwardNestedRestrictIso_inv_app_apply
    (D : Opens U')
    (t : ((e.restrictOpen _ (mapsTo_map_obj_of_apply_eq q hq U')).invariantPushforward
        (U'.ofHomRestrictPreimage q)
          (Opens.ofHomRestrictPreimage_restrictAction_apply q hq U')).obj.obj
          (op D)) :
    (((e.restrictOpen _ (mapsTo_map_obj_of_apply_eq q hq U)).restrictOpen _
        (mapsTo_map_obj_of_apply_eq _ (Opens.ofHomRestrictPreimage_restrictAction_apply q hq U)
          (Opens.relativeOpen h))).invariantPushforwardObjEquiv
        ((Opens.relativeOpen h).ofHomRestrictPreimage (U.ofHomRestrictPreimage q))
        (Opens.ofHomRestrictPreimage_restrictAction_apply _
          (Opens.ofHomRestrictPreimage_restrictAction_apply q hq U)
          (Opens.relativeOpen h)) ((Opens.map (Opens.relativeOpenIso h).hom).obj D)
        ((Sheaf.pushforwardObjObjIso (Opens.relativeOpenIso h).hom
            (((e.restrictOpen _ (mapsTo_map_obj_of_apply_eq q hq U)).restrictOpen _
              (mapsTo_map_obj_of_apply_eq _
                (Opens.ofHomRestrictPreimage_restrictAction_apply q hq U)
                (Opens.relativeOpen h))).invariantPushforward
              ((Opens.relativeOpen h).ofHomRestrictPreimage (U.ofHomRestrictPreimage q))
              (Opens.ofHomRestrictPreimage_restrictAction_apply _
                (Opens.ofHomRestrictPreimage_restrictAction_apply q hq U)
                  (Opens.relativeOpen h))) D).hom
          ((invariantPushforwardNestedRestrictIso e hq h).inv.hom.app (op D) t))).val =
      ((Sheaf.pullbackCompIsoOfComm _
          (Opens.preimageRelativeOpenIso_hom_comp_ofHomVal q h).symm).inv.app F).hom.app
        (op ((Opens.map ((Opens.relativeOpen h).ofHomRestrictPreimage
          (U.ofHomRestrictPreimage q))).obj ((Opens.map (Opens.relativeOpenIso h).hom).obj D)))
        (((Sheaf.pullback _ (Opens.preimageRelativeOpenIso q h).hom).obj
            ((Sheaf.pullback _ ((Opens.map q).obj U').ofHomVal).obj F)).obj.map
          (eqToHom (by
            -- the preimage of `D` under a composite is the iterated preimage by definition
            rw [←
              Opens.preimageRelativeOpenIso_hom_comp_ofHomRestrictPreimage_comp_relativeOpenIso_inv]
            rfl))
          ((Sheaf.pullbackPushforwardUnit (Opens.preimageRelativeOpenIso q h).hom
              ((Sheaf.pullback _ ((Opens.map q).obj U').ofHomVal).obj F)).app
              (op ((Opens.map (U'.ofHomRestrictPreimage q ≫ (Opens.relativeOpenIso h).inv)).obj
                ((Opens.map (Opens.relativeOpenIso h).hom).obj D)))
            (((Sheaf.pullback _ ((Opens.map q).obj U').ofHomVal).obj F).obj.map
              (eqToHom (by
                rw [← Opens.map_comp_obj, Category.assoc, Iso.inv_hom_id, Category.comp_id]))
              ((e.restrictOpen _ (mapsTo_map_obj_of_apply_eq q hq U')).invariantPushforwardObjEquiv
                (U'.ofHomRestrictPreimage q)
                  (Opens.ofHomRestrictPreimage_restrictAction_apply q hq U') D
                t).val))) := by
  -- the section over the relative open to which the inverse of
  -- `invariantPushforwardRelativeOpenIso` sends `t`
  set x := ((e.restrictOpen _
    (mapsTo_map_obj_of_apply_eq q hq U')).invariantPushforwardRelativeOpenIso
    h (comp_apply_eq_of_apply_eq (Opens.ofHomRestrictPreimage_restrictAction_apply q hq U') _)
    (by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id])).inv.hom.app (op D) t
  have key :=
    coe_invariantPushforwardObjEquiv_invariantPushforwardRestrictRelativeOpenIso_inv_app_apply
      e hq h ((Opens.map (Opens.relativeOpenIso h).hom).obj D)
      ((Sheaf.pushforwardObjObjIso (Opens.relativeOpenIso h).hom
        ((e.restrictOpen _ (mapsTo_map_obj_of_apply_eq q hq U')).invariantPushforward
          (U'.ofHomRestrictPreimage q ≫ (Opens.relativeOpenIso h).inv)
          (comp_apply_eq_of_apply_eq
            (Opens.ofHomRestrictPreimage_restrictAction_apply q hq U') _)) D).hom x)
  rw [coe_invariantPushforwardObjEquiv_invariantPushforwardRelativeOpenIso_inv_app_apply] at key
  rw [invariantPushforwardNestedRestrictIso_def, Iso.trans_inv,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, ConcreteCategory.comp_apply,
    Functor.mapIso_inv]
  convert key using 3
  -- the functor of `relativeSheafEquivalence h` is the pushforward only up to unfolding
  -- (`relativeSheafEquivalence_functor`), so the composite in this lemma is not rewritten
  exact ConcreteCategory.congr_hom
    (Sheaf.pushforward_map_hom_app_comp_pushforwardObjObjIso_hom (Opens.relativeOpenIso h).hom
      (invariantPushforwardRestrictRelativeOpenIso e hq h).inv D) x

end EquivariantStructure

end SymplecticGeometry

end
