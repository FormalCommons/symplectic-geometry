/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Category.TopCat.RestrictPreimage
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Quotient

/-!
# Restricting the pullback of an equivariant sheaf to the preimage of an open set

Let `π : G →* G'` be a hom of groups acting on spaces `Y` and `Y'`, through `ρ` and `ρ'`, let
`p : Y ⟶ Y'` be a map with `p ∘ ρ g = ρ' (π g) ∘ p`, let `q : Y' ⟶ X` be a map with
`q ∘ ρ' g' = q`, and let `F'` be a `G'`-equivariant sheaf on `Y'`. For an open `U` of `X`, put
`W' = q⁻¹ U` and `W = (p ≫ q)⁻¹ U = p⁻¹ W'`, both mapped into themselves by the actions, and let
`p_W : W ⟶ W'` be the restriction of `p`, equivariant along `π` for the restricted actions
(`TopCat.restrictPreimage_restrictAction_comp_apply`).

The inclusions `i_W`, `i_W'` and `p` form a commutative square `i_W ≫ p = p_W ≫ i_W'`
(`TopCat.ofHom_subtypeVal_preimage_comp`), so the restriction to `W` of `p^* F'` and the pullback
along `p_W` of the restriction of `F'` to `W'` are identified by
`TopCat.Sheaf.pullbackCompIsoOfComm`. That identification is equivariant, from the restriction to
`W` of the structure of `p^* F'` to the pullback along `p_W` of the restricted structure of `F'`
(`IsHom.restrict_pullbackCompIsoOfComm_hom_app`, and its inverse), by
`IsHom.pullbackCompIsoOfComm_hom_app` for the restricting homs `π ∘ id = id ∘ π`. It thus induces
an isomorphism of the sheaves of invariant sections of the pushforwards of both along the
restriction `W ⟶ U` of `p ≫ q` (`invariantPushforwardRestrictPullbackIso`), a map that is
`p_W` followed by the restriction `W' ⟶ U` of `q`.
-/

public section

open CategoryTheory TopologicalSpace Opposite TopCat

universe u

namespace SymplecticGeometry

namespace EquivariantStructure

variable {G G' : Type*} [Group G] [Group G'] {Y Y' X : TopCat.{u}} {ρ : G →* (Y ≃ₜ Y)}
  {ρ' : G' →* (Y' ≃ₜ Y')} {π : G →* G'} {p : Y ⟶ Y'}
  (hp : ∀ g y, p (ρ g y) = (ρ'.comp π) g (p y)) {q : Y' ⟶ X} (hq : ∀ g y, q (ρ' g y) = q y)
  (U : Opens X)

variable {k : Type u} [Ring k] {F' : Y'.Sheaf (ModuleCat.{u} k)} (e' : EquivariantStructure ρ' F')

/-- The identification of the restriction to `(p ≫ q)⁻¹ U` of `p^* F'` with the pullback along
`(p ≫ q)⁻¹ U ⟶ q⁻¹ U` of the restriction of `F'` to `q⁻¹ U` is equivariant, from the restriction
of the structure of `p^* F'` to that of the pullback of the restriction of the structure of
`F'`, restricted along `π`. -/
theorem IsHom.restrict_pullbackCompIsoOfComm_hom_app :
    IsHom (((e'.comap π).pullback p hp).restrict _
        (mapsTo_map_obj_of_apply_eq _ (comp_apply_eq_comp_apply π p q hp hq) U))
      (((e'.restrict _ (mapsTo_map_obj_of_apply_eq q hq U)).comap π).pullback _
        (restrictPreimage_restrictAction_comp_apply hp _ (mapsTo_map_obj_of_apply_eq q hq U)))
      ((Sheaf.pullbackCompIsoOfComm _
        (ofHom_subtypeVal_preimage_comp p ((Opens.map q).obj U))).hom.app F') := by
  have h := IsHom.pullbackCompIsoOfComm_hom_app (e'' := e') (πf := MonoidHom.id G) (πg' :=
    MonoidHom.id G') (ofHom_subtypeVal_restrictAction ρ _
      (mapsTo_map_obj_of_apply_eq _ (comp_apply_eq_comp_apply π p q hp hq) U)) hp
    (restrictPreimage_restrictAction_comp_apply hp _ (mapsTo_map_obj_of_apply_eq q hq U))
    (ofHom_subtypeVal_restrictAction ρ' _ (mapsTo_map_obj_of_apply_eq q hq U))
    (ofHom_subtypeVal_preimage_comp p ((Opens.map q).obj U)) rfl
  rw [comap_id, comap_id] at h
  rw [restrict_def, restrict_def]
  exact h

/-- The inverse of the identification of `IsHom.restrict_pullbackCompIsoOfComm_hom_app` is
equivariant. -/
theorem IsHom.restrict_pullbackCompIsoOfComm_inv_app :
    IsHom (((e'.restrict _ (mapsTo_map_obj_of_apply_eq q hq U)).comap π).pullback _
        (restrictPreimage_restrictAction_comp_apply hp _ (mapsTo_map_obj_of_apply_eq q hq U)))
      (((e'.comap π).pullback p hp).restrict _
        (mapsTo_map_obj_of_apply_eq _ (comp_apply_eq_comp_apply π p q hp hq) U))
      ((Sheaf.pullbackCompIsoOfComm _
        (ofHom_subtypeVal_preimage_comp p ((Opens.map q).obj U))).inv.app F') :=
  IsHom.inv (φ := (Sheaf.pullbackCompIsoOfComm _
    (ofHom_subtypeVal_preimage_comp p ((Opens.map q).obj U))).app F')
    (IsHom.restrict_pullbackCompIsoOfComm_hom_app hp hq U e')

/-- The isomorphism of the sheaves of invariant sections on `U` induced by the equivariant
identification of `IsHom.restrict_pullbackCompIsoOfComm_hom_app`: from the invariant
pushforward of the restriction of `p^* F'` to `(p ≫ q)⁻¹ U`, along the restriction of `p ≫ q`,
to that of the pullback along `(p ≫ q)⁻¹ U ⟶ q⁻¹ U` of the restriction of `F'` to `q⁻¹ U`,
along that map followed by the restriction `q⁻¹ U ⟶ U` of `q`. The two maps to `U` agree by
definition. -/
noncomputable def invariantPushforwardRestrictPullbackIso :
    invariantPushforward (((e'.comap π).pullback p hp).restrict _
        (mapsTo_map_obj_of_apply_eq _ (comp_apply_eq_comp_apply π p q hp hq) U))
        (ofHom ((p ≫ q).hom.restrictPreimage U) :
          TopCat.of ((Opens.map (p ≫ q)).obj U) ⟶ TopCat.of U)
        (restrictPreimage_restrictAction_apply _ (comp_apply_eq_comp_apply π p q hp hq) U) ≅
      invariantPushforward (((e'.restrict _ (mapsTo_map_obj_of_apply_eq q hq U)).comap π).pullback _
          (restrictPreimage_restrictAction_comp_apply hp _ (mapsTo_map_obj_of_apply_eq q hq U)))
        ((ofHom (p.hom.restrictPreimage ((Opens.map q).obj U)) :
          TopCat.of ((Opens.map (p ≫ q)).obj U) ⟶ TopCat.of ((Opens.map q).obj U)) ≫
          (ofHom (q.hom.restrictPreimage U) : TopCat.of ((Opens.map q).obj U) ⟶ TopCat.of U))
        (comp_apply_eq_comp_apply π _ _
          (restrictPreimage_restrictAction_comp_apply hp _ (mapsTo_map_obj_of_apply_eq q hq U))
          (restrictPreimage_restrictAction_apply q hq U)) :=
  invariantPushforwardMapIso _ _
    ((Sheaf.pullbackCompIsoOfComm _
      (ofHom_subtypeVal_preimage_comp p ((Opens.map q).obj U))).app F')
    (IsHom.restrict_pullbackCompIsoOfComm_hom_app hp hq U e')

/-- The forward map of `invariantPushforwardRestrictPullbackIso` is the map of invariant
pushforwards induced by the equivariant identification
`IsHom.restrict_pullbackCompIsoOfComm_hom_app`. -/
theorem invariantPushforwardRestrictPullbackIso_hom :
    (invariantPushforwardRestrictPullbackIso hp hq U e').hom =
      invariantPushforwardMap _ _ _ (IsHom.restrict_pullbackCompIsoOfComm_hom_app hp hq U e') :=
  invariantPushforwardMapIso_hom _ _ _ _

/-- The inverse of `invariantPushforwardRestrictPullbackIso` is the map of invariant pushforwards
induced by the inverse identification `IsHom.restrict_pullbackCompIsoOfComm_inv_app`. -/
theorem invariantPushforwardRestrictPullbackIso_inv :
    (invariantPushforwardRestrictPullbackIso hp hq U e').inv =
      invariantPushforwardMap _ _ _ (IsHom.restrict_pullbackCompIsoOfComm_inv_app hp hq U e') :=
  invariantPushforwardMapIso_inv _ _ _ _

end EquivariantStructure

end SymplecticGeometry

end
