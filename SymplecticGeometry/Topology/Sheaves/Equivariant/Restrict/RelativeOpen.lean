/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Homeomorph.RelativeOpen
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Quotient

/-!
# Restricting an equivariant sheaf to the preimage of a relative open

Let a group `G` act on a space `Y` through `ρ : G →* (Y ≃ₜ Y)`, let `F` be a `G`-equivariant
sheaf on `Y`, and let `q : Y ⟶ X` be continuous. For opens `U' ≤ U` of `X`, write
`W = q⁻¹ U` and `W' = q⁻¹ U'`, and assume that the action maps both into themselves (as it does
when `q ∘ ρ g = q`, by `TopCat.mapsTo_map_obj_of_apply_eq`). Write `W''` for the
preimage of Tau Ceti's `TopologicalSpace.Opens.relativeOpen h` under the restriction
`q_U : W → U` of `q`, an open of `W` mapped into itself by the restricted action
(`TopologicalSpace.Opens.mapsTo_relativeOpen_opensRestrictAction`). The isomorphism
`TopologicalSpace.Opens.preimageRelativeOpenIso q h : W'' ≅ W'` keeps each point of `Y`, so the
inclusions of `W''` into `Y` through `W` and through `W'` form a commutative square
(`TopologicalSpace.Opens.preimageRelativeOpenIso_hom_comp_ofHomVal`).

Since `EquivariantStructure.restrictOpen` is the pullback along the inclusion `Opens.ofHomVal`
(`EquivariantStructure.restrictOpen_def`), the identification `TopCat.Sheaf.pullbackCompIsoOfComm`
of that square identifies the restriction to `W''` of the restriction of `F` to `W` with the
pullback along `W'' ≅ W'` of the restriction of `F` to `W'`. This file shows that this
identification and its inverse are equivariant, for the restricted structures on one side and the
pullback structure along the equivariant isomorphism
(`TopologicalSpace.Opens.preimageRelativeOpenIso_hom_opensRestrictAction`) on the other.

The square is one of a restriction of a pullback, for the inclusion `p : W → Y`, the subsets
opens `W''` of `W` and `W'` of `Y`, and `q = preimageRelativeOpenIso`, so the first result is the
case of `EquivariantStructure.IsHom.restrictOpen_pullbackCompIsoOfComm_hom_app_of_comm`
for that square. The body of `preimageRelativeOpenIso` is not exposed, so its `hom` is not
definitionally the restriction `p⁻¹ W' → W'` of `p`, and the case
`EquivariantStructure.IsHom.restrictOpen_pullbackCompIsoOfComm_hom_app` for `V = W'` does not
apply to it directly.

For sheaves of modules and `q ∘ ρ g = q`, the file then compares two sheaves of invariant sections
on the relative open: that of the pushforward of the restriction to `W''` of the restriction of
`F` to `W`, along the restriction `W'' → relativeOpen h` of `q_U`, and that of the pushforward
of the restriction of `F` to `W'`, along `W' → U'` read in the relative open through the inverse
of Tau Ceti's `TopologicalSpace.Opens.relativeOpenIso h`. The comparison is the inverse of a
composite of three isomorphisms: `invariantPushforwardPullbackCompIso` for `W'' ≅ W'`, an
isomorphism of spaces and so an open surjection whose fibres are points, with the identity of
`G`; `invariantPushforwardIsoOfEq`, since `W'' ≅ W'` followed by the second map is the first
(`preimageRelativeOpenIso_hom_comp_ofHomRestrictPreimage_comp_relativeOpenIso_inv`); and the map
of invariant pushforwards that the inverse of the equivariant identification above induces.

## Main results

* `EquivariantStructure.IsHom.restrictOpen_relativeOpen_pullbackCompIsoOfComm_hom_app` and
  `EquivariantStructure.IsHom.restrictOpen_relativeOpen_pullbackCompIsoOfComm_inv_app`: the
  identification and its inverse are equivariant.
* `EquivariantStructure.invariantPushforwardRestrictRelativeOpenIso`: the isomorphism of the two
  sheaves of invariant sections on the relative open, with its inverse on sections
  (`coe_invariantPushforwardObjEquiv_invariantPushforwardRestrictRelativeOpenIso_inv_app_apply`).
-/

public section

open CategoryTheory TopologicalSpace Opposite TopCat

universe u

namespace SymplecticGeometry

namespace EquivariantStructure

section Restrict

variable {G : Type*} [Group G] {Y X : TopCat.{u}} {ρ : G →* (Y ≃ₜ Y)} {A : Type*}
  [Category.{u} A] {FA : A → A → Type*} {CA : A → Type u} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)]
  [ConcreteCategory.{u} A FA] [Limits.HasColimits A] [Limits.HasLimits A]
  [Limits.PreservesLimits (CategoryTheory.forget A)]
  [Limits.PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms] {F : Y.Sheaf A}
  (e : EquivariantStructure ρ F) {q : Y ⟶ X} {U U' : Opens X} (h : U' ≤ U)
  (hW : ∀ g, Set.MapsTo (ρ g) ((Opens.map q).obj U) ((Opens.map q).obj U))
  (hW' : ∀ g, Set.MapsTo (ρ g) ((Opens.map q).obj U') ((Opens.map q).obj U'))

/-- Let `U' ≤ U` be opens of `X` whose preimages under `q` the action maps into themselves. The
identification `TopCat.Sheaf.pullbackCompIsoOfComm` of the square of inclusions into `Y` of the
preimage `W''` of the open `U'` of `U` under `q⁻¹ U → U`, through `q⁻¹ U` and, by
`preimageRelativeOpenIso`, through `q⁻¹ U'`, is equivariant: from the restriction to `W''` of
the restriction of the structure to `q⁻¹ U`, to the pullback along `W'' ≅ q⁻¹ U'` of the
restriction of the structure to `q⁻¹ U'`. -/
theorem IsHom.restrictOpen_relativeOpen_pullbackCompIsoOfComm_hom_app :
    IsHom ((e.restrictOpen _ hW).restrictOpen _
        (Opens.mapsTo_relativeOpen_opensRestrictAction ((Opens.map q).monotone h) ρ hW hW'))
      ((e.restrictOpen _ hW').pullback _
        (Opens.preimageRelativeOpenIso_hom_opensRestrictAction q h ρ hW hW'))
      ((Sheaf.pullbackCompIsoOfComm A
        (Opens.preimageRelativeOpenIso_hom_comp_ofHomVal q h).symm).hom.app F) := by
  have key := IsHom.restrictOpen_pullbackCompIsoOfComm_hom_app_of_comm (π := MonoidHom.id G)
    (Opens.ofHomVal_restrictAction ρ _ hW) e
    (Opens.mapsTo_relativeOpen_opensRestrictAction ((Opens.map q).monotone h) ρ hW hW') hW'
    (Opens.preimageRelativeOpenIso_hom_comp_ofHomVal q h).symm
  rw [comap_id, comap_id] at key
  rw [restrictOpen_def e _ hW]
  exact key

/-- The inverse of the identification of
`IsHom.restrictOpen_relativeOpen_pullbackCompIsoOfComm_hom_app`, from the pullback along
`W'' ≅ q⁻¹ U'` of the restriction of the structure to `q⁻¹ U'` to the restriction to `W''` of
the restriction of the structure to `q⁻¹ U`, is equivariant. -/
theorem IsHom.restrictOpen_relativeOpen_pullbackCompIsoOfComm_inv_app :
    IsHom ((e.restrictOpen _ hW').pullback _
        (Opens.preimageRelativeOpenIso_hom_opensRestrictAction q h ρ hW hW'))
      ((e.restrictOpen _ hW).restrictOpen _
        (Opens.mapsTo_relativeOpen_opensRestrictAction ((Opens.map q).monotone h) ρ hW hW'))
      ((Sheaf.pullbackCompIsoOfComm A
        (Opens.preimageRelativeOpenIso_hom_comp_ofHomVal q h).symm).inv.app F) :=
  IsHom.inv (φ := (Sheaf.pullbackCompIsoOfComm A
    (Opens.preimageRelativeOpenIso_hom_comp_ofHomVal q h).symm).app F)
    (IsHom.restrictOpen_relativeOpen_pullbackCompIsoOfComm_hom_app e h hW hW')

end Restrict

section Invariants

variable {G : Type*} [Group G] {Y X : TopCat.{u}} {ρ : G →* (Y ≃ₜ Y)} {k : Type u} [Ring k]
  {F : Y.Sheaf (ModuleCat.{u} k)} (e : EquivariantStructure ρ F) {q : Y ⟶ X}
  (hq : ∀ g y, q (ρ g y) = q y) {U U' : Opens X} (h : U' ≤ U)

/-- The isomorphism of sheaves on the open `U'` of `U` from the sheaf of invariant sections of the
pushforward, along the restriction of `q⁻¹ U → U`, of the restriction to the preimage `W''` of
`U'` of the restriction of `F` to `q⁻¹ U`, to that of the pushforward along `q⁻¹ U' → U'`, read
in the relative open through Tau Ceti's `relativeOpenIso h`, of the restriction of `F` to
`q⁻¹ U'`. It is the inverse of the composite of `invariantPushforwardPullbackCompIso` for the
isomorphism `preimageRelativeOpenIso q h : W'' ≅ q⁻¹ U'`, the isomorphism
`invariantPushforwardIsoOfEq` for the two equal maps from `W''` to the relative open, and the map
of invariant pushforwards induced by the equivariant identification of
`IsHom.restrictOpen_relativeOpen_pullbackCompIsoOfComm_inv_app`. -/
noncomputable def invariantPushforwardRestrictRelativeOpenIso :
    ((e.restrictOpen _ (mapsTo_map_obj_of_apply_eq q hq U)).restrictOpen _
        (mapsTo_map_obj_of_apply_eq _ (Opens.ofHomRestrictPreimage_restrictAction_apply q hq U)
          (Opens.relativeOpen h))).invariantPushforward
        ((Opens.relativeOpen h).ofHomRestrictPreimage (U.ofHomRestrictPreimage q))
        (Opens.ofHomRestrictPreimage_restrictAction_apply _
          (Opens.ofHomRestrictPreimage_restrictAction_apply q hq U)
          (Opens.relativeOpen h)) ≅
      (e.restrictOpen _ (mapsTo_map_obj_of_apply_eq q hq U')).invariantPushforward
        (U'.ofHomRestrictPreimage q ≫ (Opens.relativeOpenIso h).inv)
        (comp_apply_eq_of_apply_eq (Opens.ofHomRestrictPreimage_restrictAction_apply q hq U') _) :=
  (invariantPushforwardPullbackCompIso (e.restrictOpen _ (mapsTo_map_obj_of_apply_eq q hq U'))
      (MonoidHom.id G) (Opens.preimageRelativeOpenIso q h).hom
      (Opens.preimageRelativeOpenIso_hom_opensRestrictAction q h ρ _ _) _
      (comp_apply_eq_of_apply_eq (Opens.ofHomRestrictPreimage_restrictAction_apply q hq U') _)
      Function.surjective_id (homeoOfIso (Opens.preimageRelativeOpenIso q h)).isOpenMap
      (homeoOfIso (Opens.preimageRelativeOpenIso q h)).surjective
      (fun y z hyz ↦ ⟨1, rfl, (DFunLike.congr_fun (map_one _) y).trans
        ((homeoOfIso (Opens.preimageRelativeOpenIso q h)).injective hyz)⟩) ≪≫
    invariantPushforwardIsoOfEq _ _ _
      (Opens.preimageRelativeOpenIso_hom_comp_ofHomRestrictPreimage_comp_relativeOpenIso_inv
        q h) ≪≫
    invariantPushforwardMapIso (e₂ := (e.restrictOpen _
      (mapsTo_map_obj_of_apply_eq q hq U)).restrictOpen _
        (mapsTo_map_obj_of_apply_eq _ (Opens.ofHomRestrictPreimage_restrictAction_apply q hq U)
          (Opens.relativeOpen h))) _ _
      ((Sheaf.pullbackCompIsoOfComm _
        (Opens.preimageRelativeOpenIso_hom_comp_ofHomVal q h).symm).app F).symm
      (by
        rw [comap_id]
        -- the lemma names the preimage of the relative open as Tau Ceti's `relativeOpen` of
        -- `q⁻¹ U' ≤ q⁻¹ U`, which it is by definition
        -- (`map_ofHomRestrictPreimage_obj_relativeOpen`)
        exact IsHom.restrictOpen_relativeOpen_pullbackCompIsoOfComm_inv_app e h _ _)).symm

/-- On sections over an open `V` of the relative open, read through `invariantPushforwardObjEquiv`
on both sides, the inverse of `invariantPushforwardRestrictRelativeOpenIso` sends an invariant
section of the restriction of `F` to `q⁻¹ U'` to its image under the unit of the pullback along
`preimageRelativeOpenIso q h`, restricted along the equality of the preimages of `V` under the two
equal maps to the relative open, and read in the restriction to `W''` of the restriction of `F` to
`q⁻¹ U` through the inverse of the identification `TopCat.Sheaf.pullbackCompIsoOfComm`. -/
theorem coe_invariantPushforwardObjEquiv_invariantPushforwardRestrictRelativeOpenIso_inv_app_apply
    (V : Opens (Opens.relativeOpen h))
    (t : ((e.restrictOpen _ (mapsTo_map_obj_of_apply_eq q hq U')).invariantPushforward
        (U'.ofHomRestrictPreimage q ≫ (Opens.relativeOpenIso h).inv)
        (comp_apply_eq_of_apply_eq
          (Opens.ofHomRestrictPreimage_restrictAction_apply q hq U') _)).obj.obj
          (op V)) :
    (((e.restrictOpen _ (mapsTo_map_obj_of_apply_eq q hq U)).restrictOpen _
        (mapsTo_map_obj_of_apply_eq _ (Opens.ofHomRestrictPreimage_restrictAction_apply q hq U)
          (Opens.relativeOpen h))).invariantPushforwardObjEquiv
        ((Opens.relativeOpen h).ofHomRestrictPreimage (U.ofHomRestrictPreimage q))
        (Opens.ofHomRestrictPreimage_restrictAction_apply _
          (Opens.ofHomRestrictPreimage_restrictAction_apply q hq U)
          (Opens.relativeOpen h)) V
        ((invariantPushforwardRestrictRelativeOpenIso e hq h).inv.hom.app (op V) t)).val =
      ((Sheaf.pullbackCompIsoOfComm _
          (Opens.preimageRelativeOpenIso_hom_comp_ofHomVal q h).symm).inv.app F).hom.app
        (op ((Opens.map ((Opens.relativeOpen h).ofHomRestrictPreimage
          (U.ofHomRestrictPreimage q))).obj V))
        (((Sheaf.pullback _ (Opens.preimageRelativeOpenIso q h).hom).obj
            ((Sheaf.pullback _ ((Opens.map q).obj U').ofHomVal).obj F)).obj.map
          (eqToHom (by
            -- the preimage of `V` under a composite is the iterated preimage by definition
            rw [←
              Opens.preimageRelativeOpenIso_hom_comp_ofHomRestrictPreimage_comp_relativeOpenIso_inv]
            rfl))
          ((Sheaf.pullbackPushforwardUnit (Opens.preimageRelativeOpenIso q h).hom
              ((Sheaf.pullback _ ((Opens.map q).obj U').ofHomVal).obj F)).app
              (op ((Opens.map (U'.ofHomRestrictPreimage q ≫ (Opens.relativeOpenIso h).inv)).obj V))
            ((e.restrictOpen _ (mapsTo_map_obj_of_apply_eq q hq U')).invariantPushforwardObjEquiv
              (U'.ofHomRestrictPreimage q ≫ (Opens.relativeOpenIso h).inv)
              (comp_apply_eq_of_apply_eq
                (Opens.ofHomRestrictPreimage_restrictAction_apply q hq U') _) V
              t).val)) := by
  simp only [invariantPushforwardRestrictRelativeOpenIso, Iso.symm_inv, Iso.trans_hom,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
  -- the structures in the statement and those of the composite name the preimage of the relative
  -- open in two ways that agree only up to unfolding, so `rw` cannot see these patterns
  erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, invariantPushforwardMapIso_hom]
  refine (coe_invariantPushforwardObjEquiv_invariantPushforwardMap_hom_app_apply _ _ _ _ _).trans
    (congrArg _ ?_)
  refine (coe_invariantPushforwardObjEquiv_invariantPushforwardIsoOfEq_hom_app_apply _ _ _ _ _
    _).trans (congrArg _ ?_)
  exact coe_invariantPushforwardObjEquiv_invariantPushforwardPullbackCompIso_hom_app_apply _ _ _ _ _
    _ _ _ _ _ _ _

end Invariants

end EquivariantStructure

end SymplecticGeometry

end
