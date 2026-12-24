/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Homeomorph.RestrictAction
public import TauCeti.Topology.Category.TopCat.Opens

/-!
# Preimages of a relative open

Let `q : Y ⟶ X` be a continuous map and `U' ≤ U` opens of `X`. Write `W` and `W'` for the
preimages of `U` and `U'` under `q`, and `q_U : W ⟶ U` for the restriction of `q`
(`TopologicalSpace.Opens.ofHomRestrictPreimage`). Tau Ceti's
`TopologicalSpace.Opens.relativeOpen h` is `U'` seen as an open of the subspace `U`. Its
preimage under `q_U` is an open `W''` of the subspace `W`, made of the points of `W` that lie over
`U'`; these are the points of `W'`, so `W''` and `W'` are homeomorphic, and the homeomorphism
keeps each point of `Y`.

## Main definitions

* `TopologicalSpace.Opens.preimageRelativeOpenIso`: the isomorphism `W'' ≅ W'` of `TopCat`.
  It is Tau Ceti's `TopologicalSpace.Opens.relativeHomeomorph` for `W' ≤ W`, since `W''` is by
  definition `TopologicalSpace.Opens.relativeOpen` of `W' ≤ W`
  (`TopologicalSpace.Opens.map_ofHomRestrictPreimage_obj_relativeOpen`).

## Main results

* `TopologicalSpace.Opens.coe_preimageRelativeOpenIso_hom_apply` and
  `TopologicalSpace.Opens.coe_coe_preimageRelativeOpenIso_inv_apply`: the isomorphism and its
  inverse keep each point of `Y`.
* `TopologicalSpace.Opens.preimageRelativeOpenIso_hom_comp_ofHom_subtypeVal`: the square of
  inclusions into `Y`, followed by the isomorphism on one side.
* `TopologicalSpace.Opens.ofHomRestrictPreimage_comp_relativeOpenIso_hom`: the isomorphism lies
  over Tau Ceti's `TopologicalSpace.Opens.relativeOpenIso h`.
* `TopologicalSpace.Opens.preimageRelativeOpenIso_hom_restrictAction`: for an action of a group
  by homeomorphisms of `Y` under which `W`, `W''` and `W'` are invariant, the isomorphism is
  equivariant for the restricted actions `TopCat.restrictAction`.
-/

public section

open CategoryTheory

universe u

namespace TopologicalSpace.Opens

variable {X Y : TopCat.{u}} (q : Y ⟶ X) {U U' : Opens X} (h : U' ≤ U)

/-- The preimage under the restriction `q⁻¹(U) → U` of `q` of the open `U'` of `U` is the open
of `q⁻¹(U)` made of the points that lie over `U'`, Tau Ceti's `relativeOpen` of
`q⁻¹(U') ≤ q⁻¹(U)`. -/
theorem map_ofHomRestrictPreimage_obj_relativeOpen :
    (Opens.map (U.ofHomRestrictPreimage q)).obj (relativeOpen h) =
      relativeOpen ((Opens.map q).monotone h) :=
  (rfl)

/-- The isomorphism of `TopCat` from the preimage under the restriction `q⁻¹(U) → U` of `q` of
the open `U'` of `U` to the preimage `q⁻¹(U')`. It keeps each point of `Y`
(`coe_preimageRelativeOpenIso_hom_apply`). -/
def preimageRelativeOpenIso :
    TopCat.of ((Opens.map (U.ofHomRestrictPreimage q)).obj (relativeOpen h)) ≅
      TopCat.of ((Opens.map q).obj U') :=
  -- The source is `relativeOpen` of `q⁻¹(U') ≤ q⁻¹(U)` by definition
  -- (`map_ofHomRestrictPreimage_obj_relativeOpen`).
  @TopCat.isoOfHomeo (TopCat.of _) (TopCat.of _) (relativeHomeomorph ((Opens.map q).monotone h))

theorem preimageRelativeOpenIso_def :
    preimageRelativeOpenIso q h =
      @TopCat.isoOfHomeo (TopCat.of _) (TopCat.of _)
        (relativeHomeomorph ((Opens.map q).monotone h)) :=
  (rfl)

/-- `preimageRelativeOpenIso` sends a point to the same point of `Y`. -/
@[simp]
theorem coe_preimageRelativeOpenIso_hom_apply
    (w : TopCat.of ((Opens.map (U.ofHomRestrictPreimage q)).obj (relativeOpen h))) :
    ((preimageRelativeOpenIso q h).hom w : Y) = (w.val : Y) :=
  congrArg Subtype.val (relativeHomeomorph_apply ((Opens.map q).monotone h) w)

/-- The inverse of `preimageRelativeOpenIso` sends a point to the same point of `Y`. -/
@[simp]
theorem coe_coe_preimageRelativeOpenIso_inv_apply (w : TopCat.of ((Opens.map q).obj U')) :
    (((preimageRelativeOpenIso q h).inv w).val : Y) = w :=
  congrArg (fun x ↦ (x.val : Y)) (relativeHomeomorph_symm_apply ((Opens.map q).monotone h) w)

/-- The square of inclusions into `Y`: `preimageRelativeOpenIso` followed by the inclusion of
`q⁻¹(U')` is the inclusion of the preimage of the open `U'` of `U` into `q⁻¹(U)`, followed by the
inclusion of `q⁻¹(U)`. -/
theorem preimageRelativeOpenIso_hom_comp_ofHom_subtypeVal :
    (preimageRelativeOpenIso q h).hom ≫
        TopCat.ofHom (ContinuousMap.subtypeVal ((Opens.map q).obj U' : Set Y)) =
      TopCat.ofHom (ContinuousMap.subtypeVal
          ((Opens.map (U.ofHomRestrictPreimage q)).obj (relativeOpen h) :
            Set ((Opens.map q).obj U))) ≫
        TopCat.ofHom (ContinuousMap.subtypeVal ((Opens.map q).obj U : Set Y)) := by
  ext w
  exact coe_preimageRelativeOpenIso_hom_apply q h w

/-- `preimageRelativeOpenIso` lies over Tau Ceti's `relativeOpenIso h`: the restriction of
`q⁻¹(U) → U` to the preimage of the open `U'` of `U`, followed by `relativeOpenIso h`, is
`preimageRelativeOpenIso` followed by the restriction `q⁻¹(U') → U'` of `q`. -/
theorem ofHomRestrictPreimage_comp_relativeOpenIso_hom :
    (relativeOpen h).ofHomRestrictPreimage (U.ofHomRestrictPreimage q) ≫
        (relativeOpenIso h).hom =
      (preimageRelativeOpenIso q h).hom ≫ U'.ofHomRestrictPreimage q := by
  ext w
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  exact (congrArg Subtype.val (relativeOpenIso_hom_apply h _)).trans
    (congrArg q (coe_preimageRelativeOpenIso_hom_apply q h w)).symm

/-- `preimageRelativeOpenIso` is equivariant for the actions that an action `ρ` of `G` by
homeomorphisms of `Y` restricts to: on the preimage of the open `U'` of `U`, the restriction of
the action on `q⁻¹(U)`, and on `q⁻¹(U')`, the restriction of `ρ`. When `q ∘ ρ g = q` for every
`g`, the invariance hypotheses hold by `TopCat.mapsTo_map_obj_of_apply_eq`. -/
theorem preimageRelativeOpenIso_hom_restrictAction {G : Type*} [Group G] (ρ : G →* (Y ≃ₜ Y))
    (hW : ∀ g, Set.MapsTo (ρ g) ((Opens.map q).obj U) ((Opens.map q).obj U))
    (hW'' : ∀ g, Set.MapsTo (TopCat.restrictAction ρ _ hW g)
      ((Opens.map (U.ofHomRestrictPreimage q)).obj (relativeOpen h))
      ((Opens.map (U.ofHomRestrictPreimage q)).obj (relativeOpen h)))
    (hW' : ∀ g, Set.MapsTo (ρ g) ((Opens.map q).obj U') ((Opens.map q).obj U')) (g : G)
    (w : TopCat.of ((Opens.map (U.ofHomRestrictPreimage q)).obj (relativeOpen h))) :
    (preimageRelativeOpenIso q h).hom (TopCat.restrictAction (TopCat.restrictAction ρ _ hW) _
        hW'' g w) =
      TopCat.restrictAction ρ _ hW' g ((preimageRelativeOpenIso q h).hom w) :=
  Subtype.ext <| (coe_preimageRelativeOpenIso_hom_apply q h _).trans <|
    ((congrArg Subtype.val (TopCat.restrictAction_apply_coe _ _ hW'' g w)).trans
      (TopCat.restrictAction_apply_coe ρ _ hW g w.val)).trans
    ((TopCat.restrictAction_apply_coe ρ _ hW' g _).trans
      (congrArg (ρ g) (coe_preimageRelativeOpenIso_hom_apply q h w))).symm

end TopologicalSpace.Opens

end
