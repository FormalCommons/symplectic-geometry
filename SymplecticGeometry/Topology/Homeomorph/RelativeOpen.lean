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
  It is Tau Ceti's `TopologicalSpace.Opens.relativeOpenIso` for `W' ≤ W`, since `W''` is by
  definition `TopologicalSpace.Opens.relativeOpen` of `W' ≤ W`
  (`TopologicalSpace.Opens.map_ofHomRestrictPreimage_obj_relativeOpen`).

## Main results

* `TopologicalSpace.Opens.relativeOpenIso_hom_comp_ofHom_subtypeVal` and
  `TopologicalSpace.Opens.relativeOpenIso_hom_restrictAction`: for opens `V ≤ W` of `Y`, Tau
  Ceti's `relativeOpenIso` commutes with the inclusions into `Y`, and is equivariant for the
  restricted actions `TopCat.restrictAction` of an action by homeomorphisms of `Y` under which
  `V` and `W` are invariant (the relative open is then invariant too,
  `TopologicalSpace.Opens.mapsTo_relativeOpen_restrictAction`).
* `TopologicalSpace.Opens.coe_preimageRelativeOpenIso_hom_apply` and
  `TopologicalSpace.Opens.coe_coe_preimageRelativeOpenIso_inv_apply`: the isomorphism and its
  inverse keep each point of `Y`.
* `TopologicalSpace.Opens.preimageRelativeOpenIso_hom_comp_ofHom_subtypeVal`: the square of
  inclusions into `Y`, followed by the isomorphism on one side.
* `TopologicalSpace.Opens.ofHomRestrictPreimage_comp_relativeOpenIso_hom`: the isomorphism lies
  over Tau Ceti's `TopologicalSpace.Opens.relativeOpenIso h`. In the form
  `preimageRelativeOpenIso_hom_comp_ofHomRestrictPreimage_comp_relativeOpenIso_inv`: the
  isomorphism, followed by the restriction `q⁻¹(U') → U'` of `q` and the inverse of
  `relativeOpenIso h`, is the restriction of `q⁻¹(U) → U` to the preimage of the relative open.
* `TopologicalSpace.Opens.preimageRelativeOpenIso_hom_restrictAction`: for an action of a group
  by homeomorphisms of `Y` under which `W` and `W'` are invariant, the isomorphism is
  equivariant for the restricted actions.
* `TopologicalSpace.Opens.relativeOpenIso_hom_comp_ofHomVal`,
  `TopologicalSpace.Opens.preimageRelativeOpenIso_hom_comp_ofHomVal`,
  `TopologicalSpace.Opens.mapsTo_relativeOpen_opensRestrictAction`,
  `TopologicalSpace.Opens.relativeOpenIso_hom_opensRestrictAction` and
  `TopologicalSpace.Opens.preimageRelativeOpenIso_hom_opensRestrictAction`: the same facts for
  the open-set forms, with the inclusions written as `TopologicalSpace.Opens.ofHomVal` and the
  actions restricted by `TopologicalSpace.Opens.restrictAction`, which act on `TopCat.of V` for an
  open `V` rather than on `TopCat.of ↥(V : Set Y)`.
-/

public section

open CategoryTheory

universe u

namespace TopologicalSpace.Opens

section relativeOpenIso

variable {Y : TopCat.{u}} {V W : Opens Y} (h : V ≤ W)

/-- The square of inclusions into `Y` for Tau Ceti's `relativeOpenIso h`: the isomorphism
followed by the inclusion of `V` is the inclusion of the relative open into `W`, followed by the
inclusion of `W`. -/
@[reassoc]
theorem relativeOpenIso_hom_comp_ofHom_subtypeVal :
    (relativeOpenIso h).hom ≫ TopCat.ofHom (ContinuousMap.subtypeVal (V : Set Y)) =
      TopCat.ofHom (ContinuousMap.subtypeVal (relativeOpen h : Set W)) ≫
        TopCat.ofHom (ContinuousMap.subtypeVal (W : Set Y)) := by
  ext w
  exact congrArg Subtype.val (relativeOpenIso_hom_apply h w)

/-- For an action `ρ` of `G` by homeomorphisms of `Y` under which `V` and `W` are invariant,
the relative open of `V ≤ W` is invariant under the restriction of `ρ` to `W`. -/
theorem mapsTo_relativeOpen_restrictAction {G : Type*} [Group G] (ρ : G →* (Y ≃ₜ Y))
    (hW : ∀ g, Set.MapsTo (ρ g) W W) (hV : ∀ g, Set.MapsTo (ρ g) V V) (g : G) :
    Set.MapsTo (TopCat.restrictAction ρ _ hW g) (relativeOpen h) (relativeOpen h) :=
  fun w hw ↦ (congrArg (· ∈ V) (TopCat.restrictAction_apply_coe ρ _ hW g w)).mpr (hV g hw)

/-- Tau Ceti's `relativeOpenIso h` is equivariant for the actions that an action `ρ` of `G` by
homeomorphisms of `Y`, under which `V` and `W` are invariant, restricts to: on the relative open,
the restriction of the action on `W`, and on `V`, the restriction of `ρ`. -/
theorem relativeOpenIso_hom_restrictAction {G : Type*} [Group G] (ρ : G →* (Y ≃ₜ Y))
    (hW : ∀ g, Set.MapsTo (ρ g) W W) (hV : ∀ g, Set.MapsTo (ρ g) V V) (g : G)
    (w : TopCat.of (relativeOpen h)) :
    (relativeOpenIso h).hom (TopCat.restrictAction (TopCat.restrictAction ρ _ hW) _
        (mapsTo_relativeOpen_restrictAction h ρ hW hV) g w) =
      TopCat.restrictAction ρ _ hV g ((relativeOpenIso h).hom w) :=
  TopCat.restrictAction_comp_apply_of_comm (π := MonoidHom.id G)
    (TopCat.ofHom_subtypeVal_restrictAction ρ _ hW) _ hV
    (relativeOpenIso_hom_comp_ofHom_subtypeVal h).symm g w

/-- The square of inclusions into `Y` for Tau Ceti's `relativeOpenIso h`, written with
`Opens.ofHomVal`: the isomorphism followed by `V.ofHomVal` is `(relativeOpen h).ofHomVal`
followed by `W.ofHomVal`. -/
@[reassoc]
theorem relativeOpenIso_hom_comp_ofHomVal :
    (relativeOpenIso h).hom ≫ V.ofHomVal =
      (relativeOpen h).ofHomVal (X := TopCat.of W) ≫ W.ofHomVal := by
  ext w
  exact congrArg Subtype.val (relativeOpenIso_hom_apply h w)

/-- For an action `ρ` of `G` by homeomorphisms of `Y` under which `V` and `W` are invariant,
the relative open of `V ≤ W` is invariant under the restriction `W.restrictAction ρ hW` of `ρ` to
the open `W`. -/
theorem mapsTo_relativeOpen_opensRestrictAction {G : Type*} [Group G] (ρ : G →* (Y ≃ₜ Y))
    (hW : ∀ g, Set.MapsTo (ρ g) W W) (hV : ∀ g, Set.MapsTo (ρ g) V V) (g : G) :
    Set.MapsTo (W.restrictAction ρ hW g) (relativeOpen h) (relativeOpen h) :=
  fun w hw ↦ (congrArg (· ∈ V) (restrictAction_apply_coe ρ W hW g w)).mpr (hV g hw)

/-- Tau Ceti's `relativeOpenIso h` is equivariant for the open-set restrictions
`Opens.restrictAction` of an action `ρ` of `G` by homeomorphisms of `Y` under which `V` and `W`
are invariant: on the relative open, the restriction of the action `W.restrictAction ρ hW` on
`W`, and on `V`, the restriction `V.restrictAction ρ hV` of `ρ`. -/
theorem relativeOpenIso_hom_opensRestrictAction {G : Type*} [Group G] (ρ : G →* (Y ≃ₜ Y))
    (hW : ∀ g, Set.MapsTo (ρ g) W W) (hV : ∀ g, Set.MapsTo (ρ g) V V) (g : G)
    (w : TopCat.of (relativeOpen h)) :
    (relativeOpenIso h).hom ((relativeOpen h).restrictAction (Y := TopCat.of W)
        (W.restrictAction ρ hW) (mapsTo_relativeOpen_opensRestrictAction h ρ hW hV) g w) =
      V.restrictAction ρ hV g ((relativeOpenIso h).hom w) :=
  Subtype.ext <| (congrArg Subtype.val (relativeOpenIso_hom_apply h _)).trans <|
    (congrArg Subtype.val (restrictAction_apply_coe (W.restrictAction ρ hW) (relativeOpen h)
      (mapsTo_relativeOpen_opensRestrictAction h ρ hW hV) g w)).trans <|
    (restrictAction_apply_coe ρ W hW g w.val).trans <|
    (congrArg (ρ g) (congrArg Subtype.val (relativeOpenIso_hom_apply h w)).symm).trans
      (restrictAction_apply_coe ρ V hV g _).symm

end relativeOpenIso

variable {X Y : TopCat.{u}} (q : Y ⟶ X) {U U' : Opens X} (h : U' ≤ U)

/-- The preimage under the restriction `q⁻¹(U) → U` of `q` of the open `U'` of `U` is the open
of `q⁻¹(U)` made of the points that lie over `U'`, Tau Ceti's `relativeOpen` of
`q⁻¹(U') ≤ q⁻¹(U)`. -/
theorem map_ofHomRestrictPreimage_obj_relativeOpen :
    (Opens.map (U.ofHomRestrictPreimage q)).obj (relativeOpen h) =
      relativeOpen ((Opens.map q).monotone h) :=
  (rfl)

/-- The isomorphism of `TopCat` from the preimage under the restriction `q⁻¹(U) → U` of `q` of
the open `U'` of `U` to the preimage `q⁻¹(U')`: Tau Ceti's `relativeOpenIso` of
`q⁻¹(U') ≤ q⁻¹(U)` (`preimageRelativeOpenIso_def`). It keeps each point of `Y`
(`coe_preimageRelativeOpenIso_hom_apply`). -/
def preimageRelativeOpenIso :
    TopCat.of ((Opens.map (U.ofHomRestrictPreimage q)).obj (relativeOpen h)) ≅
      TopCat.of ((Opens.map q).obj U') :=
  -- The source is `relativeOpen` of `q⁻¹(U') ≤ q⁻¹(U)` by definition
  -- (`map_ofHomRestrictPreimage_obj_relativeOpen`).
  relativeOpenIso ((Opens.map q).monotone h)

theorem preimageRelativeOpenIso_def :
    preimageRelativeOpenIso q h = relativeOpenIso ((Opens.map q).monotone h) :=
  (rfl)

/-- `preimageRelativeOpenIso` sends a point to the same point of `Y`. -/
-- The point and the map are typed without `TopCat.of`, with the category of `Functor.obj`
-- given as `Opens ↥U`: `simp` reduces `(TopCat.of _).carrier` in goals but not in the keys of
-- a lemma, so it finds the lemma only in this form.
@[simp]
theorem coe_preimageRelativeOpenIso_hom_apply
    (w : @Functor.obj (Opens U) _ (Opens ((Opens.map q).obj U)) _
      (Opens.map (U.ofHomRestrictPreimage q)) (relativeOpen h)) :
    (DFunLike.coe (F := C(@Functor.obj (Opens U) _ (Opens ((Opens.map q).obj U)) _
        (Opens.map (U.ofHomRestrictPreimage q)) (relativeOpen h), (Opens.map q).obj U'))
      (ConcreteCategory.hom (preimageRelativeOpenIso q h).hom) w : Y) = (w.val : Y) := by
  rw [preimageRelativeOpenIso_def]
  exact congrArg Subtype.val (relativeOpenIso_hom_apply ((Opens.map q).monotone h) w)

/-- The inverse of `preimageRelativeOpenIso` sends a point to the same point of `Y`. -/
-- The point and the map are typed without `TopCat.of`, for the reason given at
-- `coe_preimageRelativeOpenIso_hom_apply`.
@[simp]
theorem coe_coe_preimageRelativeOpenIso_inv_apply (w : (Opens.map q).obj U') :
    ((DFunLike.coe (F := C((Opens.map q).obj U', @Functor.obj (Opens U) _
        (Opens ((Opens.map q).obj U)) _ (Opens.map (U.ofHomRestrictPreimage q)) (relativeOpen h)))
      (ConcreteCategory.hom (preimageRelativeOpenIso q h).inv) w).val : Y) = w := by
  rw [preimageRelativeOpenIso_def]
  exact congrArg (fun x ↦ (x.val : Y)) (relativeOpenIso_inv_apply ((Opens.map q).monotone h) w)

/-- The square of inclusions into `Y`: `preimageRelativeOpenIso` followed by the inclusion of
`q⁻¹(U')` is the inclusion of the preimage of the open `U'` of `U` into `q⁻¹(U)`, followed by the
inclusion of `q⁻¹(U)`. -/
@[reassoc]
theorem preimageRelativeOpenIso_hom_comp_ofHom_subtypeVal :
    (preimageRelativeOpenIso q h).hom ≫
        TopCat.ofHom (ContinuousMap.subtypeVal ((Opens.map q).obj U' : Set Y)) =
      TopCat.ofHom (ContinuousMap.subtypeVal
          ((Opens.map (U.ofHomRestrictPreimage q)).obj (relativeOpen h) :
            Set ((Opens.map q).obj U))) ≫
        TopCat.ofHom (ContinuousMap.subtypeVal ((Opens.map q).obj U : Set Y)) := by
  rw [preimageRelativeOpenIso_def]
  exact relativeOpenIso_hom_comp_ofHom_subtypeVal ((Opens.map q).monotone h)

/-- `preimageRelativeOpenIso` lies over Tau Ceti's `relativeOpenIso h`: the restriction of
`q⁻¹(U) → U` to the preimage of the open `U'` of `U`, followed by `relativeOpenIso h`, is
`preimageRelativeOpenIso` followed by the restriction `q⁻¹(U') → U'` of `q`. -/
@[reassoc]
theorem ofHomRestrictPreimage_comp_relativeOpenIso_hom :
    (relativeOpen h).ofHomRestrictPreimage (U.ofHomRestrictPreimage q) ≫
        (relativeOpenIso h).hom =
      (preimageRelativeOpenIso q h).hom ≫ U'.ofHomRestrictPreimage q := by
  ext w
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  exact (congrArg Subtype.val (relativeOpenIso_hom_apply h _)).trans
    (congrArg q (coe_preimageRelativeOpenIso_hom_apply q h w)).symm

/-- The restriction of `q⁻¹(U) → U` to the preimage of the open `U'` of `U` is
`preimageRelativeOpenIso` followed by the restriction `q⁻¹(U') → U'` of `q` and the inverse of
Tau Ceti's `relativeOpenIso h`. -/
theorem preimageRelativeOpenIso_hom_comp_ofHomRestrictPreimage_comp_relativeOpenIso_inv :
    (preimageRelativeOpenIso q h).hom ≫ U'.ofHomRestrictPreimage q ≫ (relativeOpenIso h).inv =
      (relativeOpen h).ofHomRestrictPreimage (U.ofHomRestrictPreimage q) := by
  rw [← Category.assoc, ← ofHomRestrictPreimage_comp_relativeOpenIso_hom, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- `preimageRelativeOpenIso` is equivariant for the actions that an action `ρ` of `G` by
homeomorphisms of `Y`, under which `q⁻¹(U)` and `q⁻¹(U')` are invariant, restricts to: on the
preimage of the open `U'` of `U`, the restriction of the action on `q⁻¹(U)`, and on `q⁻¹(U')`,
the restriction of `ρ`. When `q ∘ ρ g = q` for every `g`, the invariance hypotheses hold by
`TopCat.mapsTo_map_obj_of_apply_eq`. -/
theorem preimageRelativeOpenIso_hom_restrictAction {G : Type*} [Group G] (ρ : G →* (Y ≃ₜ Y))
    (hW : ∀ g, Set.MapsTo (ρ g) ((Opens.map q).obj U) ((Opens.map q).obj U))
    (hW' : ∀ g, Set.MapsTo (ρ g) ((Opens.map q).obj U') ((Opens.map q).obj U')) (g : G)
    (w : TopCat.of ((Opens.map (U.ofHomRestrictPreimage q)).obj (relativeOpen h))) :
    (preimageRelativeOpenIso q h).hom (TopCat.restrictAction (TopCat.restrictAction ρ _ hW) _
        (mapsTo_relativeOpen_restrictAction ((Opens.map q).monotone h) ρ hW hW') g w) =
      TopCat.restrictAction ρ _ hW' g ((preimageRelativeOpenIso q h).hom w) := by
  rw [preimageRelativeOpenIso_def]
  exact relativeOpenIso_hom_restrictAction ((Opens.map q).monotone h) ρ hW hW' g w

/-- The square of inclusions into `Y`, written with `Opens.ofHomVal`: `preimageRelativeOpenIso`
followed by the inclusion of `q⁻¹(U')` is the inclusion of the preimage of the open `U'` of `U`
into `q⁻¹(U)`, followed by the inclusion of `q⁻¹(U)`. -/
@[reassoc]
theorem preimageRelativeOpenIso_hom_comp_ofHomVal :
    (preimageRelativeOpenIso q h).hom ≫ ((Opens.map q).obj U').ofHomVal =
      ((Opens.map (U.ofHomRestrictPreimage q)).obj (relativeOpen h)).ofHomVal
          (X := TopCat.of ((Opens.map q).obj U)) ≫
        ((Opens.map q).obj U).ofHomVal := by
  rw [preimageRelativeOpenIso_def]
  exact relativeOpenIso_hom_comp_ofHomVal ((Opens.map q).monotone h)

/-- `preimageRelativeOpenIso` is equivariant for the open-set restrictions `Opens.restrictAction`
of an action `ρ` of `G` by homeomorphisms of `Y` under which `q⁻¹(U)` and `q⁻¹(U')` are
invariant: on the preimage of the open `U'` of `U`, the restriction of the action on `q⁻¹(U)`,
and on `q⁻¹(U')`, the restriction of `ρ`. When `q ∘ ρ g = q` for every `g`, the invariance
hypotheses hold by `TopCat.mapsTo_map_obj_of_apply_eq`. -/
theorem preimageRelativeOpenIso_hom_opensRestrictAction {G : Type*} [Group G]
    (ρ : G →* (Y ≃ₜ Y))
    (hW : ∀ g, Set.MapsTo (ρ g) ((Opens.map q).obj U) ((Opens.map q).obj U))
    (hW' : ∀ g, Set.MapsTo (ρ g) ((Opens.map q).obj U') ((Opens.map q).obj U')) (g : G)
    (w : TopCat.of ((Opens.map (U.ofHomRestrictPreimage q)).obj (relativeOpen h))) :
    (preimageRelativeOpenIso q h).hom
        (((Opens.map (U.ofHomRestrictPreimage q)).obj (relativeOpen h)).restrictAction
          (Y := TopCat.of ((Opens.map q).obj U)) (((Opens.map q).obj U).restrictAction ρ hW)
          (mapsTo_relativeOpen_opensRestrictAction ((Opens.map q).monotone h) ρ hW hW') g w) =
      ((Opens.map q).obj U').restrictAction ρ hW' g ((preimageRelativeOpenIso q h).hom w) := by
  rw [preimageRelativeOpenIso_def]
  exact relativeOpenIso_hom_opensRestrictAction ((Opens.map q).monotone h) ρ hW hW' g w

end TopologicalSpace.Opens

end
