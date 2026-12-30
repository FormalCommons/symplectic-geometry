/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import SymplecticGeometry.Topology.Sheaves.Compose.Basic
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Hom

/-!
# The twist commutes with the pullback, equivariantly

Let a group `G` act on spaces `X` and `Y` through `σ` and `ρ`, let `f : X ⟶ Y` satisfy
`f ∘ σ(g) = ρ(g) ∘ f`, let `F` be a sheaf of `k`-modules on `Y` with a `G`-equivariant structure
`e`, and let `τ` be a linear action of `G` on a `k`-module `L`. The sheaf `f^* Hom(L, F)` gets
two equivariant structures: the pullback of the twist of `e` by `τ`, and, through the
isomorphism `f^* Hom(L, F) ≅ Hom(L, f^* F)` of `TopCat.Sheaf.pullbackSheafComposeIso`, the twist
by `τ` of the pullback of `e`. This file shows that this isomorphism is equivariant for them,
whenever it is defined, such as for `L` finitely presented
(`ModuleCat.preservesFilteredColimits_ihom`).

The proof checks the equivariance on the images of sections under the unit of the adjunction
between pullback and pushforward, as
`EquivariantStructure.IsHom.pullbackCompIsoOfEq_inv_app_of_eq` does for the identification of
iterated pullbacks: there the comparison morphism is `Hom(L, -)` applied to the unit
(`TopCat.Sheaf.pullbackPushforwardUnit_app_comp_pullbackSheafComposeComparison_app_hom_app`),
and the actions of `g` on both sides are `Hom(L, -)` applied to the action on `F`, precomposed
with `τ(g)`.

## Main results

* `SymplecticGeometry.EquivariantStructure.IsHom.pullbackSheafComposeIso_hom_app_twist`: the
  isomorphism `f^* Hom(L, F) ⟶ Hom(L, f^* F)` is equivariant, from the pullback of the twist to
  the twist of the pullback.
* `SymplecticGeometry.EquivariantStructure.IsHom.pullbackSheafComposeIso_inv_app_twist`: so is
  its inverse, in the other direction.
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TopCat

universe u

namespace SymplecticGeometry

namespace EquivariantStructure

variable {G : Type*} [Group G] {X Y : TopCat.{u}} {σ : G →* (X ≃ₜ X)} {ρ : G →* (Y ≃ₜ Y)}
  {k : Type u} [CommRing k] {F : Y.Sheaf (ModuleCat.{u} k)} {L : Type u} [AddCommGroup L]
  [Module k L]

variable (e : EquivariantStructure ρ F) (τ : Representation k G L) {f : X ⟶ Y}
  (hf : ∀ g x, f (σ g x) = ρ g (f x))

/-- A morphism `ψ : f^* Hom(L, F) ⟶ Hom(L, f^* F)` that maps the image of a section under the unit
for `Hom(L, F)` to `Hom(L, -)` of its image under the unit for `F` intertwines the action of `g`
on `f^* Hom(L, F)` with the inverse of the isomorphism of `g` of the twist of the pullback. -/
private theorem comp_twist_pullbackAction_of_pullbackPushforwardUnit
    (ψ : (Sheaf.pullback _ f).obj ((sheafCompose _ (ihom (ModuleCat.of k L))).obj F) ⟶
      (sheafCompose _ (ihom (ModuleCat.of k L))).obj ((Sheaf.pullback _ f).obj F))
    (hψ : ∀ U, (Sheaf.pullbackPushforwardUnit f _).app (op U) ≫
        ψ.hom.app (op ((Opens.map f).obj U)) =
      (ihom (ModuleCat.of k L)).map ((Sheaf.pullbackPushforwardUnit f F).app (op U))) (g : G) :
    ψ ≫ ObjectProperty.homMk ((((e.pullback f hf).twist τ).iso g).inv ≫
        (Sheaf.pushforwardObjIso (actionHom σ g) _).inv) =
      (e.twist τ).pullbackAction f hf g ≫ (Sheaf.pushforward _ (actionHom σ g)).map ψ := by
  refine Sheaf.pullback_hom_ext' ?_
  refine NatTrans.ext (funext fun ⟨U⟩ ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, Presheaf.pushforward_map_app,
    Presheaf.pushforward_map_app, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, NatTrans.comp_app,
    ← cancel_mono (Sheaf.pushforwardObjObjIso (actionHom σ g) _ ((Opens.map f).obj U)).hom]
  simp only [Category.assoc]
  rw [Sheaf.pushforward_map_hom_app_comp_pushforwardObjObjIso_hom,
    pullbackPushforwardUnit_app_comp_pullbackAction_app_assoc,
    Sheaf.homMk_comp_pushforwardObjIso_inv_hom_app_comp_pushforwardObjObjIso_hom,
    reassoc_of% (hψ U), twist_iso, twistIso_inv_app,
    ψ.hom.naturality]
  simp only [Functor.op_obj, Opposite.unop_op]
  rw [reassoc_of% (hψ ((Opens.map (actionHom ρ g)).obj U)), twist_iso, twistIso_inv_app,
    Category.assoc]
  -- the source of the unit and the object at which `pre` is taken agree only by unfolding the
  -- pushforward, so the naturality of `pre` is used as a term
  refine ((MonoidalClosed.pre (ModuleCat.ofHom (τ g))).naturality_assoc _ _).trans
    (congrArg (_ ≫ ·) ?_)
  rw [← Functor.map_comp, pullbackPushforwardUnit_app_comp_pullback_iso_inv_app, Functor.map_comp,
    Functor.map_comp]
  simp only [sheafCompose_obj_obj, Functor.comp_map]

variable [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ (ihom (ModuleCat.of k L))]
  [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ (ihom (ModuleCat.of k L))]

/-- **The twist commutes with the pullback, equivariantly.** For `f : X ⟶ Y` with
`f ∘ σ(g) = ρ(g) ∘ f`, the isomorphism `f^* Hom(L, F) ⟶ Hom(L, f^* F)` of
`TopCat.Sheaf.pullbackSheafComposeIso` is equivariant, from the pullback along `f` of the twist
of `e` by `τ` to the twist by `τ` of the pullback of `e`. -/
theorem IsHom.pullbackSheafComposeIso_hom_app_twist :
    IsHom ((e.twist τ).pullback f hf) ((e.pullback f hf).twist τ)
      ((Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k L)) f).hom.app F) :=
  .of_pullbackAction_comp hf _ <|
    comp_twist_pullbackAction_of_pullbackPushforwardUnit e τ hf _ fun U ↦ by
      rw [Sheaf.pullbackSheafComposeIso_hom]
      -- the target of the comparison is `(pullback ⋙ sheafCompose).obj F`, which is `ψ`'s up to
      -- unfolding `Functor.comp_obj`
      exact
        Sheaf.pullbackPushforwardUnit_app_comp_pullbackSheafComposeComparison_app_hom_app _ f F U

/-- The isomorphism `Hom(L, f^* F) ⟶ f^* Hom(L, F)` of `TopCat.Sheaf.pullbackSheafComposeIso` is
equivariant, from the twist by `τ` of the pullback of `e` to the pullback of the twist. -/
theorem IsHom.pullbackSheafComposeIso_inv_app_twist :
    IsHom ((e.pullback f hf).twist τ) ((e.twist τ).pullback f hf)
      ((Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k L)) f).inv.app F) :=
  IsHom.inv (φ := (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k L)) f).app F)
    (IsHom.pullbackSheafComposeIso_hom_app_twist e τ hf)

end EquivariantStructure

end SymplecticGeometry

end
