/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Equivariant.Pushforward
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Twist.Basic

/-!
# The twist commutes with the pushforward, equivariantly

Let a group `G` act on spaces `Y₁` and `Y` through `σ` and `ρ`, let `j : Y₁ ⟶ Y` satisfy
`j ∘ σ(g) = ρ(g) ∘ j`, let `F` be a sheaf of `k`-modules on `Y₁` with a `G`-equivariant structure
`e`, and let `τ` be a linear action of `G` on a `k`-module `L`. The sheaves `j_* Hom(L, F)` and
`Hom(L, j_* F)` have the same sections, `Hom(L, F(j⁻¹ V))` over `V`, and the identity between
them is the isomorphism `CategoryTheory.Functor.sheafPushforwardContinuousCompSheafComposeIso`
of the functor `Opens.map j`. The first sheaf carries the pushforward of the twist of `e` by `τ`,
the second the twist by `τ` of the pushforward of `e`; this file shows that the isomorphism is
equivariant for them, in both directions.

This is the counterpart for the pushforward of
`SymplecticGeometry/Topology/Sheaves/Equivariant/Twist/Pullback.lean`. Unlike there, no
adjunction is needed: on sections over `V`, read through `TopCat.Sheaf.pushforwardObjObjIso`, the
actions of `g` on both sides are `Hom(L, -)` applied to the restriction along
`j⁻¹ (ρ(g)⁻¹ V) = σ(g)⁻¹ (j⁻¹ V)` followed by the action of `g` of `e` over `j⁻¹ V`, precomposed
with `τ(g⁻¹)`.

## Main results

* `EquivariantStructure.IsHom.sheafPushforwardContinuousCompSheafComposeIso_inv_app_twist`: the
  isomorphism `j_* Hom(L, F) ⟶ Hom(L, j_* F)` is equivariant, from the pushforward of the twist
  to the twist of the pushforward.
* `EquivariantStructure.IsHom.sheafPushforwardContinuousCompSheafComposeIso_hom_app_twist`: so is
  its inverse, in the other direction.
-/

public section

open CategoryTheory TopologicalSpace Opposite TopCat

universe u

namespace SymplecticGeometry

namespace EquivariantStructure

variable {G : Type*} [Group G] {Y₁ Y : TopCat.{u}} {σ : G →* (Y₁ ≃ₜ Y₁)} {ρ : G →* (Y ≃ₜ Y)}
  {k : Type u} [CommRing k] {F : Y₁.Sheaf (ModuleCat.{u} k)} {L : Type u} [AddCommGroup L]
  [Module k L]

variable (e : EquivariantStructure σ F) (τ : Representation k G L) {j : Y₁ ⟶ Y}
  (hj : ∀ g y, j (σ g y) = ρ g (j y))

/-- **The twist commutes with the pushforward, equivariantly.** For `j : Y₁ ⟶ Y` with
`j ∘ σ(g) = ρ(g) ∘ j`, the isomorphism `j_* Hom(L, F) ⟶ Hom(L, j_* F)`, the inverse of
`CategoryTheory.Functor.sheafPushforwardContinuousCompSheafComposeIso` for `Opens.map j`, is
equivariant, from the pushforward along `j` of the twist of `e` by `τ` to the twist by `τ` of the
pushforward of `e`. -/
theorem IsHom.sheafPushforwardContinuousCompSheafComposeIso_inv_app_twist :
    IsHom ((e.twist τ).pushforward j hj) ((e.pushforward j hj).twist τ)
      (((Opens.map j).sheafPushforwardContinuousCompSheafComposeIso (ihom (ModuleCat.of k L))
        _ _).inv.app F) where
  comm g := by
    refine NatTrans.ext (funext fun ⟨V⟩ ↦ ?_)
    rw [NatTrans.comp_app, NatTrans.comp_app, Presheaf.pushforward_map_app', twist_iso,
      twistIso_hom_app, pushforward_iso_hom_app, pushforward_iso_hom_app, twist_iso,
      twistIso_hom_app]
    -- the comparison and the identifications `pushforwardObjObjIso` are identities on sections
    simp [Sheaf.pushforwardObjObjIso_hom_def, Sheaf.pushforwardObjObjIso_inv_def]

/-- The isomorphism `Hom(L, j_* F) ⟶ j_* Hom(L, F)` of
`CategoryTheory.Functor.sheafPushforwardContinuousCompSheafComposeIso` for `Opens.map j` is
equivariant, from the twist by `τ` of the pushforward of `e` to the pushforward of the twist. -/
theorem IsHom.sheafPushforwardContinuousCompSheafComposeIso_hom_app_twist :
    IsHom ((e.pushforward j hj).twist τ) ((e.twist τ).pushforward j hj)
      (((Opens.map j).sheafPushforwardContinuousCompSheafComposeIso (ihom (ModuleCat.of k L))
        _ _).hom.app F) :=
  IsHom.inv (φ := (((Opens.map j).sheafPushforwardContinuousCompSheafComposeIso
      (ihom (ModuleCat.of k L)) _ _).app F).symm)
    (IsHom.sheafPushforwardContinuousCompSheafComposeIso_inv_app_twist e τ hj)

end EquivariantStructure

end SymplecticGeometry

end
