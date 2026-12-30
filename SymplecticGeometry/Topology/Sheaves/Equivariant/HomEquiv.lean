/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Equivariant.Pushforward

/-!
# Equivariant morphisms through the pullback adjunction

Let a group `G` act on spaces `X` and `Y` through `σ` and `ρ`, and let `f : X ⟶ Y` be an
equivariant map. For `G`-equivariant sheaves `(F, e)` on `Y` and `(F', e')` on `X`, a morphism
`ψ : F ⟶ f_* F'` that is equivariant from `e` to the pushforward structure
`EquivariantStructure.pushforward` of `e'` has an equivariant adjoint transpose `f^* F ⟶ F'`,
from the pulled-back structure `EquivariantStructure.pullback` of `e` to `e'`.

## Main results

* `SymplecticGeometry.EquivariantStructure.IsHom.homEquiv_symm`: the adjoint transpose under
  `TopCat.Sheaf.pullbackPushforwardAdjunction` of an equivariant morphism into a pushforward is
  equivariant.

## Implementation notes

The proof checks the criterion `EquivariantStructure.IsHom.of_pullbackPushforwardUnit_app` on the
images of sections under the unit of the adjunction, where the transpose of `ψ` gives back `ψ`
(`TopCat.Sheaf.pullbackPushforwardUnit_app_comp_homEquiv_symm_app`), as in the proof of
`EquivariantStructure.IsHom.pullbackPushforwardBaseChange_app`.

## References

* [The Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
-/

public section

open CategoryTheory TopologicalSpace Opposite TopCat

universe u

namespace SymplecticGeometry

namespace EquivariantStructure

variable {G : Type*} [Group G] {A : Type*} [Category.{u} A] {FA : A → A → Type*}
  {CA : A → Type u} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA]
  [Limits.HasColimits A] [Limits.HasLimits A] [Limits.PreservesLimits (CategoryTheory.forget A)]
  [Limits.PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  {X Y : TopCat.{u}} {σ : G →* (X ≃ₜ X)} {ρ : G →* (Y ≃ₜ Y)} {F : Y.Sheaf A}
  {e : EquivariantStructure ρ F} {F' : X.Sheaf A} {e' : EquivariantStructure σ F'} {f : X ⟶ Y}

/-- **Equivariance through the pullback adjunction.** For an equivariant map `f : X ⟶ Y`, a
morphism `ψ : F ⟶ f_* F'` that is equivariant from `e` to the pushforward structure of `e'` has
as adjoint transpose `f^* F ⟶ F'` (`TopCat.Sheaf.pullbackPushforwardAdjunction`) a morphism that
is equivariant from the pullback of `e` along `f` to `e'`. -/
theorem IsHom.homEquiv_symm (hf : ∀ g x, f (σ g x) = ρ g (f x))
    {ψ : F ⟶ (Sheaf.pushforward A f).obj F'} (hψ : IsHom e (e'.pushforward f hf) ψ) :
    IsHom (e.pullback f hf) e'
      (((Sheaf.pullbackPushforwardAdjunction A f).homEquiv F F').symm ψ) := by
  refine IsHom.of_pullbackPushforwardUnit_app _ _ _ fun g U ↦ ?_
  have h := hψ.comm_inv_app g U
  rw [pushforward_iso_inv_app, Sheaf.pushforwardObjObjIso_hom_eq_eqToHom,
    Sheaf.pushforwardObjObjIso_inv_eq_eqToHom, Sheaf.eqToHom_pushforward_obj_obj_obj_comp,
    Sheaf.comp_eqToHom_pushforward_obj_obj_obj_symm] at h
  rw [Sheaf.pullbackPushforwardUnit_app_comp_homEquiv_symm_app_assoc,
    Sheaf.pullbackPushforwardUnit_app_comp_homEquiv_symm_app_assoc]
  -- the composites meet at objects that agree only after unfolding the pushforward along `f`,
  -- where `rw` does not see them
  exact ((Iso.comp_inv_eq
    (F'.obj.mapIso (eqToIso (congrArg op (map_map_actionHom_obj f hf g U))))).1
      ((Category.assoc _ _ _).trans h)).trans (Category.assoc _ _ _)

end EquivariantStructure

end SymplecticGeometry

end
