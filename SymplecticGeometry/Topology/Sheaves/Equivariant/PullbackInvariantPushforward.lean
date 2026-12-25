/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Equivariant.Descent
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Hom

/-!
# The pullback of the sheaf of invariant sections

Let a group `K` act on a space `Y` by homeomorphisms, through `ρ : K →* (Y ≃ₜ Y)`, let
`p : Y → Y'` be a continuous map with `p ∘ ρ g = p` for all `g`, and let `F` be a `K`-equivariant
sheaf of modules on `Y`. The inclusion of the sheaf of `K`-invariant sections of `p_* F`
(`EquivariantStructure.invariantPushforward`) into `p_* F` corresponds, under the adjunction
between pullback and pushforward, to a morphism `p^* (p_* F)^K ⟶ F`. This file defines it and
describes it on germs: the germ at `p y` of an invariant section `t` over `V`, a section of `F`
over `p⁻¹ V`, goes to the germ of `t` at `y`. It is equivariant, for the structure on the pullback
that comes from the trivial action of `K` on `Y'`
(`EquivariantStructure.pullbackTrivial`).

This is the counterpart, on the side of the counit, of
`EquivariantStructure.toInvariantPushforwardPullback`, which treats the unit.

## Main definitions and results

* `SymplecticGeometry.EquivariantStructure.fromPullbackInvariantPushforward`: the morphism
  `p^* (p_* F)^K ⟶ F` adjoint to `invariantPushforwardι`.
* `unit_app_comp_pushforward_map_fromPullbackInvariantPushforward`: the unit followed by its
  pushforward is `invariantPushforwardι`.
* `stalkFunctor_map_fromPullbackInvariantPushforward_stalkPullbackIso_hom_germ`: its description
  on germs.
* `SymplecticGeometry.EquivariantStructure.isHom_fromPullbackInvariantPushforward`: it is an
  equivariant morphism (`EquivariantStructure.IsHom`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], Appendix A
-/

public section

open CategoryTheory TopologicalSpace Opposite TopCat

universe u

namespace SymplecticGeometry

namespace EquivariantStructure

section Monoid

variable {K : Type*} [Monoid K] {Y Y' : TopCat.{u}} {ρ : K →* (Y ≃ₜ Y)} {k : Type u} [Ring k]
  {F : Y.Sheaf (ModuleCat.{u} k)} (e : EquivariantStructure ρ F) (p : Y ⟶ Y')
  (hp : ∀ g y, p (ρ g y) = p y)

/-- The morphism `p^* (p_* F)^K ⟶ F` from the pullback of the sheaf of `K`-invariant sections of
`p_* F` that corresponds, under the adjunction between pullback and pushforward, to the inclusion
`invariantPushforwardι` of the invariant sections into `p_* F`. -/
noncomputable def fromPullbackInvariantPushforward :
    (Sheaf.pullback _ p).obj (e.invariantPushforward p hp) ⟶ F :=
  ((Sheaf.pullbackPushforwardAdjunction _ p).homEquiv _ _).symm (e.invariantPushforwardι p hp)

theorem fromPullbackInvariantPushforward_def :
    e.fromPullbackInvariantPushforward p hp =
      ((Sheaf.pullbackPushforwardAdjunction _ p).homEquiv _ _).symm
        (e.invariantPushforwardι p hp) := (rfl)

/-- The unit of the sheaf of invariant sections, followed by the pushforward of
`fromPullbackInvariantPushforward`, is the inclusion `invariantPushforwardι` of the invariant
sections into `p_* F`. -/
@[reassoc (attr := simp)]
theorem unit_app_comp_pushforward_map_fromPullbackInvariantPushforward :
    (Sheaf.pullbackPushforwardAdjunction _ p).unit.app (e.invariantPushforward p hp) ≫
        (Sheaf.pushforward _ p).map (e.fromPullbackInvariantPushforward p hp) =
      e.invariantPushforwardι p hp := by
  have h := ((Sheaf.pullbackPushforwardAdjunction _ p).homEquiv _ F).apply_symm_apply
    (e.invariantPushforwardι p hp)
  rw [Adjunction.homEquiv_unit] at h
  exact h

/-- On sections: the image under the unit of an invariant section `t` over `V`, mapped by
`fromPullbackInvariantPushforward`, is `t`, read through `invariantPushforwardObjEquiv` as a
section of `F` over `p⁻¹ V`. -/
theorem fromPullbackInvariantPushforward_hom_app_pullbackPushforwardUnit_app_apply (V : Opens Y')
    (t : (e.invariantPushforward p hp).obj.obj (op V)) :
    (e.fromPullbackInvariantPushforward p hp).hom.app (op ((Opens.map p).obj V))
        ((Sheaf.pullbackPushforwardUnit p (e.invariantPushforward p hp)).app (op V) t) =
      (e.invariantPushforwardObjEquiv p hp V t : F.obj.obj (op ((Opens.map p).obj V))) := by
  rw [fromPullbackInvariantPushforward_def,
    Sheaf.pullbackPushforwardUnit_app_comp_homEquiv_symm_app_apply,
    coe_invariantPushforwardObjEquiv_apply, Sheaf.pushforwardObjObjIso_hom_def]
  exact (ConcreteCategory.id_apply _).symm

/-- On germs: through `TopCat.Sheaf.stalkPullbackIso`, the map of
`fromPullbackInvariantPushforward` on the stalks at `y` sends the germ at `p y` of an invariant
section `t` over `V` to the germ at `y` of `t`, read through `invariantPushforwardObjEquiv` as a
section of `F` over `p⁻¹ V`. -/
theorem stalkFunctor_map_fromPullbackInvariantPushforward_stalkPullbackIso_hom_germ
    (V : Opens Y') (y : Y) (hy : p y ∈ V) (t : (e.invariantPushforward p hp).obj.obj (op V)) :
    (Presheaf.stalkFunctor _ y).map (e.fromPullbackInvariantPushforward p hp).hom
        ((Sheaf.stalkPullbackIso (ModuleCat k) p (e.invariantPushforward p hp) y).hom
          ((e.invariantPushforward p hp).presheaf.germ V (p y) hy t)) =
      F.presheaf.germ ((Opens.map p).obj V) y (Opens.mem_map.2 hy)
        (e.invariantPushforwardObjEquiv p hp V t : F.obj.obj (op ((Opens.map p).obj V))) := by
  rw [Sheaf.germ_stalkPullbackIso_hom_apply, Presheaf.stalkFunctor_map_germ_apply,
    fromPullbackInvariantPushforward_hom_app_pullbackPushforwardUnit_app_apply]

end Monoid

section Group

variable {K : Type*} [Group K] {Y Y' : TopCat.{u}} {ρ : K →* (Y ≃ₜ Y)} {k : Type u} [Ring k]
  {F : Y.Sheaf (ModuleCat.{u} k)} (e : EquivariantStructure ρ F) (p : Y ⟶ Y')
  (hp : ∀ g y, p (ρ g y) = p y)

/-- `fromPullbackInvariantPushforward` is an equivariant morphism, from the structure
`pullbackTrivial` on the pullback, which comes from the trivial action of `K` on `Y'`, to `e`.
The two forms of its equivariance are `.comm g` and `.comm_inv g`. -/
theorem isHom_fromPullbackInvariantPushforward :
    IsHom (pullbackTrivial (e.invariantPushforward p hp) p hp) e
      (e.fromPullbackInvariantPushforward p hp) :=
  .of_pullbackPushforwardUnit_app _ _ _ fun g U ↦ by
    rw [trivial_iso_inv_app, (Sheaf.pullbackPushforwardUnit p _).naturality_assoc,
      Presheaf.pushforward_obj_map,
      (e.fromPullbackInvariantPushforward p hp).hom.naturality_assoc, ← Functor.map_comp]
    -- by invariance, the inverse of the isomorphism of `g` of `e` restricts the images of
    -- invariant sections
    refine ConcreteCategory.hom_ext _ _ fun t ↦ ?_
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply,
      fromPullbackInvariantPushforward_hom_app_pullbackPushforwardUnit_app_apply,
      (e.mem_invariantSubmodule_iff_iso_inv p hp U _).1 (Subtype.property _) g]
    exact congrArg (fun φ ↦ F.obj.map φ _) (Subsingleton.elim _ _)

end Group

end EquivariantStructure

end SymplecticGeometry

end
