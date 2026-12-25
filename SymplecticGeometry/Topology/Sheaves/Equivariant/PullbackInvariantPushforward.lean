/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Equivariant.Descent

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
* `SymplecticGeometry.EquivariantStructure.fromPullbackInvariantPushforward_comp_iso_inv` and
  `pushforward_map_fromPullbackInvariantPushforward_comp_iso_hom`: its equivariance.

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

/-- `fromPullbackInvariantPushforward` is equivariant, in the form of inverses: followed by the
inverse of the isomorphism of `g` of `e`, it is the inverse of the isomorphism of `g` of
`pullbackTrivial` followed by the pushforward of `fromPullbackInvariantPushforward` along
`ρ g`. -/
@[reassoc]
theorem fromPullbackInvariantPushforward_comp_iso_inv (g : K) :
    (e.fromPullbackInvariantPushforward p hp).hom ≫ (e.iso g).inv =
      ((pullbackTrivial (e.invariantPushforward p hp) p hp).iso g).inv ≫
        (Presheaf.pushforward _ (actionHom ρ g)).map
          (e.fromPullbackInvariantPushforward p hp).hom := by
  -- on the image of the unit, the inverse of the isomorphism of `g` of `pullbackTrivial` is a
  -- restriction, which the morphism carries to a restriction of `F`
  have hR (U : Opens Y') :
      (Sheaf.pullbackPushforwardUnit p (e.invariantPushforward p hp)).app (op U) ≫
        ((pullbackTrivial (e.invariantPushforward p hp) p hp).iso g).inv.app
          (op ((Opens.map p).obj U)) ≫
        (e.fromPullbackInvariantPushforward p hp).hom.app
          (op ((Opens.map (actionHom ρ g)).obj ((Opens.map p).obj U))) =
      (Sheaf.pullbackPushforwardUnit p (e.invariantPushforward p hp)).app (op U) ≫
        (e.fromPullbackInvariantPushforward p hp).hom.app (op ((Opens.map p).obj U)) ≫
        F.obj.map (eqToHom (congrArg op (map_actionHom_obj_map_obj p hp g U).symm)) := by
    rw [pullbackPushforwardUnit_app_comp_pullback_iso_inv_app_assoc, trivial_iso_inv_app,
      (Sheaf.pullbackPushforwardUnit p _).naturality_assoc, Presheaf.pushforward_obj_map,
      ← Functor.map_comp_assoc, (e.fromPullbackInvariantPushforward p hp).hom.naturality]
    exact congrArg (_ ≫ _ ≫ ·) (congrArg _ (Subsingleton.elim _ _))
  have key := Sheaf.pullback_hom_ext p (H := (Sheaf.pushforward _ (actionHom ρ g)).obj F)
    (α := ObjectProperty.homMk ((e.fromPullbackInvariantPushforward p hp).hom ≫ (e.iso g).inv))
    (β := ObjectProperty.homMk (((pullbackTrivial (e.invariantPushforward p hp) p hp).iso g).inv ≫
        (Presheaf.pushforward _ (actionHom ρ g)).map
          (e.fromPullbackInvariantPushforward p hp).hom)) ?_
  · exact congrArg (fun χ ↦ χ.hom) key
  refine NatTrans.ext (funext fun ⟨U⟩ ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, Presheaf.pushforward_map_app,
    Presheaf.pushforward_map_app, ObjectProperty.homMk_hom, ObjectProperty.homMk_hom]
  -- by invariance, the inverse of the isomorphism of `g` of `e` restricts the images of
  -- invariant sections
  have hL : (Sheaf.pullbackPushforwardUnit p (e.invariantPushforward p hp)).app (op U) ≫
        (e.fromPullbackInvariantPushforward p hp).hom.app (op ((Opens.map p).obj U)) ≫
        (e.iso g).inv.app (op ((Opens.map p).obj U)) =
      (Sheaf.pullbackPushforwardUnit p (e.invariantPushforward p hp)).app (op U) ≫
        (e.fromPullbackInvariantPushforward p hp).hom.app (op ((Opens.map p).obj U)) ≫
        F.obj.map (eqToHom (congrArg op (map_actionHom_obj_map_obj p hp g U).symm)) := by
    refine ConcreteCategory.hom_ext _ _ fun t ↦ ?_
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply,
      fromPullbackInvariantPushforward_hom_app_pullbackPushforwardUnit_app_apply,
      (e.mem_invariantSubmodule_iff_iso_inv p hp U _).1 (Subtype.property _) g]
  -- the two sides are those of `hL` and `hR U` once the components of the composites and of the
  -- pushforward are unfolded
  exact hL.trans (hR U).symm

/-- `fromPullbackInvariantPushforward` is equivariant: its pushforward along `ρ g`, followed by
the isomorphism of `g` of `e`, is the isomorphism of `g` of `pullbackTrivial` followed by
`fromPullbackInvariantPushforward`. -/
@[reassoc]
theorem pushforward_map_fromPullbackInvariantPushforward_comp_iso_hom (g : K) :
    (Presheaf.pushforward _ (actionHom ρ g)).map (e.fromPullbackInvariantPushforward p hp).hom ≫
        (e.iso g).hom =
      ((pullbackTrivial (e.invariantPushforward p hp) p hp).iso g).hom ≫
        (e.fromPullbackInvariantPushforward p hp).hom := by
  rw [← cancel_epi ((pullbackTrivial (e.invariantPushforward p hp) p hp).iso g).inv,
    ← fromPullbackInvariantPushforward_comp_iso_inv_assoc, Iso.inv_hom_id, Category.comp_id,
    Iso.inv_hom_id_assoc]

end Group

end EquivariantStructure

end SymplecticGeometry

end
