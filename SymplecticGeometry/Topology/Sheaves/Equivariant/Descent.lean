/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Topology.IsLocalHomeomorph
public import SymplecticGeometry.Topology.Sheaves.Equivariant

/-!
# Descent of a sheaf along a quotient local homeomorphism

Let a group `K` act on a space `Y` by homeomorphisms, through `ρ : K →* (Y ≃ₜ Y)`, and let
`p : Y → Y'` be a continuous map with `p ∘ ρ k = p` for all `k`. A sheaf of modules `F'` on `Y'`
is equivariant for the trivial action of `K` on `Y'`, so its pullback `p^* F'` is
`K`-equivariant (`SymplecticGeometry.EquivariantStructure.pullback`), and the unit
`F' ⟶ p_* p^* F'` of the adjunction between pullback and pushforward takes its values in the
sheaf of `K`-invariant sections of `p_* p^* F'` (`EquivariantStructure.invariantPushforward`).

When `p` is moreover a surjective local homeomorphism whose fibres are the `K`-orbits, the
resulting morphism is an isomorphism: a sheaf on `Y'` is the sheaf of `K`-invariant sections of
the pushforward of its pullback. Injectivity on sections uses only that `p` is onto, since the
stalks of `p^* F'` are those of `F'` (`TopCat.Sheaf.stalkPullbackIso`). An invariant section over
`p⁻¹ V` descends near each point through a local inverse of `p`, and the local descents agree
because two points of a fibre differ by some `k`, which fixes the section.

## Main definitions and results

* `SymplecticGeometry.EquivariantStructure.toInvariantPushforwardPullback`: the unit
  `F' ⟶ p_* p^* F'`, as a morphism into the sheaf of invariant sections.
* `SymplecticGeometry.EquivariantStructure.invariantPushforwardPullbackIso`: for a surjective local
  homeomorphism whose fibres are the orbits, this morphism is an isomorphism.
* `SymplecticGeometry.EquivariantStructure.invariantPushforwardPullbackIso_hom_comp`: followed by
  the inclusion of the invariant sections, the isomorphism is the unit.
-/

public section

open CategoryTheory TopologicalSpace Opposite TopCat

universe u

namespace SymplecticGeometry

namespace EquivariantStructure

variable {K : Type*} [Group K] {Y Y' : TopCat.{u}} {ρ : K →* (Y ≃ₜ Y)} {k : Type u} [Ring k]
  (F' : Y'.Sheaf (ModuleCat.{u} k)) (p : Y ⟶ Y') (hp : ∀ g y, p (ρ g y) = p y)

/-- A map `p` with `p ∘ ρ g = p` for all `g` is equivariant for the trivial action of `K` on its
target, the form of hypothesis that `EquivariantStructure.pullback` takes. -/
theorem apply_eq_one_apply (hp : ∀ g y, p (ρ g y) = p y) :
    ∀ g y, p (ρ g y) = (1 : K →* (Y' ≃ₜ Y')) g (p y) := fun g y ↦ by
  rw [MonoidHom.one_apply]
  exact hp g y

/-- The unit `F' ⟶ p_* p^* F'` of the adjunction between pullback and pushforward is fixed by the
action of every `g` on `p_* p^* F'` that the pullback of the trivial equivariant structure of `F'`
gives. -/
theorem unit_hom_comp_pushforwardAction_pullback (g : K) :
    ((Sheaf.pullbackPushforwardAdjunction _ p).unit.app F').hom ≫
        ((trivial (1 : K →* (Y' ≃ₜ Y')) F' fun _ ↦ rfl).pullback p (apply_eq_one_apply p hp)).pushforwardAction p hp g =
      ((Sheaf.pullbackPushforwardAdjunction _ p).unit.app F').hom := by
  sorry

/-- The unit `F' ⟶ p_* p^* F'`, as a morphism into the sheaf of `K`-invariant sections of
`p_* p^* F'`, for the equivariant structure on `p^* F'` pulled back from the trivial one of
`F'`. -/
noncomputable def toInvariantPushforwardPullback :
    F' ⟶ ((trivial (1 : K →* (Y' ≃ₜ Y')) F' fun _ ↦ rfl).pullback p (apply_eq_one_apply p hp)).invariantPushforward p hp :=
  Sheaf.fixedPointsLift ((Sheaf.pullbackPushforwardAdjunction _ p).unit.app F')
    (unit_hom_comp_pushforwardAction_pullback F' p hp)

/-- Followed by the inclusion of the invariant sections into `p_* p^* F'`,
`toInvariantPushforwardPullback` is the unit `F' ⟶ p_* p^* F'`. -/
@[reassoc (attr := simp)]
theorem toInvariantPushforwardPullback_comp_invariantPushforwardι :
    toInvariantPushforwardPullback F' p hp ≫
        ((trivial (1 : K →* (Y' ≃ₜ Y')) F' fun _ ↦ rfl).pullback p (apply_eq_one_apply p hp)).invariantPushforwardι p hp =
      (Sheaf.pullbackPushforwardAdjunction _ p).unit.app F' :=
  by
  simp only [invariantPushforwardι_def]
  exact Sheaf.fixedPointsLift_comp_fixedPointsι _ _

/-- For a surjective `p`, the unit `F' ⟶ p_* p^* F'` is injective on sections: the germ at `y` of
the image of a section `s` is the germ of `s` at `p y`, and every point of `Y'` is some `p y`. -/
theorem pullbackPushforwardUnit_app_injective (hsurj : Function.Surjective p) (V : Opens Y') :
    Function.Injective ((Sheaf.pullbackPushforwardUnit p F').app (op V)) := by
  sorry

/-- For a local homeomorphism `p` whose fibres are the `K`-orbits, the invariant sections of
`p_* p^* F'` are locally images of sections of `F'` under the unit. -/
theorem exists_pullbackPushforwardUnit_app_eq (hlh : IsLocalHomeomorph p)
    (horb : ∀ y z, p y = p z → ∃ g, ρ g y = z) (V : Opens Y')
    (t : ((trivial (1 : K →* (Y' ≃ₜ Y')) F' fun _ ↦ rfl).pullback p (apply_eq_one_apply p hp)).invariantSubmodule p hp V)
    (x : Y') (hx : x ∈ V) :
    ∃ (W : Opens Y') (_ : x ∈ W) (i : W ⟶ V) (s : F'.obj.obj (op W)),
      (Sheaf.pullbackPushforwardUnit p F').app (op W) s =
        ((Sheaf.pullback _ p).obj F').obj.map ((Opens.map p).op.map i.op)
          (t : ((Sheaf.pullback _ p).obj F').obj.obj (op ((Opens.map p).obj V))) := by
  sorry

/-- For a surjective local homeomorphism `p` whose fibres are the `K`-orbits,
`toInvariantPushforwardPullback` is bijective on sections. -/
theorem toInvariantPushforwardPullback_hom_app_bijective (hlh : IsLocalHomeomorph p)
    (hsurj : Function.Surjective p) (horb : ∀ y z, p y = p z → ∃ g, ρ g y = z) (V : Opens Y') :
    Function.Bijective ((toInvariantPushforwardPullback F' p hp).hom.app (op V)) := by
  sorry

/-- For a surjective local homeomorphism `p` whose fibres are the `K`-orbits, a sheaf `F'` on `Y'`
is the sheaf of `K`-invariant sections of `p_* p^* F'`: the unit `F' ⟶ p_* p^* F'` is an
isomorphism onto the invariant sections. -/
noncomputable def invariantPushforwardPullbackIso (hlh : IsLocalHomeomorph p)
    (hsurj : Function.Surjective p) (horb : ∀ y z, p y = p z → ∃ g, ρ g y = z) :
    F' ≅ ((trivial (1 : K →* (Y' ≃ₜ Y')) F' fun _ ↦ rfl).pullback p (apply_eq_one_apply p hp)).invariantPushforward p hp :=
  have (V : (Opens Y')ᵒᵖ) : IsIso ((toInvariantPushforwardPullback F' p hp).hom.app V) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      (toInvariantPushforwardPullback_hom_app_bijective F' p hp hlh hsurj horb V.unop)
  have : IsIso ((sheafToPresheaf _ _).map (toInvariantPushforwardPullback F' p hp)) :=
    NatIso.isIso_of_isIso_app (toInvariantPushforwardPullback F' p hp).hom
  have : IsIso (toInvariantPushforwardPullback F' p hp) :=
    isIso_of_fully_faithful (sheafToPresheaf _ _) _
  asIso (toInvariantPushforwardPullback F' p hp)

theorem invariantPushforwardPullbackIso_hom (hlh : IsLocalHomeomorph p)
    (hsurj : Function.Surjective p) (horb : ∀ y z, p y = p z → ∃ g, ρ g y = z) :
    (invariantPushforwardPullbackIso F' p hp hlh hsurj horb).hom =
      toInvariantPushforwardPullback F' p hp := (rfl)

/-- Followed by the inclusion of the invariant sections into `p_* p^* F'`, the isomorphism
`invariantPushforwardPullbackIso` is the unit `F' ⟶ p_* p^* F'`. -/
@[reassoc (attr := simp)]
theorem invariantPushforwardPullbackIso_hom_comp (hlh : IsLocalHomeomorph p)
    (hsurj : Function.Surjective p) (horb : ∀ y z, p y = p z → ∃ g, ρ g y = z) :
    (invariantPushforwardPullbackIso F' p hp hlh hsurj horb).hom ≫
        ((trivial (1 : K →* (Y' ≃ₜ Y')) F' fun _ ↦ rfl).pullback p (apply_eq_one_apply p hp)).invariantPushforwardι p hp =
      (Sheaf.pullbackPushforwardAdjunction _ p).unit.app F' := by
  rw [invariantPushforwardPullbackIso_hom, toInvariantPushforwardPullback_comp_invariantPushforwardι]

/-- On sections, read through `invariantPushforwardObjEquiv`, the isomorphism
`invariantPushforwardPullbackIso` sends a section of `F'` over `V` to its pullback over
`p⁻¹ V`, the image under the unit `F' ⟶ p_* p^* F'`. -/
theorem coe_invariantPushforwardObjEquiv_invariantPushforwardPullbackIso_hom_app_apply
    (hlh : IsLocalHomeomorph p) (hsurj : Function.Surjective p)
    (horb : ∀ y z, p y = p z → ∃ g, ρ g y = z) (V : Opens Y') (s : F'.obj.obj (op V)) :
    ((((trivial (1 : K →* (Y' ≃ₜ Y')) F' fun _ ↦ rfl).pullback p (apply_eq_one_apply p hp)).invariantPushforwardObjEquiv
        p hp V) ((invariantPushforwardPullbackIso F' p hp hlh hsurj horb).hom.hom.app (op V) s) :
        ((Sheaf.pullback _ p).obj F').obj.obj (op ((Opens.map p).obj V))) =
      (Sheaf.pullbackPushforwardUnit p F').app (op V) s := by
  rw [coe_invariantPushforwardObjEquiv_apply, ← NatTrans.comp_app_apply,
    ← ObjectProperty.FullSubcategory.comp_hom, invariantPushforwardPullbackIso_hom_comp,
    Sheaf.pushforwardObjObjIso_hom_def, Sheaf.pullbackPushforwardUnit_def]
  exact ConcreteCategory.id_apply _

end EquivariantStructure

end SymplecticGeometry

end
