/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Equivariant
public import TauCeti.Topology.Sheaves.Over

/-!
# Moving an invariant pushforward to a relative open

Let a monoid `G` act on a space `Y` through `ρ : G →* (Y ≃ₜ Y)`, and let `F` be a `G`-equivariant
sheaf of `k`-modules on `Y`. For opens `V ≤ U` of a space `X`, Tau Ceti's
`TopologicalSpace.Opens.relativeOpenIso h` identifies the open `relativeOpen h` of `U` with `V`,
and `TopologicalSpace.Opens.relativeSheafEquivalence h` is the resulting equivalence of the
categories of sheaves; its functor takes sections over an open `D` of `V` to sections over the
preimage of `D` under `(relativeOpenIso h).hom`.

For `G`-invariant maps `p : Y ⟶ relativeOpen h` and `q : Y ⟶ V` with
`p ≫ (relativeOpenIso h).hom = q`, this file identifies the image under that functor of the
sheaf of invariant sections of `p_* F` (`EquivariantStructure.invariantPushforward`) with the
sheaf of invariant sections of `q_* F`. For `p = q ≫ (relativeOpenIso h).inv` it moves the
invariant pushforward along that map to the one along `q`.

The functor of `relativeSheafEquivalence h` is the pushforward along `(relativeOpenIso h).hom`,
and, as the functor of an equivalence, it preserves limits. So it takes the limit cone
`EquivariantStructure.isLimitInvariantPushforwardCone` of the action on `p_* F` to a limit of the
pushed forward action, which `TopCat.Sheaf.pushforwardCompIsoOfEq` identifies with the action on
`q_* F`, by
`EquivariantStructure.pushforward_map_pushforwardAction_comp_pushforwardCompIsoOfEq_hom_app`.

## Main results

* `EquivariantStructure.invariantPushforwardRelativeOpenIso`: the isomorphism of
  sheaves on `V`.
* `coe_invariantPushforwardObjEquiv_invariantPushforwardRelativeOpenIso_hom_app_apply`:
  on sections, through `EquivariantStructure.invariantPushforwardObjEquiv` on both sides, it
  restricts an invariant section along `p⁻¹ ((relativeOpenIso h).hom⁻¹ D) = q⁻¹ D`.
-/

public section

open CategoryTheory TopologicalSpace Opposite TopCat

universe u v

namespace SymplecticGeometry

namespace EquivariantStructure

variable {G : Type*} [Monoid G] {Y X : TopCat.{u}} {ρ : G →* (Y ≃ₜ Y)} {k : Type v} [Ring k]
  {F : Y.Sheaf (ModuleCat.{u} k)} (e : EquivariantStructure ρ F) {U V : Opens X} (h : V ≤ U)
  {p : Y ⟶ TopCat.of (Opens.relativeOpen h)} (hp : ∀ g y, p (ρ g y) = p y)
  {q : Y ⟶ TopCat.of V} (hq : ∀ g y, q (ρ g y) = q y)

/-- For `G`-invariant maps `p : Y ⟶ relativeOpen h` and `q : Y ⟶ V` with
`p ≫ (relativeOpenIso h).hom = q`, Tau Ceti's `relativeSheafEquivalence h` takes the sheaf of
invariant sections of `p_* F` to the sheaf of invariant sections of `q_* F`. For
`p = q ≫ (relativeOpenIso h).inv`, it moves the invariant pushforward along that map to the one
along `q`. On sections, it restricts along `p⁻¹ ((relativeOpenIso h).hom⁻¹ D) = q⁻¹ D`
(`coe_invariantPushforwardObjEquiv_invariantPushforwardRelativeOpenIso_hom_app_apply`). -/
noncomputable def invariantPushforwardRelativeOpenIso
    (hpq : p ≫ (Opens.relativeOpenIso h).hom = q) :
    (Opens.relativeSheafEquivalence h).functor.obj (e.invariantPushforward p hp) ≅
      e.invariantPushforward q hq :=
  Limits.IsLimit.conePointsIsoOfNatIso
    (Limits.isLimitOfPreserves (Opens.relativeSheafEquivalence h).functor
      (e.isLimitInvariantPushforwardCone p hp))
    (e.isLimitInvariantPushforwardCone q hq)
    -- the functor of `relativeSheafEquivalence h` is, by definition, the pushforward along
    -- `(relativeOpenIso h).hom`
    (NatIso.ofComponents (fun _ ↦ (Sheaf.pushforwardCompIsoOfEq _ hpq).app F) fun g ↦ by
      have hp' : (e.pushforwardActionHom p hp g).asHom =
          ObjectProperty.homMk (e.pushforwardAction p hp g) :=
        ObjectProperty.hom_ext _ (e.pushforwardActionHom_apply_asHom_hom p hp g)
      have hq' : (e.pushforwardActionHom q hq g).asHom =
          ObjectProperty.homMk (e.pushforwardAction q hq g) :=
        ObjectProperty.hom_ext _ (e.pushforwardActionHom_apply_asHom_hom q hq g)
      simp only [Functor.comp_map, SingleObj.functor_map]
      rw [hp', hq']
      exact e.pushforward_map_pushforwardAction_comp_pushforwardCompIsoOfEq_hom_app p hp hq hpq g)

/-- The isomorphism `invariantPushforwardRelativeOpenIso`, followed by the inclusion
of the invariant sections into `q_* F`, is the image under the functor of
`relativeSheafEquivalence h` of the inclusion into `p_* F`, followed by the identification
`TopCat.Sheaf.pushforwardCompIsoOfEq` of the pushforward of `p_* F` with `q_* F`. -/
theorem invariantPushforwardRelativeOpenIso_hom_comp_invariantPushforwardι
    (hpq : p ≫ (Opens.relativeOpenIso h).hom = q) :
    (e.invariantPushforwardRelativeOpenIso h hp hq hpq).hom ≫
        e.invariantPushforwardι q hq =
      (Opens.relativeSheafEquivalence h).functor.map (e.invariantPushforwardι p hp) ≫
        (Sheaf.pushforwardCompIsoOfEq _ hpq).hom.app F :=
  Limits.IsLimit.conePointsIsoOfNatIso_hom_comp _ _ _ (SingleObj.star G)

/-- On sections over an open `D` of `V`, read through `invariantPushforwardObjEquiv` on both
sides, `invariantPushforwardRelativeOpenIso` takes an invariant section of `F` over
`p⁻¹ ((relativeOpenIso h).hom⁻¹ D)` to its restriction along the equality of that open with
`q⁻¹ D`. -/
theorem
    coe_invariantPushforwardObjEquiv_invariantPushforwardRelativeOpenIso_hom_app_apply
    (hpq : p ≫ (Opens.relativeOpenIso h).hom = q) (D : Opens V)
    (s : (e.invariantPushforward p hp).obj.obj
      (op ((Opens.map (Opens.relativeOpenIso h).hom).obj D))) :
    (e.invariantPushforwardObjEquiv q hq D
        ((e.invariantPushforwardRelativeOpenIso h hp hq hpq).hom.hom.app (op D) s) :
        F.obj.obj (op ((Opens.map q).obj D))) =
      F.obj.map (eqToHom (by rw [← Opens.map_comp_obj, hpq]))
        (e.invariantPushforwardObjEquiv p hp ((Opens.map (Opens.relativeOpenIso h).hom).obj D) s :
          F.obj.obj (op ((Opens.map p).obj
            ((Opens.map (Opens.relativeOpenIso h).hom).obj D)))) := by
  have key := congrArg (fun φ ↦ φ.hom.app (op D) ≫ (Sheaf.pushforwardObjObjIso q F D).hom)
    (e.invariantPushforwardRelativeOpenIso_hom_comp_invariantPushforwardι h hp hq hpq)
  -- the components of a composite of morphisms of sheaves are the composites of the components,
  -- and the functor of `relativeSheafEquivalence h` takes components over the preimage
  have hcomp : ((Opens.relativeSheafEquivalence h).functor.map (e.invariantPushforwardι p hp) ≫
        (Sheaf.pushforwardCompIsoOfEq _ hpq).hom.app F).hom.app (op D) =
      (e.invariantPushforwardι p hp).hom.app
          (op ((Opens.map (Opens.relativeOpenIso h).hom).obj D)) ≫
        ((Sheaf.pushforwardCompIsoOfEq _ hpq).hom.app F).hom.app (op D) :=
    rfl
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc] at key
  rw [hcomp] at key
  have hres := ConcreteCategory.congr_hom
    (Sheaf.pushforwardCompIsoOfEq_hom_app_hom_app_comp_pushforwardObjObjIso_hom hpq F D)
    ((e.invariantPushforwardι p hp).hom.app
      (op ((Opens.map (Opens.relativeOpenIso h).hom).obj D)) s)
  rw [Sheaf.pushforwardObjObjIso_hom_def (Opens.relativeOpenIso h).hom] at hres
  rw [coe_invariantPushforwardObjEquiv_apply, coe_invariantPushforwardObjEquiv_apply]
  -- the image of an element under a composite is its image under the maps in turn, and the
  -- identity of `hres` is that of the sections of `p_* F` over the preimage of `D`
  exact (ConcreteCategory.congr_hom key s).trans hres

end EquivariantStructure

end SymplecticGeometry

end
