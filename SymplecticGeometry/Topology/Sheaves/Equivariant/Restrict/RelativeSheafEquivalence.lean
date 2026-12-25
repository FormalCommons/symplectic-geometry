/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Equivariant.Basic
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

The functor of `relativeSheafEquivalence h` is the pushforward along `(relativeOpenIso h).hom`
(`TopologicalSpace.Opens.relativeSheafEquivalence_functor`), so the isomorphism is
`EquivariantStructure.invariantPushforwardPushforwardIso` for that map, and its lemmas are
those of that isomorphism.

## Main results

* `TopologicalSpace.Opens.relativeSheafEquivalence_functor`: the functor of
  `relativeSheafEquivalence h` is the pushforward along `(relativeOpenIso h).hom`.
* `EquivariantStructure.invariantPushforwardRelativeOpenIso`: the isomorphism of
  sheaves on `V`.
* `coe_invariantPushforwardObjEquiv_invariantPushforwardRelativeOpenIso_hom_app_apply`:
  on sections, through `EquivariantStructure.invariantPushforwardObjEquiv` on both sides, it
  restricts an invariant section along `p⁻¹ ((relativeOpenIso h).hom⁻¹ D) = q⁻¹ D`.
  Its inverse on sections,
  `coe_invariantPushforwardObjEquiv_invariantPushforwardRelativeOpenIso_inv_app_apply`, restricts
  back along the same equality.
-/

public section

open CategoryTheory TopologicalSpace Opposite TopCat

universe u v

namespace TopologicalSpace.Opens

/-- The functor of Tau Ceti's `relativeSheafEquivalence h` is the pushforward along
`(relativeOpenIso h).hom`. -/
theorem relativeSheafEquivalence_functor {X : TopCat.{u}} {U V : Opens X} (h : V ≤ U)
    (A : Type*) [Category* A] :
    (relativeSheafEquivalence (A := A) h).functor = Sheaf.pushforward A (relativeOpenIso h).hom :=
  (rfl)

/-- On sections over an open `D` of `V`, read through `TopCat.Sheaf.pushforwardObjObjIso` on both
sides, the image of a morphism `α` under the functor of Tau Ceti's `relativeSheafEquivalence h` is
the component of `α` over the preimage of `D` under `(relativeOpenIso h).hom`. -/
@[reassoc]
theorem relativeSheafEquivalence_functor_map_hom_app_comp_pushforwardObjObjIso_hom {X : TopCat.{u}}
    {U V : Opens X} (h : V ≤ U) {A : Type*} [Category* A]
    {F F' : (TopCat.of (relativeOpen h)).Sheaf A}
    (α : F ⟶ F') (D : Opens V) :
    ((relativeSheafEquivalence h).functor.map α).hom.app (op D) ≫
        (Sheaf.pushforwardObjObjIso (relativeOpenIso h).hom F' D).hom =
      (Sheaf.pushforwardObjObjIso (relativeOpenIso h).hom F D).hom ≫
        α.hom.app (op ((Opens.map (relativeOpenIso h).hom).obj D)) :=
  -- the functor is the pushforward along `(relativeOpenIso h).hom` by definition
  -- (`relativeSheafEquivalence_functor`)
  Sheaf.pushforward_map_hom_app_comp_pushforwardObjObjIso_hom (relativeOpenIso h).hom α D

end TopologicalSpace.Opens

namespace SymplecticGeometry

namespace EquivariantStructure

variable {G : Type*} [Monoid G] {Y X : TopCat.{u}} {ρ : G →* (Y ≃ₜ Y)} {k : Type v} [Ring k]
  {F : Y.Sheaf (ModuleCat.{u} k)} (e : EquivariantStructure ρ F) {U V : Opens X} (h : V ≤ U)
  {p : Y ⟶ TopCat.of (Opens.relativeOpen h)} (hp : ∀ g y, p (ρ g y) = p y)
  {q : Y ⟶ TopCat.of V}

/-- For `G`-invariant maps `p : Y ⟶ relativeOpen h` and `q : Y ⟶ V` with
`p ≫ (relativeOpenIso h).hom = q`, Tau Ceti's `relativeSheafEquivalence h` takes the sheaf of
invariant sections of `p_* F` to the sheaf of invariant sections of `q_* F`. For
`p = q ≫ (relativeOpenIso h).inv`, it moves the invariant pushforward along that map to the one
along `q`. It is `invariantPushforwardPushforwardIso` for the pushforward along
`(relativeOpenIso h).hom`; on sections, it restricts along `p⁻¹ ((relativeOpenIso h).hom⁻¹ D) =
q⁻¹ D` (`coe_invariantPushforwardObjEquiv_invariantPushforwardRelativeOpenIso_hom_app_apply`). -/
noncomputable def invariantPushforwardRelativeOpenIso
    (hpq : p ≫ (Opens.relativeOpenIso h).hom = q) :
    (Opens.relativeSheafEquivalence h).functor.obj (e.invariantPushforward p hp) ≅
      e.invariantPushforward q
        (hpq ▸ comp_apply_eq_of_apply_eq hp (Opens.relativeOpenIso h).hom) :=
  -- the functor of `relativeSheafEquivalence h` is the pushforward along
  -- `(relativeOpenIso h).hom` (`TopologicalSpace.Opens.relativeSheafEquivalence_functor`)
  e.invariantPushforwardPushforwardIso (f := (Opens.relativeOpenIso h).hom) p hp hpq

/-- The isomorphism `invariantPushforwardRelativeOpenIso`, followed by the inclusion
of the invariant sections into `q_* F`, is the image under the functor of
`relativeSheafEquivalence h` of the inclusion into `p_* F`, followed by the identification
`TopCat.Sheaf.pushforwardCompIsoOfEq` of the pushforward of `p_* F` with `q_* F`. -/
theorem invariantPushforwardRelativeOpenIso_hom_comp_invariantPushforwardι
    (hpq : p ≫ (Opens.relativeOpenIso h).hom = q) :
    (e.invariantPushforwardRelativeOpenIso h hp hpq).hom ≫
        e.invariantPushforwardι q
          (hpq ▸ comp_apply_eq_of_apply_eq hp (Opens.relativeOpenIso h).hom) =
      (Opens.relativeSheafEquivalence h).functor.map (e.invariantPushforwardι p hp) ≫
        (Sheaf.pushforwardCompIsoOfEq _ hpq).hom.app F :=
  -- `relativeSheafEquivalence_functor`, through which the statement typechecks
  e.invariantPushforwardPushforwardIso_hom_comp_invariantPushforwardι
    (f := (Opens.relativeOpenIso h).hom) p hp hpq

/-- On sections over an open `D` of `V`, read through `invariantPushforwardObjEquiv` on both
sides, `invariantPushforwardRelativeOpenIso` takes an invariant section of `F` over
`p⁻¹ ((relativeOpenIso h).hom⁻¹ D)`, read as a section over `D` of its image under the functor
through `TopCat.Sheaf.pushforwardObjObjIso`, to its restriction along the equality of that open
with `q⁻¹ D`. -/
theorem
    coe_invariantPushforwardObjEquiv_invariantPushforwardRelativeOpenIso_hom_app_apply
    (hpq : p ≫ (Opens.relativeOpenIso h).hom = q) (D : Opens V)
    (s : (e.invariantPushforward p hp).obj.obj
      (op ((Opens.map (Opens.relativeOpenIso h).hom).obj D))) :
    (e.invariantPushforwardObjEquiv q
        (hpq ▸ comp_apply_eq_of_apply_eq hp (Opens.relativeOpenIso h).hom) D
        ((e.invariantPushforwardRelativeOpenIso h hp hpq).hom.hom.app (op D)
          ((Sheaf.pushforwardObjObjIso (Opens.relativeOpenIso h).hom (e.invariantPushforward p hp)
            D).inv s)) :
        F.obj.obj (op ((Opens.map q).obj D))) =
      F.obj.map (eqToHom (by rw [← Opens.map_comp_obj, hpq]))
        (e.invariantPushforwardObjEquiv p hp ((Opens.map (Opens.relativeOpenIso h).hom).obj D) s :
          F.obj.obj (op ((Opens.map p).obj
            ((Opens.map (Opens.relativeOpenIso h).hom).obj D)))) :=
  -- `invariantPushforwardRelativeOpenIso` is `invariantPushforwardPushforwardIso`, by
  -- `relativeSheafEquivalence_functor`
  e.coe_invariantPushforwardObjEquiv_invariantPushforwardPushforwardIso_hom_app_apply p hp hpq
    D s

/-- On sections over an open `D` of `V`, read through `invariantPushforwardObjEquiv` on both
sides, the inverse of `invariantPushforwardRelativeOpenIso` takes an invariant section of `F`
over `q⁻¹ D` to its restriction along the equality of that open with
`p⁻¹ ((relativeOpenIso h).hom⁻¹ D)`, read as a section over `D` of the image under the functor
through `TopCat.Sheaf.pushforwardObjObjIso`. -/
theorem
    coe_invariantPushforwardObjEquiv_invariantPushforwardRelativeOpenIso_inv_app_apply
    (hpq : p ≫ (Opens.relativeOpenIso h).hom = q) (D : Opens V)
    (t : (e.invariantPushforward q
      (hpq ▸ comp_apply_eq_of_apply_eq hp (Opens.relativeOpenIso h).hom)).obj.obj (op D)) :
    (e.invariantPushforwardObjEquiv p hp ((Opens.map (Opens.relativeOpenIso h).hom).obj D)
        ((Sheaf.pushforwardObjObjIso (Opens.relativeOpenIso h).hom (e.invariantPushforward p hp)
          D).hom ((e.invariantPushforwardRelativeOpenIso h hp hpq).inv.hom.app (op D) t)) :
        F.obj.obj (op ((Opens.map p).obj ((Opens.map (Opens.relativeOpenIso h).hom).obj D)))) =
      F.obj.map (eqToHom (by rw [← Opens.map_comp_obj, hpq]))
        (e.invariantPushforwardObjEquiv q
            (hpq ▸ comp_apply_eq_of_apply_eq hp (Opens.relativeOpenIso h).hom) D t :
          F.obj.obj (op ((Opens.map q).obj D))) :=
  -- `invariantPushforwardRelativeOpenIso` is `invariantPushforwardPushforwardIso`, by
  -- `relativeSheafEquivalence_functor`
  e.coe_invariantPushforwardObjEquiv_invariantPushforwardPushforwardIso_inv_app_apply p hp hpq
    D t

end EquivariantStructure

end SymplecticGeometry

end
