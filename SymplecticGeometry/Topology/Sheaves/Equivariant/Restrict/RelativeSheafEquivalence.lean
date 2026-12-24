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

The functor of `relativeSheafEquivalence h` is the pushforward along `(relativeOpenIso h).hom`
(`TopologicalSpace.Opens.relativeSheafEquivalence_functor`), an equivalence, so the isomorphism
is `EquivariantStructure.invariantPushforwardPushforwardIso` for that map, and its lemmas are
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

end TopologicalSpace.Opens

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
along `q`. It is `invariantPushforwardPushforwardIso` for the pushforward along
`(relativeOpenIso h).hom`; on sections, it restricts along `p⁻¹ ((relativeOpenIso h).hom⁻¹ D) =
q⁻¹ D` (`coe_invariantPushforwardObjEquiv_invariantPushforwardRelativeOpenIso_hom_app_apply`). -/
noncomputable def invariantPushforwardRelativeOpenIso
    (hpq : p ≫ (Opens.relativeOpenIso h).hom = q) :
    (Opens.relativeSheafEquivalence h).functor.obj (e.invariantPushforward p hp) ≅
      e.invariantPushforward q hq :=
  -- the functor of `relativeSheafEquivalence h` is the pushforward along
  -- `(relativeOpenIso h).hom` (`TopologicalSpace.Opens.relativeSheafEquivalence_functor`)
  e.invariantPushforwardPushforwardIso (f := (Opens.relativeOpenIso h).hom) p hp hq hpq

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
  -- `relativeSheafEquivalence_functor`, through which the statement typechecks
  e.invariantPushforwardPushforwardIso_hom_comp_invariantPushforwardι
    (f := (Opens.relativeOpenIso h).hom) p hp hq hpq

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
    (e.invariantPushforwardObjEquiv q hq D
        ((e.invariantPushforwardRelativeOpenIso h hp hq hpq).hom.hom.app (op D)
          ((Sheaf.pushforwardObjObjIso (Opens.relativeOpenIso h).hom (e.invariantPushforward p hp)
            D).inv s)) :
        F.obj.obj (op ((Opens.map q).obj D))) =
      F.obj.map (eqToHom (by rw [← Opens.map_comp_obj, hpq]))
        (e.invariantPushforwardObjEquiv p hp ((Opens.map (Opens.relativeOpenIso h).hom).obj D) s :
          F.obj.obj (op ((Opens.map p).obj
            ((Opens.map (Opens.relativeOpenIso h).hom).obj D)))) :=
  -- `invariantPushforwardRelativeOpenIso` is `invariantPushforwardPushforwardIso`, by
  -- `relativeSheafEquivalence_functor`
  e.coe_invariantPushforwardObjEquiv_invariantPushforwardPushforwardIso_hom_app_apply p hp hq hpq
    D s

/-- On sections over an open `D` of `V`, read through `invariantPushforwardObjEquiv` on both
sides, the inverse of `invariantPushforwardRelativeOpenIso` takes an invariant section of `F`
over `q⁻¹ D` to its restriction along the equality of that open with
`p⁻¹ ((relativeOpenIso h).hom⁻¹ D)`, read as a section over `D` of the image under the functor
through `TopCat.Sheaf.pushforwardObjObjIso`. -/
theorem
    coe_invariantPushforwardObjEquiv_invariantPushforwardRelativeOpenIso_inv_app_apply
    (hpq : p ≫ (Opens.relativeOpenIso h).hom = q) (D : Opens V)
    (t : (e.invariantPushforward q hq).obj.obj (op D)) :
    (e.invariantPushforwardObjEquiv p hp ((Opens.map (Opens.relativeOpenIso h).hom).obj D)
        ((Sheaf.pushforwardObjObjIso (Opens.relativeOpenIso h).hom (e.invariantPushforward p hp)
          D).hom ((e.invariantPushforwardRelativeOpenIso h hp hq hpq).inv.hom.app (op D) t)) :
        F.obj.obj (op ((Opens.map p).obj ((Opens.map (Opens.relativeOpenIso h).hom).obj D)))) =
      F.obj.map (eqToHom (by rw [← Opens.map_comp_obj, hpq]))
        (e.invariantPushforwardObjEquiv q hq D t : F.obj.obj (op ((Opens.map q).obj D))) := by
  have key :=
    e.coe_invariantPushforwardObjEquiv_invariantPushforwardRelativeOpenIso_hom_app_apply h hp hq
      hpq D ((Sheaf.pushforwardObjObjIso (Opens.relativeOpenIso h).hom
        (e.invariantPushforward p hp) D).hom
          ((e.invariantPushforwardRelativeOpenIso h hp hq hpq).inv.hom.app (op D) t))
  have ht : (e.invariantPushforwardRelativeOpenIso h hp hq hpq).hom.hom.app (op D)
      ((Sheaf.pushforwardObjObjIso (Opens.relativeOpenIso h).hom (e.invariantPushforward p hp)
        D).inv ((Sheaf.pushforwardObjObjIso (Opens.relativeOpenIso h).hom
          (e.invariantPushforward p hp) D).hom
            ((e.invariantPushforwardRelativeOpenIso h hp hq hpq).inv.hom.app (op D) t))) = t := by
    -- `pushforwardObjObjIso` is the identity, and the functor of `relativeSheafEquivalence h`
    -- is the pushforward only up to unfolding (`relativeSheafEquivalence_functor`), so the
    -- iso lemmas cannot be rewritten with here
    have h₁ := ConcreteCategory.congr_hom
      (congrArg (fun φ ↦ φ.hom.app (op D))
        (e.invariantPushforwardRelativeOpenIso h hp hq hpq).inv_hom_id) t
    simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      ConcreteCategory.comp_apply, ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app,
      ConcreteCategory.id_apply] at h₁
    refine (congrArg _ ?_).trans h₁
    exact Iso.hom_inv_id_apply
      (Sheaf.pushforwardObjObjIso (Opens.relativeOpenIso h).hom (e.invariantPushforward p hp) D) _
  rw [ht] at key
  rw [key]
  simp

end EquivariantStructure

end SymplecticGeometry

end
