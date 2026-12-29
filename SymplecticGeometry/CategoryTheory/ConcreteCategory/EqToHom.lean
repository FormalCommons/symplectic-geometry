/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.EqToHom

/-!
# Transport along equalities in concrete categories, elementwise

The behaviour of `eqToHom` on elements, in concrete categories and for functors into them.

* `CategoryTheory.eqToHom_apply_self`: `eqToHom` of an equality of an object with itself fixes each
  element; the homogeneous form, for that case, of Tau Ceti's `TauCeti.eqToHom_apply_heq`.
* `CategoryTheory.eqToHom_symm_eqToHom_apply`: transporting an element along an equality of
  objects and then back along the reversed equality gives the element back. It is the `eqToHom`
  form of Mathlib's `CategoryTheory.Iso.hom_inv_id_apply` for `eqToIso`, as a rewrite rule.
* `CategoryTheory.eqToHom_eqToHom_apply`: transporting an element along two equalities of objects
  in turn is transporting it along their composite. It is the elementwise form of
  `CategoryTheory.eqToHom_trans`.
* `CategoryTheory.Functor.map_apply_heq_of_eq`: two equal functors into a concrete category send
  heterogeneously equal elements to heterogeneously equal elements along the same morphism. It
  complements `CategoryTheory.Functor.map_apply_heq` of Tau Ceti, which is about one functor and
  two morphisms, and is the elementwise form of `CategoryTheory.Functor.hcongr_hom`.
-/

public section

open CategoryTheory

namespace CategoryTheory

variable {C : Type*} [Category* C] {FC : C → C → Type*} {CC : C → Type*}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC]

/-- In a concrete category, `eqToHom h` of an equality `h : X = X` of an object with itself sends
each element to itself. -/
-- Not `@[simp]`: `simp` proves it by `eqToHom_refl` and `ConcreteCategory.id_apply`.
theorem eqToHom_apply_self {X : C} (h : X = X) (x : ToType X) : eqToHom h x = x := by
  rw [eqToHom_refl, ConcreteCategory.id_apply]

/-- In a concrete category, `eqToHom h` followed by `eqToHom h.symm` sends each element to
itself. -/
theorem eqToHom_symm_eqToHom_apply {X Y : C} (h : X = Y) (x : ToType X) :
    eqToHom h.symm (eqToHom h x) = x := by
  subst h
  simp only [eqToHom_refl, ConcreteCategory.id_apply]

/-- In a concrete category, `eqToHom h₁` followed by `eqToHom h₂` sends each element to its
image under `eqToHom (h₁.trans h₂)`. -/
@[simp]
theorem eqToHom_eqToHom_apply {X Y Z : C} (h₁ : X = Y) (h₂ : Y = Z) (x : ToType X) :
    eqToHom h₂ (eqToHom h₁ x) = eqToHom (h₁.trans h₂) x := by
  rw [← ConcreteCategory.comp_apply, eqToHom_trans]

namespace Functor

/-- Equal functors into a concrete category apply a morphism `g` to heterogeneously equal
elements with heterogeneously equal results. -/
theorem map_apply_heq_of_eq {B : Type*} [Category* B] {F G : B ⥤ C} (h : F = G) {X Y : B}
    (g : X ⟶ Y) {a : ToType (F.obj X)} {b : ToType (G.obj X)} (hab : a ≍ b) :
    F.map g a ≍ G.map g b := by
  subst h
  cases hab
  rfl

end Functor

end CategoryTheory

end
