/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Category.CompHaus.Basic
public import Mathlib.Topology.Category.CompHausLike.Cartesian

/-!
# The cartesian monoidal structure on `CompHaus`

Compact Hausdorff spaces form a cartesian monoidal category, with the product of spaces as tensor
product and the one-point space as unit: this is `CompHausLike.cartesianMonoidalCategory`, made
an instance for `CompHaus` as Mathlib does for `LightProfinite`.

The underlying space of `A ⊗ B` is `A × B` only up to unfolding the instance. The homeomorphism
`CompHaus.tensorObjHomeomorph` names this identification, and the lemmas `CompHaus.tensorHom_apply`,
`CompHaus.whiskerLeft_apply`, `CompHaus.whiskerRight_apply`, `CompHaus.fst_apply`,
`CompHaus.snd_apply` and `CompHaus.lift_apply` compute the tensor product of morphisms, the
whiskerings, the projections and the lifts on points. They are adapted from `TopCat.tensor_apply`
and its neighbours in `Mathlib/Topology/Category/TopCat/Monoidal.lean`.
-/

public section

universe u

open CategoryTheory MonoidalCategory

namespace CompHaus

noncomputable instance instCartesianMonoidalCategory : CartesianMonoidalCategory CompHaus.{u} :=
  CompHausLike.cartesianMonoidalCategory

/-- The underlying space of the tensor product `A ⊗ B` of compact Hausdorff spaces is the product
space `A × B`. -/
noncomputable def tensorObjHomeomorph (A B : CompHaus.{u}) : ↑(A ⊗ B) ≃ₜ A × B :=
  Homeomorph.refl _

@[simp]
theorem tensorObjHomeomorph_apply (A B : CompHaus.{u}) (p : ↑(A ⊗ B)) :
    tensorObjHomeomorph A B p = (p.1, p.2) :=
  (rfl)

@[simp]
theorem fst_tensorObjHomeomorph_symm_apply (A B : CompHaus.{u}) (x : A × B) :
    ((tensorObjHomeomorph A B).symm x).1 = x.1 :=
  (rfl)

@[simp]
theorem snd_tensorObjHomeomorph_symm_apply (A B : CompHaus.{u}) (x : A × B) :
    ((tensorObjHomeomorph A B).symm x).2 = x.2 :=
  (rfl)

@[simp]
theorem tensorHom_apply {W X Y Z : CompHaus.{u}} (f : W ⟶ X) (g : Y ⟶ Z) (p : ↑(W ⊗ Y)) :
    (f ⊗ₘ g) p = (f p.1, g p.2) :=
  rfl

/-- `tensorHom_apply` read through `tensorObjHomeomorph`, so that the pair on the right is a
point of the product space. Not `@[simp]`, since `simp` rewrites its left side by
`tensorHom_apply`. -/
theorem tensorObjHomeomorph_tensorHom_apply {W X Y Z : CompHaus.{u}} (f : W ⟶ X) (g : Y ⟶ Z)
    (p : ↑(W ⊗ Y)) : tensorObjHomeomorph X Z ((f ⊗ₘ g) p) = (f p.1, g p.2) :=
  (rfl)

@[simp]
theorem whiskerLeft_apply (X : CompHaus.{u}) {Y Z : CompHaus.{u}} (f : Y ⟶ Z) (p : ↑(X ⊗ Y)) :
    (X ◁ f) p = (p.1, f p.2) :=
  rfl

@[simp]
theorem whiskerRight_apply {Y Z : CompHaus.{u}} (f : Y ⟶ Z) (X : CompHaus.{u}) (p : ↑(Y ⊗ X)) :
    (f ▷ X) p = (f p.1, p.2) :=
  rfl

@[simp]
theorem fst_apply (X Y : CompHaus.{u}) (p : ↑(X ⊗ Y)) :
    CartesianMonoidalCategory.fst X Y p = p.1 :=
  rfl

@[simp]
theorem snd_apply (X Y : CompHaus.{u}) (p : ↑(X ⊗ Y)) :
    CartesianMonoidalCategory.snd X Y p = p.2 :=
  rfl

@[simp]
protected theorem lift_apply {X Y Z : CompHaus.{u}} (f : X ⟶ Y) (g : X ⟶ Z) (x : X) :
    CartesianMonoidalCategory.lift f g x = (f x, g x) :=
  rfl

end CompHaus

end
