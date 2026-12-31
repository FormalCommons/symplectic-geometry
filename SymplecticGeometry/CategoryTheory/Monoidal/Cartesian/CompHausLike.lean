/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Category.CompHausLike.Cartesian

/-!
# Points of the cartesian monoidal structure on `CompHausLike P`

When the predicate `P` holds for binary products and for the one-point space, Mathlib's
`CompHausLike.cartesianMonoidalCategory` makes `CompHausLike P` a cartesian monoidal category, with
the product of spaces as tensor product. Mathlib keeps it a definition, and makes it an instance
for `LightProfinite`; this library makes it one for `CompHaus`. This file computes the structure
morphisms on points, for every such `P`, under that structure.

The underlying space of `A ⊗ B` is `A × B` only up to unfolding the structure: the homeomorphism
`CompHausLike.tensorObjHomeomorph` names this identification. The lemmas
`CompHausLike.tensorHom_apply`, `CompHausLike.whiskerLeft_apply`,
`CompHausLike.whiskerRight_apply`, the unitor and associator lemmas,
`CompHausLike.fst_apply`, `CompHausLike.snd_apply` and `CompHausLike.lift_apply` compute the tensor
product of morphisms, the whiskerings, the unitors, the associator, the projections and the lifts
on points. The lemmas that compute the inverse unitors and the associator as pairs are not
`@[simp]`, since `simp` could not go on from such a pair; `simp` instead uses the lemmas for
their components, such as `CompHausLike.associator_hom_apply_1`, as Mathlib does for `TopCat`.
They are adapted from `TopCat.tensor_apply` and its neighbours in
`Mathlib/Topology/Category/TopCat/Monoidal.lean`, and from `FintypeCat.tensorHom_apply` and its
neighbours in Tau Ceti's `TauCeti/CategoryTheory/Monoidal/Cartesian/FintypeCat.lean`.
-/

public section

universe u

open CategoryTheory MonoidalCategory

namespace CompHausLike

variable {P : TopCat.{u} → Prop} [∀ X Y : CompHausLike.{u} P, HasProp P (X × Y)]
  [HasProp P PUnit.{u + 1}]

attribute [local instance] cartesianMonoidalCategory

/-- The underlying space of the tensor product `A ⊗ B` in `CompHausLike P` is the product space
`A × B`. -/
noncomputable def tensorObjHomeomorph (A B : CompHausLike.{u} P) : ↑(A ⊗ B) ≃ₜ A × B :=
  Homeomorph.refl _

@[simp]
theorem tensorObjHomeomorph_apply (A B : CompHausLike.{u} P) (p : ↑(A ⊗ B)) :
    tensorObjHomeomorph A B p = (p.1, p.2) :=
  (rfl)

/-- `tensorObjHomeomorph_apply` for a pair `(a, b)` of the product space, read as a point of
`A ⊗ B`; `simp` needs it once `tensorHom_apply` has turned a point of `A ⊗ B` into such a pair. -/
@[simp]
theorem tensorObjHomeomorph_apply_mk (A B : CompHausLike.{u} P) (a : A) (b : B) :
    tensorObjHomeomorph A B (a, b) = (a, b) :=
  (rfl)

@[simp]
theorem fst_tensorObjHomeomorph_symm_apply (A B : CompHausLike.{u} P) (x : A × B) :
    ((tensorObjHomeomorph A B).symm x).1 = x.1 :=
  (rfl)

@[simp]
theorem snd_tensorObjHomeomorph_symm_apply (A B : CompHausLike.{u} P) (x : A × B) :
    ((tensorObjHomeomorph A B).symm x).2 = x.2 :=
  (rfl)

@[simp]
theorem tensorHom_apply {W X Y Z : CompHausLike.{u} P} (f : W ⟶ X) (g : Y ⟶ Z) (p : ↑(W ⊗ Y)) :
    (f ⊗ₘ g) p = (f p.1, g p.2) :=
  rfl

@[simp]
theorem whiskerLeft_apply (X : CompHausLike.{u} P) {Y Z : CompHausLike.{u} P} (f : Y ⟶ Z)
    (p : ↑(X ⊗ Y)) :
    (X ◁ f) p = (p.1, f p.2) :=
  rfl

@[simp]
theorem whiskerRight_apply {Y Z : CompHausLike.{u} P} (f : Y ⟶ Z) (X : CompHausLike.{u} P)
    (p : ↑(Y ⊗ X)) :
    (f ▷ X) p = (f p.1, p.2) :=
  rfl

@[simp]
theorem leftUnitor_hom_apply {X : CompHausLike.{u} P} (p : ↑(𝟙_ (CompHausLike.{u} P) ⊗ X)) :
    (λ_ X).hom p = p.2 :=
  rfl

theorem leftUnitor_inv_apply {X : CompHausLike.{u} P} (x : X) :
    (λ_ X).inv x = (PUnit.unit, x) :=
  rfl

@[simp]
theorem rightUnitor_hom_apply {X : CompHausLike.{u} P} (p : ↑(X ⊗ 𝟙_ (CompHausLike.{u} P))) :
    (ρ_ X).hom p = p.1 :=
  rfl

theorem rightUnitor_inv_apply {X : CompHausLike.{u} P} (x : X) :
    (ρ_ X).inv x = (x, PUnit.unit) :=
  rfl

theorem associator_hom_apply {X Y Z : CompHausLike.{u} P} (p : ↑((X ⊗ Y) ⊗ Z)) :
    (α_ X Y Z).hom p = (p.1.1, (p.1.2, p.2)) :=
  rfl

theorem associator_inv_apply {X Y Z : CompHausLike.{u} P} (p : ↑(X ⊗ (Y ⊗ Z))) :
    (α_ X Y Z).inv p = ((p.1, p.2.1), p.2.2) :=
  rfl

@[simp]
theorem leftUnitor_inv_apply_2 {X : CompHausLike.{u} P} (x : X) :
    ((λ_ X).inv x).2 = x :=
  rfl

@[simp]
theorem rightUnitor_inv_apply_1 {X : CompHausLike.{u} P} (x : X) :
    ((ρ_ X).inv x).1 = x :=
  rfl

/-- The inverse left unitor recovers a point `p` of `𝟙_ ⊗ X` from its second component. With
`leftUnitor_hom_apply`, it lets `simp` close `(λ_ X).inv ((λ_ X).hom p) = p`. -/
@[simp]
theorem leftUnitor_inv_apply_snd_self {X : CompHausLike.{u} P}
    (p : ↑(𝟙_ (CompHausLike.{u} P) ⊗ X)) :
    (λ_ X).inv p.2 = p :=
  rfl

/-- The inverse right unitor recovers a point `p` of `X ⊗ 𝟙_` from its first component. With
`rightUnitor_hom_apply`, it lets `simp` close `(ρ_ X).inv ((ρ_ X).hom p) = p`. -/
@[simp]
theorem rightUnitor_inv_apply_fst_self {X : CompHausLike.{u} P}
    (p : ↑(X ⊗ 𝟙_ (CompHausLike.{u} P))) :
    (ρ_ X).inv p.1 = p :=
  rfl

@[simp]
theorem associator_hom_apply_1 {X Y Z : CompHausLike.{u} P} (p : ↑((X ⊗ Y) ⊗ Z)) :
    ((α_ X Y Z).hom p).1 = p.1.1 :=
  rfl

@[simp]
theorem associator_hom_apply_2_1 {X Y Z : CompHausLike.{u} P} (p : ↑((X ⊗ Y) ⊗ Z)) :
    ((α_ X Y Z).hom p).2.1 = p.1.2 :=
  rfl

@[simp]
theorem associator_hom_apply_2_2 {X Y Z : CompHausLike.{u} P} (p : ↑((X ⊗ Y) ⊗ Z)) :
    ((α_ X Y Z).hom p).2.2 = p.2 :=
  rfl

@[simp]
theorem associator_inv_apply_1_1 {X Y Z : CompHausLike.{u} P} (p : ↑(X ⊗ (Y ⊗ Z))) :
    ((α_ X Y Z).inv p).1.1 = p.1 :=
  rfl

@[simp]
theorem associator_inv_apply_1_2 {X Y Z : CompHausLike.{u} P} (p : ↑(X ⊗ (Y ⊗ Z))) :
    ((α_ X Y Z).inv p).1.2 = p.2.1 :=
  rfl

@[simp]
theorem associator_inv_apply_2 {X Y Z : CompHausLike.{u} P} (p : ↑(X ⊗ (Y ⊗ Z))) :
    ((α_ X Y Z).inv p).2 = p.2.2 :=
  rfl

@[simp]
theorem fst_apply (X Y : CompHausLike.{u} P) (p : ↑(X ⊗ Y)) :
    CartesianMonoidalCategory.fst X Y p = p.1 :=
  rfl

@[simp]
theorem snd_apply (X Y : CompHausLike.{u} P) (p : ↑(X ⊗ Y)) :
    CartesianMonoidalCategory.snd X Y p = p.2 :=
  rfl

@[simp]
protected theorem lift_apply {X Y Z : CompHausLike.{u} P} (f : X ⟶ Y) (g : X ⟶ Z) (x : X) :
    CartesianMonoidalCategory.lift f g x = (f x, g x) :=
  rfl

end CompHausLike

end
