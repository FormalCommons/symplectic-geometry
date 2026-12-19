/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.Order.Category.PartOrd

/-!
# The cartesian monoidal structure on `PartOrd`

The category `PartOrd` of partial orders and monotone maps has finite products: the one-point
order `PUnit` is terminal, and the product of `X` and `Y` is `X × Y` with the product order and
the monotone projections `OrderHom.fst` and `OrderHom.snd`. This file makes them a
`CartesianMonoidalCategory PartOrd` instance, so that `X ⊗ Y` is `PartOrd.of (X × Y)`. It then
computes pointwise the tensor product of morphisms, the whiskerings, the projections, the lifts,
the unitors, the associator and the braiding, so that identities of monotone maps can be checked
by `ext` and `simp`.

The binary fan `PartOrd.prodBinaryFan` is reducible, so that the underlying type of `X ⊗ Y`
unfolds to `X × Y` at reducible transparency. Without that, `simp` would neither apply the
pointwise lemmas to a pair `(x, y)` nor close a goal `(a, b) = (a, b)` stated in `↑(X ⊗ Y)`.

## Evaluating named morphisms

For a named morphism `f : PartOrd.of X ⟶ PartOrd.of Y`, such as one defined by `PartOrd.ofHom`,
an evaluation lemma `f x = …` marked `@[simp]` is never used by `simp`, whatever the type of
`x`. The type arguments of `DFunLike.coe` in its left side contain the carrier
`(PartOrd.of X).carrier`. Lean computes the keys of simp lemmas without reducing projections, so
the key keeps that projection, while it looks up the goal with projections reduced, where the
same position reads `X`; the two keys never meet. (`simp -proj` does use the lemma.)

So state such a lemma for the underlying monotone map instead, as a `@[simp]` lemma
`f.hom = g` with `g : X →o Y`. Its left side `ConcreteCategory.hom f` has the objects, not
their carriers, in its key. Once `simp` has rewritten it, the lemmas of `OrderHom` evaluate
`g`, such as `OrderHom.coe_mk` for a structure `{ toFun := …, monotone' := … }`. That lemma
applies only if the proof in the field `monotone'` has the type `Monotone _` itself, not the
unfolded `∀ a b, a ≤ b → …` of a bare `fun`; a named lemma such as `monotone_fst`, or
`show Monotone _ from …`, gives it.

The construction follows Mathlib's `CartesianMonoidalCategory` instance on `TopCat`
(`Mathlib/Topology/Category/TopCat/Monoidal.lean`), and the pointwise lemmas are adapted from
`TopCat.tensor_apply`, `TopCat.associator_hom_apply` and their neighbours there.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

namespace PartOrd

/-- The one-point order `PUnit` is a terminal object of `PartOrd`. -/
def isTerminalPUnit : IsTerminal (PartOrd.of PUnit.{u + 1}) :=
  IsTerminal.ofUniqueHom (fun X ↦ ofHom (OrderHom.const X PUnit.unit)) fun _ _ ↦ rfl

/-- The binary fan in `PartOrd` given by the product order on `X × Y` and the two monotone
projections. It is reducible, so that the underlying type of `X ⊗ Y` is `X × Y` up to reducible
unfolding. -/
abbrev prodBinaryFan (X Y : PartOrd.{u}) : BinaryFan X Y :=
  BinaryFan.mk (P := PartOrd.of (X × Y)) (ofHom OrderHom.fst) (ofHom OrderHom.snd)

/-- The product order with its projections is a product in `PartOrd`. -/
def prodBinaryFanIsLimit (X Y : PartOrd.{u}) : IsLimit (prodBinaryFan X Y) :=
  BinaryFan.isLimitMk (fun s ↦ ofHom (s.fst.hom.prod s.snd.hom)) (fun _ ↦ rfl) (fun _ ↦ rfl)
    fun _ _ h₁ h₂ ↦ by
      ext x
      exacts [congr($h₁ x), congr($h₂ x)]

instance : CartesianMonoidalCategory PartOrd.{u} :=
  .ofChosenFiniteProducts ⟨_, isTerminalPUnit⟩
    (fun X Y ↦ ⟨prodBinaryFan X Y, prodBinaryFanIsLimit X Y⟩)

instance : BraidedCategory PartOrd.{u} := .ofCartesianMonoidalCategory

/-- The underlying type of `X ⊗ Y` is `X × Y`. Not `@[simp]`, to avoid rewriting in types. -/
theorem coe_tensorObj (X Y : PartOrd.{u}) : (X ⊗ Y : PartOrd.{u}) = (X × Y : Type u) :=
  rfl

/-- The underlying type of the unit `𝟙_ PartOrd` is `PUnit`. Not `@[simp]`, to avoid rewriting
in types. -/
theorem coe_tensorUnit : (𝟙_ PartOrd.{u} : PartOrd.{u}) = PUnit.{u + 1} :=
  rfl

/-- The order on `X ⊗ Y` is the product order. -/
@[simp]
theorem tensorObj_le_iff {X Y : PartOrd.{u}} {p q : ↑(X ⊗ Y)} : p ≤ q ↔ p.1 ≤ q.1 ∧ p.2 ≤ q.2 :=
  Iff.rfl

@[simp]
theorem tensorHom_apply {W X Y Z : PartOrd.{u}} (f : W ⟶ X) (g : Y ⟶ Z) (p : ↑(W ⊗ Y)) :
    (f ⊗ₘ g) p = (f p.1, g p.2) :=
  rfl

@[simp]
theorem whiskerLeft_apply (X : PartOrd.{u}) {Y Z : PartOrd.{u}} (f : Y ⟶ Z) (p : ↑(X ⊗ Y)) :
    (X ◁ f) p = (p.1, f p.2) :=
  rfl

@[simp]
theorem whiskerRight_apply {Y Z : PartOrd.{u}} (f : Y ⟶ Z) (X : PartOrd.{u}) (p : ↑(Y ⊗ X)) :
    (f ▷ X) p = (f p.1, p.2) :=
  rfl

@[simp]
theorem fst_apply (X Y : PartOrd.{u}) (p : ↑(X ⊗ Y)) :
    CartesianMonoidalCategory.fst X Y p = p.1 :=
  rfl

@[simp]
theorem snd_apply (X Y : PartOrd.{u}) (p : ↑(X ⊗ Y)) :
    CartesianMonoidalCategory.snd X Y p = p.2 :=
  rfl

@[simp]
protected theorem lift_apply {X Y Z : PartOrd.{u}} (f : X ⟶ Y) (g : X ⟶ Z) (x : X) :
    CartesianMonoidalCategory.lift f g x = (f x, g x) :=
  rfl

@[simp]
theorem toUnit_apply (X : PartOrd.{u}) (x : X) :
    CartesianMonoidalCategory.toUnit X x = PUnit.unit :=
  rfl

@[simp]
theorem leftUnitor_hom_apply (X : PartOrd.{u}) (p : ↑(𝟙_ PartOrd.{u} ⊗ X)) :
    (λ_ X).hom p = p.2 :=
  rfl

@[simp]
theorem leftUnitor_inv_apply (X : PartOrd.{u}) (x : X) :
    (λ_ X).inv x = (PUnit.unit, x) :=
  rfl

@[simp]
theorem rightUnitor_hom_apply (X : PartOrd.{u}) (p : ↑(X ⊗ 𝟙_ PartOrd.{u})) :
    (ρ_ X).hom p = p.1 :=
  rfl

@[simp]
theorem rightUnitor_inv_apply (X : PartOrd.{u}) (x : X) :
    (ρ_ X).inv x = (x, PUnit.unit) :=
  rfl

@[simp]
theorem associator_hom_apply (X Y Z : PartOrd.{u}) (p : ↑((X ⊗ Y) ⊗ Z)) :
    (α_ X Y Z).hom p = (p.1.1, p.1.2, p.2) :=
  rfl

@[simp]
theorem associator_inv_apply (X Y Z : PartOrd.{u}) (p : ↑(X ⊗ (Y ⊗ Z))) :
    (α_ X Y Z).inv p = ((p.1, p.2.1), p.2.2) :=
  rfl

@[simp]
theorem braiding_hom_apply (X Y : PartOrd.{u}) (p : ↑(X ⊗ Y)) :
    (β_ X Y).hom p = (p.2, p.1) :=
  rfl

@[simp]
theorem braiding_inv_apply (X Y : PartOrd.{u}) (p : ↑(Y ⊗ X)) :
    (β_ X Y).inv p = (p.2, p.1) :=
  rfl

end PartOrd

end

