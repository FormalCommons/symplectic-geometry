/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Coproducts of binary biproducts

In a category with zero morphisms and binary biproducts, let `A B : ι → C` be families that have
coproducts. Then the family `fun i ↦ A i ⊞ B i` has a coproduct, namely `(∐ A) ⊞ (∐ B)`, with the
inclusions `biprod.map (Sigma.ι A i) (Sigma.ι B i)`
(`CategoryTheory.Limits.isColimitCofanBiprodSigma`, `CategoryTheory.Limits.hasCoproduct_biprod`).

This is used to show that a mapping cone, whose terms are binary biproducts, has a total complex
when the source and target of the map have one.
-/

public section

noncomputable section

namespace CategoryTheory.Limits

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasBinaryBiproducts C] {ι : Type*}
  (A B : ι → C) [HasCoproduct A] [HasCoproduct B]

/-- The cofan of `fun i ↦ A i ⊞ B i` with point `(∐ A) ⊞ (∐ B)` and inclusions
`biprod.map (Sigma.ι A i) (Sigma.ι B i)`. -/
abbrev cofanBiprodSigma : Cofan fun i ↦ A i ⊞ B i :=
  Cofan.mk ((∐ A) ⊞ (∐ B)) fun i ↦ biprod.map (Sigma.ι A i) (Sigma.ι B i)

/-- `(∐ A) ⊞ (∐ B)` is a coproduct of the family `fun i ↦ A i ⊞ B i`. -/
def isColimitCofanBiprodSigma : IsColimit (cofanBiprodSigma A B) :=
  Cofan.IsColimit.mk _
    (fun s ↦ biprod.desc (Sigma.desc fun i ↦ biprod.inl ≫ s.inj i)
      (Sigma.desc fun i ↦ biprod.inr ≫ s.inj i))
    (fun s i ↦ by ext <;> simp)
    (fun s m hm ↦ biprod.hom_ext' _ _ (Sigma.hom_ext _ _ fun i ↦ by simp [← hm i])
      (Sigma.hom_ext _ _ fun i ↦ by simp [← hm i]))

/-- If two families `A` and `B` have coproducts, so does `fun i ↦ A i ⊞ B i`. -/
instance hasCoproduct_biprod : HasCoproduct fun i ↦ A i ⊞ B i :=
  ⟨⟨⟨_, isColimitCofanBiprodSigma A B⟩⟩⟩

end CategoryTheory.Limits

end

end
