/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.CategoryTheory.Monoidal.Mon
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.TensorMk
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit

/-!
# `ULift R` as a commutative monoid object of `ModuleCat R`

Tau Ceti's `ModuleCat.uliftTensorSelfIso R` identifies `ULift R ⊗ ULift R` with `ULift R` by
`a ⊗ b ↦ a * b`. This file makes `ModuleCat.of R (ULift R)` a monoid object of `ModuleCat R`
(`ModuleCat.instMonObjULift`), with this multiplication and with the unit `R ⟶ ULift R`,
`a ↦ ULift.up a`, and shows that it is commutative (`ModuleCat.instIsCommMonObjULift`). Mathlib's
API of monoid objects (`MonObj.mul_assoc`, `MonObj.one_mul`, `MonObj.mul_one`,
`IsCommMonObj.mul_comm` and their `reassoc` forms) then applies to `(uliftTensorSelfIso R).hom`,
which is `μ` by definition (`ModuleCat.mul_ulift`). The unit laws and the commutativity are also
stated for `(uliftTensorSelfIso R).hom` itself
(`ModuleCat.whiskerLeft_one_ulift_uliftTensorSelfIso_hom`,
`ModuleCat.one_ulift_whiskerRight_uliftTensorSelfIso_hom`,
`ModuleCat.braiding_uliftTensorSelfIso_hom`), so that they apply without rewriting it to `μ`, and
`ModuleCat.hom_one_ulift` gives the values of the unit. Its inverse `a ↦ 1 ⊗ a`, the diagonal of
cup products with coefficients `ULift R`, is therefore cocommutative
(`ModuleCat.uliftTensorSelfIso_inv_braiding`).

Mathlib's `ModuleCat.MonModuleEquivalenceAlgebra.inverseObj` gives `ModuleCat.of R A` a monoid
structure for every `R`-algebra `A`, but its multiplication is `LinearMap.mul'`, which agrees with
`(uliftTensorSelfIso R).hom` only after evaluation on pure tensors; the structure here has
`(uliftTensorSelfIso R).hom` itself as multiplication, so that the many morphisms built from it
are its `μ` without rewriting.

The proof of commutativity follows Tau Ceti's `TauCeti.integralCoeffMul_comm`, the same statement
for the multiplication of `ℤ`. The right unit law evaluates `a ↦ a ⊗ 1` with Tau Ceti's
`TauCeti.ModuleCat.rightUnitor_inv_whiskerLeft_toSpanSingleton_apply`, and the associativity law
is Tau Ceti's `ModuleCat.uliftTensorSelfIso_hom_assoc`.
-/

public section

open CategoryTheory MonoidalCategory MonObj
open scoped TensorProduct

universe u

namespace ModuleCat

variable (R : Type u) [CommRing R]

/-- `ULift R` is a monoid object of `ModuleCat R`: its multiplication is
`(uliftTensorSelfIso R).hom`, `a ⊗ b ↦ a * b`, and its unit is `R ⟶ ULift R`, `a ↦ ULift.up a`. -/
instance instMonObjULift : MonObj (of R (ULift.{u} R)) where
  one := ofHom (ULift.moduleEquiv.symm : R ≃ₗ[R] ULift.{u} R).toLinearMap
  mul := (uliftTensorSelfIso R).hom
  one_mul := by
    refine MonoidalCategory.tensor_ext fun a b ↦ ?_
    -- the whiskering acts on pure tensors by definition, which `simp` does not see through the
    -- carrier of `𝟙_ (ModuleCat R)`
    change (uliftTensorSelfIso R).hom (ULift.up a ⊗ₜ b) = (λ_ (of R (ULift.{u} R))).hom (a ⊗ₜ b)
    rw [uliftTensorSelfIso_hom_tmul, MonoidalCategory.leftUnitor_hom_apply]
    exact ULift.ext (by rw [ULift.smul_down, smul_eq_mul])
  mul_one := by
    -- `ULift.up 1` rather than `1`, so that the product below is `a.down * 1` for `mul_one`.
    have h : (ULift.moduleEquiv.symm : R ≃ₗ[R] ULift.{u} R).toLinearMap =
        LinearMap.toSpanSingleton R (of R (ULift.{u} R)) (ULift.up 1) :=
      LinearMap.ext_ring (by simp)
    rw [← cancel_epi (ρ_ (of R (ULift.{u} R))).inv, Iso.inv_hom_id, ← Category.assoc]
    refine hom_ext (LinearMap.ext fun a ↦ ?_)
    rw [h, ConcreteCategory.comp_apply,
      TauCeti.ModuleCat.rightUnitor_inv_whiskerLeft_toSpanSingleton_apply,
      uliftTensorSelfIso_hom_tmul, _root_.mul_one, hom_id, LinearMap.id_apply]
  mul_assoc := uliftTensorSelfIso_hom_assoc R

/-- The multiplication of the monoid object `ULift R` is `(uliftTensorSelfIso R).hom`. -/
theorem mul_ulift : μ[of R (ULift.{u} R)] = (uliftTensorSelfIso R).hom := (rfl)

/-- The unit of the monoid object `ULift R` is `R ⟶ ULift R`, `a ↦ ULift.up a`. -/
theorem one_ulift :
    η[of R (ULift.{u} R)] = ofHom (ULift.moduleEquiv.symm : R ≃ₗ[R] ULift.{u} R).toLinearMap :=
  (rfl)

/-- The linear map underlying the unit of the monoid object `ULift R` is `a ↦ ULift.up a`. It is
stated for the linear map rather than for its values so that `simp` finds it: a value `η a` is
met with `a` in the carrier of `𝟙_ (ModuleCat R)`. -/
@[simp]
theorem hom_one_ulift :
    η[of R (ULift.{u} R)].hom = (ULift.moduleEquiv.symm : R ≃ₗ[R] ULift.{u} R).toLinearMap :=
  (rfl)

/-- The right unit law of the product `a ⊗ b ↦ a * b` of `ULift R`: the product of `a` with the
unit `ULift.up 1` on the right is `a`. -/
@[reassoc (attr := simp)]
theorem whiskerLeft_one_ulift_uliftTensorSelfIso_hom :
    of R (ULift.{u} R) ◁ η[of R (ULift.{u} R)] ≫ (uliftTensorSelfIso R).hom = (ρ_ _).hom :=
  MonObj.mul_one _

/-- The left unit law of the product `a ⊗ b ↦ a * b` of `ULift R`: the product of the unit
`ULift.up 1` with `a` on the left is `a`. -/
@[reassoc (attr := simp)]
theorem one_ulift_whiskerRight_uliftTensorSelfIso_hom :
    η[of R (ULift.{u} R)] ▷ of R (ULift.{u} R) ≫ (uliftTensorSelfIso R).hom = (λ_ _).hom :=
  MonObj.one_mul _

/-- The monoid object `ULift R` of `ModuleCat R` is commutative: `b * a = a * b`. -/
instance instIsCommMonObjULift : IsCommMonObj (of R (ULift.{u} R)) where
  mul_comm := by
    refine MonoidalCategory.tensor_ext fun a b ↦ ?_
    rw [mul_ulift, hom_comp, LinearMap.comp_apply,
      ModuleCat.MonoidalCategory.braiding_hom_apply, uliftTensorSelfIso_hom_tmul,
      uliftTensorSelfIso_hom_tmul, _root_.mul_comm]

/-- The product `a ⊗ b ↦ a * b` of `ULift R` is commutative: preceded by the braiding it is
unchanged. -/
@[reassoc (attr := simp)]
theorem braiding_uliftTensorSelfIso_hom :
    (β_ _ _).hom ≫ (uliftTensorSelfIso R).hom = (uliftTensorSelfIso R).hom :=
  IsCommMonObj.mul_comm _

/-- The inverse `a ↦ 1 ⊗ a` of the multiplication of `ULift R` is cocommutative: followed by the
braiding it is unchanged. -/
@[reassoc (attr := simp)]
theorem uliftTensorSelfIso_inv_braiding :
    (uliftTensorSelfIso R).inv ≫ (β_ _ _).hom = (uliftTensorSelfIso R).inv := by
  rw [Iso.inv_comp_eq, Iso.eq_comp_inv, braiding_uliftTensorSelfIso_hom]

end ModuleCat
