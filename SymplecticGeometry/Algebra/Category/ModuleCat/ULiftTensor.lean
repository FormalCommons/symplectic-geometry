/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.TensorMk
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit

/-!
# Associativity, commutativity and unit of the multiplication of `ULift R`

Tau Ceti's `ModuleCat.uliftTensorSelfIso R` identifies `ULift R ⊗ ULift R` with `ULift R` by
`a ⊗ b ↦ a * b`. This multiplication is associative as a morphism of `ModuleCat R`
(`ModuleCat.uliftTensorSelfIso_hom_assoc`): the two ways of multiplying three factors agree after
the associator of the tensor product. It is commutative
(`ModuleCat.braiding_hom_uliftTensorSelfIso_hom`): composing it with the braiding does not change
it; the proof follows Tau Ceti's `TauCeti.integralCoeffMul_comm`, the same statement for the
multiplication of `ℤ`. It has `1` as a right unit
(`ModuleCat.rightUnitor_inv_whiskerLeft_uliftTensorSelfIso_hom`): `a ↦ a ⊗ 1 ↦ a * 1` is the
identity. Its proof evaluates `a ↦ a ⊗ 1` with Tau Ceti's
`TauCeti.ModuleCat.rightUnitor_inv_whiskerLeft_toSpanSingleton_apply`. It also has `1` as a left
unit (`ModuleCat.leftUnitor_inv_whiskerRight_uliftTensorSelfIso_hom`): `a ↦ 1 ⊗ a ↦ 1 * a` is the
identity.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe u

namespace ModuleCat

variable (R : Type u) [CommRing R]

/-- The multiplication `ULift R ⊗ ULift R ⟶ ULift R` of `ModuleCat.uliftTensorSelfIso` is
associative: `(a * b) * c = a * (b * c)`, after the associator of the tensor product. -/
theorem uliftTensorSelfIso_hom_assoc :
    ((uliftTensorSelfIso R).hom ▷ of R (ULift.{u} R)) ≫ (uliftTensorSelfIso R).hom =
      (α_ _ _ _).hom ≫ (of R (ULift.{u} R) ◁ (uliftTensorSelfIso R).hom) ≫
        (uliftTensorSelfIso R).hom := by
  refine MonoidalCategory.tensor_ext₃' fun a b c ↦ ?_
  -- the whiskerings and the associator act on pure tensors by definition
  -- (`ModuleCat.MonoidalCategory.whiskerRight_apply` and its neighbours), which `simp` does not
  -- see through the carrier of `ModuleCat.of R (ULift R)`
  change (uliftTensorSelfIso R).hom ((uliftTensorSelfIso R).hom (a ⊗ₜ b) ⊗ₜ c) =
    (uliftTensorSelfIso R).hom (a ⊗ₜ (uliftTensorSelfIso R).hom (b ⊗ₜ c))
  rw [uliftTensorSelfIso_hom_tmul R a b, uliftTensorSelfIso_hom_tmul R b c,
    uliftTensorSelfIso_hom_tmul, uliftTensorSelfIso_hom_tmul]
  exact congrArg ULift.up (mul_assoc _ _ _)

/-- The multiplication `ULift R ⊗ ULift R ⟶ ULift R` of `ModuleCat.uliftTensorSelfIso` is
commutative: composed with the braiding of the tensor product it is unchanged, `b * a = a * b`. -/
theorem braiding_hom_uliftTensorSelfIso_hom :
    (β_ (of R (ULift.{u} R)) (of R (ULift.{u} R))).hom ≫ (uliftTensorSelfIso R).hom =
      (uliftTensorSelfIso R).hom := by
  refine MonoidalCategory.tensor_ext fun a b ↦ ?_
  rw [hom_comp, LinearMap.comp_apply, ModuleCat.MonoidalCategory.braiding_hom_apply,
    uliftTensorSelfIso_hom_tmul, uliftTensorSelfIso_hom_tmul, mul_comm]

/-- The multiplication `ULift R ⊗ ULift R ⟶ ULift R` of `ModuleCat.uliftTensorSelfIso` has `1` as
a right unit: `a ↦ a ⊗ 1 ↦ a * 1` is the identity of `ULift R`. -/
theorem rightUnitor_inv_whiskerLeft_uliftTensorSelfIso_hom :
    ((ρ_ (of R (ULift.{u} R))).inv ≫
        of R (ULift.{u} R) ◁ ofHom (ULift.moduleEquiv.symm : R ≃ₗ[R] ULift.{u} R).toLinearMap) ≫
      (uliftTensorSelfIso R).hom = 𝟙 _ := by
  have h : (ULift.moduleEquiv.symm : R ≃ₗ[R] ULift.{u} R).toLinearMap =
      LinearMap.toSpanSingleton R (of R (ULift.{u} R)) (ULift.up 1) :=
    LinearMap.ext_ring (by simp)
  refine hom_ext (LinearMap.ext fun a ↦ ?_)
  rw [h, ConcreteCategory.comp_apply,
    TauCeti.ModuleCat.rightUnitor_inv_whiskerLeft_toSpanSingleton_apply,
    uliftTensorSelfIso_hom_tmul, mul_one, hom_id, LinearMap.id_apply]

/-- The multiplication `ULift R ⊗ ULift R ⟶ ULift R` of `ModuleCat.uliftTensorSelfIso` has `1` as
a left unit: `a ↦ 1 ⊗ a ↦ 1 * a` is the identity of `ULift R`. -/
theorem leftUnitor_inv_whiskerRight_uliftTensorSelfIso_hom :
    ((λ_ (of R (ULift.{u} R))).inv ≫
        ofHom (ULift.moduleEquiv.symm : R ≃ₗ[R] ULift.{u} R).toLinearMap ▷ of R (ULift.{u} R)) ≫
      (uliftTensorSelfIso R).hom = 𝟙 _ := by
  refine hom_ext (LinearMap.ext fun a ↦ ?_)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    MonoidalCategory.leftUnitor_inv_apply, MonoidalCategory.whiskerRight_apply,
    uliftTensorSelfIso_hom_tmul]
  simp

end ModuleCat
