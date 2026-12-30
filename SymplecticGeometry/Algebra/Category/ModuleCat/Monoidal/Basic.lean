/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Linear equivalences out of a tensor product as isomorphisms out of the monoidal product

In the monoidal category `ModuleCat R`, the monoidal product `ModuleCat.of R M ⊗ ModuleCat.of R N`
is `ModuleCat.of R (M ⊗[R] N)` by definition. A linear equivalence `e : M ⊗[R] N ≃ₗ[R] P` is
therefore an isomorphism `ModuleCat.of R M ⊗ ModuleCat.of R N ≅ ModuleCat.of R P` whose source is
the monoidal product, which is what the monoidal and closed structures (`MonoidalClosed.pre`, the
currying of internal homs) expect. `LinearEquiv.toModuleIsoOfTensor` gives it that type once, so
that its users need not unfold `ModuleCat.of` and the monoidal product. Mathlib builds the
associator and the unitors of `ModuleCat R` from `LinearEquiv.toModuleIso` in the same way.

For an `R`-algebra `A`, `LinearEquiv.baseChangeModuleIsoOfTensor` gives the base change of such
an `e` the same form:
`ModuleCat.of A (A ⊗[R] M) ⊗ ModuleCat.of A (A ⊗[R] N) ≅ ModuleCat.of A (A ⊗[R] P)`. It is stated
for any `R`, so that over `R = ℤ` it carries the module structure of the tensor product
`M ⊗[ℤ] N`, and not the `ℤ`-module structure of its additive group, which instance search finds
first when that tensor product is written over `ℤ`.

## Main definitions

* `LinearEquiv.toModuleIsoOfTensor`: a linear equivalence `M ⊗[R] N ≃ₗ[R] P` as an isomorphism
  `ModuleCat.of R M ⊗ ModuleCat.of R N ≅ ModuleCat.of R P`.
* `LinearEquiv.baseChangeModuleIsoOfTensor`: its base change to an `R`-algebra `A`, through
  `TensorProduct.AlgebraTensorModule.distribBaseChange`.

## Main statements

* `LinearEquiv.toModuleIsoOfTensor_def`: it is `e.toModuleIso`, so that other files can connect it
  to isomorphisms still written with `LinearEquiv.toModuleIso`.
* `LinearEquiv.baseChangeModuleIsoOfTensor_hom_tmul`: the base change sends `(a ⊗ m) ⊗ (b ⊗ n)` to
  `(a * b) ⊗ e (m ⊗ n)`.
-/

public section

universe u

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace LinearEquiv

variable {R : Type u} [CommRing R] {M N P : Type u} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- A linear equivalence `e : M ⊗[R] N ≃ₗ[R] P`, read as an isomorphism in `ModuleCat R` whose
source is the monoidal product `ModuleCat.of R M ⊗ ModuleCat.of R N`. -/
def toModuleIsoOfTensor (e : M ⊗[R] N ≃ₗ[R] P) :
    ModuleCat.of R M ⊗ ModuleCat.of R N ≅ ModuleCat.of R P :=
  e.toModuleIso

/-- `LinearEquiv.toModuleIsoOfTensor e` is `e.toModuleIso`, read at the monoidal-product source. -/
theorem toModuleIsoOfTensor_def (e : M ⊗[R] N ≃ₗ[R] P) :
    e.toModuleIsoOfTensor = e.toModuleIso :=
  (rfl)

/-- The forward map of `LinearEquiv.toModuleIsoOfTensor e` is `e`. -/
@[simp]
theorem toModuleIsoOfTensor_hom_hom (e : M ⊗[R] N ≃ₗ[R] P) :
    e.toModuleIsoOfTensor.hom.hom = e.toLinearMap :=
  (rfl)

/-- The inverse map of `LinearEquiv.toModuleIsoOfTensor e` is `e.symm`. -/
@[simp]
theorem toModuleIsoOfTensor_inv_hom (e : M ⊗[R] N ≃ₗ[R] P) :
    e.toModuleIsoOfTensor.inv.hom = e.symm.toLinearMap :=
  (rfl)


section BaseChange

variable {R : Type*} [CommSemiring R] (A : Type u) [CommRing A] [Algebra R A] {M N P : Type u}
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

/-- The base change to an `R`-algebra `A` of a linear equivalence `e : M ⊗[R] N ≃ₗ[R] P`, as an
isomorphism `ModuleCat.of A (A ⊗[R] M) ⊗ ModuleCat.of A (A ⊗[R] N) ≅ ModuleCat.of A (A ⊗[R] P)`
out of the monoidal product of `ModuleCat A`: the inverse of the distributivity of base change
over tensor products (`TensorProduct.AlgebraTensorModule.distribBaseChange`), then
`e.baseChange R A`; the first step is the `μIso` of Mathlib's monoidal structure on
`ModuleCat.extendScalars`. It sends `(a ⊗ m) ⊗ (b ⊗ n)` to `(a * b) ⊗ e (m ⊗ n)`
(`baseChangeModuleIsoOfTensor_hom_tmul`). -/
def baseChangeModuleIsoOfTensor (e : M ⊗[R] N ≃ₗ[R] P) :
    ModuleCat.of A (A ⊗[R] M) ⊗ ModuleCat.of A (A ⊗[R] N) ≅ ModuleCat.of A (A ⊗[R] P) :=
  ((TensorProduct.AlgebraTensorModule.distribBaseChange R A M N).symm ≪≫ₗ
    e.baseChange R A _ _).toModuleIsoOfTensor

theorem baseChangeModuleIsoOfTensor_def (e : M ⊗[R] N ≃ₗ[R] P) :
    e.baseChangeModuleIsoOfTensor A =
      ((TensorProduct.AlgebraTensorModule.distribBaseChange R A M N).symm ≪≫ₗ
        e.baseChange R A _ _).toModuleIsoOfTensor :=
  (rfl)

/-- `LinearEquiv.baseChangeModuleIsoOfTensor` sends `(a ⊗ m) ⊗ (b ⊗ n)` to
`(a * b) ⊗ e (m ⊗ n)`. -/
theorem baseChangeModuleIsoOfTensor_hom_tmul (e : M ⊗[R] N ≃ₗ[R] P) (a b : A) (m : M) (n : N) :
    (e.baseChangeModuleIsoOfTensor A).hom.hom ((a ⊗ₜ m) ⊗ₜ (b ⊗ₜ n)) = (a * b) ⊗ₜ e (m ⊗ₜ n) := by
  -- The monoidal product of `ModuleCat A` is `ModuleCat.of A` of the tensor product, so its
  -- pure tensors are those of the source of `distribBaseChange`.
  rw [baseChangeModuleIsoOfTensor_def, toModuleIsoOfTensor_hom_hom]
  exact (congrArg (e.baseChange R A _ _)
    (TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul R A m n a b)).trans
    (LinearEquiv.baseChange_tmul R A _ _ _ _)

end BaseChange
end LinearEquiv

end
