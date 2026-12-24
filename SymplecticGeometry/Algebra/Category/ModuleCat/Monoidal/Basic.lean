/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# Linear equivalences out of a tensor product as isomorphisms out of the monoidal product

In the monoidal category `ModuleCat R`, the monoidal product `ModuleCat.of R M ⊗ ModuleCat.of R N`
is `ModuleCat.of R (M ⊗[R] N)` by definition. A linear equivalence `e : M ⊗[R] N ≃ₗ[R] P` is
therefore an isomorphism `ModuleCat.of R M ⊗ ModuleCat.of R N ≅ ModuleCat.of R P` whose source is
the monoidal product, which is what the monoidal and closed structures (`MonoidalClosed.pre`, the
currying of internal homs) expect. `LinearEquiv.toModuleIsoOfTensor` gives it that type once, so
that its users need not unfold `ModuleCat.of` and the monoidal product. Mathlib builds the
associator and the unitors of `ModuleCat R` from `LinearEquiv.toModuleIso` in the same way.

## Main definitions

* `LinearEquiv.toModuleIsoOfTensor`: a linear equivalence `M ⊗[R] N ≃ₗ[R] P` as an isomorphism
  `ModuleCat.of R M ⊗ ModuleCat.of R N ≅ ModuleCat.of R P`.

## Main statements

* `LinearEquiv.toModuleIsoOfTensor_def`: it is `e.toModuleIso`, so that other files can connect it
  to isomorphisms still written with `LinearEquiv.toModuleIso`.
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

end LinearEquiv

end
