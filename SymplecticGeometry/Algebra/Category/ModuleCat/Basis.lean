/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import SymplecticGeometry.LinearAlgebra.TensorProduct.Basis

/-!
# The scalar extension of a module of rank one as an object of `ModuleCat`

For a basis `b` of an `R`-module `M` indexed by `Unit` and an `R`-algebra `S`, the library's
`Module.Basis.baseChangeEquivSelf` identifies the scalar extension `S ⊗[R] M` with `S`. This file
records it as an isomorphism `ModuleCat.of S (S ⊗[R] M) ≅ ModuleCat.of S S` in `ModuleCat S`. When
`S` is commutative, the target is the monoidal unit `𝟙_ (ModuleCat S)` by definition, and the
isomorphism can be passed where an isomorphism with the unit is expected.

## Main declarations

* `Module.Basis.baseChangeIsoUnit`: the isomorphism of `ModuleCat S` given by
  `Module.Basis.baseChangeEquivSelf`, with its `hom` and `inv` lemmas.
* `Module.Basis.baseChangeIsoUnit_hom_comp_ofHom_toSpanSingleton`: a morphism of `ModuleCat S`
  given by an `S`-linear map `f` out of `S ⊗[R] M` is this isomorphism followed by
  `c ↦ c • f (1 ⊗ b ())`.
-/

public section

noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u

namespace Module.Basis

variable {R : Type*} {M : Type u} [CommSemiring R] [AddCommMonoid M] [Module R M]
  (S : Type u) [Ring S] [Algebra R S]

/-- For a basis `b` of `M` indexed by `Unit`, the isomorphism `S ⊗[R] M ≅ S` of `ModuleCat S`
given by the coordinate `Module.Basis.baseChangeEquivSelf` in the basis `1 ⊗ b ()`.

The target is written `ModuleCat.of S S`, which for commutative `S` is `𝟙_ (ModuleCat S)` by
definition, so that the `hom` and `inv` lemmas below are usable by `simp`. -/
def baseChangeIsoUnit (b : Basis Unit R M) : ModuleCat.of S (S ⊗[R] M) ≅ ModuleCat.of S S :=
  (b.baseChangeEquivSelf S).toModuleIso

/-- The forward map of `Module.Basis.baseChangeIsoUnit` is the coordinate
`Module.Basis.baseChangeEquivSelf`. -/
@[simp]
theorem baseChangeIsoUnit_hom (b : Basis Unit R M) :
    (b.baseChangeIsoUnit S).hom = ModuleCat.ofHom (b.baseChangeEquivSelf S).toLinearMap := by
  rw [baseChangeIsoUnit, LinearEquiv.toModuleIso_hom]

/-- The inverse map of `Module.Basis.baseChangeIsoUnit` is the inverse of the coordinate
`Module.Basis.baseChangeEquivSelf`. -/
@[simp]
theorem baseChangeIsoUnit_inv (b : Basis Unit R M) :
    (b.baseChangeIsoUnit S).inv = ModuleCat.ofHom (b.baseChangeEquivSelf S).symm.toLinearMap := by
  rw [baseChangeIsoUnit, LinearEquiv.toModuleIso_inv]

/-- A morphism of `ModuleCat S` given by an `S`-linear map `f` out of `S ⊗[R] M` is
`Module.Basis.baseChangeIsoUnit` followed by `c ↦ c • f (1 ⊗ b ())`. -/
theorem baseChangeIsoUnit_hom_comp_ofHom_toSpanSingleton {N : Type u} [AddCommGroup N]
    [Module S N] (b : Basis Unit R M) (f : S ⊗[R] M →ₗ[S] N) :
    (b.baseChangeIsoUnit S).hom ≫
        ModuleCat.ofHom (LinearMap.toSpanSingleton S N (f ((1 : S) ⊗ₜ[R] b ()))) =
      ModuleCat.ofHom f := by
  rw [baseChangeIsoUnit_hom, ← ModuleCat.ofHom_comp, toSpanSingleton_comp_baseChangeEquivSelf]

end Module.Basis

end
