/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Projection

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Linear maps out of a sum of complementary submodules

For complementary submodules `p` and `q` of `E`, Mathlib's
`LinearMap.ofIsComplProdEquiv h : ((p →ₗ F) × (q →ₗ F)) ≃ₗ (E →ₗ F)` glues a pair of linear
maps on `p` and on `q` into one on `E`. This file gives its value,
`LinearMap.ofIsComplProdEquiv_apply`: the equivalence sends `(φ, ψ)` to `ofIsCompl h φ ψ`, the
map that is `φ` on `p` and `ψ` on `q`.

It also extends an injective linear map `L : V₁ → W` into a finite-dimensional space to a
linear equivalence `V₁ × V₂ ≃ W`, for `V₂` of the complementary dimension
(`LinearMap.exists_linearEquiv_prod_apply_inl`), by Mathlib's `Submodule.prodEquivOfIsCompl` for
the range of `L` and a complement of it.
-/

public section

namespace LinearMap

variable {R : Type*} [CommRing R] {E : Type*} [AddCommGroup E] [Module R E]
  {F : Type*} [AddCommGroup F] [Module R F] {p q : Submodule R E}

/-- The equivalence `LinearMap.ofIsComplProdEquiv` glues a pair of linear maps on complementary
submodules into the linear map `ofIsCompl h φ.1 φ.2`. -/
@[simp]
theorem ofIsComplProdEquiv_apply (h : IsCompl p q) (φ : (p →ₗ[R] F) × (q →ₗ[R] F)) :
    ofIsComplProdEquiv h φ = ofIsCompl h φ.1 φ.2 :=
  rfl


section Extend

variable {K : Type*} [DivisionRing K] {V₁ V₂ W : Type*} [AddCommGroup V₁] [Module K V₁]
  [AddCommGroup V₂] [Module K V₂] [AddCommGroup W] [Module K W]
  [FiniteDimensional K V₂] [FiniteDimensional K W]

/-- An injective linear map `L : V₁ → W` into a finite-dimensional space extends, for any
finite-dimensional `V₂` of the complementary dimension, to a linear equivalence `V₁ × V₂ ≃ W`
that is `L` on `V₁ × 0`. -/
theorem exists_linearEquiv_prod_apply_inl {L : V₁ →ₗ[K] W} (hL : Function.Injective L)
    (hdim : Module.finrank K V₁ + Module.finrank K V₂ = Module.finrank K W) :
    ∃ P : (V₁ × V₂) ≃ₗ[K] W, ∀ a, P (a, 0) = L a := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range L)
  have hCdim : Module.finrank K V₂ = Module.finrank K C := by
    have h := Submodule.finrank_add_eq_of_isCompl hC
    rw [LinearMap.finrank_range_of_inj hL] at h
    omega
  refine ⟨((LinearEquiv.ofInjective L hL).prodCongr (LinearEquiv.ofFinrankEq _ _ hCdim)).trans
    (Submodule.prodEquivOfIsCompl _ _ hC), fun a ↦ ?_⟩
  simp

end Extend
end LinearMap

end
