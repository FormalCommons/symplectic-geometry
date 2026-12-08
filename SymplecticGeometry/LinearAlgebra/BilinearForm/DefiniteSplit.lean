/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Definite splittings of a real bilinear form along a subspace and a linear map

`LinearMap.BilinForm.HasDefiniteSplit T j H` says that a real bilinear form `H` on `V` splits
along a subspace `T` and a linear map `j : V → V`: some `j`-invariant complement `C₁` of
`T ⊔ j T` is such that `H` is negative definite on `T`, positive definite on `j T ⊔ C₁`, and
`H v w = 0` for `v ∈ T` and `w ∈ j T ⊔ C₁`. Definiteness is stated, as in Tau Ceti's Morse
theory (`TauCeti.finrank_le_manifoldMorseIndex_of_negDef_criticalHessian`), by
`QuadraticMap.PosDef` of the restriction of `-H.toQuadraticMap` or of `H.toQuadraticMap`.

This is the shape of the Hessian at the centre of a Weinstein handle whose core has tangent
space `T`, for `j` the almost complex structure there.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §12.5.
-/

public section

namespace LinearMap.BilinForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A real bilinear form `H` on `V` *splits definitely* along a subspace `T` and a linear map
`j : V → V` if some `j`-invariant subspace `C₁` is a complement of `T ⊔ j T` such that `H` is
negative definite on `T`, positive definite on `j T ⊔ C₁`, and `H v w = 0` for `v ∈ T` and
`w ∈ j T ⊔ C₁`. -/
def HasDefiniteSplit (T : Submodule ℝ V) (j : V →ₗ[ℝ] V) (H : LinearMap.BilinForm ℝ V) : Prop :=
  ∃ C₁ : Submodule ℝ V, (∀ v ∈ C₁, j v ∈ C₁) ∧ IsCompl (T ⊔ T.map j) C₁ ∧
    ((-H.toQuadraticMap).restrict T).PosDef ∧
    (H.toQuadraticMap.restrict (T.map j ⊔ C₁)).PosDef ∧
    ∀ v ∈ T, ∀ w ∈ T.map j ⊔ C₁, H v w = 0

theorem hasDefiniteSplit_def {T : Submodule ℝ V} {j : V →ₗ[ℝ] V}
    {H : LinearMap.BilinForm ℝ V} :
    HasDefiniteSplit T j H ↔
      ∃ C₁ : Submodule ℝ V, (∀ v ∈ C₁, j v ∈ C₁) ∧ IsCompl (T ⊔ T.map j) C₁ ∧
        ((-H.toQuadraticMap).restrict T).PosDef ∧
        (H.toQuadraticMap.restrict (T.map j ⊔ C₁)).PosDef ∧
        ∀ v ∈ T, ∀ w ∈ T.map j ⊔ C₁, H v w = 0 :=
  Iff.rfl

end LinearMap.BilinForm

end
