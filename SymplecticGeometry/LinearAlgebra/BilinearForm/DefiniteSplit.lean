/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import SymplecticGeometry.LinearAlgebra.Complex.Span
import TauCeti.LinearAlgebra.Complex.Module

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

On a complex module, with `j` multiplication by `i`, the complement can be taken complex:
`LinearMap.BilinForm.hasDefiniteSplit_lsmul_I_iff` states the split with a complex complement
`C` of the complex span of `T` and the real span of `i • T ∪ C`.

## Main results

* `LinearMap.BilinForm.hasDefiniteSplit_lsmul_I_iff`: the split along multiplication by `i`,
  with a complex complement.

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


section Complex

open scoped Pointwise

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

/-- **The definite split along multiplication by `i`.** On a complex module, a real bilinear
form `H` splits definitely along a real subspace `T` and multiplication by `i` if and only if
some complex complement `C` of the complex span of `T` is such that `H` is negative definite on
`T`, positive definite on the real span of `i • T ∪ C`, and `H v w = 0` for `v ∈ T` and `w` in
that span. -/
theorem hasDefiniteSplit_lsmul_I_iff {T : Submodule ℝ V} {H : LinearMap.BilinForm ℝ V} :
    HasDefiniteSplit T ((LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ) H ↔
      ∃ C : Submodule ℂ V, IsCompl (Submodule.span ℂ (T : Set V)) C ∧
        ((-H.toQuadraticMap).restrict T).PosDef ∧
        (H.toQuadraticMap.restrict
          (Submodule.span ℝ (Complex.I • (T : Set V) ∪ (C : Set V)))).PosDef ∧
        ∀ v ∈ T, ∀ w ∈ Submodule.span ℝ (Complex.I • (T : Set V) ∪ (C : Set V)), H v w = 0 := by
  constructor
  · rintro ⟨C₁, hC₁, hcompl, hrest⟩
    obtain ⟨C, rfl⟩ := C₁.exists_restrictScalars_eq_iff_I_smul_mem.2 hC₁
    refine ⟨C, ?_, ?_⟩
    · rwa [← Submodule.isCompl_restrictScalars_iff ℝ, Submodule.restrictScalars_span_complex]
    · rwa [Submodule.span_I_smul_union_eq_map_sup_restrictScalars]
  · rintro ⟨C, hcompl, hrest⟩
    refine ⟨C.restrictScalars ℝ, fun v hv ↦ C.smul_mem Complex.I hv, ?_, ?_⟩
    · rwa [← Submodule.isCompl_restrictScalars_iff ℝ, Submodule.restrictScalars_span_complex]
        at hcompl
    · rwa [Submodule.span_I_smul_union_eq_map_sup_restrictScalars] at hrest

end Complex

end LinearMap.BilinForm

end
