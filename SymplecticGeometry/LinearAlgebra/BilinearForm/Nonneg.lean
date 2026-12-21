/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Nonnegative bilinear forms from positive definite quadratic forms

If the quadratic form `x ↦ B x x` of a bilinear form `B` is positive definite
(`QuadraticMap.PosDef`), then `B` is nonnegative in the sense of Mathlib's
`LinearMap.BilinForm.IsNonneg`, that is `0 ≤ B x x` for every `x`. This is
`LinearMap.BilinForm.isNonneg_of_posDef`, which turns `QuadraticMap.PosDef.nonneg` into the
structure `IsNonneg`.

For such a `B` that is also nondegenerate, on a finite-dimensional space, the inverse
`B⁻¹ : V^* → V` of `x ↦ B x` is positive definite: `0 < ν (B⁻¹ ν)` for every covector `ν ≠ 0`
(`LinearMap.BilinForm.pos_apply_toDual_symm_self`).
-/

public section

namespace LinearMap.BilinForm

variable {R M : Type*} [CommSemiring R] [PartialOrder R] [AddCommMonoid M] [Module R M]

/-- A bilinear form whose associated quadratic form `x ↦ B x x` is positive definite is
nonnegative: `0 ≤ B x x` for every `x`. -/
theorem isNonneg_of_posDef {B : LinearMap.BilinForm R M} (hB : B.toQuadraticMap.PosDef) :
    B.IsNonneg :=
  ⟨fun x ↦ by simpa only [LinearMap.BilinMap.toQuadraticMap_apply] using hB.nonneg x⟩

/-- For a nondegenerate bilinear form `B` on a finite-dimensional space whose quadratic form
`x ↦ B x x` is positive definite, the inverse of `x ↦ B x` is positive definite on the dual:
`0 < ν (B⁻¹ ν)` for every covector `ν ≠ 0`. -/
theorem pos_apply_toDual_symm_self {K V : Type*} [Field K] [PartialOrder K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate)
    (hBp : B.toQuadraticMap.PosDef) {ν : Module.Dual K V} (hν : ν ≠ 0) :
    0 < ν ((B.toDual hB).symm ν) := by
  have h := hBp ((B.toDual hB).symm ν) ((LinearEquiv.map_ne_zero_iff _).2 hν)
  rwa [LinearMap.BilinMap.toQuadraticMap_apply, LinearMap.BilinForm.apply_toDual_symm_apply] at h

end LinearMap.BilinForm

end
