/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.LinearIsometryEquiv.Prod

/-!
# Products, restriction of scalars and lifts of linear isometry equivalences

Tau Ceti's `LinearIsometryEquiv.prodCongr` applies two linear isometry equivalences
`e : E ≃ₗᵢ[R] F` and `e' : E' ≃ₗᵢ[R] F'` componentwise; this file adds how it meets
`toLinearEquiv`, `refl` and `trans`. An `S`-linear isometry
equivalence is `R`-linear when the scalar actions are compatible, which gives
`LinearIsometryEquiv.restrictScalars`. This is the isometric version of
`LinearEquiv.restrictScalars`, and follows `ContinuousLinearEquiv.restrictScalars`.
`LinearIsometryEquiv.ulift_apply` and `LinearIsometryEquiv.ulift_symm_apply` say how Mathlib's
`LinearIsometryEquiv.ulift : ULift E ≃ₗᵢ[R] E` and its inverse act, and
`LinearIsometryEquiv.toContinuousLinearEquiv_ulift` says that it is `ContinuousLinearEquiv.ulift`.

## Main definitions

* `LinearIsometryEquiv.restrictScalars`: an `S`-linear isometry equivalence seen as an `R`-linear
  one.
-/

public section

namespace LinearIsometryEquiv

section Prod

variable {R E E' F F' : Type*} [Semiring R]
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup E'] [SeminormedAddCommGroup F]
  [SeminormedAddCommGroup F'] [Module R E] [Module R E'] [Module R F] [Module R F']

variable (e : E ≃ₗᵢ[R] F) (e' : E' ≃ₗᵢ[R] F')

@[simp]
theorem toLinearEquiv_prodCongr :
    (e.prodCongr e').toLinearEquiv = e.toLinearEquiv.prodCongr e'.toLinearEquiv :=
  LinearEquiv.ext fun x ↦ prodCongr_apply e e' x

theorem prodCongr_symm_apply (x : F × F') :
    (e.prodCongr e').symm x = (e.symm x.1, e'.symm x.2) := by
  rw [prodCongr_symm, prodCongr_apply]

@[simp]
theorem prodCongr_refl : (refl R E).prodCongr (refl R E') = refl R (E × E') :=
  LinearIsometryEquiv.ext fun x ↦ prodCongr_apply _ _ x

theorem prodCongr_trans {G G' : Type*} [SeminormedAddCommGroup G] [SeminormedAddCommGroup G']
    [Module R G] [Module R G'] (f : F ≃ₗᵢ[R] G) (f' : F' ≃ₗᵢ[R] G') :
    (e.prodCongr e').trans (f.prodCongr f') = (e.trans f).prodCongr (e'.trans f') :=
  LinearIsometryEquiv.ext fun x ↦ by simp

end Prod

section RestrictScalars

variable (R : Type*) {S E F : Type*} [Semiring R] [Semiring S]
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [Module R E] [Module R F]
  [Module S E] [Module S F] [LinearMap.CompatibleSMul E F R S]

/-- An `S`-linear isometry equivalence seen as an `R`-linear one, when the actions of `R` on `E`
and `F` are compatible with those of `S`, for instance through scalar towers. -/
def restrictScalars (e : E ≃ₗᵢ[S] F) : E ≃ₗᵢ[R] F where
  toLinearEquiv := e.toLinearEquiv.restrictScalars R
  norm_map' := e.norm_map

variable {R} (e : E ≃ₗᵢ[S] F)

theorem restrictScalars_apply (x : E) : e.restrictScalars R x = e x :=
  (rfl)

@[simp]
theorem coe_restrictScalars : ⇑(e.restrictScalars R) = e :=
  (rfl)

@[simp]
theorem toLinearEquiv_restrictScalars :
    (e.restrictScalars R).toLinearEquiv = e.toLinearEquiv.restrictScalars R :=
  (rfl)

@[simp]
theorem symm_restrictScalars [LinearMap.CompatibleSMul F E R S] :
    (e.restrictScalars R).symm = e.symm.restrictScalars R :=
  (rfl)

end RestrictScalars

section ULift

variable (R : Type*) {E : Type*} [Semiring R] [SeminormedAddCommGroup E] [Module R E]

/-- `LinearIsometryEquiv.ulift` sends a lifted vector to the vector it lifts. -/
@[simp]
theorem ulift_apply (x : ULift E) : ulift R E x = x.down :=
  (rfl)

/-- The inverse of `LinearIsometryEquiv.ulift` lifts a vector to the larger universe. -/
@[simp]
theorem ulift_symm_apply (x : E) : (ulift R E).symm x = ULift.up x :=
  (rfl)

/-- As a continuous linear equivalence, `LinearIsometryEquiv.ulift` is
`ContinuousLinearEquiv.ulift`. -/
theorem toContinuousLinearEquiv_ulift :
    (ulift R E).toContinuousLinearEquiv = ContinuousLinearEquiv.ulift :=
  (rfl)

end ULift

end LinearIsometryEquiv

end
