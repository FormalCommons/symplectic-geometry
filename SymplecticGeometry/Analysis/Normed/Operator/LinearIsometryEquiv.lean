/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# Products and restriction of scalars of linear isometry equivalences

Two linear isometry equivalences `e : E ≃ₗᵢ[R] F` and `e' : E' ≃ₗᵢ[R] F'` give the linear isometry
equivalence `e.prodCongr e'` between the products `E × E'` and `F × F'`, each with the norm of
the larger component, that applies `e` and `e'` componentwise. An `S`-linear isometry
equivalence is `R`-linear when the scalar actions are compatible, which gives
`LinearIsometryEquiv.restrictScalars`. These are the isometric versions of
`LinearEquiv.prodCongr` and `LinearEquiv.restrictScalars`, and the latter follows
`ContinuousLinearEquiv.restrictScalars`.

## Main definitions

* `LinearIsometryEquiv.prodCongr`: `e.prodCongr e' : E × E' ≃ₗᵢ[R] F × F'`.
* `LinearIsometryEquiv.restrictScalars`: an `S`-linear isometry equivalence seen as an `R`-linear
  one.
-/

public section

namespace LinearIsometryEquiv

section Prod

variable {R E E' F F' : Type*} [Semiring R]
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup E'] [SeminormedAddCommGroup F]
  [SeminormedAddCommGroup F'] [Module R E] [Module R E'] [Module R F] [Module R F']

/-- The product of two linear isometry equivalences, acting componentwise on `E × E'`, where both
products carry the norm of the larger component. -/
def prodCongr (e : E ≃ₗᵢ[R] F) (e' : E' ≃ₗᵢ[R] F') : E × E' ≃ₗᵢ[R] F × F' where
  toLinearEquiv := e.toLinearEquiv.prodCongr e'.toLinearEquiv
  norm_map' _ := by simp [Prod.norm_def]

variable (e : E ≃ₗᵢ[R] F) (e' : E' ≃ₗᵢ[R] F')

@[simp]
theorem prodCongr_apply (x : E × E') : e.prodCongr e' x = (e x.1, e' x.2) :=
  (rfl)

@[simp]
theorem toLinearEquiv_prodCongr :
    (e.prodCongr e').toLinearEquiv = e.toLinearEquiv.prodCongr e'.toLinearEquiv :=
  (rfl)

@[simp]
theorem symm_prodCongr : (e.prodCongr e').symm = e.symm.prodCongr e'.symm :=
  (rfl)

theorem prodCongr_symm_apply (x : F × F') :
    (e.prodCongr e').symm x = (e.symm x.1, e'.symm x.2) :=
  (rfl)

@[simp]
theorem prodCongr_refl : (refl R E).prodCongr (refl R E') = refl R (E × E') :=
  (rfl)

theorem prodCongr_trans {G G' : Type*} [SeminormedAddCommGroup G] [SeminormedAddCommGroup G']
    [Module R G] [Module R G'] (f : F ≃ₗᵢ[R] G) (f' : F' ≃ₗᵢ[R] G') :
    (e.prodCongr e').trans (f.prodCongr f') = (e.trans f).prodCongr (e'.trans f') :=
  (rfl)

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

end LinearIsometryEquiv

end
