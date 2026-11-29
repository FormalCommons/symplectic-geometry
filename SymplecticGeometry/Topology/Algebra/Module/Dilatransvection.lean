/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Transvection.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
import SymplecticGeometry.LinearAlgebra.Transvection

/-!
# Continuous dilatransvections

Let `R` be a ring with a topology and `V` a topological `R`-module. For a continuous linear form
`f : V →L[R] R` and a vector `v : V`, the map `x ↦ x + f x • v` is the continuous linear map
`1 + f.smulRight v`, whose underlying linear map is Mathlib's `LinearMap.transvection f v`. When
`1 + f v` is a unit it is invertible, with inverse `x ↦ x - f x • (1 + f v)⁻¹ • v`, which is again
of this form and hence continuous. This file packages it as a continuous linear equivalence,
the continuous form of Mathlib's `LinearEquiv.dilatransvection`.

## Main definitions and results

* `ContinuousLinearMap.coe_one_add_smulRight`: as a linear map, `1 + f.smulRight v` is
  `LinearMap.transvection f v`.
* `ContinuousLinearEquiv.dilatransvection`: for `h : IsUnit (1 + f v)`, the map
  `x ↦ x + f x • v` as a continuous linear equivalence, whose linear equivalence is
  `LinearEquiv.dilatransvection h` (`ContinuousLinearEquiv.toLinearEquiv_dilatransvection`).
* `ContinuousLinearEquiv.coe_dilatransvection`, `ContinuousLinearEquiv.dilatransvection_apply`:
  it is `1 + f.smulRight v`, and sends `x` to `x + f x • v`.
* `ContinuousLinearEquiv.coe_dilatransvection_symm`,
  `ContinuousLinearEquiv.dilatransvection_symm_apply`: its inverse is
  `1 - f.smulRight ((1 + f v)⁻¹ • v)`, and sends `x` to `x - f x • (1 + f v)⁻¹ • v`, where the
  inverse of `1 + f v` is taken in the group of units of `R`.

## Implementation notes

The continuity of the two maps is obtained as in Tau Ceti's `TauCeti.transvectionEquivL`, which
does this for the transvections `x ↦ x + ⟪ν, x⟫ s` of a real inner product space with
`⟪ν, s⟫ = 0`: each map is identified with a continuous linear map built from the identity and
`smulRight`.
-/

public section

namespace ContinuousLinearMap

variable {R V : Type*} [Ring R] [TopologicalSpace R] [AddCommGroup V] [TopologicalSpace V]
  [ContinuousAdd V] [Module R V] [ContinuousSMul R V]

/-- As a linear map, `1 + f.smulRight v` is the transvection `x ↦ x + f x • v`, Mathlib's
`LinearMap.transvection f v`. -/
theorem coe_one_add_smulRight (f : V →L[R] R) (v : V) :
    ((1 + f.smulRight v : V →L[R] V) : V →ₗ[R] V) = LinearMap.transvection f v := by
  ext x
  rw [coe_coe, add_apply, one_apply_eq_self, smulRight_apply, LinearMap.transvection.apply, coe_coe]

end ContinuousLinearMap

namespace ContinuousLinearEquiv

open ContinuousLinearMap

variable {R V : Type*} [Ring R] [TopologicalSpace R] [AddCommGroup V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [Module R V] [ContinuousSMul R V]

/-- For a continuous linear form `f` and a vector `v` such that `1 + f v` is a unit, the
dilatransvection `x ↦ x + f x • v` as a continuous linear equivalence. Its underlying linear
equivalence is Mathlib's `LinearEquiv.dilatransvection`. -/
noncomputable def dilatransvection {f : V →L[R] R} {v : V} (h : IsUnit (1 + f v)) :
    V ≃L[R] V where
  toLinearEquiv := LinearEquiv.dilatransvection (f := (f : V →ₗ[R] R)) h
  continuous_toFun := by
    refine (1 + f.smulRight v).continuous.congr fun x ↦ ?_
    rw [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearEquiv.coe_coe,
      LinearEquiv.dilatransvection.apply, add_apply, one_apply_eq_self, smulRight_apply]
    -- `f` appears as a term of `Module.Dual R V`, whose coercion to functions `rw` does not
    -- match with the one in `ContinuousLinearMap.coe_coe`, so the lemma is applied by `exact`.
    exact congrArg (x + · • v) (congrFun (ContinuousLinearMap.coe_coe f) x).symm
  continuous_invFun := by
    refine (1 - f.smulRight (((h.unit⁻¹ : Rˣ) : R) • v)).continuous.congr fun x ↦ ?_
    rw [LinearEquiv.invFun_eq_symm, LinearEquiv.dilatransvection.symm_apply, sub_apply,
      one_apply_eq_self, smulRight_apply]
    exact congrArg (x - · • _) (congrFun (ContinuousLinearMap.coe_coe f) x).symm

/-- The underlying linear equivalence of `ContinuousLinearEquiv.dilatransvection h` is Mathlib's
`LinearEquiv.dilatransvection h`. -/
theorem toLinearEquiv_dilatransvection {f : V →L[R] R} {v : V} (h : IsUnit (1 + f v)) :
    (dilatransvection h).toLinearEquiv = LinearEquiv.dilatransvection (f := (f : V →ₗ[R] R)) h :=
  (rfl)

/-- The dilatransvection `ContinuousLinearEquiv.dilatransvection h` sends `x` to `x + f x • v`. -/
@[simp]
theorem dilatransvection_apply {f : V →L[R] R} {v : V} (h : IsUnit (1 + f v)) (x : V) :
    dilatransvection h x = x + f x • v := by
  rw [← coe_toLinearEquiv, toLinearEquiv_dilatransvection, LinearEquiv.dilatransvection.apply,
    ContinuousLinearMap.coe_coe]

/-- As a continuous linear map, `ContinuousLinearEquiv.dilatransvection h` is
`1 + f.smulRight v`. -/
@[simp]
theorem coe_dilatransvection {f : V →L[R] R} {v : V} (h : IsUnit (1 + f v)) :
    (dilatransvection h : V →L[R] V) = 1 + f.smulRight v := by
  ext x
  rw [coe_coe, dilatransvection_apply, add_apply, one_apply_eq_self, smulRight_apply]

/-- The inverse of `ContinuousLinearEquiv.dilatransvection h` sends `x` to
`x - f x • (1 + f v)⁻¹ • v`, the inverse being taken in the group of units of `R`. -/
@[simp]
theorem dilatransvection_symm_apply {f : V →L[R] R} {v : V} (h : IsUnit (1 + f v)) (x : V) :
    (dilatransvection h).symm x = x - f x • ((h.unit⁻¹ : Rˣ) : R) • v := by
  rw [← coe_symm_toLinearEquiv, toLinearEquiv_dilatransvection,
    LinearEquiv.dilatransvection.symm_apply]
  -- As in `dilatransvection`, `f` appears as a term of `Module.Dual R V`.
  exact congrArg (x - · • _) (congrFun (ContinuousLinearMap.coe_coe f) x)

/-- As a continuous linear map, the inverse of `ContinuousLinearEquiv.dilatransvection h` is
`1 - f.smulRight ((1 + f v)⁻¹ • v)`, the inverse being taken in the group of units of `R`. -/
@[simp]
theorem coe_dilatransvection_symm {f : V →L[R] R} {v : V} (h : IsUnit (1 + f v)) :
    ((dilatransvection h).symm : V →L[R] V) = 1 - f.smulRight (((h.unit⁻¹ : Rˣ) : R) • v) := by
  ext x
  rw [coe_coe, dilatransvection_symm_apply, sub_apply, one_apply_eq_self, smulRight_apply]

end ContinuousLinearEquiv

end
