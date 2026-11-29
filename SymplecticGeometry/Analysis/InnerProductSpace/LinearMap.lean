/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Complements on the inner product as a linear map, and on rank-one operators

This file complements Mathlib's `Mathlib/Analysis/InnerProductSpace/LinearMap.lean`, which
defines `innerSL` and proves `innerSL_apply_apply`. Over `ℝ` the map
`innerSL ℝ : E →L⋆[ℝ] E →L[ℝ] ℝ` is also a term of the real bilinear type
`E →L[ℝ] E →L[ℝ] ℝ`, and is often used at that type, for example as an element of a set of
continuous bilinear forms. Mathlib's `innerSL_apply_apply` is stated for the coercion at the
conjugate-linear type, so `simp` cannot use it for the coercion at the bilinear type.

It also gives the Sherman–Morrison formula for the rank-one updates `1 + a • rankOne 𝕜 x y` of
the identity, where `rankOne 𝕜 x y = ⟪y, ·⟫ • x` is Mathlib's `InnerProductSpace.rankOne`.

## Main results

* `innerSL_real_apply_apply`: `innerSL ℝ`, coerced to a function at the type
  `E →L[ℝ] E →L[ℝ] ℝ`, evaluates at `u` and `v` to `⟪u, v⟫`.
* `InnerProductSpace.coe_one_add_smul_rankOne`: as a linear map, `1 + a • rankOne 𝕜 x y` is
  Mathlib's transvection `LinearMap.transvection (innerₛₗ 𝕜 y) (a • x)`.
* `InnerProductSpace.one_add_smul_rankOne_mul_one_add_smul_rankOne`: the composition law
  `(1 + a R) (1 + a' R) = 1 + (a + a' + a a' ⟪y, x⟫) R`, with `R = rankOne 𝕜 x y`.
* `InnerProductSpace.one_sub_smul_rankOne_mul_one_add_smul_rankOne_div` and
  `InnerProductSpace.one_add_smul_rankOne_div_mul_one_sub_smul_rankOne`: for `a ⟪y, x⟫ ≠ 1`,
  the inverse of `1 - a R` is `1 + (a / (1 - a ⟪y, x⟫)) R`.
* `InnerProductSpace.norm_one_add_smul_rankOne_apply_le`,
  `InnerProductSpace.norm_one_add_smul_rankOne_div_apply_le` and
  `InnerProductSpace.norm_one_add_smul_rankOne_div_apply_le_two_mul`: bounds on how much these
  maps can stretch a vector.

## Implementation notes

The operator `1 + a • rankOne 𝕜 x y` is the continuous form of Mathlib's
`LinearMap.transvection (innerₛₗ 𝕜 y) (a • x)`, and `coe_one_add_smul_rankOne` says so. The
composition law is Mathlib's `LinearMap.transvection.comp_smul_smul` read through that
identity, and the inverse is the continuous form of the inverse of Mathlib's
`LinearEquiv.dilatransvection`, which exists when `1 + ⟪y, a • x⟫` is a unit. The norm bounds
follow from `InnerProductSpace.norm_rankOne`; over `ℝ`, the first one is Tau Ceti's
`TauCeti.norm_transvectionL_le` applied to a vector. Tau Ceti's `Matrix.inv_add_vecMulVec` is
the Sherman–Morrison formula for matrices over a commutative ring, stated with the matrix
inverse.
-/

public section

namespace SymplecticGeometry

/-- The inner product of a real inner product space, read as a real bilinear map
`E →L[ℝ] E →L[ℝ] ℝ` rather than as the conjugate-linear map `innerSL ℝ : E →L⋆[ℝ] E →L[ℝ] ℝ`,
evaluates at `u` and `v` to `⟪u, v⟫`. -/
@[simp]
theorem innerSL_real_apply_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) :
    -- The coercion is given at the type `E →L[ℝ] E →L[ℝ] ℝ`, so that the left side matches
    -- `innerSL ℝ` used as a term of that type, where `innerSL_apply_apply` does not apply.
    @DFunLike.coe (E →L[ℝ] E →L[ℝ] ℝ) E (fun _ ↦ E →L[ℝ] ℝ) _ (innerSL ℝ) u v = inner ℝ u v :=
  innerSL_apply_apply ..

end SymplecticGeometry

namespace InnerProductSpace

open ContinuousLinearMap

variable {𝕜 F : Type*} [RCLike 𝕜] [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- As a linear map, the rank-one update `1 + a • rankOne 𝕜 x y` of the identity is the
transvection `v ↦ v + ⟪y, v⟫ • (a • x)`. -/
theorem coe_one_add_smul_rankOne (a : 𝕜) (x y : F) :
    ((1 + a • rankOne 𝕜 x y : F →L[𝕜] F) : F →ₗ[𝕜] F) =
      LinearMap.transvection (innerₛₗ 𝕜 y) (a • x) := by
  ext v
  simp [LinearMap.transvection.apply, smul_smul, mul_comm]

/-- The composition law of the rank-one updates of the identity along one rank-one operator
`R = rankOne 𝕜 x y`: `(1 + a R) (1 + a' R) = 1 + (a + a' + a a' ⟪y, x⟫) R`. -/
theorem one_add_smul_rankOne_mul_one_add_smul_rankOne (a a' : 𝕜) (x y : F) :
    (1 + a • rankOne 𝕜 x y) * (1 + a' • rankOne 𝕜 x y) =
      1 + (a + a' + a * a' * inner 𝕜 y x) • rankOne 𝕜 x y := by
  refine ContinuousLinearMap.coe_injective ?_
  rw [mul_def, toLinearMap_comp, coe_one_add_smul_rankOne, coe_one_add_smul_rankOne,
    coe_one_add_smul_rankOne, LinearMap.transvection.comp_smul_smul, innerₛₗ_apply_apply]
  congr 2
  ring

/-- **Sherman–Morrison formula.** For `a ⟪y, x⟫ ≠ 1`, `1 + (a / (1 - a ⟪y, x⟫)) • rankOne 𝕜 x y`
is a right inverse of `1 - a • rankOne 𝕜 x y`. -/
theorem one_sub_smul_rankOne_mul_one_add_smul_rankOne_div {a : 𝕜} {x y : F}
    (h : a * inner 𝕜 y x ≠ 1) :
    (1 - a • rankOne 𝕜 x y) * (1 + (a / (1 - a * inner 𝕜 y x)) • rankOne 𝕜 x y) = 1 := by
  have h' : 1 - a * inner 𝕜 y x ≠ 0 := sub_ne_zero.2 h.symm
  have h0 : -a + a / (1 - a * inner 𝕜 y x) + -a * (a / (1 - a * inner 𝕜 y x)) * inner 𝕜 y x =
      0 := by
    field_simp
    ring
  rw [sub_eq_add_neg, ← neg_smul, one_add_smul_rankOne_mul_one_add_smul_rankOne, h0, zero_smul,
    add_zero]

/-- **Sherman–Morrison formula.** For `a ⟪y, x⟫ ≠ 1`, `1 + (a / (1 - a ⟪y, x⟫)) • rankOne 𝕜 x y`
is a left inverse of `1 - a • rankOne 𝕜 x y`. -/
theorem one_add_smul_rankOne_div_mul_one_sub_smul_rankOne {a : 𝕜} {x y : F}
    (h : a * inner 𝕜 y x ≠ 1) :
    (1 + (a / (1 - a * inner 𝕜 y x)) • rankOne 𝕜 x y) * (1 - a • rankOne 𝕜 x y) = 1 := by
  refine Eq.trans ?_ (one_sub_smul_rankOne_mul_one_add_smul_rankOne_div h)
  simp only [sub_eq_add_neg, ← neg_smul, one_add_smul_rankOne_mul_one_add_smul_rankOne]
  congr 2
  ring

/-- The rank-one update `1 + a • rankOne 𝕜 x y` of the identity multiplies norms by at most
`1 + ‖a‖ ‖x‖ ‖y‖`. -/
theorem norm_one_add_smul_rankOne_apply_le (a : 𝕜) (x y v : F) :
    ‖(1 + a • rankOne 𝕜 x y) v‖ ≤ (1 + ‖a‖ * (‖x‖ * ‖y‖)) * ‖v‖ := by
  rw [add_apply, one_apply_eq_self, smul_apply]
  calc ‖v + a • rankOne 𝕜 x y v‖ ≤ ‖v‖ + ‖a‖ * (‖x‖ * ‖y‖ * ‖v‖) := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_smul, ← norm_rankOne (𝕜 := 𝕜) x y]
        gcongr
        exact le_opNorm _ _
    _ = (1 + ‖a‖ * (‖x‖ * ‖y‖)) * ‖v‖ := by ring

/-- The map `1 + (a / (1 - a ⟪y, x⟫)) • rankOne 𝕜 x y`, which is the inverse of
`1 - a • rankOne 𝕜 x y` when `a ⟪y, x⟫ ≠ 1`, multiplies norms by at most
`1 + ‖a‖ ‖x‖ ‖y‖ / ‖1 - a ⟪y, x⟫‖`. -/
theorem norm_one_add_smul_rankOne_div_apply_le (a : 𝕜) (x y v : F) :
    ‖(1 + (a / (1 - a * inner 𝕜 y x)) • rankOne 𝕜 x y) v‖ ≤
      (1 + ‖a‖ * (‖x‖ * ‖y‖) / ‖1 - a * inner 𝕜 y x‖) * ‖v‖ := by
  refine (norm_one_add_smul_rankOne_apply_le _ x y v).trans_eq ?_
  rw [norm_div, div_mul_eq_mul_div]

/-- For `‖a‖ ‖x‖ ‖y‖ ≤ 1 / 2`, the inverse `1 + (a / (1 - a ⟪y, x⟫)) • rankOne 𝕜 x y` of
`1 - a • rankOne 𝕜 x y` multiplies norms by at most `2`. -/
theorem norm_one_add_smul_rankOne_div_apply_le_two_mul {a : 𝕜} {x y : F}
    (h : ‖a‖ * (‖x‖ * ‖y‖) ≤ 1 / 2) (v : F) :
    ‖(1 + (a / (1 - a * inner 𝕜 y x)) • rankOne 𝕜 x y) v‖ ≤ 2 * ‖v‖ := by
  have h1 : 1 / 2 ≤ ‖1 - a * inner 𝕜 y x‖ := by
    have h2 := norm_sub_norm_le (1 : 𝕜) (a * inner 𝕜 y x)
    have h3 : ‖a * inner 𝕜 y x‖ ≤ ‖a‖ * (‖x‖ * ‖y‖) := by
      rw [norm_mul, mul_comm ‖x‖]
      gcongr
      exact norm_inner_le_norm _ _
    rw [norm_one] at h2
    linarith
  refine (norm_one_add_smul_rankOne_div_apply_le a x y v).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
  have : ‖a‖ * (‖x‖ * ‖y‖) / ‖1 - a * inner 𝕜 y x‖ ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  linarith

end InnerProductSpace

end
