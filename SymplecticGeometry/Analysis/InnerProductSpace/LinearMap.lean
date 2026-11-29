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

It also treats the rank-one updates `1 + a • rankOne 𝕜 x y` of the identity, where
`rankOne 𝕜 x y = ⟪y, ·⟫ • x` is Mathlib's `InnerProductSpace.rankOne`, over any `RCLike 𝕜`:
they are the continuous transvections along the inner product, they are continuous linear
equivalences when `1 + a ⟪y, x⟫ ≠ 0`, and their inverses are given by the Sherman–Morrison
formula.

## Main results

* `innerSL_real_apply_apply`: `innerSL ℝ`, coerced to a function at the type
  `E →L[ℝ] E →L[ℝ] ℝ`, evaluates at `u` and `v` to `⟪u, v⟫`.
* `InnerProductSpace.coe_one_add_smul_rankOne`: as a linear map, `1 + a • rankOne 𝕜 x y` is
  Mathlib's transvection `LinearMap.transvection (innerₛₗ 𝕜 y) (a • x)`.
* `InnerProductSpace.one_add_smul_rankOne_mul_one_add_smul_rankOne`: the composition law
  `(1 + a R) (1 + a' R) = 1 + (a + a' + a a' ⟪y, x⟫) R`, with `R = rankOne 𝕜 x y`.
* `InnerProductSpace.oneAddSmulRankOneEquiv`: for `1 + a ⟪y, x⟫ ≠ 0`, the map `1 + a R` as a
  continuous linear equivalence, whose linear equivalence is Mathlib's
  `LinearEquiv.dilatransvection`.
* `InnerProductSpace.coe_oneAddSmulRankOneEquiv_symm`: its inverse is
  `1 - (a / (1 + a ⟪y, x⟫)) R`.
* `InnerProductSpace.one_sub_smul_rankOne_mul_one_add_smul_rankOne_div` and
  `InnerProductSpace.one_add_smul_rankOne_div_mul_one_sub_smul_rankOne`: for `a ⟪y, x⟫ ≠ 1`,
  the inverse of `1 - a R` is `1 + (a / (1 - a ⟪y, x⟫)) R`.
* `InnerProductSpace.norm_one_add_smul_rankOne_le`: `‖1 + a R‖ ≤ 1 + ‖a‖ ‖x‖ ‖y‖`.
* `InnerProductSpace.norm_one_add_smul_rankOne_apply_le`,
  `InnerProductSpace.norm_one_add_smul_rankOne_div_apply_le` and
  `InnerProductSpace.norm_one_add_smul_rankOne_div_apply_le_two_mul`: bounds on how much these
  maps can stretch a vector.

## Implementation notes

The operator `1 + a • rankOne 𝕜 x y` is the continuous form of Mathlib's
`LinearMap.transvection (innerₛₗ 𝕜 y) (a • x)`, and `coe_one_add_smul_rankOne` says so; over `ℝ`
it is Tau Ceti's `TauCeti.transvectionL y (a • x)`, which is stated only for real inner product
spaces. The composition law is Mathlib's `LinearMap.transvection.comp_smul_smul` read through
that identity. The equivalence `oneAddSmulRankOneEquiv` is Mathlib's
`LinearEquiv.dilatransvection`, which exists when `1 + ⟪y, a • x⟫` is a unit, with continuity
added as in Tau Ceti's `TauCeti.transvectionEquivL`; the composition law identifies its inverse,
and the Sherman–Morrison lemmas for `1 - a R` are its two inverse laws at `-a`. The operator
norm bound is the `RCLike` form of Tau Ceti's `TauCeti.norm_transvectionL_le`, proved from
`InnerProductSpace.norm_rankOne`. Tau Ceti's `Matrix.inv_add_vecMulVec` is the Sherman–Morrison
formula for matrices over a commutative ring, stated with the matrix inverse.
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

/-- For `1 + a ⟪y, x⟫ ≠ 0`, `1 - (a / (1 + a ⟪y, x⟫)) • rankOne 𝕜 x y` is a right inverse of
`1 + a • rankOne 𝕜 x y`. -/
theorem one_add_smul_rankOne_mul_one_sub_smul_rankOne_div {a : 𝕜} {x y : F}
    (h : 1 + a * inner 𝕜 y x ≠ 0) :
    (1 + a • rankOne 𝕜 x y) * (1 - (a / (1 + a * inner 𝕜 y x)) • rankOne 𝕜 x y) = 1 := by
  have h0 : a + -(a / (1 + a * inner 𝕜 y x)) + a * -(a / (1 + a * inner 𝕜 y x)) * inner 𝕜 y x =
      0 := by
    field_simp
    ring
  rw [sub_eq_add_neg, ← neg_smul, one_add_smul_rankOne_mul_one_add_smul_rankOne, h0, zero_smul,
    add_zero]

/-- For `1 + a ⟪y, x⟫ ≠ 0`, the rank-one update `1 + a • rankOne 𝕜 x y` of the identity as a
continuous linear equivalence. Its underlying linear equivalence is Mathlib's
`LinearEquiv.dilatransvection` for the linear form `⟪y, ·⟫` and the vector `a • x`
(`toLinearEquiv_oneAddSmulRankOneEquiv`), and its inverse is
`1 - (a / (1 + a ⟪y, x⟫)) • rankOne 𝕜 x y` (`coe_oneAddSmulRankOneEquiv_symm`). -/
noncomputable def oneAddSmulRankOneEquiv (a : 𝕜) (x y : F) (h : 1 + a * inner 𝕜 y x ≠ 0) :
    F ≃L[𝕜] F where
  toLinearEquiv := LinearEquiv.dilatransvection (f := innerₛₗ 𝕜 y) (v := a • x)
    (by rw [innerₛₗ_apply_apply, inner_smul_right]; exact h.isUnit)
  continuous_toFun := by
    have := (1 + a • rankOne 𝕜 x y).continuous
    rwa [← ContinuousLinearMap.coe_coe, coe_one_add_smul_rankOne] at this
  continuous_invFun := by
    refine (1 - (a / (1 + a * inner 𝕜 y x)) • rankOne 𝕜 x y).continuous.congr fun v ↦ ?_
    rw [LinearEquiv.invFun_eq_symm, LinearEquiv.eq_symm_apply, ← LinearEquiv.coe_toLinearMap,
      LinearEquiv.dilatransvection.coe_toLinearMap, ← coe_one_add_smul_rankOne,
      ContinuousLinearMap.coe_coe, ← mul_apply_eq_comp,
      one_add_smul_rankOne_mul_one_sub_smul_rankOne_div h, one_apply_eq_self]

/-- The underlying linear equivalence of `oneAddSmulRankOneEquiv a x y h` is Mathlib's
`LinearEquiv.dilatransvection` for the linear form `⟪y, ·⟫` and the vector `a • x`. -/
theorem toLinearEquiv_oneAddSmulRankOneEquiv (a : 𝕜) (x y : F) (h : 1 + a * inner 𝕜 y x ≠ 0) :
    (oneAddSmulRankOneEquiv a x y h).toLinearEquiv =
      LinearEquiv.dilatransvection (f := innerₛₗ 𝕜 y) (v := a • x)
        (by rw [innerₛₗ_apply_apply, inner_smul_right]; exact h.isUnit) :=
  (rfl)

/-- As a continuous linear map, `oneAddSmulRankOneEquiv a x y h` is `1 + a • rankOne 𝕜 x y`. -/
@[simp]
theorem coe_oneAddSmulRankOneEquiv (a : 𝕜) (x y : F) (h : 1 + a * inner 𝕜 y x ≠ 0) :
    (oneAddSmulRankOneEquiv a x y h : F →L[𝕜] F) = 1 + a • rankOne 𝕜 x y := by
  ext v
  rw [ContinuousLinearEquiv.coe_coe, ← ContinuousLinearEquiv.coe_toLinearEquiv,
    toLinearEquiv_oneAddSmulRankOneEquiv, ← LinearEquiv.coe_toLinearMap,
    LinearEquiv.dilatransvection.coe_toLinearMap, ← coe_one_add_smul_rankOne,
    ContinuousLinearMap.coe_coe]

/-- `oneAddSmulRankOneEquiv a x y h` sends `v` to `(1 + a • rankOne 𝕜 x y) v`. -/
@[simp]
theorem oneAddSmulRankOneEquiv_apply (a : 𝕜) (x y : F) (h : 1 + a * inner 𝕜 y x ≠ 0) (v : F) :
    oneAddSmulRankOneEquiv a x y h v = (1 + a • rankOne 𝕜 x y) v := by
  rw [← coe_oneAddSmulRankOneEquiv a x y h, ContinuousLinearEquiv.coe_coe]

/-- **Sherman–Morrison formula.** The inverse of `oneAddSmulRankOneEquiv a x y h`, the rank-one
update `1 + a • rankOne 𝕜 x y` with `1 + a ⟪y, x⟫ ≠ 0`, is
`1 - (a / (1 + a ⟪y, x⟫)) • rankOne 𝕜 x y`. -/
@[simp]
theorem coe_oneAddSmulRankOneEquiv_symm (a : 𝕜) (x y : F) (h : 1 + a * inner 𝕜 y x ≠ 0) :
    ((oneAddSmulRankOneEquiv a x y h).symm : F →L[𝕜] F) =
      1 - (a / (1 + a * inner 𝕜 y x)) • rankOne 𝕜 x y := by
  ext v
  rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_eq,
    oneAddSmulRankOneEquiv_apply, ← mul_apply_eq_comp,
    one_add_smul_rankOne_mul_one_sub_smul_rankOne_div h, one_apply_eq_self]

/-- The inverse of `oneAddSmulRankOneEquiv a x y h` sends `v` to
`(1 - (a / (1 + a ⟪y, x⟫)) • rankOne 𝕜 x y) v`. -/
@[simp]
theorem oneAddSmulRankOneEquiv_symm_apply (a : 𝕜) (x y : F) (h : 1 + a * inner 𝕜 y x ≠ 0)
    (v : F) :
    (oneAddSmulRankOneEquiv a x y h).symm v =
      (1 - (a / (1 + a * inner 𝕜 y x)) • rankOne 𝕜 x y) v := by
  rw [← coe_oneAddSmulRankOneEquiv_symm a x y h, ContinuousLinearEquiv.coe_coe]

/-- The hypothesis `a ⟪y, x⟫ ≠ 1` of the Sherman–Morrison formula for `1 - a • rankOne 𝕜 x y`,
written as that of `oneAddSmulRankOneEquiv (-a) x y`. -/
private theorem one_add_neg_mul_inner_ne_zero {a : 𝕜} {x y : F} (h : a * inner 𝕜 y x ≠ 1) :
    1 + -a * inner 𝕜 y x ≠ 0 := by
  rw [neg_mul, ← sub_eq_add_neg]
  exact sub_ne_zero.2 h.symm

/-- `oneAddSmulRankOneEquiv (-a) x y` and its inverse, written as `1 - a • rankOne 𝕜 x y` and
`1 + (a / (1 - a ⟪y, x⟫)) • rankOne 𝕜 x y`. -/
private theorem coe_oneAddSmulRankOneEquiv_neg {a : 𝕜} {x y : F} (h : a * inner 𝕜 y x ≠ 1) :
    (oneAddSmulRankOneEquiv (-a) x y (one_add_neg_mul_inner_ne_zero h) : F →L[𝕜] F) =
        1 - a • rankOne 𝕜 x y ∧
      ((oneAddSmulRankOneEquiv (-a) x y (one_add_neg_mul_inner_ne_zero h)).symm : F →L[𝕜] F) =
        1 + (a / (1 - a * inner 𝕜 y x)) • rankOne 𝕜 x y := by
  rw [coe_oneAddSmulRankOneEquiv, coe_oneAddSmulRankOneEquiv_symm, neg_smul, ← sub_eq_add_neg,
    sub_eq_add_neg _ ((-a / _) • _), ← neg_smul, neg_mul, ← sub_eq_add_neg, neg_div, neg_neg]
  exact ⟨rfl, rfl⟩

/-- **Sherman–Morrison formula.** For `a ⟪y, x⟫ ≠ 1`, `1 + (a / (1 - a ⟪y, x⟫)) • rankOne 𝕜 x y`
is a right inverse of `1 - a • rankOne 𝕜 x y`. -/
theorem one_sub_smul_rankOne_mul_one_add_smul_rankOne_div {a : 𝕜} {x y : F}
    (h : a * inner 𝕜 y x ≠ 1) :
    (1 - a • rankOne 𝕜 x y) * (1 + (a / (1 - a * inner 𝕜 y x)) • rankOne 𝕜 x y) = 1 := by
  rw [← (coe_oneAddSmulRankOneEquiv_neg h).1, ← (coe_oneAddSmulRankOneEquiv_neg h).2, mul_def,
    ContinuousLinearEquiv.coe_comp_coe_symm, one_def]

/-- **Sherman–Morrison formula.** For `a ⟪y, x⟫ ≠ 1`, `1 + (a / (1 - a ⟪y, x⟫)) • rankOne 𝕜 x y`
is a left inverse of `1 - a • rankOne 𝕜 x y`. -/
theorem one_add_smul_rankOne_div_mul_one_sub_smul_rankOne {a : 𝕜} {x y : F}
    (h : a * inner 𝕜 y x ≠ 1) :
    (1 + (a / (1 - a * inner 𝕜 y x)) • rankOne 𝕜 x y) * (1 - a • rankOne 𝕜 x y) = 1 := by
  rw [← (coe_oneAddSmulRankOneEquiv_neg h).1, ← (coe_oneAddSmulRankOneEquiv_neg h).2, mul_def,
    ContinuousLinearEquiv.coe_symm_comp_coe, one_def]

/-- The rank-one update `1 + a • rankOne 𝕜 x y` of the identity has operator norm at most
`1 + ‖a‖ ‖x‖ ‖y‖`. -/
theorem norm_one_add_smul_rankOne_le (a : 𝕜) (x y : F) :
    ‖1 + a • rankOne 𝕜 x y‖ ≤ 1 + ‖a‖ * (‖x‖ * ‖y‖) := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [one_def]
    exact norm_id_le
  · rw [norm_smul, norm_rankOne]

/-- The rank-one update `1 + a • rankOne 𝕜 x y` of the identity multiplies norms by at most
`1 + ‖a‖ ‖x‖ ‖y‖`. -/
theorem norm_one_add_smul_rankOne_apply_le (a : 𝕜) (x y v : F) :
    ‖(1 + a • rankOne 𝕜 x y) v‖ ≤ (1 + ‖a‖ * (‖x‖ * ‖y‖)) * ‖v‖ :=
  le_of_opNorm_le _ (norm_one_add_smul_rankOne_le a x y) v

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
