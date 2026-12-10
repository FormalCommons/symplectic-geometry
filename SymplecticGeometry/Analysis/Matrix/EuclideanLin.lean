/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Linear maps of matrices on Euclidean space

Tau Ceti's `Matrix.toEuclideanCLE A hA` is the continuous linear automorphism of
`EuclideanSpace 𝕜 ι` given by a matrix `A` with `A.det ≠ 0`, and `Matrix.coe_toEuclideanCLE`
identifies its underlying continuous linear map. This file gives the same identification for the
underlying linear equivalence, read as a linear map. It also identifies the continuous linear
maps of Tau Ceti's `Matrix.UnitaryGroup.toLinearIsometryEquiv A`, for a unitary matrix `A`, and
of its inverse. Finally, it relates left inverses of a rectangular matrix to complements of its
image.

## Main results

* `Matrix.toLinearMap_toLinearEquiv_toEuclideanCLE`: the linear map underlying
  `(A.toEuclideanCLE hA).toLinearEquiv` is `Matrix.toEuclideanLin A`.
* `Matrix.UnitaryGroup.coe_toLinearIsometryEquiv`: the continuous linear map of
  `UnitaryGroup.toLinearIsometryEquiv A` is `Matrix.toEuclideanCLM A`;
  `Matrix.UnitaryGroup.coe_toLinearIsometryEquiv_symm`: that of its inverse is
  `Matrix.toEuclideanCLM (star A)`.
* `Matrix.exists_mul_eq_one_and_ker_toEuclideanLin_eq`: an injective matrix `Z` has, for each
  complement `W` of its image, a left inverse with kernel `W`;
  `Matrix.isCompl_range_toEuclideanLin_of_isUnit_mul`: conversely, if `K` has kernel `W` and
  `K * Z` is invertible, the image of `Z` is a complement of `W`.
-/

public section

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- The linear map underlying the linear equivalence of an invertible matrix `A` is the action
`Matrix.toEuclideanLin A` of `A` on `EuclideanSpace 𝕜 ι`. -/
@[simp]
theorem toLinearMap_toLinearEquiv_toEuclideanCLE (A : Matrix ι ι 𝕜) (hA : A.det ≠ 0) :
    ((A.toEuclideanCLE hA).toLinearEquiv : EuclideanSpace 𝕜 ι →ₗ[𝕜] EuclideanSpace 𝕜 ι) =
      A.toEuclideanLin :=
  LinearMap.ext (toEuclideanCLE_apply A hA)

/-- The continuous linear map of the linear isometry equivalence of a unitary matrix `A` is
`Matrix.toEuclideanCLM A`. -/
@[simp]
theorem UnitaryGroup.coe_toLinearIsometryEquiv (A : unitaryGroup ι 𝕜) :
    (UnitaryGroup.toLinearIsometryEquiv A : EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) =
      toEuclideanCLM (n := ι) (𝕜 := 𝕜) (A : Matrix ι ι 𝕜) := by
  ext x : 1
  simp [toLpLin_apply, UnitaryGroup.toLinearIsometryEquiv_apply]

/-- The continuous linear map of the inverse of the linear isometry equivalence of a unitary
matrix `A` is `Matrix.toEuclideanCLM (star A)`. -/
theorem UnitaryGroup.coe_toLinearIsometryEquiv_symm (A : unitaryGroup ι 𝕜) :
    ((UnitaryGroup.toLinearIsometryEquiv A).symm :
        EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) =
      toEuclideanCLM (n := ι) (𝕜 := 𝕜) (star (A : Matrix ι ι 𝕜)) := by
  ext x : 1
  simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [← UnitaryGroup.toLinearIsometryEquiv_inv_apply, UnitaryGroup.toLinearIsometryEquiv_apply,
    UnitaryGroup.inv_val, ← ofLp_toEuclideanCLM, WithLp.toLp_ofLp]

section LeftInverse

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  {W : Submodule 𝕜 (EuclideanSpace 𝕜 m)}

/-- A matrix `Z` whose action on `EuclideanSpace` is injective has, for each complement `W` of its
image, a left inverse `K` whose kernel is `W`: the coordinates of the projection onto the image of
`Z` along `W`. -/
theorem exists_mul_eq_one_and_ker_toEuclideanLin_eq {Z : Matrix m n 𝕜}
    (hZ : Function.Injective (toEuclideanLin Z))
    (hW : IsCompl (LinearMap.range (toEuclideanLin Z)) W) :
    ∃ K : Matrix n m 𝕜, K * Z = 1 ∧ LinearMap.ker (toEuclideanLin K) = W := by
  set K₀ := LinearMap.linearProjOfIsCompl W (toEuclideanLin Z) hZ hW
  have hK : toEuclideanLin (toEuclideanLin.symm K₀) = K₀ := LinearEquiv.apply_symm_apply _ _
  refine ⟨toEuclideanLin.symm K₀, toEuclideanLin.injective <| LinearMap.ext fun x ↦ ?_, ?_⟩
  · rw [toLpLin_mul_same, hK, toLpLin_one, LinearMap.comp_apply, LinearMap.id_apply]
    exact LinearMap.linearProjOfIsCompl_apply_left _ _ _ _ x
  · rw [hK, LinearMap.ker_linearProjOfIsCompl]

/-- If `K` has kernel `W` and `K * Z` is invertible, then the image of `Z` is a complement of
`W`. -/
theorem isCompl_range_toEuclideanLin_of_isUnit_mul {K : Matrix n m 𝕜} {Z : Matrix m n 𝕜}
    (hK : LinearMap.ker (toEuclideanLin K) = W) (hu : IsUnit (K * Z)) :
    IsCompl (LinearMap.range (toEuclideanLin Z)) W := by
  have hu' := (isUnit_iff_isUnit_det _).1 hu
  have hinv (x : EuclideanSpace 𝕜 n) :
      toEuclideanLin (K * Z)⁻¹ (toEuclideanLin (K * Z) x) = x := by
    rw [← LinearMap.comp_apply, ← toLpLin_mul_same, nonsing_inv_mul _ hu', toLpLin_one,
      LinearMap.id_apply]
  refine ⟨Submodule.disjoint_def.2 ?_, Submodule.codisjoint_iff_exists_add_eq.2 fun z ↦ ?_⟩
  · rintro _ ⟨a, rfl⟩ ha
    have hKa : toEuclideanLin (K * Z) a = 0 := by
      rw [toLpLin_mul_same, LinearMap.comp_apply, ← LinearMap.mem_ker, hK]
      exact ha
    rw [← hinv a, hKa, map_zero, map_zero]
  · refine ⟨toEuclideanLin (Z * (K * Z)⁻¹ * K) z, z - toEuclideanLin (Z * (K * Z)⁻¹ * K) z,
      ⟨toEuclideanLin ((K * Z)⁻¹ * K) z, ?_⟩, hK ▸ ?_, add_sub_cancel _ _⟩
    · simp only [toLpLin_mul_same, LinearMap.comp_apply]
    · rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, ← toLpLin_mul_same,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hu', Matrix.one_mul, sub_self]

end LeftInverse

end Matrix

end
