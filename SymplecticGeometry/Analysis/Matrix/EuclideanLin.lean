/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.LinearMap.Comp
import SymplecticGeometry.Topology.Instances.Matrix

/-!
# Linear maps of matrices on Euclidean space

Tau Ceti's `Matrix.toEuclideanCLE A hA` is the continuous linear automorphism of
`EuclideanSpace 𝕜 ι` given by a matrix `A` with `A.det ≠ 0`, and `Matrix.coe_toEuclideanCLE`
identifies its underlying continuous linear map. This file gives the same identification for the
underlying linear equivalence, read as a linear map. It also identifies the continuous linear
maps of Tau Ceti's `Matrix.UnitaryGroup.toLinearIsometryEquiv A`, for a unitary matrix `A`, and
of its inverse, and shows that two linear equivalences of `EuclideanSpace 𝕜 ι` with a module that
carry the squared norm to the same function differ by a unitary matrix. Finally, it relates left
inverses of a rectangular matrix to complements of its image, and shows that such a complement
stays one when the matrix moves continuously.

## Main results

* `Matrix.toLinearMap_toLinearEquiv_toEuclideanCLE`: the linear map underlying
  `(A.toEuclideanCLE hA).toLinearEquiv` is `Matrix.toEuclideanLin A`.
* `Matrix.UnitaryGroup.coe_toLinearIsometryEquiv`: the continuous linear map of
  `UnitaryGroup.toLinearIsometryEquiv A` is `Matrix.toEuclideanCLM A`;
  `Matrix.UnitaryGroup.coe_toLinearIsometryEquiv_symm`: that of its inverse is
  `Matrix.toEuclideanCLM (star A)`.
* `LinearEquiv.exists_unitaryGroup_forall_apply_eq`: two linear equivalences of
  `EuclideanSpace 𝕜 ι` with a module that carry the squared norm to the same function differ by
  a unitary matrix.
* `Matrix.exists_mul_eq_one_and_ker_toEuclideanLin_eq`: an injective matrix `Z` has, for each
  complement `W` of its image, a left inverse with kernel `W`;
  `Matrix.isCompl_range_toEuclideanLin_of_isUnit_mul`: conversely, if `K` has kernel `W` and
  `K * Z` is invertible, the image of `Z` is a complement of `W`.
* `ContinuousWithinAt.eventually_isCompl_range_toEuclideanLin`: for a continuous family `Z` of
  matrices with `Z t` injective, a complement of the image of `Z t` stays a complement of the
  image of `Z x` for `x` near `t`.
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

/-- Two linear equivalences `L₁ L₂` of `EuclideanSpace 𝕜 ι` with a module `V` that both take
the Euclidean norm squared to the same function `g` on `V`, `g (Lᵢ u) = ‖u‖ ^ 2`, differ by a
unitary matrix `A`: `L₁ u = L₂ (A u)` for every `u`. Indeed `L₂⁻¹ ∘ L₁` preserves the norm. -/
theorem _root_.LinearEquiv.exists_unitaryGroup_forall_apply_eq {V : Type*} [AddCommGroup V]
    [Module 𝕜 V] (L₁ L₂ : EuclideanSpace 𝕜 ι ≃ₗ[𝕜] V) (g : V → ℝ)
    (h₁ : ∀ u, g (L₁ u) = ‖u‖ ^ 2) (h₂ : ∀ u, g (L₂ u) = ‖u‖ ^ 2) :
    ∃ A : unitaryGroup ι 𝕜, ∀ u, L₁ u = L₂ (UnitaryGroup.toLinearIsometryEquiv A u) := by
  have hn (u : EuclideanSpace 𝕜 ι) : ‖(L₁.trans L₂.symm) u‖ = ‖u‖ := by
    have h := h₂ ((L₁.trans L₂.symm) u)
    rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, h₁] at h
    exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h).symm
  refine ⟨UnitaryGroup.ofLinearIsometryEquiv ⟨L₁.trans L₂.symm, hn⟩, fun u ↦ ?_⟩
  rw [UnitaryGroup.toLinearIsometryEquiv_ofLinearIsometryEquiv, LinearIsometryEquiv.coe_mk,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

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
  have hb : Function.Bijective (toEuclideanLin (K * Z)) := by
    rw [← toLinearMap_toLinearEquiv_toEuclideanCLE _ ((isUnit_iff_isUnit_det _).1 hu).ne_zero]
    exact LinearEquiv.bijective _
  rw [toLpLin_mul_same] at hb
  exact hK ▸ (LinearMap.bijective_comp_iff.1 hb).2.1

end LeftInverse

end Matrix

open Matrix in
open scoped Topology in
/-- Let `Z` be a family of matrices, continuous within `s` at `t`, such that `Z t` acts
injectively on `EuclideanSpace`. A complement `W` of the image of `Z t` is a complement of the
image of `Z x` for the points `x` of `s` near `t`. -/
theorem ContinuousWithinAt.eventually_isCompl_range_toEuclideanLin {α 𝕜 m n : Type*} [RCLike 𝕜]
    [TopologicalSpace α] [Finite m] [Fintype n] [DecidableEq n]
    {W : Submodule 𝕜 (EuclideanSpace 𝕜 m)} {Z : α → Matrix m n 𝕜} {s : Set α} {t : α}
    (hZ : ContinuousWithinAt Z s t) (hinj : Function.Injective (toEuclideanLin (Z t)))
    (hW : IsCompl (LinearMap.range (toEuclideanLin (Z t))) W) :
    ∀ᶠ x in 𝓝[s] t, IsCompl (LinearMap.range (toEuclideanLin (Z x))) W := by
  classical
  have := Fintype.ofFinite m
  obtain ⟨K, hKZ, hK⟩ := exists_mul_eq_one_and_ker_toEuclideanLin_eq hinj hW
  have hc : ContinuousWithinAt (fun x ↦ K * Z x) s t :=
    ((continuous_const.matrix_mul continuous_id).tendsto _).comp hZ
  filter_upwards [hc.eventually_isUnit_matrix (by rw [hKZ]; exact isUnit_one)] with x hx
  exact isCompl_range_toEuclideanLin_of_isUnit_mul hK hx

end
