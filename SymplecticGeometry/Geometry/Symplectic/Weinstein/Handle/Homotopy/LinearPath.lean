/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Model
public import SymplecticGeometry.LinearAlgebra.Symplectic.Standard.Matrix
public import SymplecticGeometry.LinearAlgebra.Symplectic.LiouvilleBlockForm
import SymplecticGeometry.Analysis.ODE.SpectralSubspace
import SymplecticGeometry.LinearAlgebra.Eigenspace.Hyperbolic

/-!
# Linear Liouville fields on the handle model

This file compares the model of the standard Weinstein handle, `ℂᵏ × ℂᵐ` with the constant form
`Im ⟪·, ·⟫_ℂ ⊕ Im ⟪·, ·⟫_ℂ` (`Handle/Model.lean`), with the standard model
`StdSpace (Fin k ⊕ Fin m)` of linear symplectic geometry, on which linear Liouville fields have
the matrix block form of `LinearAlgebra/Symplectic/LiouvilleBlockForm.lean`. The comparison is
the symplectomorphism `StdSpace.complexProdEquiv (Fin k) (Fin m)`
(`SymplecticGeometry.isSymplectomorphism_complexProdEquiv`).

## Main results

* `SymplecticGeometry.complexProdEquiv_modelHandleField`: `complexProdEquiv (Fin k) (Fin m)`
  carries the handle field `modelHandleField k m` to the map of the block matrix
  `symplecticSum (fromBlocks (-1) 0 0 (1 - (-1)ᵀ)) ((1 / 2) • 1)`, the block form with `C = -1`
  and `B = 0`; `SymplecticGeometry.conj_complexProdEquiv_modelHandleField` states this as a
  conjugation.
* `SymplecticGeometry.hyperbolicLiouvilleFields k m`: the continuous real-linear maps `A` of
  `ℂᵏ × ℂᵐ` with `A - ½ • 1` in the symplectic Lie algebra of the constant form, no eigenvalue on
  the imaginary axis, and a stable subspace (`ContinuousLinearMap.stableSubspace`) of
  dimension `k`.
* `SymplecticGeometry.mem_hyperbolicLiouvilleFields_iff_mem_hyperbolicLiouvilleMatrices`: through
  `complexProdEquiv (Fin k) (Fin m)` these are the matrices of
  `SymplecticGeometry.hyperbolicLiouvilleMatrices k m`; the stable subspace has the dimension of
  the spectral subspace for real part `< 0`
  (`ContinuousLinearMap.finrank_stableSubspace_eq_finrank_spectralSubspace`).
* `SymplecticGeometry.modelHandleField_mem_hyperbolicLiouvilleFields` and
  `SymplecticGeometry.isPathConnected_hyperbolicLiouvilleFields`: the set contains the handle
  field and is path-connected, as the image of the path-connected set of matrices
  (`SymplecticGeometry.isPathConnected_hyperbolicLiouvilleMatrices`).

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Proposition 12.12 and §12.3.
-/

public section

namespace SymplecticGeometry

open Matrix TauCeti StdSpace

variable {k m : ℕ}

/-- `complexProdEquiv (Fin k) (Fin m)` carries the handle field
`(x + i y, w) ↦ (-x + 2 i y, w / 2)` to the map of the block matrix
`symplecticSum (fromBlocks (-1) 0 0 (1 - (-1)ᵀ)) ((1 / 2) • 1)` on `StdSpace (Fin k ⊕ Fin m)`. -/
theorem complexProdEquiv_modelHandleField
    (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    complexProdEquiv (Fin k) (Fin m) (modelHandleField k m p) =
      toEuclideanLin (symplecticSum (fromBlocks (-1) 0 0 (1 - (-1)ᵀ)) ((1 / 2 : ℝ) • 1))
        (complexProdEquiv (Fin k) (Fin m) p) := by
  refine (sumEquiv (Fin k) (Fin m)).injective ?_
  rw [sumEquiv_toEuclideanLin_symplecticSum, sumEquiv_complexProdEquiv,
    sumEquiv_complexProdEquiv]
  refine Prod.ext (StdSpace.ext ?_ ?_) (StdSpace.ext ?_ ?_)
  · ext j
    simp only [x_toEuclideanLin_fromBlocks, x_complexToRealEuclideanIsometry,
      y_complexToRealEuclideanIsometry]
    simp [Matrix.neg_mulVec]
  · ext j
    simp only [y_toEuclideanLin_fromBlocks, x_complexToRealEuclideanIsometry,
      y_complexToRealEuclideanIsometry, im_modelHandleField_apply_fst_apply, zero_mulVec,
      transpose_neg, transpose_one, sub_neg_eq_add, add_mulVec, one_mulVec, Pi.add_apply,
      Pi.zero_apply, zero_add]
    ring
  · ext j; simp
  · ext j; simp

/-- **The handle field in block form**: conjugated by `complexProdEquiv (Fin k) (Fin m)`, the
handle field is the map of `symplecticSum (fromBlocks (-1) 0 0 (1 - (-1)ᵀ)) ((1 / 2) • 1)`, the
block form `C ⊕ (1 - Cᵀ) ⊕ (½ • 1 + B)` with `C = -1` and `B = 0`. -/
theorem conj_complexProdEquiv_modelHandleField :
    (complexProdEquiv (Fin k) (Fin m)).toLinearEquiv.conj (modelHandleField k m).toLinearMap =
      toEuclideanLin (symplecticSum (fromBlocks (-1) 0 0 (1 - (-1)ᵀ)) ((1 / 2 : ℝ) • 1)) := by
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨p, rfl⟩ := (complexProdEquiv (Fin k) (Fin m)).surjective z
  simp [LinearEquiv.conj_apply, complexProdEquiv_modelHandleField]

variable (k m) in
/-- The hyperbolic linear Liouville fields of index `k` on the handle model `ℂᵏ × ℂᵐ`: the
continuous real-linear maps `A` with `A - ½ • 1` in the symplectic Lie algebra of the constant form
`Im ⟪·, ·⟫_ℂ ⊕ Im ⟪·, ·⟫_ℂ`, with no eigenvalue on the imaginary axis (no `v, w`, not both zero,
with `A v = -b • w` and `A w = b • v`), and with a stable subspace of dimension `k`. -/
def hyperbolicLiouvilleFields (k m : ℕ) :
    Set ((EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) →L[ℝ]
      EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :=
  {A | (A : _ →ₗ[ℝ] _) - (1 / 2 : ℝ) • 1 ∈ skewAdjointLieSubalgebra
      ((imInnerSymplecticForm (EuclideanSpace ℂ (Fin k))).prod
        (imInnerSymplecticForm (EuclideanSpace ℂ (Fin m)))).toBilinForm ∧
    (∀ (b : ℝ) (v w : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)),
      A v = -b • w → A w = b • v → v = 0 ∧ w = 0) ∧
    Module.finrank ℝ A.stableSubspace = k}

/-- Membership in `hyperbolicLiouvilleFields k m`, unfolded. -/
theorem mem_hyperbolicLiouvilleFields_iff
    {A : (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) →L[ℝ]
      EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)} :
    A ∈ hyperbolicLiouvilleFields k m ↔
      (A : _ →ₗ[ℝ] _) - (1 / 2 : ℝ) • 1 ∈ skewAdjointLieSubalgebra
        ((imInnerSymplecticForm (EuclideanSpace ℂ (Fin k))).prod
          (imInnerSymplecticForm (EuclideanSpace ℂ (Fin m)))).toBilinForm ∧
      (∀ (b : ℝ) (v w : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)),
        A v = -b • w → A w = b • v → v = 0 ∧ w = 0) ∧
      Module.finrank ℝ A.stableSubspace = k :=
  Iff.rfl

/-- Read in the standard model through `complexProdEquiv (Fin k) (Fin m)`, the hyperbolic linear
Liouville fields of index `k` on `ℂᵏ × ℂᵐ` are the matrices of `hyperbolicLiouvilleMatrices k m`:
`A` lies in `hyperbolicLiouvilleFields k m` if and only if the matrix of
`complexProdEquiv ∘ A ∘ complexProdEquiv⁻¹` lies in `hyperbolicLiouvilleMatrices k m`. -/
theorem mem_hyperbolicLiouvilleFields_iff_mem_hyperbolicLiouvilleMatrices
    {A : (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) →L[ℝ]
      EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)} :
    A ∈ hyperbolicLiouvilleFields k m ↔
      toEuclideanLin.symm ((complexProdEquiv (Fin k) (Fin m)).toLinearEquiv.conj A) ∈
        hyperbolicLiouvilleMatrices k m := by
  have hΦ := isSymplectomorphism_complexProdEquiv (Fin k) (Fin m)
  rw [mem_hyperbolicLiouvilleMatrices_iff, LinearEquiv.apply_symm_apply]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨hΦ.conj_sub_smul_one_mem_skewAdjointLieSubalgebra h₁,
      LinearEquiv.eq_zero_of_conj_apply_eq_neg_smul_of_conj_apply_eq_smul _ h₂, ?_⟩
    rw [Module.End.spectralSubspace_conj, LinearEquiv.finrank_map_eq]
    exact (ContinuousLinearMap.finrank_stableSubspace_eq_finrank_spectralSubspace h₂).symm.trans h₃
  · rintro ⟨h₁, h₂, h₃⟩
    have hA : (complexProdEquiv (Fin k) (Fin m)).toLinearEquiv.symm.conj
        ((complexProdEquiv (Fin k) (Fin m)).toLinearEquiv.conj A) = A := by
      ext p <;> simp
    have h₂' := LinearEquiv.eq_zero_of_conj_apply_eq_neg_smul_of_conj_apply_eq_smul
      (complexProdEquiv (Fin k) (Fin m)).toLinearEquiv.symm h₂
    rw [hA] at h₂'
    refine ⟨hA ▸ hΦ.symm.conj_sub_smul_one_mem_skewAdjointLieSubalgebra h₁, h₂', ?_⟩
    refine (ContinuousLinearMap.finrank_stableSubspace_eq_finrank_spectralSubspace h₂').trans
      (Eq.trans ?_ h₃)
    rw [Module.End.spectralSubspace_conj, LinearEquiv.finrank_map_eq]

/-- The standard Weinstein handle field `modelHandleField k m` is a hyperbolic linear Liouville
field of index `k`. -/
theorem modelHandleField_mem_hyperbolicLiouvilleFields :
    modelHandleField k m ∈ hyperbolicLiouvilleFields k m := by
  rw [mem_hyperbolicLiouvilleFields_iff_mem_hyperbolicLiouvilleMatrices,
    conj_complexProdEquiv_modelHandleField, LinearEquiv.symm_apply_apply]
  exact symplecticSum_neg_one_mem_hyperbolicLiouvilleMatrices

variable (k m) in
/-- **The hyperbolic linear Liouville fields of index `k` on the handle model form a
path-connected set**: any two continuous real-linear maps of `ℂᵏ × ℂᵐ` with `A - ½ • 1` in the
symplectic Lie algebra of `Im ⟪·, ·⟫_ℂ ⊕ Im ⟪·, ·⟫_ℂ`, no eigenvalue on the imaginary axis, and
a stable subspace of dimension `k` are joined by a path of such maps. The set contains
`modelHandleField k m` (`modelHandleField_mem_hyperbolicLiouvilleFields`). -/
theorem isPathConnected_hyperbolicLiouvilleFields :
    IsPathConnected (hyperbolicLiouvilleFields k m) := by
  set Φ := (complexProdEquiv (Fin k) (Fin m)).toLinearEquiv
  -- The matrices act on `ℂᵏ × ℂᵐ` through `Φ`; this is a linear map of finite-dimensional spaces.
  let L : Matrix ((Fin k ⊕ Fin m) ⊕ (Fin k ⊕ Fin m)) ((Fin k ⊕ Fin m) ⊕ (Fin k ⊕ Fin m)) ℝ →ₗ[ℝ]
      ((EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) →L[ℝ]
        EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :=
    LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ Φ.symm.conj.toLinearMap ∘ₗ
      toEuclideanLin.toLinearMap
  have hL (M) : Φ.conj (L M : _ →ₗ[ℝ] _) = toEuclideanLin M := by
    ext z <;> simp [L]
  have himage : L '' hyperbolicLiouvilleMatrices k m = hyperbolicLiouvilleFields k m := by
    refine Set.Subset.antisymm ?_ fun A hA => ⟨_,
      mem_hyperbolicLiouvilleFields_iff_mem_hyperbolicLiouvilleMatrices.1 hA, ?_⟩
    · rintro _ ⟨M, hM, rfl⟩
      rwa [mem_hyperbolicLiouvilleFields_iff_mem_hyperbolicLiouvilleMatrices, hL,
        LinearEquiv.symm_apply_apply]
    · ext p <;> simp [L, Φ]
  rw [← himage]
  exact (isPathConnected_hyperbolicLiouvilleMatrices k m).image L.continuous_of_finiteDimensional

end SymplecticGeometry

end
