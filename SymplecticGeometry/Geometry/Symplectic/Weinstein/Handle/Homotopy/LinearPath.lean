/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Model
public import SymplecticGeometry.LinearAlgebra.Symplectic.Standard.Matrix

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

end SymplecticGeometry

end
