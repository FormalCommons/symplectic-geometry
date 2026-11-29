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
the matrix block form of `LinearAlgebra/Symplectic/LiouvilleBlockForm.lean`.

* `SymplecticGeometry.modelHandleStdEquiv k m`: the continuous real-linear equivalence
  `ℂᵏ × ℂᵐ ≃ StdSpace (Fin k ⊕ Fin m)` sending `(x + i y, w)` to the point whose `x`-coordinates
  are `(x, Re w)` and whose `y`-coordinates are `(y, Im w)`: on each factor it is
  `TauCeti.complexToRealEuclideanIsometry`, and the two are joined by `StdSpace.sumEquiv`.

## Main results

* `SymplecticGeometry.isSymplectomorphism_modelHandleStdEquiv`: `modelHandleStdEquiv k m` is a
  symplectomorphism from the product form to `stdForm`, since `ω₀(v, w) = Im ⟪v, w⟫` on each
  factor (`SymplecticGeometry.stdForm_apply_eq_im_inner`) and `StdSpace.sumEquiv` splits `ω₀`
  (`SymplecticGeometry.isSymplectomorphism_sumEquiv`).
* `SymplecticGeometry.modelHandleStdEquiv_modelHandleField`: it carries the handle field
  `modelHandleField k m` to the map of the block matrix
  `symplecticSum (fromBlocks (-1) 0 0 (1 - (-1)ᵀ)) ((1 / 2) • 1)`, the block form with `C = -1`
  and `B = 0`; `SymplecticGeometry.conj_modelHandleStdEquiv_modelHandleField` states this as a
  conjugation.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Proposition 12.12 and §12.3.
-/

public section

namespace SymplecticGeometry

open Matrix TauCeti StdSpace

variable (k m : ℕ)

/-- The identification of the handle model `ℂᵏ × ℂᵐ` with the standard model
`StdSpace (Fin k ⊕ Fin m)`: `(x + i y, w)` goes to the point with `x`-coordinates `(x, Re w)` and
`y`-coordinates `(y, Im w)`. -/
noncomputable def modelHandleStdEquiv :
    (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) ≃L[ℝ] StdSpace (Fin k ⊕ Fin m) :=
  ((complexToRealEuclideanIsometry (Fin k)).toContinuousLinearEquiv.prodCongr
    (complexToRealEuclideanIsometry (Fin m)).toContinuousLinearEquiv).trans
      (sumEquiv (Fin k) (Fin m)).symm

theorem modelHandleStdEquiv_def :
    modelHandleStdEquiv k m =
      ((complexToRealEuclideanIsometry (Fin k)).toContinuousLinearEquiv.prodCongr
        (complexToRealEuclideanIsometry (Fin m)).toContinuousLinearEquiv).trans
          (sumEquiv (Fin k) (Fin m)).symm :=
  (rfl)

variable {k m}

/-- Split by `StdSpace.sumEquiv`, `modelHandleStdEquiv k m` is
`complexToRealEuclideanIsometry` on each factor. -/
@[simp]
theorem sumEquiv_modelHandleStdEquiv (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    sumEquiv (Fin k) (Fin m) (modelHandleStdEquiv k m p) =
      (complexToRealEuclideanIsometry (Fin k) p.1, complexToRealEuclideanIsometry (Fin m) p.2) := by
  simp [modelHandleStdEquiv_def]

/-- The `x`-coordinates of `modelHandleStdEquiv k m (x + i y, w)` are `(x, Re w)`. -/
@[simp]
theorem x_modelHandleStdEquiv (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    (modelHandleStdEquiv k m p).x = Sum.elim (fun j ↦ (p.1 j).re) fun j ↦ (p.2 j).re := by
  rw [← (sumEquiv (Fin k) (Fin m)).symm_apply_apply (modelHandleStdEquiv k m p),
    x_sumEquiv_symm, sumEquiv_modelHandleStdEquiv, x_complexToRealEuclideanIsometry,
    x_complexToRealEuclideanIsometry]

/-- The `y`-coordinates of `modelHandleStdEquiv k m (x + i y, w)` are `(y, Im w)`. -/
@[simp]
theorem y_modelHandleStdEquiv (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    (modelHandleStdEquiv k m p).y = Sum.elim (fun j ↦ (p.1 j).im) fun j ↦ (p.2 j).im := by
  rw [← (sumEquiv (Fin k) (Fin m)).symm_apply_apply (modelHandleStdEquiv k m p),
    y_sumEquiv_symm, sumEquiv_modelHandleStdEquiv, y_complexToRealEuclideanIsometry,
    y_complexToRealEuclideanIsometry]

variable (k m) in
/-- `modelHandleStdEquiv k m` is a linear symplectomorphism from the constant form
`Im ⟪·, ·⟫_ℂ ⊕ Im ⟪·, ·⟫_ℂ` of the handle model to the standard form `ω₀` on
`StdSpace (Fin k ⊕ Fin m)`. -/
theorem isSymplectomorphism_modelHandleStdEquiv :
    ((imInnerSymplecticForm (EuclideanSpace ℂ (Fin k))).prod
        (imInnerSymplecticForm (EuclideanSpace ℂ (Fin m)))).IsSymplectomorphism
      (stdForm (Fin k ⊕ Fin m)) (modelHandleStdEquiv k m).toLinearEquiv := by
  refine SymplecticForm.isSymplectomorphism_iff.2 fun u v ↦ ?_
  rw [ContinuousLinearEquiv.coe_toLinearEquiv, ← isSymplectomorphism_sumEquiv.apply,
    ContinuousLinearEquiv.coe_toLinearEquiv, sumEquiv_modelHandleStdEquiv,
    sumEquiv_modelHandleStdEquiv, SymplecticForm.prod_apply, SymplecticForm.prod_apply,
    stdForm_apply_eq_im_inner, stdForm_apply_eq_im_inner, imInnerSymplecticForm_apply,
    imInnerSymplecticForm_apply]

/-- `modelHandleStdEquiv k m` carries the handle field `(x + i y, w) ↦ (-x + 2 i y, w / 2)` to
the map of the block matrix `symplecticSum (fromBlocks (-1) 0 0 (1 - (-1)ᵀ)) ((1 / 2) • 1)` on
`StdSpace (Fin k ⊕ Fin m)`. -/
theorem modelHandleStdEquiv_modelHandleField
    (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    modelHandleStdEquiv k m (modelHandleField k m p) =
      toEuclideanLin (symplecticSum (fromBlocks (-1) 0 0 (1 - (-1)ᵀ)) ((1 / 2 : ℝ) • 1))
        (modelHandleStdEquiv k m p) := by
  refine (sumEquiv (Fin k) (Fin m)).injective ?_
  rw [sumEquiv_toEuclideanLin_symplecticSum, sumEquiv_modelHandleStdEquiv,
    sumEquiv_modelHandleStdEquiv]
  refine Prod.ext (StdSpace.ext ?_ ?_) (StdSpace.ext ?_ ?_)
  · ext j
    simp only [x_toEuclideanLin_fromBlocks, x_complexToRealEuclideanIsometry,
      y_complexToRealEuclideanIsometry]
    simp [Matrix.neg_mulVec]
  · ext j
    simp only [y_toEuclideanLin_fromBlocks, x_complexToRealEuclideanIsometry,
      y_complexToRealEuclideanIsometry]
    simp [Matrix.add_mulVec]
    ring
  · ext j; simp
  · ext j; simp

/-- **The handle field in block form**: conjugated by `modelHandleStdEquiv k m`, the handle field
is the map of `symplecticSum (fromBlocks (-1) 0 0 (1 - (-1)ᵀ)) ((1 / 2) • 1)`, the block form
`C ⊕ (1 - Cᵀ) ⊕ (½ • 1 + B)` with `C = -1` and `B = 0`. -/
theorem conj_modelHandleStdEquiv_modelHandleField :
    (modelHandleStdEquiv k m).toLinearEquiv.conj (modelHandleField k m).toLinearMap =
      toEuclideanLin (symplecticSum (fromBlocks (-1) 0 0 (1 - (-1)ᵀ)) ((1 / 2 : ℝ) • 1)) := by
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨p, rfl⟩ := (modelHandleStdEquiv k m).surjective z
  simp [LinearEquiv.conj_apply, modelHandleStdEquiv_modelHandleField]

end SymplecticGeometry

end
