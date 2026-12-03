/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
import TauCeti.Analysis.InnerProductSpace.IsometricSMul

/-!
# The form `Im ⟪·, ·⟫_ℂ`: real coordinates and isometric actions

On `ℂⁿ`, written `z = x + i y` through Tau Ceti's `TauCeti.complexEuclideanEquivRealProd`, the
symplectic form `TauCeti.imInnerSymplecticForm` is `⟪x₁, y₂⟫ - ⟪y₁, x₂⟫`. On any complex inner
product space, an action by isometries that commute with the complex scalars preserves this form.

## Main results

* `TauCeti.imInnerSymplecticForm_apply_eq_inner_complexEuclideanEquivRealProd`: the formula
  above. It is read off Tau Ceti's `TauCeti.isSymplectomorphism_complexEuclideanEquivRealProd_symm`.
* `TauCeti.imInnerSymplecticForm_smul_smul`: an action by isometries commuting with the complex
  scalars is symplectic for `Im ⟪·, ·⟫_ℂ`. It is the counterpart for this form of Tau Ceti's
  `TauCeti.stdSymplecticForm_smul`, and follows from Tau Ceti's
  `TauCeti.inner_smul_smul_of_isIsometricSMul`.
-/

public section

open scoped InnerProductSpace

namespace TauCeti

/-- The form `Im ⟪·, ·⟫_ℂ` of `ℂⁿ` in the real coordinates `z = x + i y` of
`TauCeti.complexEuclideanEquivRealProd`: `ω (x₁ + i y₁, x₂ + i y₂) = ⟪x₁, y₂⟫ - ⟪y₁, x₂⟫`. -/
theorem imInnerSymplecticForm_apply_eq_inner_complexEuclideanEquivRealProd {ι : Type*}
    [Fintype ι] (z z' : EuclideanSpace ℂ ι) :
    imInnerSymplecticForm (EuclideanSpace ℂ ι) z z' =
      ⟪(complexEuclideanEquivRealProd ι z).1, (complexEuclideanEquivRealProd ι z').2⟫_ℝ -
        ⟪(complexEuclideanEquivRealProd ι z).2, (complexEuclideanEquivRealProd ι z').1⟫_ℝ := by
  simpa using SymplecticForm.isSymplectomorphism_iff.1
    (isSymplectomorphism_complexEuclideanEquivRealProd_symm (ι := ι))
    (complexEuclideanEquivRealProd ι z) (complexEuclideanEquivRealProd ι z')

/-- **Isometric actions are symplectic for `Im ⟪·, ·⟫_ℂ`.** If `M` acts on a complex inner product
space by isometries that commute with the complex scalars, then `Im ⟪g • u, g • v⟫ = Im ⟪u, v⟫`.
For instance, the circle acts in this way by scalar multiplication. -/
theorem imInnerSymplecticForm_smul_smul {E M : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [DistribSMul M E] [SMulCommClass M ℂ E] [IsIsometricSMul M E]
    (g : M) (u v : E) :
    imInnerSymplecticForm E (g • u) (g • v) = imInnerSymplecticForm E u v := by
  simp [imInnerSymplecticForm_apply]

end TauCeti

end
