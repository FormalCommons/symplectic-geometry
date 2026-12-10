/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.SlashActions
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.RankOne
public import SymplecticGeometry.Analysis.Complex.SiegelUpperHalfSpace.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence

/-!
# The genus-one action on the Siegel upper half space

Tau Ceti's `MulAction` of `TauCeti.GLSymplectic (Fin g) ℝ` on `TauCeti.SiegelUpperHalfSpace g`
acts by `Z ↦ (AZ + B)(CZ + D)⁻¹` (`TauCeti.SiegelUpperHalfSpace.coe_GLSymplectic_smul`). In genus
one this file compares it with Mathlib's action of `SL(2, ℝ)` on `UpperHalfPlane` by Möbius
transformations, through Tau Ceti's identification
`TauCeti.GLSymplecticFin.mulEquivSpecialLinearGroup` of the rank-one symplectic group with
`SL(2, ℝ)`.

## Main results

* `TauCeti.SiegelUpperHalfSpace.homeomorphUpperHalfPlane_smul`: through
  `homeomorphUpperHalfPlane`, the action of `Ψ` is the Möbius action of the matrix of `SL(2, ℝ)`
  with the same entries.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §2.5
-/

public section

noncomputable section

open Complex Matrix
open scoped MatrixGroups

namespace TauCeti.SiegelUpperHalfSpace

/-- The entries of the element of `SL(2, ℝ)` that Tau Ceti attaches to a symplectic matrix of
genus one are those of the matrix. -/
private theorem coe_mulEquivSpecialLinearGroup_symm_mulEquivGLSymplectic
    (Ψ : GLSymplectic (Fin 1) ℝ) (i j : Fin 2) :
    (GLSymplecticFin.mulEquivSpecialLinearGroup ℝ
        ((GLSymplecticFin.mulEquivGLSymplectic 1 ℝ).symm Ψ) : Matrix (Fin 2) (Fin 2) ℝ) i j =
      ((Ψ : GL (Fin 1 ⊕ Fin 1) ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
        (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) := by
  rw [GLSymplecticFin.coe_mulEquivSpecialLinearGroup_apply,
    GLSymplecticFin.coe_mulEquivGLSymplectic_symm_apply]
  simp [Equiv.coe_reindexGL]

/-- In genus one, the action of a symplectic matrix `Ψ` on the Siegel upper half space is, through
`homeomorphUpperHalfPlane`, the Möbius action on the upper half plane of the matrix of `SL(2, ℝ)`
with the same entries. -/
theorem homeomorphUpperHalfPlane_smul (Ψ : GLSymplectic (Fin 1) ℝ)
    (Z : SiegelUpperHalfSpace 1) :
    homeomorphUpperHalfPlane (Ψ • Z) =
      GLSymplecticFin.mulEquivSpecialLinearGroup ℝ
          ((GLSymplecticFin.mulEquivGLSymplectic 1 ℝ).symm Ψ) •
        homeomorphUpperHalfPlane Z := by
  have h₀ : (finSumFinEquiv.symm (0 : Fin (1 + 1)) : Fin 1 ⊕ Fin 1) = Sum.inl 0 := rfl
  have h₁ : (finSumFinEquiv.symm (1 : Fin (1 + 1)) : Fin 1 ⊕ Fin 1) = Sum.inr 0 := rfl
  ext1
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [← Homeomorph.coe_toEquiv, toEquiv_homeomorphUpperHalfPlane,
    coe_mulEquivSpecialLinearGroup_symm_mulEquivGLSymplectic, h₀, h₁]
  simp [siegelAction_def, siegelNumerator_def, siegelFactor_def, Matrix.mul_apply, toBlocks₁₁,
    toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, div_eq_mul_inv]

end TauCeti.SiegelUpperHalfSpace

end
