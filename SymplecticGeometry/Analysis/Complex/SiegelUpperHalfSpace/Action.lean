/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.RankOne
public import SymplecticGeometry.Analysis.Complex.SiegelUpperHalfSpace.Basic
import TauCeti.Analysis.Complex.SiegelUpperHalfSpace.GenusOne
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence

/-!
# The genus-one action on the Siegel upper half space

Tau Ceti's `MulAction` of `TauCeti.GLSymplectic (Fin g) ℝ` on `TauCeti.SiegelUpperHalfSpace g`
acts by `Z ↦ (AZ + B)(CZ + D)⁻¹` (`TauCeti.SiegelUpperHalfSpace.coe_GLSymplectic_smul`). In genus
one this file compares it with Mathlib's action of `SL(2, ℝ)` on `UpperHalfPlane` by Möbius
transformations, through Tau Ceti's identification
`TauCeti.GLSymplecticFin.mulEquivSpecialLinearGroup` of the rank-one symplectic group with
`SL(2, ℝ)`. The computation of the action is Tau Ceti's
`TauCeti.siegelUpperHalfSpaceOneEquiv_symm_smul`, for the larger group `GSp⁺_2(ℝ)` acting through
`GL (Fin 2) ℝ`; this file reads it for the symplectic group and `SL(2, ℝ)`.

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

/-- In genus one, the action of a symplectic matrix `Ψ` on the Siegel upper half space is, through
`homeomorphUpperHalfPlane`, the Möbius action on the upper half plane of the matrix of `SL(2, ℝ)`
with the same entries. -/
theorem homeomorphUpperHalfPlane_smul (Ψ : GLSymplectic (Fin 1) ℝ)
    (Z : SiegelUpperHalfSpace 1) :
    homeomorphUpperHalfPlane (Ψ • Z) =
      GLSymplecticFin.mulEquivSpecialLinearGroup ℝ
          ((GLSymplecticFin.mulEquivGLSymplectic 1 ℝ).symm Ψ) •
        homeomorphUpperHalfPlane Z := by
  -- Tau Ceti computes the action of `GSp⁺_2(ℝ)` as the Möbius action of `GL (Fin 2) ℝ`;
  -- `SL(2, ℝ)` acts on the upper half plane through `SpecialLinearGroup.mapGL`.
  rw [← inclusion_smul, coe_homeomorphUpperHalfPlane, siegelUpperHalfSpaceOneEquiv_symm_smul,
    MulAction.compHom_smul_def]
  congr 1
  ext i j
  simp only [GeneralLinearGroup.reindex_apply, SpecialLinearGroup.mapGL_coe_matrix,
    SpecialLinearGroup.map_apply_coe, GLSymplecticFin.coe_mulEquivSpecialLinearGroup_apply,
    GLSymplecticFin.coe_mulEquivGLSymplectic_symm_apply]
  simp [Equiv.coe_reindexGL]

end TauCeti.SiegelUpperHalfSpace

end
