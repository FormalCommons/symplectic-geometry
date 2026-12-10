/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Complex.SiegelUpperHalfSpace.Homogeneous
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Levi

/-!
# Symplectic matrices that send the base point to a given point

For a point `Z = X + iY` of Tau Ceti's Siegel upper half space `TauCeti.SiegelUpperHalfSpace g`
and an invertible real matrix `G`, this file considers the product of the translation
`!![1, X; 0, 1]` and the Levi element `!![G, 0; 0, G⁻ᵀ]` of the real symplectic group. Its matrix
is `!![G, X G⁻ᵀ; 0, G⁻ᵀ]`, and when `G Gᵀ = Y` it sends the base point `i𝟙` to `Z`. This is the
element of Tau Ceti's proof of `TauCeti.SiegelUpperHalfSpace.exists_smul_basePoint_eq`, and the
proof of `translationLevi_smul_basePoint` follows that proof.

## Main definitions

* `TauCeti.SiegelUpperHalfSpace.translationLevi Z G`: the product of the translation by the real
  part of `Z` and the Levi element of `G`.

## Main results

* `TauCeti.SiegelUpperHalfSpace.coe_translationLevi`: its matrix is `!![G, X G⁻ᵀ; 0, G⁻ᵀ]`.
* `TauCeti.SiegelUpperHalfSpace.translationLevi_smul_basePoint`: if `G Gᵀ = Y`, it sends `i𝟙`
  to `Z`.

## References

* G. van der Geer, *Siegel modular forms and their applications*, in *The 1-2-3 of modular
  forms*, Springer (2008), §2.
* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §2.5
-/

public section

noncomputable section

open Matrix

namespace TauCeti.SiegelUpperHalfSpace

variable {g : ℕ}

/-- The real part of a point of the Siegel upper half space is symmetric. -/
theorem isSymm_map_re (Z : SiegelUpperHalfSpace g) :
    ((Z : Matrix (Fin g) (Fin g) ℂ).map Complex.re).IsSymm :=
  IsSymm.map (transpose_eq Z.property) Complex.re

/-- For `Z = X + iY` in the Siegel upper half space and `G` an invertible real matrix, the product
of the translation `!![1, X; 0, 1]` and the Levi element `!![G, 0; 0, G⁻ᵀ]`, which is the
symplectic matrix `!![G, X G⁻ᵀ; 0, G⁻ᵀ]` (`coe_translationLevi`). -/
def translationLevi (Z : SiegelUpperHalfSpace g) (G : GL (Fin g) ℝ) : GLSymplectic (Fin g) ℝ :=
  GLSymplectic.upperUnipotent _ (isSymm_map_re Z) * GLSymplectic.leviHom G

theorem translationLevi_def (Z : SiegelUpperHalfSpace g) (G : GL (Fin g) ℝ) :
    translationLevi Z G =
      GLSymplectic.upperUnipotent _ (isSymm_map_re Z) * GLSymplectic.leviHom G :=
  (rfl)

/-- The matrix of `translationLevi Z G` is `!![G, X G⁻ᵀ; 0, G⁻ᵀ]`, for `Z = X + iY`. -/
@[simp]
theorem coe_translationLevi (Z : SiegelUpperHalfSpace g) (G : GL (Fin g) ℝ) :
    (((translationLevi Z G : GLSymplectic (Fin g) ℝ) : GL (Fin g ⊕ Fin g) ℝ) :
        Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) =
      fromBlocks (G : Matrix (Fin g) (Fin g) ℝ)
        ((Z : Matrix (Fin g) (Fin g) ℂ).map Complex.re * (↑G⁻¹ : Matrix (Fin g) (Fin g) ℝ)ᵀ) 0
        (↑G⁻¹ : Matrix (Fin g) (Fin g) ℝ)ᵀ := by
  simp [translationLevi_def, fromBlocks_multiply]

/-- For `Z = X + iY` in the Siegel upper half space and `G` invertible with `G Gᵀ = Y`, the
symplectic matrix `translationLevi Z G` sends the base point `i𝟙` to `Z`. -/
theorem translationLevi_smul_basePoint (Z : SiegelUpperHalfSpace g) {G : GL (Fin g) ℝ}
    (hG : (G : Matrix (Fin g) (Fin g) ℝ) * (G : Matrix (Fin g) (Fin g) ℝ)ᵀ =
      (Z : Matrix (Fin g) (Fin g) ℂ).map Complex.im) :
    translationLevi Z G • basePoint = Z := by
  -- The Levi element sends `i𝟙` to `G (i𝟙) Gᵀ = iY`.
  have hm : ((GLSymplectic.leviHom G • basePoint : SiegelUpperHalfSpace g) :
      Matrix (Fin g) (Fin g) ℂ) =
        Complex.I • ((Z : Matrix (Fin g) (Fin g) ℂ).map Complex.im).map ((↑) : ℝ → ℂ) := by
    rw [← inclusion_smul, coe_leviHom_smul, coe_basePoint, ← hG]
    simp [transpose_map]
  -- The translation then adds `X`.
  refine Subtype.ext ?_
  rw [translationLevi_def, mul_smul, coe_GLSymplectic_smul, hm, GLSymplectic.coe_upperUnipotent,
    siegelAction_translation]
  ext i j
  apply Complex.ext <;> simp

end TauCeti.SiegelUpperHalfSpace

end
