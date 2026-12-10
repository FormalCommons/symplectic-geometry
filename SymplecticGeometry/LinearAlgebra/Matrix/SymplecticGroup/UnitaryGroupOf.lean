/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
import TauCeti.LinearAlgebra.Matrix.OfReal

/-!
# Real symplectic matrices in the quasi-split unitary group

A real matrix `Ψ` with `Ψᵀ J Ψ = J`, read over `ℂ`, satisfies `Ψᴴ J Ψ = J`, since its entries
are real. So the real symplectic group `Sp(2n, ℝ)` lies in Tau Ceti's unitary group
`U(n, n) = Matrix.unitaryGroupOf (Matrix.J l ℂ)` of the skew-hermitian form with Gram matrix `J`.
This lets the block identities that Tau Ceti proves for `U(n, n)`, such as those of
`TauCeti/LinearAlgebra/Matrix/UnitaryGroup/QuasiSplit.lean`, be applied to real symplectic
matrices.

## Main results

* `Matrix.SymplecticGroup.coe_map_ofReal_ofSymplecticGroup`: the underlying matrix of a real
  symplectic matrix read in `GL (l ⊕ l) ℂ`.
* `Matrix.SymplecticGroup.map_ofReal_mem_unitaryGroupOf_J`: a real symplectic matrix, read in
  `GL (l ⊕ l) ℂ`, lies in `Matrix.unitaryGroupOf (Matrix.J l ℂ)`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §2.5
-/

public section

open Complex Matrix

namespace Matrix.SymplecticGroup

variable {l : Type*} [Fintype l] [DecidableEq l]

/-- A real symplectic matrix, read in `GL (l ⊕ l) ℂ`, has the complex matrix with the same entries
as underlying matrix. -/
theorem coe_map_ofReal_ofSymplecticGroup {Ψ : Matrix (l ⊕ l) (l ⊕ l) ℝ}
    (hΨ : Ψ ∈ symplecticGroup l ℝ) :
    ((GeneralLinearGroup.map ofRealHom (TauCeti.GLSymplectic.ofSymplecticGroup l ℝ ⟨Ψ, hΨ⟩) :
      GL (l ⊕ l) ℂ) : Matrix (l ⊕ l) (l ⊕ l) ℂ) = Ψ.map ofReal := by
  ext
  simp [GeneralLinearGroup.map_apply]

/-- A real symplectic matrix, read over `ℂ`, lies in the unitary group `U(l, l)` of the
skew-hermitian form with Gram matrix `Matrix.J l ℂ`. -/
theorem map_ofReal_mem_unitaryGroupOf_J {Ψ : Matrix (l ⊕ l) (l ⊕ l) ℝ}
    (hΨ : Ψ ∈ symplecticGroup l ℝ) :
    GeneralLinearGroup.map ofRealHom (TauCeti.GLSymplectic.ofSymplecticGroup l ℝ ⟨Ψ, hΨ⟩) ∈
      unitaryGroupOf (J l ℂ) := by
  rw [mem_unitaryGroupOf_iff, coe_map_ofReal_ofSymplecticGroup, star_eq_conjTranspose,
    conjTranspose_map_ofReal]
  exact SymplecticGroup.mem_iff'.1 (SymplecticGroup.map_mem hΨ ofRealHom)

end Matrix.SymplecticGroup

end
