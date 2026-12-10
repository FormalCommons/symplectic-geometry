/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Complex.SiegelUpperHalfSpace
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.BlockFractionalLinear
import TauCeti.Analysis.Matrix.Normed

/-!
# Real analyticity of the fractional linear action in the block matrix and the point

Tau Ceti's `TauCeti.siegelAction M Ω = (A Ω + B) (C Ω + D)⁻¹` is defined for a real block matrix
`M = [[A, B], [C, D]]` and a complex `g × g` matrix `Ω`. Tau Ceti proves that it is complex
analytic in `Ω` for a fixed `M` (`TauCeti.analyticAt_siegelAction`). This file proves that it is
real analytic as a function of the pair `(M, Ω)`, at each pair where `C Ω + D` is invertible.
The statement uses the `L∞` operator norm `Matrix.Norms.Operator` on the matrices, the norm of the
real manifold structure on the Siegel upper half space.

The proof applies Tau Ceti's `AnalyticAt.matrix_blockFractionalLinear_apply` over `ℝ` with the
block matrix as a variable, where Tau Ceti's `TauCeti.analyticAt_siegelAction` applies it over `ℂ`
with the block matrix fixed.

## Main results

* `TauCeti.analyticAt_uncurry_siegelAction`: `(M, Ω) ↦ siegelAction M Ω` is real analytic at
  each pair where the automorphy factor `C Ω + D` is invertible.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §2.5
-/

public section

open Matrix
open scoped Matrix.Norms.Operator

namespace TauCeti

variable {g : ℕ}

/-- The fractional linear map `(M, Ω) ↦ (A Ω + B) (C Ω + D)⁻¹` of a real block matrix
`M = [[A, B], [C, D]]` and a complex matrix `Ω` is real analytic, as a function of the pair, at
every pair where `C Ω + D` is invertible. -/
theorem analyticAt_uncurry_siegelAction {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ}
    {Ω : Matrix (Fin g) (Fin g) ℂ} (h : IsUnit (siegelFactor M Ω).det) :
    AnalyticAt ℝ (Function.uncurry siegelAction) (M, Ω) := by
  rw [siegelFactor_eq_blockDenom] at h
  -- Each entry is analytic, by Tau Ceti's entrywise analyticity of the fractional linear map.
  have hentries : AnalyticAt ℝ
      (fun p : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ × Matrix (Fin g) (Fin g) ℂ ↦
        fun i j ↦ blockFractionalLinear (p.1.map ((↑) : ℝ → ℂ)) p.2 i j) (M, Ω) := by
    refine AnalyticAt.pi fun i ↦ AnalyticAt.pi fun j ↦
      AnalyticAt.matrix_blockFractionalLinear_apply (𝕜 := ℝ)
        (G := fun p : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ × Matrix (Fin g) (Fin g) ℂ ↦
          p.1.map ((↑) : ℝ → ℂ)) (fun a b ↦ ?_) (fun a b ↦ ?_) h.ne_zero i j
    · have hfst := (LinearMap.toContinuousLinearMap ((entryLinearMap ℝ ℝ a b).comp
        (LinearMap.fst ℝ (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ)
          (Matrix (Fin g) (Fin g) ℂ)))).analyticAt (M, Ω)
      exact (Complex.ofRealCLM.analyticAt _).comp hfst
    · exact (LinearMap.toContinuousLinearMap ((entryLinearMap ℝ ℂ a b).comp
        (LinearMap.snd ℝ (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ)
          (Matrix (Fin g) (Fin g) ℂ)))).analyticAt (M, Ω)
  -- Pass from the entries to the matrix through `Matrix.of`, a continuous linear equivalence.
  have heq : Function.uncurry siegelAction = ofContinuousLinearEquiv ℝ ∘
      fun p : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ × Matrix (Fin g) (Fin g) ℂ ↦
        fun i j ↦ blockFractionalLinear (p.1.map ((↑) : ℝ → ℂ)) p.2 i j := by
    ext ⟨M', Ω'⟩ i j
    simp [coe_ofContinuousLinearEquiv, siegelAction_eq_blockFractionalLinear]
  rw [heq]
  exact ((ofContinuousLinearEquiv ℝ).analyticAt _).comp hentries

end TauCeti

end
