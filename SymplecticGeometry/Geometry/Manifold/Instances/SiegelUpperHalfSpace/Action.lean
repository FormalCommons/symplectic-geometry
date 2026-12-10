/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.SymplecticGroup
public import SymplecticGeometry.Geometry.Manifold.Instances.SiegelUpperHalfSpace
import TauCeti.Analysis.Matrix.BlockFractionalLinear
import SymplecticGeometry.Analysis.Matrix.LinftyOpNorm

/-!
# The action of the real symplectic group on the Siegel upper half space is smooth

The real symplectic group `TauCeti.GLSymplectic (Fin g) ℝ` acts on Tau Ceti's Siegel upper half
space by `Ψ • Z = (A Z + B) (C Z + D)⁻¹`. This file proves that this action is smooth, for the
closed-subgroup charts that Tau Ceti builds on `GLSymplectic` (`TauCeti.Lie.symplecticEmbeddedData`)
and for the real manifold structure of the Siegel upper half space, modelled on the complex
symmetric matrices (`Geometry/Manifold/Instances/SiegelUpperHalfSpace.lean`).

Tau Ceti makes the closed-subgroup charts on `GLSymplectic` instances only locally, in
`TauCeti/Geometry/Manifold/Instances/SymplecticGroup.lean`. This file does the same: the charted
space `(TauCeti.Lie.symplecticEmbeddedData (Fin g) ℝ).chartedSpace` is a local instance, and the
statements below are for it. A file that uses them makes the same local instance, together with
`Matrix.linftyOpTopologicalSpace` and the scope `TauCeti.SiegelUpperHalfSpace`, as the file of the
Siegel manifold says.

## Main results

* `TauCeti.contDiffAt_uncurry_siegelAction`: the map `(M, Ω) ↦ (A Ω + B) (C Ω + D)⁻¹`, from real
  block matrices and complex matrices to complex matrices, is smooth over `ℝ` at every pair where
  `C Ω + D` is invertible.
* `TauCeti.SiegelUpperHalfSpace.contMDiffSMul_GLSymplectic`: the action of `GLSymplectic (Fin g) ℝ`
  on `SiegelUpperHalfSpace g` is smooth.
* `TauCeti.SiegelUpperHalfSpace.contMDiff_GLSymplectic_smul`: for every point `Z`, the orbit map
  `Ψ ↦ Ψ • Z` is smooth, in particular the orbit map of `basePoint = i·1`.

The entrywise analyticity of the fractional linear map is Tau Ceti's
`AnalyticAt.matrix_blockFractionalLinear_apply`, applied here over `ℝ` with the block matrix as a
variable, where Tau Ceti's `TauCeti.analyticAt_siegelAction` applies it over `ℂ` with the block
matrix fixed. The smoothness of the action then follows the proof of Tau Ceti's
`TauCeti.Lie.instContMDiffSMulSymplecticGroup`: compose a smooth map of matrices with the smooth
inclusion of the group into the matrices.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §2.5
-/

public section

noncomputable section

open Matrix
open scoped Manifold ContDiff Matrix.Norms.Operator TauCeti.SiegelUpperHalfSpace

attribute [local instance] Matrix.linftyOpTopologicalSpace

namespace TauCeti

variable {g : ℕ}

/-- The fractional linear map `(M, Ω) ↦ (A Ω + B) (C Ω + D)⁻¹` of a real block matrix
`M = [[A, B], [C, D]]` and a complex matrix `Ω` is smooth over `ℝ`, of every order, as a function
of the pair, at every pair where `C Ω + D` is invertible. -/
theorem contDiffAt_uncurry_siegelAction {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ}
    {Ω : Matrix (Fin g) (Fin g) ℂ} (h : IsUnit (siegelFactor M Ω).det) {k : WithTop ℕ∞} :
    ContDiffAt ℝ k (Function.uncurry siegelAction) (M, Ω) := by
  rw [siegelFactor_eq_blockDenom] at h
  refine Matrix.contDiffAt_linftyOp_iff.2 fun i j ↦ ?_
  simp_rw [Function.uncurry_def, siegelAction_eq_blockFractionalLinear]
  refine (AnalyticAt.matrix_blockFractionalLinear_apply (𝕜 := ℝ)
    (G := fun p : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ × Matrix (Fin g) (Fin g) ℂ ↦
      p.1.map ((↑) : ℝ → ℂ)) (fun a b ↦ ?_) (fun a b ↦ ?_) h.ne_zero i j).contDiffAt
  · have hfst := (LinearMap.toContinuousLinearMap ((entryLinearMap ℝ ℝ a b).comp
      (LinearMap.fst ℝ (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ)
        (Matrix (Fin g) (Fin g) ℂ)))).analyticAt (M, Ω)
    exact (Complex.ofRealCLM.analyticAt _).comp hfst
  · exact (LinearMap.toContinuousLinearMap ((entryLinearMap ℝ ℂ a b).comp
      (LinearMap.snd ℝ (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ)
        (Matrix (Fin g) (Fin g) ℂ)))).analyticAt (M, Ω)

namespace SiegelUpperHalfSpace

/-- The model space of the Siegel upper half space: the complex symmetric matrices. -/
local notation "𝒮" g => selfAdjointMatricesSubmodule (1 : Matrix (Fin g) (Fin g) ℂ)

/-- Tau Ceti's closed-subgroup charts on the real symplectic group, made an instance in this file
only, as Tau Ceti does. -/
local instance : ChartedSpace (Lie.SymplecticGroupModel (Fin g) ℝ) (GLSymplectic (Fin g) ℝ) :=
  (Lie.symplecticEmbeddedData (Fin g) ℝ).chartedSpace

/-- **The action of the real symplectic group on the Siegel upper half space is smooth**, for
Tau Ceti's closed-subgroup charts on `GLSymplectic (Fin g) ℝ` and the real manifold structure of
the Siegel upper half space. -/
theorem contMDiffSMul_GLSymplectic :
    ContMDiffSMul 𝓘(ℝ, Lie.SymplecticGroupModel (Fin g) ℝ) 𝓘(ℝ, 𝒮 g) ∞
      (GLSymplectic (Fin g) ℝ) (SiegelUpperHalfSpace g) where
  contMDiff_smul := by
    refine contMDiff_iff_coe_comp.2 fun p ↦ ?_
    simp only [coe_GLSymplectic_smul]
    -- The pair of matrices `(Ψ, Z)` depends smoothly on the point `(Ψ, Z)`.
    have hpair : ContMDiff (𝓘(ℝ, Lie.SymplecticGroupModel (Fin g) ℝ).prod 𝓘(ℝ, 𝒮 g))
        𝓘(ℝ, Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ × Matrix (Fin g) (Fin g) ℂ) ∞
        (fun q : GLSymplectic (Fin g) ℝ × SiegelUpperHalfSpace g ↦
          (((q.1 : GL (Fin g ⊕ Fin g) ℝ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ),
            (q.2 : Matrix (Fin g) (Fin g) ℂ))) := by
      rw [← modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact ((Units.contMDiff_val.comp
        (Lie.symplecticEmbeddedData (Fin g) ℝ).contMDiff_subtypeVal).comp contMDiff_fst).prodMk
        (contMDiff_coe.comp contMDiff_snd)
    exact (contDiffAt_uncurry_siegelAction
      (SiegelUpperHalfSpace.isUnit_det_siegelFactor
        (Subgroup.inclusion (GSpPos.GLSymplectic_le_GSpPos (Fin g) ℝ) p.1) p.2)).contMDiffAt.comp
      p (hpair p)

/-- For every point `Z` of the Siegel upper half space, the orbit map `Ψ ↦ Ψ • Z` of the real
symplectic group is smooth, for Tau Ceti's closed-subgroup charts on `GLSymplectic (Fin g) ℝ`. -/
theorem contMDiff_GLSymplectic_smul (Z : SiegelUpperHalfSpace g) :
    ContMDiff 𝓘(ℝ, Lie.SymplecticGroupModel (Fin g) ℝ) 𝓘(ℝ, 𝒮 g) ∞
      fun Ψ : GLSymplectic (Fin g) ℝ ↦ Ψ • Z :=
  haveI := contMDiffSMul_GLSymplectic (g := g)
  contMDiff_id.smul contMDiff_const

end SiegelUpperHalfSpace

end TauCeti

end
