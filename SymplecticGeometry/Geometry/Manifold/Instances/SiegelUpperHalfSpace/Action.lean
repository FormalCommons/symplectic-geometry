/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.SymplecticGroup
public import SymplecticGeometry.Geometry.Manifold.Instances.SiegelUpperHalfSpace.Basic
import SymplecticGeometry.Analysis.Complex.SiegelUpperHalfSpace.Analytic

/-!
# The action of the real symplectic group on the Siegel upper half space is smooth

The real symplectic group `TauCeti.GLSymplectic (Fin g) ℝ` acts on Tau Ceti's Siegel upper half
space by `Ψ • Z = (A Z + B) (C Z + D)⁻¹`. This file proves that this action is smooth, for the
closed-subgroup charts that Tau Ceti builds on `GLSymplectic` (`TauCeti.Lie.symplecticEmbeddedData`)
and for the real manifold structure of the Siegel upper half space: Tau Ceti's chart on the
coordinates `TauCeti.SiegelUpperHalfSpace.Coordinates g`, with the real scalars of
`TauCeti.ComplexManifold.isManifold_real`, read through the matrices as in
`Geometry/Manifold/Instances/SiegelUpperHalfSpace/Basic.lean`.

Tau Ceti makes the closed-subgroup charts on `GLSymplectic` instances only locally, in
`TauCeti/Geometry/Manifold/Instances/SymplecticGroup.lean`. This file does the same: the charted
space `(TauCeti.Lie.symplecticEmbeddedData (Fin g) ℝ).chartedSpace` is the local instance
`TauCeti.SiegelUpperHalfSpace.instChartedSpaceGLSymplectic`, and the statements below are for it.
A file that uses them makes that declaration a local instance by name, together with
`Matrix.linftyOpTopologicalSpace` and the scope `TauCeti.SiegelUpperHalfSpace`, as the file of the
Siegel manifold says.

## Main results

* `TauCeti.SiegelUpperHalfSpace.instContMDiffSMulGLSymplectic`: the action of
  `GLSymplectic (Fin g) ℝ` on `SiegelUpperHalfSpace g` is smooth. In particular, for every point
  `Z`, the orbit map `Ψ ↦ Ψ • Z` is smooth by `ContMDiffSMul.contMDiff_smul_const Z`; for
  `Z = basePoint = i·1` this is the smoothness of the orbit map of the base point.

The proof follows Tau Ceti's `TauCeti.Lie.instContMDiffSMulSymplecticGroup`: compose a smooth map
of matrices, here the real analytic map `TauCeti.analyticAt_uncurry_siegelAction`
(`Analysis/Complex/SiegelUpperHalfSpace/Analytic.lean`), with the smooth inclusion of the group
into the matrices.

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

namespace SiegelUpperHalfSpace

/-- Tau Ceti's closed-subgroup charts on the real symplectic group, made an instance in this file
only, as Tau Ceti does. Other files make this declaration a local instance by name, so that all
of them use the same charts and no two declare a copy. -/
local instance instChartedSpaceGLSymplectic :
    ChartedSpace (Lie.SymplecticGroupModel (Fin g) ℝ) (GLSymplectic (Fin g) ℝ) :=
  (Lie.symplecticEmbeddedData (Fin g) ℝ).chartedSpace

/-- **The action of the real symplectic group on the Siegel upper half space is smooth**, for
Tau Ceti's closed-subgroup charts on `GLSymplectic (Fin g) ℝ` and the real manifold structure of
the Siegel upper half space. -/
instance instContMDiffSMulGLSymplectic :
    ContMDiffSMul 𝓘(ℝ, Lie.SymplecticGroupModel (Fin g) ℝ) 𝓘(ℝ, Coordinates g) ∞
      (GLSymplectic (Fin g) ℝ) (SiegelUpperHalfSpace g) where
  contMDiff_smul := by
    refine contMDiff_iff_coe_comp.2 fun p ↦ ?_
    simp only [coe_GLSymplectic_smul]
    -- The pair of matrices `(Ψ, Z)` depends smoothly on the point `(Ψ, Z)`.
    have hpair : ContMDiff (𝓘(ℝ, Lie.SymplecticGroupModel (Fin g) ℝ).prod 𝓘(ℝ, Coordinates g))
        𝓘(ℝ, Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ × Matrix (Fin g) (Fin g) ℂ) ∞
        (fun q : GLSymplectic (Fin g) ℝ × SiegelUpperHalfSpace g ↦
          (((q.1 : GL (Fin g ⊕ Fin g) ℝ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ),
            (q.2 : Matrix (Fin g) (Fin g) ℂ))) := by
      rw [← modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact ((Units.contMDiff_val.comp
        (Lie.symplecticEmbeddedData (Fin g) ℝ).contMDiff_subtypeVal).comp contMDiff_fst).prodMk
        (contMDiff_coe.comp contMDiff_snd)
    exact (analyticAt_uncurry_siegelAction (SiegelUpperHalfSpace.isUnit_det_siegelFactor
      (Subgroup.inclusion (GSpPos.GLSymplectic_le_GSpPos (Fin g) ℝ) p.1) p.2)).contDiffAt
      |>.contMDiffAt.comp p (hpair p)

end SiegelUpperHalfSpace

end TauCeti

end
