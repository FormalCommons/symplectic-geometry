/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
import TauCeti.Geometry.Manifold.Instances.OnePoint.FirstJet

/-!
# Möbius transformations read in the affine chart

Tau Ceti's file `TauCeti/Geometry/Manifold/Instances/OnePoint/FirstJet.lean` reads a Möbius
transformation `g` near a finite point `z` in the preferred charts of `OnePoint 𝕜` at `z` and at
`g • z`, through `writtenInExtChartAt`, and shows that its derivative there is nonzero
(`OnePoint.deriv_writtenInExtChartAt_pgl_smul_coe_ne_zero`). When `g • z` is finite as well, both
charts are the affine chart, so this is the function `w ↦ affineChart (g • w)` of `w : 𝕜`
(`OnePoint.writtenInExtChartAt_pgl_smul_coe`), whose derivative at `z` is therefore nonzero
(`OnePoint.deriv_affineChart_pgl_smul_coe_ne_zero`). This is the form in which cross ratios,
which are Möbius transformations of their last argument, are differentiated in coordinates.
-/

public section

open scoped Manifold MatrixGroups

namespace OnePoint

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [DecidableEq 𝕜] [ProperSpace 𝕜]

/-- **A Möbius transformation between finite points, in the affine chart.** If `g • z` is finite,
`g` read in the preferred charts at `z` and at `g • z` is `w ↦ affineChart (g • w)`. -/
theorem writtenInExtChartAt_pgl_smul_coe (g : PGL(2, 𝕜)) {z : 𝕜}
    (hz : g • (z : OnePoint 𝕜) ≠ ∞) :
    writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) (z : OnePoint 𝕜) (fun y ↦ g • y) =
      fun w : 𝕜 ↦ affineChart (g • (w : OnePoint 𝕜)) := by
  obtain ⟨y, hy⟩ := ne_infty_iff_exists.1 hz
  funext w
  simp [writtenInExtChartAt, ← hy]

/-- **The derivative of a Möbius transformation in the affine chart is nonzero** at a finite point
`z` with finite image: `w ↦ affineChart (g • w)` has nonzero derivative at `z`. -/
theorem deriv_affineChart_pgl_smul_coe_ne_zero (g : PGL(2, 𝕜)) {z : 𝕜}
    (hz : g • (z : OnePoint 𝕜) ≠ ∞) :
    deriv (fun w : 𝕜 ↦ affineChart (g • (w : OnePoint 𝕜))) z ≠ 0 := by
  rw [← writtenInExtChartAt_pgl_smul_coe g hz]
  exact deriv_writtenInExtChartAt_pgl_smul_coe_ne_zero g z

end OnePoint
