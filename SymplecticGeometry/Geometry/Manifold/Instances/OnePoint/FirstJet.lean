/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
import TauCeti.Geometry.Manifold.Instances.OnePoint.FirstJet
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Diffeomorph

/-!
# Möbius transformations read in charts

This file reads a transformation `z ↦ g • z` of the projective line `OnePoint 𝕜` in charts, as a
function of `z : 𝕜`.

**In any chart.** Let a group `G` act on `OnePoint 𝕜` by analytic maps, such as `GL(2, 𝕜)`,
`PGL(2, 𝕜)` or `PSL(2, 𝕜)` by Möbius transformations. For `g : G`, the map `z ↦ g • z` from `𝕜` to
`OnePoint 𝕜` is the inclusion `𝕜 → OnePoint 𝕜`, a local diffeomorphism
(`OnePoint.isLocalDiffeomorph_coe`), followed by the diffeomorphism `Diffeomorph.constSmul` of
`g`, so it is a local diffeomorphism (`OnePoint.isLocalDiffeomorph_smul_coe`). A chart of the
maximal atlas is a local diffeomorphism at each point of its source (Tau Ceti's
`OpenPartialHomeomorph.isLocalDiffeomorphAt_of_mem_maximalAtlas`), so read in a chart
`chartAt 𝕜 x`, the map is a local diffeomorphism of `𝕜` at every point that it sends into the
source of the chart (`OnePoint.isLocalDiffeomorphAt_chartAt_smul_coe`). In particular it is smooth
near such a point, with invertible derivative there; and it is injective on the set of these
points (`OnePoint.injOn_chartAt_smul_coe`), since both the chart on its source and `g` are
injective.

**In the affine chart.** Tau Ceti's file
`TauCeti/Geometry/Manifold/Instances/OnePoint/FirstJet.lean` reads a Möbius transformation `g`
near a finite point `z` in the preferred charts of `OnePoint 𝕜` at `z` and at `g • z`, through
`writtenInExtChartAt`, and shows that its derivative there is nonzero
(`OnePoint.deriv_writtenInExtChartAt_pgl_smul_coe_ne_zero`). When `g • z` is finite as well, both
charts are the affine chart, and Tau Ceti's `OnePoint.writtenInExtChartAt_coe_of_ne_infty`
identifies that reading with the function `w ↦ affineChart (g • w)` of `w : 𝕜`. Its derivative at
`z` is therefore nonzero (`OnePoint.deriv_affineChart_pgl_smul_coe_ne_zero`). This is the form in
which cross ratios, which are Möbius transformations of their last argument, are differentiated in
coordinates.

## Main results

* `OnePoint.isLocalDiffeomorph_smul_coe`: `z ↦ g • z` is a `C^n` local diffeomorphism from `𝕜` to
  `OnePoint 𝕜`, for every `n`.
* `OnePoint.isLocalDiffeomorphAt_chartAt_smul_coe`: read in the chart at `x`, it is a `C^n` local
  diffeomorphism of `𝕜` at each point that it sends into the source of the chart.
* `OnePoint.injOn_chartAt_smul_coe`: read in the chart at `x`, it is injective on the points that
  it sends into the source of the chart.
* `OnePoint.deriv_affineChart_pgl_smul_coe_ne_zero`: for `g ∈ PGL(2, 𝕜)`, the derivative of
  `w ↦ affineChart (g • w)` is nonzero at a finite point with finite image.
-/

public section

open Set
open scoped Manifold MatrixGroups

namespace OnePoint

section Chart

open scoped ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜]
  {G : Type*} [Group G] [MulAction G (OnePoint 𝕜)]

/-- **A transformation of the projective line restricted to `𝕜` is a local diffeomorphism.** For
`g` in a group acting on `OnePoint 𝕜` by analytic maps, the map `z ↦ g • z` from `𝕜` to
`OnePoint 𝕜` is a `C^n` local diffeomorphism, for every `n`. -/
theorem isLocalDiffeomorph_smul_coe [ContMDiffConstSMul 𝓘(𝕜) ω G (OnePoint 𝕜)] (g : G)
    {n : WithTop ℕ∞} :
    IsLocalDiffeomorph 𝓘(𝕜) 𝓘(𝕜) n fun z : 𝕜 ↦ g • (z : OnePoint 𝕜) := fun z ↦
  (isLocalDiffeomorph_coe z).comp
    (hg := (Diffeomorph.constSmul 𝓘(𝕜) ω g).isLocalDiffeomorph_of_le le_top _)

/-- **A transformation of the projective line read in a chart.** For `g` in a group acting on
`OnePoint 𝕜` by analytic maps and a point `x` of `OnePoint 𝕜`, the map `z ↦ chartAt 𝕜 x (g • z)`
is a `C^n` local diffeomorphism of `𝕜` at every point `w` such that `g • w` lies in the source of
the chart at `x`. -/
theorem isLocalDiffeomorphAt_chartAt_smul_coe [ContMDiffConstSMul 𝓘(𝕜) ω G (OnePoint 𝕜)]
    (g : G) (x : OnePoint 𝕜) {n : WithTop ℕ∞} {w : 𝕜}
    (hw : g • (w : OnePoint 𝕜) ∈ (chartAt 𝕜 x).source) :
    IsLocalDiffeomorphAt 𝓘(𝕜) 𝓘(𝕜) n (fun z : 𝕜 ↦ chartAt 𝕜 x (g • (z : OnePoint 𝕜))) w :=
  (isLocalDiffeomorph_smul_coe g w).comp
    (hg := (chartAt 𝕜 x).isLocalDiffeomorphAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas x) hw)

/-- **A transformation of the projective line read in a chart is injective.** For `g` in a group
acting on `OnePoint 𝕜` and a point `x` of `OnePoint 𝕜`, the map `z ↦ chartAt 𝕜 x (g • z)` is
injective on the points `z` such that `g • z` lies in the source of the chart at `x`. -/
theorem injOn_chartAt_smul_coe (g : G) (x : OnePoint 𝕜) :
    InjOn (fun z : 𝕜 ↦ chartAt 𝕜 x (g • (z : OnePoint 𝕜)))
      {z | g • (z : OnePoint 𝕜) ∈ (chartAt 𝕜 x).source} := fun _ hz _ hz' h ↦
  coe_injective (smul_left_cancel g ((chartAt 𝕜 x).injOn hz hz' h))

end Chart

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [DecidableEq 𝕜] [ProperSpace 𝕜]

/-- **The derivative of a Möbius transformation in the affine chart is nonzero** at a finite point
`z` with finite image: `w ↦ affineChart (g • w)` has nonzero derivative at `z`. -/
theorem deriv_affineChart_pgl_smul_coe_ne_zero (g : PGL(2, 𝕜)) {z : 𝕜}
    (hz : g • (z : OnePoint 𝕜) ≠ ∞) :
    deriv (fun w : 𝕜 ↦ affineChart (g • (w : OnePoint 𝕜))) z ≠ 0 := by
  rw [← writtenInExtChartAt_coe_of_ne_infty (f := (g • ·)) hz]
  exact deriv_writtenInExtChartAt_pgl_smul_coe_ne_zero g z

end OnePoint
