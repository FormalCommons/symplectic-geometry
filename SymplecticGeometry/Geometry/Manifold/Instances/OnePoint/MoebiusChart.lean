/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Diffeomorph

/-!
# A Möbius transformation of the projective line, read in a chart

For an invertible matrix `g ∈ GL(2, 𝕜)`, the map `z ↦ g • z` from `𝕜` to the projective line
`OnePoint 𝕜` is the inclusion `𝕜 → OnePoint 𝕜`, a local diffeomorphism
(`OnePoint.isLocalDiffeomorph_coe`), followed by the Möbius transformation of `g`, a diffeomorphism
of `OnePoint 𝕜` (Tau Ceti's `Diffeomorph.constSmul`, by the analyticity of the action,
`OnePoint.instContMDiffConstSMul`). So it is a local diffeomorphism
(`OnePoint.isLocalDiffeomorph_smul_coe`). Read in a chart `chartAt 𝕜 x` of the projective line, it
is a local diffeomorphism of `𝕜` at every point that it sends into the source of the chart
(`OnePoint.isLocalDiffeomorphAt_chartAt_smul_coe`), by Tau Ceti's
`TauCeti.isLocalDiffeomorphAt_extChartAt`. In particular it is smooth near such a point, with
invertible derivative there; and it is injective on the set of these points, since both the chart
on its source and the Möbius transformation are injective.

## Main results

* `OnePoint.isLocalDiffeomorph_smul_coe`: `z ↦ g • z` is a `C^n` local diffeomorphism from `𝕜` to
  `OnePoint 𝕜`, for every `n`.
* `OnePoint.isLocalDiffeomorphAt_chartAt_smul_coe`: read in the chart at `x`, it is a `C^n` local
  diffeomorphism of `𝕜` at each point that it sends into the source of the chart.
* `OnePoint.injOn_chartAt_smul_coe`: read in the chart at `x`, it is injective on the points that
  it sends into the source of the chart.
-/

public section

open Set
open scoped ContDiff Manifold

namespace OnePoint

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [DecidableEq 𝕜] [ProperSpace 𝕜]

/-- **A Möbius transformation restricted to `𝕜` is a local diffeomorphism.** For `g ∈ GL(2, 𝕜)`,
the map `z ↦ g • z` from `𝕜` to `OnePoint 𝕜` is a `C^n` local diffeomorphism, for every `n`. -/
theorem isLocalDiffeomorph_smul_coe (g : GL (Fin 2) 𝕜) {n : WithTop ℕ∞} :
    IsLocalDiffeomorph 𝓘(𝕜) 𝓘(𝕜) n fun z : 𝕜 ↦ g • (z : OnePoint 𝕜) := fun z ↦
  (isLocalDiffeomorph_coe z).comp
    (hg := (Diffeomorph.constSmul 𝓘(𝕜) ω g).isLocalDiffeomorph_of_le le_top _)

/-- **A Möbius transformation read in a chart.** For `g ∈ GL(2, 𝕜)` and a point `x` of
`OnePoint 𝕜`, the map `z ↦ chartAt 𝕜 x (g • z)` is a `C^n` local diffeomorphism of `𝕜` at every
point `w` such that `g • w` lies in the source of the chart at `x`. -/
theorem isLocalDiffeomorphAt_chartAt_smul_coe (g : GL (Fin 2) 𝕜) (x : OnePoint 𝕜)
    {n : WithTop ℕ∞} {w : 𝕜} (hw : g • (w : OnePoint 𝕜) ∈ (chartAt 𝕜 x).source) :
    IsLocalDiffeomorphAt 𝓘(𝕜) 𝓘(𝕜) n (fun z : 𝕜 ↦ chartAt 𝕜 x (g • (z : OnePoint 𝕜))) w := by
  have hw' : g • (w : OnePoint 𝕜) ∈ (extChartAt 𝓘(𝕜) x).source := by rwa [extChartAt_source]
  have h := (isLocalDiffeomorph_smul_coe g (n := n) w).comp
    (hg := TauCeti.isLocalDiffeomorphAt_extChartAt (I := 𝓘(𝕜)) (n := n) hw' (by
      rw [(isOpen_extChartAt_target x).interior_eq]; exact (extChartAt 𝓘(𝕜) x).map_source hw'))
  simp only [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp] at h
  exact h

/-- **A Möbius transformation read in a chart is injective.** For `g ∈ GL(2, 𝕜)` and a point `x`
of `OnePoint 𝕜`, the map `z ↦ chartAt 𝕜 x (g • z)` is injective on the points `z` such that
`g • z` lies in the source of the chart at `x`. -/
theorem injOn_chartAt_smul_coe (g : GL (Fin 2) 𝕜) (x : OnePoint 𝕜) :
    InjOn (fun z : 𝕜 ↦ chartAt 𝕜 x (g • (z : OnePoint 𝕜)))
      {z | g • (z : OnePoint 𝕜) ∈ (chartAt 𝕜 x).source} := fun _ hz _ hz' h ↦
  coe_injective (smul_left_cancel g ((chartAt 𝕜 x).injOn hz hz' h))

end OnePoint
