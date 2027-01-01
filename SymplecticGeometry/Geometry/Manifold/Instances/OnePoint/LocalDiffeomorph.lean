/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# The inclusion of `𝕜` in the projective line is a local diffeomorphism

The inclusion `𝕜 → OnePoint 𝕜` is the inverse of Tau Ceti's affine chart `OnePoint.affineChart`,
whose target is all of `𝕜`, and so is a local diffeomorphism at every regularity, by Tau Ceti's
`OpenPartialHomeomorph.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas`. For `𝕜 = ℂ` it is a local
biholomorphism onto the Riemann sphere minus `∞`. Tau Ceti's `OnePoint.contMDiff_coe` gives the
smoothness of the inclusion alone. Since the affine chart is the chart at every finite point,
smoothness at a finite point is read on `𝕜`, with `OnePoint 𝕜` regarded as a manifold over any
normed field `𝕜₀` over which `𝕜` is a normed space.

## Main results

* `OnePoint.isLocalDiffeomorph_coe`: the inclusion `𝕜 → OnePoint 𝕜` is a `C^n` local
  diffeomorphism.
* `OnePoint.contMDiffAt_comp_coe_iff`: with `OnePoint 𝕜` regarded as a manifold over a normed
  field `𝕜₀` over which `𝕜` is a normed space, a map out of `OnePoint 𝕜` is `C^n` at a finite point
  exactly when its restriction to `𝕜` is.
-/

public section

open Manifold

namespace OnePoint

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜]

/-- The inclusion `𝕜 → OnePoint 𝕜` is a `C^n` local diffeomorphism, for every `n`: it is the
inverse of the affine chart, whose target is all of `𝕜`. -/
theorem isLocalDiffeomorph_coe {n : WithTop ℕ∞} :
    IsLocalDiffeomorph 𝓘(𝕜) 𝓘(𝕜) n ((↑) : 𝕜 → OnePoint 𝕜) := fun z ↦ by
  have h := affineChart.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas
    (affineChart_mem_maximalAtlas (n := n)) (y := z) (by simp [affineChart_target])
  rwa [show ⇑(affineChart.symm : OpenPartialHomeomorph 𝕜 (OnePoint 𝕜)) = (↑) from
    funext affineChart_symm_apply] at h

variable {𝕜₀ : Type*} [NontriviallyNormedField 𝕜₀] [NormedSpace 𝕜₀ 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜₀ E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜₀ E H} [TopologicalSpace M] [ChartedSpace H M] {n : WithTop ℕ∞}

/-- **Smoothness at a finite point.** For `OnePoint 𝕜` regarded as a manifold over a normed field
`𝕜₀` over which `𝕜` is a normed space, a map `v` out of it is `C^n` at a finite point `z` exactly
when its restriction to `𝕜` is `C^n` at `z`: the affine chart at `z` has the inclusion as
inverse. -/
theorem contMDiffAt_comp_coe_iff {v : OnePoint 𝕜 → M} {z : 𝕜} :
    ContMDiffAt 𝓘(𝕜₀, 𝕜) I n (v ∘ (↑)) z ↔ ContMDiffAt 𝓘(𝕜₀, 𝕜) I n v z := by
  rw [contMDiffAt_iff_source, contMDiffAt_iff_source]
  simp [chartAt_coe, affineChart_coe, funext affineChart_symm_apply]

end OnePoint

end
