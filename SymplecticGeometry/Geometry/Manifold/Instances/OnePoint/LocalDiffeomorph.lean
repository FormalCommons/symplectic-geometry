/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# The inclusion of `𝕜` in the projective line is a local diffeomorphism

The inclusion `𝕜 → OnePoint 𝕜` is the inverse of Tau Ceti's affine chart `OnePoint.affineChart`,
whose target is all of `𝕜`, and so is a local diffeomorphism at every regularity, by Tau Ceti's
`OpenPartialHomeomorph.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas`. For `𝕜 = ℂ` it is a local
biholomorphism onto the Riemann sphere minus `∞`, and also a local diffeomorphism of real
surfaces. Tau Ceti's `OnePoint.contMDiff_coe` gives the smoothness of the inclusion alone.

## Main results

* `OnePoint.isLocalDiffeomorph_coe`: the inclusion `𝕜 → OnePoint 𝕜` is a `C^n` local
  diffeomorphism.
* `OnePoint.isLocalDiffeomorph_coe_real`: the inclusion `ℂ → OnePoint ℂ` is a `C^n` local
  diffeomorphism of real surfaces.
-/

public section

open Manifold
open scoped ContDiff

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

/-- On the Riemann sphere regarded as a real surface, the inclusion `ℂ → OnePoint ℂ` is a `C^n`
local diffeomorphism, for every `n`: the affine chart is also a chart of the real structure
(`IsManifold.maximalAtlas_subset_restrictScalars_of_ne_zero`). -/
theorem isLocalDiffeomorph_coe_real {n : WithTop ℕ∞} :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n ((↑) : ℂ → OnePoint ℂ) := fun z ↦ by
  have h := affineChart.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas
    (IsManifold.maximalAtlas_subset_restrictScalars_of_ne_zero n (m := ω) (by simp)
      affineChart_mem_maximalAtlas) (y := z) (by simp [affineChart_target])
  rwa [show ⇑(affineChart.symm : OpenPartialHomeomorph ℂ (OnePoint ℂ)) = (↑) from
    funext affineChart_symm_apply] at h

end OnePoint

end
