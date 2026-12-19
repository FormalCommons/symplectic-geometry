/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Smoothness of affine maps on finite-dimensional spaces

An affine map out of a finite-dimensional normed space over a complete field is continuous
(`AffineMap.continuous_of_finiteDimensional`), so it is a continuous affine map and smooth by
`ContinuousAffineMap.contDiff`. This file records that it is smooth
(`AffineMap.contDiff_of_finiteDimensional`).
-/

public section

namespace AffineMap

variable {𝕜 V W : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- An affine map out of a finite-dimensional normed space over a complete field is smooth. -/
theorem contDiff_of_finiteDimensional {n : WithTop ℕ∞} (f : V →ᵃ[𝕜] W) : ContDiff 𝕜 n f :=
  (⟨f, f.continuous_of_finiteDimensional⟩ : V →ᴬ[𝕜] W).contDiff

end AffineMap

end
