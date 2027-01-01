/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Differentials of maps into the range of a split linear map

Let `Φ : E →L[𝕜] F` be a continuous linear map with a continuous linear left inverse `Ψ`. A map
`g : N → F` from a manifold whose range lies in the range of `Φ` factors as `Φ ∘ (Ψ ∘ g)`, so by
the chain rule its differential at every point also takes values in the range of `Φ`
(`ContinuousLinearMap.mfderiv_apply_mem_range_of_range_subset`). Where `g` is not differentiable
its differential is zero, which lies in the range too.
-/

public section

open Function Set
open scoped Manifold

namespace ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace 𝕜 EN] {HN : Type*} [TopologicalSpace HN]
  {IN : ModelWithCorners 𝕜 EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

/-- If `Φ` has a continuous linear left inverse `Ψ` and the range of `g : N → F` lies in the range
of `Φ`, then every differential of `g` takes values in the range of `Φ`. -/
theorem mfderiv_apply_mem_range_of_range_subset (Φ : E →L[𝕜] F) (Ψ : F →L[𝕜] E)
    (hΨΦ : LeftInverse Ψ Φ) {g : N → F} (hg : range g ⊆ range Φ) (y : N)
    (v : TangentSpace IN y) : mfderiv IN 𝓘(𝕜, F) g y v ∈ range Φ := by
  by_cases hd : MDifferentiableAt IN 𝓘(𝕜, F) g y
  swap
  · rw [mfderiv_zero_of_not_mdifferentiableAt hd]
    exact ⟨0, map_zero _⟩
  have heq : g = Φ ∘ (Ψ ∘ g) := funext fun z ↦ by
    obtain ⟨x, hx⟩ := hg ⟨z, rfl⟩
    rw [Function.comp_apply, Function.comp_apply, ← hx, hΨΦ x]
  have hd' : MDifferentiableAt IN 𝓘(𝕜, E) (Ψ ∘ g) y := Ψ.mdifferentiableAt.comp y hd
  rw [heq, mfderiv_comp_apply y Φ.mdifferentiableAt hd', Φ.mfderiv_eq]
  exact mem_range_self _

end ContinuousLinearMap

end
