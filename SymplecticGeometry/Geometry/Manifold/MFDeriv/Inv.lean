/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The derivative of the inverse of a function on a manifold

For a function `g` on a manifold with values in a normed field, and a point `x` with
`g x ≠ 0`, the derivative of `y ↦ (g y)⁻¹` at `x` is `-(g x ^ 2)⁻¹ • dg_x`
(`mvfderiv_fun_inv`). Where `g` is differentiable at `x` this is Mathlib's
`HasMFDerivAt.inv`; where it is not, `g⁻¹` is not differentiable there either
(`MDifferentiableAt.inv`), and both sides vanish.
-/

public section

open scoped Manifold

variable {𝕜 E H M F' : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M]
  [ChartedSpace H M] [NormedField F'] [NormedAlgebra 𝕜 F'] {g : M → F'} {x : M}

/-- The derivative of `y ↦ (g y)⁻¹` at a point `x` with `g x ≠ 0` is `-(g x ^ 2)⁻¹ • dg_x`.
Where `g` is not differentiable at `x`, neither is `g⁻¹`, and both sides vanish. -/
theorem mvfderiv_fun_inv (hx : g x ≠ 0) :
    mvfderiv I (fun y ↦ (g y)⁻¹) x = -(g x ^ 2)⁻¹ • mvfderiv I g x := by
  by_cases hg : MDifferentiableAt I 𝓘(𝕜, F') g x
  · -- `mvfderiv` is `mfderiv` followed by the identification `NormedSpace.fromTangentSpace`,
    -- which is the identity by definition and has no lemma that removes it under `∘L`.
    exact (hg.hasMFDerivAt.inv hx).mfderiv
  · have hg' : ¬ MDifferentiableAt I 𝓘(𝕜, F') (fun y ↦ (g y)⁻¹) x := fun h ↦
      hg (by simpa [Pi.inv_def] using h.inv (inv_ne_zero hx))
    simp [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hg,
      mfderiv_zero_of_not_mdifferentiableAt hg']

end
