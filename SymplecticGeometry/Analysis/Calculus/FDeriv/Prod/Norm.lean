/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# The norm of the derivative of a pair of functions

For `f : E → F` and `g : E → G`, `norm_fderiv_prodMk_le` bounds the operator norm of the
derivative of `y ↦ (f y, g y)` by the larger of the norms of the derivatives of `f` and `g`.
Where both are differentiable this is an equality, by Mathlib's `DifferentiableAt.fderiv_prodMk`
and `ContinuousLinearMap.opNorm_prod`; otherwise the derivative of the pair is zero.
-/

public section

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {f : E → F} {g : E → G} {x : E}

/-- The derivative of a pair `y ↦ (f y, g y)` has norm at most the larger of the norms of the
derivatives of `f` and `g`. -/
theorem norm_fderiv_prodMk_le :
    ‖fderiv 𝕜 (fun y ↦ (f y, g y)) x‖ ≤ max ‖fderiv 𝕜 f x‖ ‖fderiv 𝕜 g x‖ := by
  by_cases h : DifferentiableAt 𝕜 f x ∧ DifferentiableAt 𝕜 g x
  · rw [h.1.fderiv_prodMk h.2, ContinuousLinearMap.opNorm_prod, Prod.norm_def]
  · rw [fderiv_zero_of_not_differentiableAt fun hp ↦ h ⟨hp.fst, hp.snd⟩, norm_zero]
    positivity

end
