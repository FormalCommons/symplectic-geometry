/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import TauCeti.Geometry.Manifold.Diffeomorph.Perturbation

/-!
# The derivative of a right inverse of a Lipschitz perturbation of the identity

Let `u` be `K`-Lipschitz with `K < 1`, and `g` a right inverse of `x ↦ x + u x`. Then `g` is
`(1 - K)⁻¹`-Lipschitz and, where `u` is differentiable at `g y`, `Dg y = (1 + Du (g y))⁻¹`, so
that `Dg y - 1 = -Du (g y) ∘ Dg y` and `‖Dg y - 1‖ ≤ K / (1 - K)`
(`LipschitzWith.norm_fderiv_sub_id_le_of_add_apply_eq`).

The derivative of `g` is the one of Tau Ceti's `LipschitzWith.hasFDerivAt_idAddHomeomorph_symm`,
obtained here for any right inverse through the same `HasFDerivAt.of_local_left_inverse`.
-/

public section

open Filter
open scoped NNReal

namespace LipschitzWith

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [CompleteSpace E] {u : E → E} {K : ℝ≥0}

/-- If `u` is `K`-Lipschitz with `K < 1` and `g` is a right inverse of `x ↦ x + u x`, then at
each `y` where `u` is differentiable at `g y`, the derivative of `g` is within `K / (1 - K)` of
the identity. -/
theorem norm_fderiv_sub_id_le_of_add_apply_eq (hlip : LipschitzWith K u) (hK : K < 1)
    {g : E → E} (hg : ∀ y, g y + u (g y) = y) {y : E} (hu : DifferentiableAt 𝕜 u (g y)) :
    ‖fderiv 𝕜 g y - ContinuousLinearMap.id 𝕜 E‖ ≤ K / (1 - K) := by
  have hglip : LipschitzWith (1 - K)⁻¹ g := (hlip.antilipschitzWith_id_add hK).to_rightInverse hg
  have hB : ‖fderiv 𝕜 u (g y)‖ ≤ K := norm_fderiv_le_of_lipschitz 𝕜 hlip
  have hd := HasFDerivAt.of_local_left_inverse hglip.continuous.continuousAt
    (hlip.hasFDerivAt_id_add hK hu)
    (Eventually.of_forall hg)
  have hM := norm_fderiv_le_of_lipschitz 𝕜 hglip (x₀ := y)
  have hcomp : (ContinuousLinearMap.id 𝕜 E + fderiv 𝕜 u (g y)).comp (fderiv 𝕜 g y) =
      ContinuousLinearMap.id 𝕜 E := by
    rw [hd.fderiv, ← coe_idAddFDerivEquiv 𝕜 hlip hK, ContinuousLinearEquiv.coe_comp_coe_symm]
  have heq : fderiv 𝕜 g y - ContinuousLinearMap.id 𝕜 E =
      -(fderiv 𝕜 u (g y)).comp (fderiv 𝕜 g y) := by
    rw [← hcomp, ContinuousLinearMap.add_comp, ContinuousLinearMap.id_comp]
    abel
  rw [heq, norm_neg, div_eq_mul_inv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hB ?_ (norm_nonneg _)
    K.coe_nonneg)
  simpa [NNReal.coe_sub hK.le] using hM

end LipschitzWith

end
