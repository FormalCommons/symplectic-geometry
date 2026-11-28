/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Coercive functions along continuous linear equivalences

If a real function `q` on a seminormed space `F` is bounded below by `c * ‖v‖ ^ 2` for some
`c > 0`, and `e : E ≃SL[σ₁₂] F` is a continuous (semi)linear equivalence, then `q ∘ e` is bounded
below in the same way, with the constant divided by `(‖e.symm‖ + 1) ^ 2`. This moves a coercive
Lyapunov form, `c * ‖v‖ ^ 2 ≤ B v (A v)`, along a choice of coordinates.

## Main results

* `ContinuousLinearEquiv.exists_pos_forall_mul_norm_sq_le_comp`: if `c * ‖v‖ ^ 2 ≤ q v` for all
  `v` with `c > 0`, then `c' * ‖u‖ ^ 2 ≤ q (e u)` for all `u`, for some `c' > 0`.

## Implementation notes

The constant `c / (‖e.symm‖ + 1) ^ 2` is the one of Tau Ceti's
`ContinuousLinearMap.mul_norm_sq_le_inner_comp_comp_adjoint`, whose bound
`‖u‖ ≤ (‖N‖ + 1) * ‖M† u‖` is used here for `e.symm` and `e`.
-/

public section

namespace ContinuousLinearEquiv

variable {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜₂ F]
  {σ₁₂ : 𝕜 →+* 𝕜₂} {σ₂₁ : 𝕜₂ →+* 𝕜} [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂]
  [RingHomIsometric σ₂₁]

/-- **Coercivity is invariant under a continuous linear equivalence.** If `q : F → ℝ` satisfies
`c * ‖v‖ ^ 2 ≤ q v` for all `v`, with `c > 0`, and `e : E ≃SL[σ₁₂] F`, then there is `c' > 0`
with `c' * ‖u‖ ^ 2 ≤ q (e u)` for all `u`. -/
theorem exists_pos_forall_mul_norm_sq_le_comp (e : E ≃SL[σ₁₂] F) {q : F → ℝ} {c : ℝ}
    (hc : 0 < c) (hq : ∀ v, c * ‖v‖ ^ 2 ≤ q v) :
    ∃ c' > 0, ∀ u, c' * ‖u‖ ^ 2 ≤ q (e u) := by
  set K := ‖(e.symm : F →SL[σ₂₁] E)‖ + 1
  have hK : 0 < K := by positivity
  refine ⟨c / K ^ 2, by positivity, fun u ↦ le_trans ?_ (hq (e u))⟩
  have hu : ‖u‖ ≤ K * ‖e u‖ :=
    calc ‖u‖ = ‖(e.symm : F →SL[σ₂₁] E) (e u)‖ := by rw [coe_coe, symm_apply_apply]
      _ ≤ ‖(e.symm : F →SL[σ₂₁] E)‖ * ‖e u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ K * ‖e u‖ := by gcongr; linarith
  calc c / K ^ 2 * ‖u‖ ^ 2 ≤ c / K ^ 2 * (K * ‖e u‖) ^ 2 := by gcongr
    _ = c * ‖e u‖ ^ 2 := by field_simp

end ContinuousLinearEquiv

end
