/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Coercive functions along continuous linear equivalences

If a real function `q` on a seminormed space `F` satisfies `c * ‖v‖ ^ 2 ≤ q v` for all `v`, and
`e : E ≃SL[σ₁₂] F` is a continuous (semi)linear equivalence, then `q ∘ e` satisfies a bound of
the same kind, with `c` replaced by `c / (‖e.symm‖ + 1) ^ 2`. This moves a coercive Lyapunov
form, `c * ‖v‖ ^ 2 ≤ B v (A v)`, along a choice of coordinates.

## Main results

* `ContinuousLinearEquiv.mul_norm_sq_le_comp`: if `0 ≤ c` and `c * ‖v‖ ^ 2 ≤ q v` for all `v`,
  then `c / (‖e.symm‖ + 1) ^ 2 * ‖u‖ ^ 2 ≤ q (e u)` for all `u`.

## Implementation notes

The statement and its proof follow Tau Ceti's
`ContinuousLinearMap.mul_norm_sq_le_inner_comp_comp_adjoint`, which proves a bound of this kind,
with the same constant, for conjugated operators on an inner product space. The argument is
repeated here in the setting of an arbitrary function, not derived from that lemma.
-/

public section

namespace ContinuousLinearEquiv

variable {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜₂ F]
  {σ₁₂ : 𝕜 →+* 𝕜₂} {σ₂₁ : 𝕜₂ →+* 𝕜} [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂]
  [RingHomIsometric σ₂₁]

/-- **Coercivity is invariant under a continuous linear equivalence.** If `q : F → ℝ` satisfies
`c * ‖v‖ ^ 2 ≤ q v` for all `v`, with `0 ≤ c`, and `e : E ≃SL[σ₁₂] F`, then
`c / (‖e.symm‖ + 1) ^ 2 * ‖u‖ ^ 2 ≤ q (e u)` for every `u`. -/
theorem mul_norm_sq_le_comp (e : E ≃SL[σ₁₂] F) {q : F → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hq : ∀ v, c * ‖v‖ ^ 2 ≤ q v) (u : E) :
    c / (‖(e.symm : F →SL[σ₂₁] E)‖ + 1) ^ 2 * ‖u‖ ^ 2 ≤ q (e u) := by
  set K := ‖(e.symm : F →SL[σ₂₁] E)‖ + 1
  have hK : 0 < K := by positivity
  refine le_trans ?_ (hq (e u))
  have hu : ‖u‖ ≤ K * ‖e u‖ :=
    calc ‖u‖ = ‖(e.symm : F →SL[σ₂₁] E) (e u)‖ := by rw [coe_coe, symm_apply_apply]
      _ ≤ ‖(e.symm : F →SL[σ₂₁] E)‖ * ‖e u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ K * ‖e u‖ := by gcongr; linarith
  calc c / K ^ 2 * ‖u‖ ^ 2 ≤ c / K ^ 2 * (K * ‖e u‖) ^ 2 := by gcongr
    _ = c * ‖e u‖ ^ 2 := by field_simp

end ContinuousLinearEquiv

end
