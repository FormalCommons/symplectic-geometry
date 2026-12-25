/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Maps on a product that agree off the first factor

Let `L` and `a` be continuous linear maps on a product `M × N` that agree on `{0} × N`. Then
`L - a` sees only the first component, so `‖L v‖ ≤ ‖a v‖ + ‖L - a‖ * ‖v.1‖`. A typical use: `L`
and `a` are first-order operators on jets `(v, ∂ v)` with the same principal part, and the bound
controls `L` by `a` and a term of order zero.

The splitting `v = (v.1, 0) + (0, v.2)` follows Tau Ceti's private lemma
`TauCeti.CylinderSobolev.apply_eq_add_sub_apply`.

## Main results

* `ContinuousLinearMap.norm_apply_le_of_forall_apply_zero_eq`: if `L (0, n) = a (0, n)` for
  every `n`, then `‖L v‖ ≤ ‖a v‖ + ‖L - a‖ * ‖v.1‖`.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 M N E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup M]
  [NormedSpace 𝕜 M] [SeminormedAddCommGroup N] [NormedSpace 𝕜 N] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- If two continuous linear maps on `M × N` agree on `{0} × N`, then
`‖L v‖ ≤ ‖a v‖ + ‖L - a‖ * ‖v.1‖`. -/
theorem norm_apply_le_of_forall_apply_zero_eq {L a : M × N →L[𝕜] E}
    (h : ∀ n, L (0, n) = a (0, n)) (v : M × N) : ‖L v‖ ≤ ‖a v‖ + ‖L - a‖ * ‖v.1‖ := by
  have h0 : (L - a) (0, v.2) = 0 := by simp [h]
  have hv : (L - a) v = (L - a) (v.1, 0) := by
    rw [← add_zero ((L - a) (v.1, 0)), ← h0, ← map_add, Prod.mk_add_mk, zero_add, add_zero]
  calc ‖L v‖ = ‖a v + (L - a) (v.1, 0)‖ := by rw [← hv]; simp
    _ ≤ ‖a v‖ + ‖L - a‖ * ‖v.1‖ := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        simpa [Prod.norm_def] using (L - a).le_opNorm (v.1, 0)

end ContinuousLinearMap

end
