/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# The operator norm of a dilatransvection

For a continuous linear form `f` and a vector `v` of a seminormed space `E` over a nontrivially
normed field, the dilatransvection `x ↦ x + f x • v` is the continuous linear map
`1 + f.smulRight v` (see `ContinuousLinearEquiv.coe_dilatransvection`), and its operator norm is
at most `1 + ‖f‖ ‖v‖`.

## Main results

* `ContinuousLinearMap.norm_one_add_smulRight_le`: `‖1 + f.smulRight v‖ ≤ 1 + ‖f‖ * ‖v‖`.

## Implementation notes

This is the form for an arbitrary continuous linear form of Tau Ceti's
`TauCeti.norm_transvectionL_le`, which bounds the transvection `x ↦ x + ⟪ν, x⟫ s` of a real inner
product space by `1 + ‖ν‖ ‖s‖`. It follows from Mathlib's `norm_id_le` and
`ContinuousLinearMap.norm_smulRight_apply`.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The map `1 + f.smulRight v`, which sends `x` to `x + f x • v`, has operator norm
at most `1 + ‖f‖ ‖v‖`. -/
theorem norm_one_add_smulRight_le (f : StrongDual 𝕜 E) (v : E) :
    ‖1 + f.smulRight v‖ ≤ 1 + ‖f‖ * ‖v‖ := by
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_smulRight_apply f v).le)
  rw [one_def]
  exact norm_id_le

end ContinuousLinearMap

end
