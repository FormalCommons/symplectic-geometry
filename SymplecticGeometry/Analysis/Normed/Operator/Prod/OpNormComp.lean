/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Operator norms of compositions with the maps of a product

The inclusions `inl : E → E × G`, `inr : G → E × G` and the projections `fst : E × G → E`,
`snd : E × G → G` have operator norm at most `1` (Mathlib's `ContinuousLinearMap.norm_inl_le_one`,
`ContinuousLinearMap.norm_inr_le_one`, `ContinuousLinearMap.norm_fst_le` and
`ContinuousLinearMap.norm_snd_le`). So composing a
continuous linear map with one of them on the right does not increase its operator norm. A typical
use is the zero-order part `f ∘ inl` of a map `f` on jets `(v, ∂ v)`.

The inclusions are isometries (Mathlib's `LinearIsometry.inl` and `LinearIsometry.inr`), so
composing a continuous linear map with one of them on the left keeps its operator norm. The
proofs follow that of Mathlib's `LinearIsometry.norm_toContinuousLinearMap_comp`, which says
this for any linear isometry.

## Main results

* `ContinuousLinearMap.opNorm_comp_inl_le`: `‖f.comp (inl 𝕜 E G)‖ ≤ ‖f‖`.
* `ContinuousLinearMap.opNorm_comp_inr_le`: `‖f.comp (inr 𝕜 E G)‖ ≤ ‖f‖`.
* `ContinuousLinearMap.opNorm_comp_fst_le`: `‖g.comp (fst 𝕜 E G)‖ ≤ ‖g‖`.
* `ContinuousLinearMap.opNorm_comp_snd_le`: `‖g.comp (snd 𝕜 E G)‖ ≤ ‖g‖`.
* `ContinuousLinearMap.opNorm_inl_comp`: `‖(inl 𝕜 E G).comp f‖ = ‖f‖`, and
  `ContinuousLinearMap.opNNNorm_inl_comp` for `‖·‖₊`.
* `ContinuousLinearMap.opNorm_inr_comp`: `‖(inr 𝕜 E G).comp g‖ = ‖g‖`, and
  `ContinuousLinearMap.opNNNorm_inr_comp` for `‖·‖₊`.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 E G H : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E] [SeminormedAddCommGroup G] [NormedSpace 𝕜 G] [SeminormedAddCommGroup H]
  [NormedSpace 𝕜 H]

/-- Restricting a continuous linear map on `E × G` to the first factor `E` does not increase its
operator norm. -/
theorem opNorm_comp_inl_le (f : E × G →L[𝕜] H) : ‖f.comp (inl 𝕜 E G)‖ ≤ ‖f‖ :=
  (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_inl_le_one 𝕜 E G))

/-- Restricting a continuous linear map on `E × G` to the second factor `G` does not increase its
operator norm. -/
theorem opNorm_comp_inr_le (f : E × G →L[𝕜] H) : ‖f.comp (inr 𝕜 E G)‖ ≤ ‖f‖ :=
  (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_inr_le_one 𝕜 E G))

/-- Precomposing a continuous linear map on `E` with the projection `E × G → E` does not increase
its operator norm. -/
theorem opNorm_comp_fst_le (g : E →L[𝕜] H) : ‖g.comp (fst 𝕜 E G)‖ ≤ ‖g‖ :=
  (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_fst_le 𝕜 E G))

/-- Precomposing a continuous linear map on `G` with the projection `E × G → G` does not increase
its operator norm. -/
theorem opNorm_comp_snd_le (g : G →L[𝕜] H) : ‖g.comp (snd 𝕜 E G)‖ ≤ ‖g‖ :=
  (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_snd_le 𝕜 E G))

/-- Composing a continuous linear map into `E` with the inclusion `E → E × G` keeps its operator
norm. -/
theorem opNorm_inl_comp (f : H →L[𝕜] E) : ‖(inl 𝕜 E G).comp f‖ = ‖f‖ :=
  opNorm_ext _ _ fun x ↦ by simp

/-- Composing a continuous linear map into `E` with the inclusion `E → E × G` keeps its operator
norm, stated for `‖·‖₊`. -/
theorem opNNNorm_inl_comp (f : H →L[𝕜] E) : ‖(inl 𝕜 E G).comp f‖₊ = ‖f‖₊ :=
  NNReal.eq (opNorm_inl_comp f)

/-- Composing a continuous linear map into `G` with the inclusion `G → E × G` keeps its operator
norm. -/
theorem opNorm_inr_comp (g : H →L[𝕜] G) : ‖(inr 𝕜 E G).comp g‖ = ‖g‖ :=
  opNorm_ext _ _ fun x ↦ by simp

/-- Composing a continuous linear map into `G` with the inclusion `G → E × G` keeps its operator
norm, stated for `‖·‖₊`. -/
theorem opNNNorm_inr_comp (g : H →L[𝕜] G) : ‖(inr 𝕜 E G).comp g‖₊ = ‖g‖₊ :=
  NNReal.eq (opNorm_inr_comp g)

end ContinuousLinearMap

end
