/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.RCLike.Extend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A vector at which the `𝕜`-linear extension of a real functional is `1`

A nonzero continuous linear functional `L` on a normed space takes the value `1` at some vector of
norm at most `2 / ‖L‖`. For a real functional `ℓ : StrongDual ℝ F` on a normed space `F` over an
`RCLike` field `𝕜`, the `𝕜`-linear extension `λ = StrongDual.extendRCLike ℓ` has the norm of `ℓ`,
so `λ` takes the value `1` at some vector of norm at most `2 / ‖ℓ‖`.

The modulus and the kernel of `λ`, which need no norm on `F`, are in
`SymplecticGeometry/Analysis/RCLike/Extend.lean`.

## Main results

* `ContinuousLinearMap.exists_apply_eq_one_norm_le`: a nonzero continuous linear functional `L`
  takes the value `1` at some vector of norm at most `2 / ‖L‖`.
* `StrongDual.exists_extendRCLike_apply_eq_one_norm_le`: if `ℓ ≠ 0`, some `n` has `λ n = 1` and
  `‖n‖ ≤ 2 / ‖ℓ‖`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Chapter 2, on complex tangencies of hypersurfaces.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A nonzero continuous linear functional `L` takes the value `1` at some vector of norm at most
`2 / ‖L‖`. -/
theorem exists_apply_eq_one_norm_le {L : StrongDual 𝕜 E} (hL : L ≠ 0) :
    ∃ n : E, L n = 1 ∧ ‖n‖ ≤ 2 / ‖L‖ := by
  have hL' : 0 < ‖L‖ := norm_pos_iff.2 hL
  obtain ⟨y, hy⟩ := L.exists_mul_lt_of_lt_opNorm (r := ‖L‖ / 2) (by positivity) (by linarith)
  have hLy : 0 < ‖L y‖ := lt_of_le_of_lt (by positivity) hy
  refine ⟨(L y)⁻¹ • y, by simp [inv_mul_cancel₀ (norm_pos_iff.1 hLy)], ?_⟩
  rw [norm_smul, norm_inv, inv_mul_le_iff₀ hLy, mul_div_assoc', le_div_iff₀ hL']
  linarith

end ContinuousLinearMap

namespace StrongDual

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
  [IsScalarTower ℝ 𝕜 F]

/-- The `𝕜`-linear extension of a nonzero real functional `ℓ` takes the value `1` at some vector
of norm at most `2 / ‖ℓ‖`. -/
theorem exists_extendRCLike_apply_eq_one_norm_le {ℓ : StrongDual ℝ F} (hℓ : ℓ ≠ 0) :
    ∃ n : F, (ℓ.extendRCLike : StrongDual 𝕜 F) n = 1 ∧ ‖n‖ ≤ 2 / ‖ℓ‖ := by
  have hL : (ℓ.extendRCLike : StrongDual 𝕜 F) ≠ 0 := by
    rw [← norm_pos_iff, norm_extendRCLike]
    exact norm_pos_iff.2 hℓ
  simpa [norm_extendRCLike] using ContinuousLinearMap.exists_apply_eq_one_norm_le hL

end StrongDual

end
