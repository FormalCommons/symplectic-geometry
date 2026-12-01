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
# Kernel and modulus of the `𝕜`-linear extension of a real functional

Let `ℓ : StrongDual ℝ F` be a real functional on a normed space `F` over an `RCLike` field `𝕜`,
and `λ = StrongDual.extendRCLike ℓ` its `𝕜`-linear extension, with real part `ℓ` and imaginary
part `-ℓ (I • ·)`. This file computes the modulus of `λ v` and the kernel of `λ` in terms of `ℓ`,
and splits each vector into a vector of that kernel and a multiple of a fixed vector `n` with
`λ n = 1`. Over `ℂ`, the kernel of `λ` is the set of complex tangencies of `ℓ`: the vectors `v`
with `ℓ v = 0` and `ℓ (I • v) = 0`.

## Main results

* `ContinuousLinearMap.exists_apply_eq_one_norm_le`: a nonzero continuous linear functional `L`
  takes the value `1` at some vector of norm at most `2 / ‖L‖`.
* `StrongDual.sq_norm_extendRCLike_apply`: `‖λ v‖ ^ 2 = ℓ v ^ 2 + ℓ (I • v) ^ 2`.
* `StrongDual.extendRCLike_apply_eq_zero_iff`: `λ v = 0` exactly when `ℓ v = 0` and
  `ℓ (I • v) = 0`.
* `StrongDual.exists_extendRCLike_apply_eq_one_norm_le`: if `ℓ ≠ 0`, some `n` has `λ n = 1` and
  `‖n‖ ≤ 2 / ‖ℓ‖`.
* `StrongDual.extendRCLike_apply_sub_smul_eq_zero`: for such `n`, `λ (v - λ v • n) = 0` for every
  `v`.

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

/-- The squared modulus of the `𝕜`-linear extension of a real functional `ℓ` at `v` is
`ℓ v ^ 2 + ℓ (I • v) ^ 2`. -/
theorem sq_norm_extendRCLike_apply (ℓ : StrongDual ℝ F) (v : F) :
    ‖(ℓ.extendRCLike : StrongDual 𝕜 F) v‖ ^ 2 = ℓ v ^ 2 + ℓ ((RCLike.I : 𝕜) • v) ^ 2 := by
  rw [RCLike.norm_sq_eq_def (K := 𝕜), re_extendRCLike_apply, im_extendRCLike_apply]
  ring

/-- The `𝕜`-linear extension of a real functional `ℓ` vanishes at `v` exactly when
`ℓ v = 0` and `ℓ (I • v) = 0`. -/
theorem extendRCLike_apply_eq_zero_iff (ℓ : StrongDual ℝ F) (v : F) :
    (ℓ.extendRCLike : StrongDual 𝕜 F) v = 0 ↔ ℓ v = 0 ∧ ℓ ((RCLike.I : 𝕜) • v) = 0 := by
  rw [← norm_eq_zero, ← sq_eq_zero_iff, sq_norm_extendRCLike_apply,
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff]

/-- The `𝕜`-linear extension of a nonzero real functional `ℓ` takes the value `1` at some vector
of norm at most `2 / ‖ℓ‖`. -/
theorem exists_extendRCLike_apply_eq_one_norm_le {ℓ : StrongDual ℝ F} (hℓ : ℓ ≠ 0) :
    ∃ n : F, (ℓ.extendRCLike : StrongDual 𝕜 F) n = 1 ∧ ‖n‖ ≤ 2 / ‖ℓ‖ := by
  have hL : (ℓ.extendRCLike : StrongDual 𝕜 F) ≠ 0 := by
    rw [← norm_pos_iff, norm_extendRCLike]
    exact norm_pos_iff.2 hℓ
  simpa [norm_extendRCLike] using ContinuousLinearMap.exists_apply_eq_one_norm_le hL

/-- If the `𝕜`-linear extension `λ` of a real functional `ℓ` takes the value `1` at `n`, then
`λ (v - λ v • n) = 0` for every `v`. -/
theorem extendRCLike_apply_sub_smul_eq_zero (ℓ : StrongDual ℝ F) {n : F}
    (hn : (ℓ.extendRCLike : StrongDual 𝕜 F) n = 1) (v : F) :
    (ℓ.extendRCLike : StrongDual 𝕜 F) (v - (ℓ.extendRCLike : StrongDual 𝕜 F) v • n) = 0 := by
  rw [map_sub, map_smul, hn, smul_eq_mul, mul_one, sub_self]

end StrongDual

end
