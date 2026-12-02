/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.RCLike.Extend
import SymplecticGeometry.Analysis.RCLike.Extend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A vector at which the `𝕜`-linear extension of a real functional is `1`

A nonzero continuous linear functional `L` on a normed space takes the value `1` at some vector of
norm at most `2 / ‖L‖`. For a real functional `ℓ : StrongDual ℝ F` on a normed space `F` over an
`RCLike` field `𝕜`, the `𝕜`-linear extension `λ = StrongDual.extendRCLike ℓ` has the norm of `ℓ`,
so `λ` takes the value `1` at some vector of norm at most `2 / ‖ℓ‖`. Splitting off a multiple of
such a vector moves each `v` into the kernel of `λ` by at most `2 ‖λ v‖ / ‖ℓ‖`.

The modulus and the kernel of `λ`, which need no norm on `F`, are in
`SymplecticGeometry/Analysis/RCLike/Extend.lean`.

## Main results

* `ContinuousLinearMap.exists_apply_eq_one_norm_le`: a nonzero continuous linear functional `L`
  takes the value `1` at some vector of norm at most `2 / ‖L‖`.
* `ContinuousLinearMap.exists_apply_sub_smul_eq_zero_norm_le`: for every continuous linear
  functional `L`, some `n` makes `v ↦ v - L v • n` map into the kernel of `L`, with
  `‖v - L v • n‖ ≤ 3 * ‖v‖`.
* `StrongDual.exists_extendRCLike_apply_eq_one_norm_le`: if `ℓ ≠ 0`, some `n` has `λ n = 1` and
  `‖n‖ ≤ 2 / ‖ℓ‖`.
* `StrongDual.exists_extendRCLike_apply_eq_zero_norm_sub_le`: if `‖λ v‖ ≤ ‖ℓ‖ * δ`, some `v₀`
  has `λ v₀ = 0` and `‖v - v₀‖ ≤ 2 * δ`.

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

/-- For a continuous linear functional `L`, some vector `n` makes `v ↦ v - L v • n` a map into
the kernel of `L` that at most triples norms. For `L ≠ 0`, `n` is a vector with `L n = 1` and
`‖n‖ ≤ 2 / ‖L‖`; for `L = 0` it is `0`. -/
theorem exists_apply_sub_smul_eq_zero_norm_le (L : StrongDual 𝕜 E) :
    ∃ n : E, (∀ v, L (v - L v • n) = 0) ∧ ∀ v, ‖v - L v • n‖ ≤ 3 * ‖v‖ := by
  rcases eq_or_ne L 0 with rfl | hL
  · exact ⟨0, fun v ↦ by simp, fun v ↦ by simp; linarith [norm_nonneg v]⟩
  obtain ⟨n, h₁, h₂⟩ := exists_apply_eq_one_norm_le hL
  have : 0 < ‖L‖ := norm_pos_iff.2 hL
  refine ⟨n, fun v ↦ by simp [h₁], fun v ↦ ?_⟩
  have hn : ‖L‖ * ‖n‖ ≤ 2 := by
    calc ‖L‖ * ‖n‖ ≤ ‖L‖ * (2 / ‖L‖) := by gcongr
      _ = 2 := by field_simp
  have h₃ : ‖L v • n‖ ≤ ‖L‖ * ‖n‖ * ‖v‖ := by
    rw [norm_smul, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (L.le_opNorm v) (norm_nonneg n)
  have h₄ : ‖L‖ * ‖n‖ * ‖v‖ ≤ 2 * ‖v‖ := by gcongr
  linarith [norm_sub_le v (L v • n)]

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

/-- A vector `v` at which the `𝕜`-linear extension `λ` of a real functional `ℓ` is small,
`‖λ v‖ ≤ ‖ℓ‖ * δ`, lies within `2 * δ` of the kernel of `λ`. For `ℓ ≠ 0` the vector of the kernel
is `v - λ v • n` with `λ n = 1` and `‖n‖ ≤ 2 / ‖ℓ‖`; for `ℓ = 0` it is `v`. -/
theorem exists_extendRCLike_apply_eq_zero_norm_sub_le (ℓ : StrongDual ℝ F) {v : F} {δ : ℝ}
    (hδ : 0 ≤ δ) (hv : ‖(ℓ.extendRCLike : StrongDual 𝕜 F) v‖ ≤ ‖ℓ‖ * δ) :
    ∃ v₀ : F, (ℓ.extendRCLike : StrongDual 𝕜 F) v₀ = 0 ∧ ‖v - v₀‖ ≤ 2 * δ := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · exact ⟨v, (extendRCLike_apply_eq_zero_iff (𝕜 := 𝕜) 0 v).2 (by simp), by simpa using hδ⟩
  obtain ⟨n, hn, hnn⟩ := exists_extendRCLike_apply_eq_one_norm_le (𝕜 := 𝕜) hℓ
  refine ⟨v - (ℓ.extendRCLike : StrongDual 𝕜 F) v • n,
    ℓ.extendRCLike_apply_sub_smul_eq_zero hn v, ?_⟩
  rw [sub_sub_cancel, norm_smul]
  calc ‖(ℓ.extendRCLike : StrongDual 𝕜 F) v‖ * ‖n‖ ≤ ‖ℓ‖ * δ * (2 / ‖ℓ‖) :=
        mul_le_mul hv hnn (norm_nonneg _) (by positivity)
    _ = 2 * δ := by field_simp [norm_ne_zero_iff.2 hℓ]

end StrongDual

end
