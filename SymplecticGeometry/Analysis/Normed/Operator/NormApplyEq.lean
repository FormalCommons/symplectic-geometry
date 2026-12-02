/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Operator norms of maps with the same pointwise norms through a third map

Let `A : V →L[ℝ] F` and `L : W →L[ℝ] G` be continuous linear maps and `d : V → W` a map with
`‖A v‖ = ‖L (d v)‖` for every `v`. If `d` stretches norms by a factor between two bounds, the
operator norms of `A` and `L` compare with the same factors:

* `ContinuousLinearMap.sqrt_mul_opNorm_le_of_norm_apply_eq`: if `b ‖d v‖ ^ 2 ≤ a ‖v‖ ^ 2` for
  every `v`, then `√b * ‖A‖ ≤ √a * ‖L‖`;
* `ContinuousLinearMap.sqrt_mul_opNorm_le_of_norm_apply_eq_of_surjective`: if `d` is surjective
  and `a ‖v‖ ^ 2 ≤ b ‖d v‖ ^ 2` for every `v`, then `√a * ‖L‖ ≤ √b * ‖A‖`.

When `d` multiplies every norm by `√a`, the two give `‖A‖ = √a * ‖L‖`. With no bound on `d`, but `d`
surjective and the norms of `F` and `G` definite, `A` vanishes exactly when `L` does
(`ContinuousLinearMap.eq_zero_iff_of_norm_apply_eq_of_surjective`). A typical `d` is the
derivative of a chart, `A` a form on a tangent space and `L` its reading in the chart.
-/

public section

namespace ContinuousLinearMap

variable {V W F G : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup W] [NormedSpace ℝ W] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
  [SeminormedAddCommGroup G] [NormedSpace ℝ G]

/-- If `‖A v‖ = ‖L (d v)‖` and `b ‖d v‖ ^ 2 ≤ a ‖v‖ ^ 2` for every `v`, then
`√b * ‖A‖ ≤ √a * ‖L‖`. -/
theorem sqrt_mul_opNorm_le_of_norm_apply_eq {A : V →L[ℝ] F} {L : W →L[ℝ] G} {d : V → W}
    {a b : ℝ} (hd : ∀ v, b * ‖d v‖ ^ 2 ≤ a * ‖v‖ ^ 2) (h : ∀ v, ‖A v‖ = ‖L (d v)‖) :
    √b * ‖A‖ ≤ √a * ‖L‖ := by
  have hd' : ∀ v, √b * ‖d v‖ ≤ √a * ‖v‖ := fun v ↦ by
    rw [← Real.sqrt_sq (norm_nonneg (d v)), ← Real.sqrt_sq (norm_nonneg v),
      ← Real.sqrt_mul' _ (sq_nonneg _), ← Real.sqrt_mul' _ (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (hd v)
  rcases (Real.sqrt_nonneg b).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
    positivity
  rw [← le_div_iff₀' h0]
  refine A.opNorm_le_bound (by positivity) fun v ↦ ?_
  rw [h v, div_mul_eq_mul_div, le_div_iff₀' h0]
  calc √b * ‖L (d v)‖ ≤ √b * (‖L‖ * ‖d v‖) := by gcongr; exact L.le_opNorm _
    _ = ‖L‖ * (√b * ‖d v‖) := by ring
    _ ≤ ‖L‖ * (√a * ‖v‖) := mul_le_mul_of_nonneg_left (hd' v) (norm_nonneg _)
    _ = √a * ‖L‖ * ‖v‖ := by ring

/-- If `d` is surjective, `‖A v‖ = ‖L (d v)‖` and `a ‖v‖ ^ 2 ≤ b ‖d v‖ ^ 2` for every `v`, then
`√a * ‖L‖ ≤ √b * ‖A‖`. -/
theorem sqrt_mul_opNorm_le_of_norm_apply_eq_of_surjective {A : V →L[ℝ] F} {L : W →L[ℝ] G}
    {d : V → W} (hsurj : Function.Surjective d) {a b : ℝ}
    (hd : ∀ v, a * ‖v‖ ^ 2 ≤ b * ‖d v‖ ^ 2) (h : ∀ v, ‖A v‖ = ‖L (d v)‖) :
    √a * ‖L‖ ≤ √b * ‖A‖ :=
  sqrt_mul_opNorm_le_of_norm_apply_eq (d := Function.surjInv hsurj)
    (fun w ↦ by simpa [Function.surjInv_eq hsurj w] using hd (Function.surjInv hsurj w))
    fun w ↦ by rw [h, Function.surjInv_eq hsurj w]

section EqZero

variable {R V' W' F' G' : Type*} [Semiring R] [AddCommMonoid V'] [Module R V']
  [TopologicalSpace V'] [AddCommMonoid W'] [Module R W'] [TopologicalSpace W']
  [NormedAddCommGroup F'] [Module R F'] [NormedAddCommGroup G'] [Module R G']

/-- If `d` is surjective and `‖A v‖ = ‖L (d v)‖` for every `v`, then `A` is zero if and only if
`L` is. -/
theorem eq_zero_iff_of_norm_apply_eq_of_surjective {A : V' →L[R] F'} {L : W' →L[R] G'}
    {d : V' → W'} (hsurj : Function.Surjective d) (h : ∀ v, ‖A v‖ = ‖L (d v)‖) :
    A = 0 ↔ L = 0 := by
  constructor
  · rintro rfl
    ext w
    obtain ⟨v, rfl⟩ := hsurj w
    rw [zero_apply, ← norm_eq_zero, ← h, zero_apply, norm_zero]
  · rintro rfl
    ext v
    rw [zero_apply, ← norm_eq_zero, h, zero_apply, norm_zero]

end EqZero

end ContinuousLinearMap

end
