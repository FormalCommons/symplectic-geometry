/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Algebra.Ring.Parity

/-!
# A lower bound for the sine

The value `sign x * sin x` is at least `1 / 2` where `π / 6 ≤ |x| ≤ 5 π / 6`. This follows from
`Real.sin_pi_div_six` and Tau Ceti's `Real.sin_le_sin_of_mem_Icc`, by which the sine is at least
`1 / 2` on `[π / 6, 5 π / 6]`.
-/

public section

open scoped Real

namespace Real

/-- Where `π / 6 ≤ |x| ≤ 5 π / 6`, the sine has the sign of `x` and absolute value at least
`1 / 2`. -/
theorem one_half_le_sign_mul_sin {x : ℝ} (h₁ : π / 6 ≤ |x|) (h₂ : |x| ≤ 5 * π / 6) :
    1 / 2 ≤ (SignType.sign x : ℝ) * sin x := by
  have one_half_le_sin {y : ℝ} (h₁ : π / 6 ≤ y) (h₂ : y ≤ 5 * π / 6) : 1 / 2 ≤ sin y := by
    simpa only [sin_pi_div_six] using
      sin_le_sin_of_mem_Icc (a := π / 6) (by linarith [pi_pos]) ⟨h₁, by linarith⟩
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [abs_of_neg hx] at h₁ h₂
    rw [_root_.sign_neg hx, SignType.coe_neg_one, neg_one_mul, ← sin_neg]
    exact one_half_le_sin h₁ h₂
  · rw [abs_zero] at h₁
    linarith [pi_pos]
  · rw [abs_of_pos hx] at h₁ h₂
    rw [_root_.sign_pos hx, SignType.coe_one, one_mul]
    exact one_half_le_sin h₁ h₂

/-- Where `π / 6 ≤ |x| ≤ 5 π / 6`, the value `sin (x + i π) = (-1) ^ i sin x` has the sign
`(-1) ^ i sign x` and absolute value at least `1 / 2`. -/
theorem one_half_le_neg_one_pow_mul_sign_mul_sin_add_nat_mul_pi {x : ℝ} (h₁ : π / 6 ≤ |x|)
    (h₂ : |x| ≤ 5 * π / 6) (i : ℕ) :
    1 / 2 ≤ (-1) ^ i * (SignType.sign x : ℝ) * sin (x + i * π) := by
  have hsq : ((-1 : ℝ) ^ i) * (-1) ^ i = 1 := TauCeti.neg_one_pow_mul_neg_one_pow i
  have key : (-1 : ℝ) ^ i * (SignType.sign x : ℝ) * ((-1) ^ i * sin x) =
      (SignType.sign x : ℝ) * sin x := by
    linear_combination ((SignType.sign x : ℝ) * sin x) * hsq
  rw [sin_add_nat_mul_pi, key]
  exact one_half_le_sign_mul_sin h₁ h₂

end Real

end
