/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The functions `x ↦ κ + l exp (A x)`

For real constants `κ`, `l` and `A`, the function `g x = κ + l exp (A x)` is the standard convex
increasing reparametrization: with `l > 0` and `A > 0` it is strictly increasing, and its
derivatives are `g⁽ⁿ⁾ x = l Aⁿ exp (A x)` for `n ≥ 1`, so that `C g' ≤ g''` as soon as `C ≤ A`.
Moreover `κ` and `l` can be chosen so that `g` takes a given value at one point and has
increments as large as wanted between given points.

## Main results

* `Real.iteratedDeriv_succ_const_add_mul_exp`, `Real.deriv_const_add_mul_exp`: the derivatives.
* `Real.strictMono_const_add_mul_exp`: strict monotonicity for `l > 0` and `A > 0`.
* `Real.mul_deriv_le_iteratedDeriv_two_const_add_mul_exp`: `C g' ≤ g''` for `C ≤ A`.
* `Real.exists_const_add_mul_exp`: the choice of `κ` and `l` for prescribed bounds.
-/

public section

namespace Real

variable {κ l A : ℝ}

/-- The `(n + 1)`-st derivative of `x ↦ κ + l exp (A x)` is `x ↦ l A ^ (n + 1) exp (A x)`. -/
theorem iteratedDeriv_succ_const_add_mul_exp (n : ℕ) (x : ℝ) :
    iteratedDeriv (n + 1) (fun x ↦ κ + l * exp (A * x)) x = l * A ^ (n + 1) * exp (A * x) := by
  rw [iteratedDeriv_const_add n.add_one_pos, iteratedDeriv_const_mul_field,
    iteratedDeriv_exp_const_mul]
  ring

/-- The derivative of `x ↦ κ + l exp (A x)` is `x ↦ l A exp (A x)`. -/
theorem deriv_const_add_mul_exp (x : ℝ) :
    deriv (fun x ↦ κ + l * exp (A * x)) x = l * A * exp (A * x) := by
  simpa using iteratedDeriv_succ_const_add_mul_exp (κ := κ) (l := l) (A := A) 0 x

/-- For `l > 0` and `A > 0`, the function `x ↦ κ + l exp (A x)` is strictly increasing. -/
theorem strictMono_const_add_mul_exp (hl : 0 < l) (hA : 0 < A) :
    StrictMono fun x ↦ κ + l * exp (A * x) := fun x y hxy ↦ by
  simp only
  gcongr

/-- For `l ≥ 0`, `A ≥ 0` and `C ≤ A`, the function `g x = κ + l exp (A x)` has `C g' ≤ g''`. -/
theorem mul_deriv_le_iteratedDeriv_two_const_add_mul_exp {C : ℝ} (hl : 0 ≤ l) (hA : 0 ≤ A)
    (hCA : C ≤ A) (x : ℝ) :
    C * deriv (fun x ↦ κ + l * exp (A * x)) x ≤
      iteratedDeriv 2 (fun x ↦ κ + l * exp (A * x)) x := by
  rw [deriv_const_add_mul_exp, iteratedDeriv_succ_const_add_mul_exp]
  have h : l * A ^ (1 + 1) * exp (A * x) = A * (l * A * exp (A * x)) := by ring
  rw [h]
  exact mul_le_mul_of_nonneg_right hCA (by positivity)

/-- For `A > 0`, points `x₀ < x₁ < x₂` and reals `B`, `d > 0` and `y₀`, there are `κ` and `l > 0`
such that `g x = κ + l exp (A x)` has `g x₀ = y₀`, `B ≤ g x₁ - g x₀` and `d / 2 < g x₂ - g x₁`. -/
theorem exists_const_add_mul_exp {x₀ x₁ x₂ B d y₀ : ℝ} (hA : 0 < A) (h₀₁ : x₀ < x₁)
    (h₁₂ : x₁ < x₂) (hd : 0 < d) :
    ∃ κ l : ℝ, 0 < l ∧ κ + l * exp (A * x₀) = y₀ ∧
      B ≤ (κ + l * exp (A * x₁)) - (κ + l * exp (A * x₀)) ∧
      d / 2 < (κ + l * exp (A * x₂)) - (κ + l * exp (A * x₁)) := by
  have e₁ : 0 < exp (A * x₁) - exp (A * x₀) :=
    sub_pos.2 (exp_lt_exp.2 (mul_lt_mul_of_pos_left h₀₁ hA))
  have e₂ : 0 < exp (A * x₂) - exp (A * x₁) :=
    sub_pos.2 (exp_lt_exp.2 (mul_lt_mul_of_pos_left h₁₂ hA))
  set l := max (B / (exp (A * x₁) - exp (A * x₀))) (d / (exp (A * x₂) - exp (A * x₁))) + 1
  have hl₂ : d / (exp (A * x₂) - exp (A * x₁)) + 1 ≤ l := by simp [l]
  have hl₁ : B / (exp (A * x₁) - exp (A * x₀)) ≤ l := by
    simp only [l]
    linarith [le_max_left (B / (exp (A * x₁) - exp (A * x₀)))
      (d / (exp (A * x₂) - exp (A * x₁)))]
  have hl : 0 < l := lt_of_lt_of_le (by positivity) hl₂
  refine ⟨y₀ - l * exp (A * x₀), l, hl, by ring, ?_, ?_⟩
  · have := (div_le_iff₀ e₁).1 hl₁
    linarith
  · have := mul_le_mul_of_nonneg_right hl₂ e₂.le
    rw [add_mul, div_mul_cancel₀ _ e₂.ne'] at this
    linarith

end Real

end
