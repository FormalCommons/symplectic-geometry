/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Square-root bounds under a change of exponential weight

If `c ^ 2 e^{-a} ≤ C e^{-b}`, then `c ≤ √(max C 0 · e^{a - b})`, and
`e^{b - a} c ≤ √(max C 0 · e^{b - a})`. The right sides do not depend on `c`, and the constant
`max C 0` makes the square roots meaningful for every `C`. These are the bounds that turn a
weighted bound on the `∂̄` of a cut-off function into a dominating function, independent of the
cut-off, when the weight of a square-integrable form is changed.

The file also has the bound `x ^ k e^{-x} ≤ k!` for `x ≥ 0`, which turns a weight `e^{-tρ}`
into a power of `t⁻¹`.

## Main results

* `Real.le_sqrt_max_mul_exp_sub_of_sq_mul_exp_neg_le`: the bound on `c`.
* `Real.exp_sub_mul_le_sqrt_max_mul_exp_sub_of_sq_mul_exp_neg_le`: the bound on `e^{b - a} c`.
* `Real.pow_mul_exp_neg_le_factorial`: `x ^ k e^{-x} ≤ k!` for `x ≥ 0`.
-/

public section

namespace Real

/-- If `c ^ 2 e^{-a} ≤ C e^{-b}`, then `c ≤ √(max C 0 · e^{a - b})`. -/
theorem le_sqrt_max_mul_exp_sub_of_sq_mul_exp_neg_le {a b c C : ℝ}
    (h : c ^ 2 * exp (-a) ≤ C * exp (-b)) : c ≤ √(max C 0 * exp (a - b)) := by
  refine le_sqrt_of_sq_le ?_
  calc c ^ 2 = c ^ 2 * exp (-a) * exp a := by
        rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
    _ ≤ max C 0 * exp (-b) * exp a := mul_le_mul_of_nonneg_right
        (h.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (exp_pos _).le)) (exp_pos _).le
    _ = max C 0 * exp (a - b) := by rw [mul_assoc, ← exp_add, neg_add_eq_sub]

/-- If `c ^ 2 e^{-a} ≤ C e^{-b}`, then `e^{b - a} c ≤ √(max C 0 · e^{b - a})`. -/
theorem exp_sub_mul_le_sqrt_max_mul_exp_sub_of_sq_mul_exp_neg_le {a b c C : ℝ}
    (h : c ^ 2 * exp (-a) ≤ C * exp (-b)) : exp (b - a) * c ≤ √(max C 0 * exp (b - a)) := by
  refine le_sqrt_max_mul_exp_sub_of_sq_mul_exp_neg_le ?_
  have he : exp (b - a) ^ 2 * exp (-b) = exp (-a) * exp (b - a) := by
    rw [sq, ← exp_add, ← exp_add, ← exp_add]
    ring_nf
  calc (exp (b - a) * c) ^ 2 * exp (-b) = c ^ 2 * exp (-a) * exp (b - a) := by
        rw [mul_pow, mul_right_comm, he]; ring
    _ ≤ C * exp (-b) * exp (b - a) := mul_le_mul_of_nonneg_right h (exp_pos _).le
    _ = C * exp (-a) := by rw [mul_assoc, ← exp_add]; ring_nf

/-- For `x ≥ 0`, `x ^ k e^{-x} ≤ k!`: the exponential series dominates its `k`-th term. -/
theorem pow_mul_exp_neg_le_factorial {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ k * exp (-x) ≤ k.factorial := by
  have h := pow_div_factorial_le_exp _ hx k
  rw [div_le_iff₀ (by exact_mod_cast k.factorial_pos)] at h
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos x)]
  linarith

end Real

end
