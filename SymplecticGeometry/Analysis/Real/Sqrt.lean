/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.NormNum.RealSqrt
import TauCeti.Analysis.Real.Sqrt

/-!
# Algebraic facts about the real square root

Inequalities and identities for `Real.sqrt` that involve no derivatives.

* `Real.le_sqrt_sq_add_sq`, `Real.lt_sqrt_sq_add_sq`: a real number `x` is at most
  `√(x ^ 2 + y ^ 2)`, and strictly less for `y ≠ 0`. The radius `√(l ^ 2 + ε ^ 2)` of the ball
  removed in the blowup of weight `l` is of this form.
* `Real.sqrt_sixtyFour_mul_sub_sixtyFour_mul`: `√(64 x - 64 y) = 8 √(x - y)` for all real `x`
  and `y`, by `Real.sqrt_mul` and the `norm_num` extension that evaluates `√64`.
* `Real.abs_sqrt_sub_sqrt_div_mul_le`: for `a` and `b` at least `c > 0`,
  `|√a - √b| / (√a √b) ≤ |a - b| / (2 c √c)`, from Tau Ceti's
  `Real.lipschitzOnWith_sqrt_Ici`.
* `Real.inv_sqrt_natCast_le_one`: `(√k)⁻¹ ≤ 1` for every natural number `k`, the case `k = 0`
  included, since `(√0)⁻¹ = 0`.
-/

public section

namespace Real

/-- A real number is at most the square root of the sum of its square and another square. -/
theorem le_sqrt_sq_add_sq (x y : ℝ) : x ≤ √(x ^ 2 + y ^ 2) :=
  le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg y))

/-- A real number is less than the square root of the sum of its square and a nonzero square. -/
theorem lt_sqrt_sq_add_sq (x : ℝ) {y : ℝ} (hy : y ≠ 0) : x < √(x ^ 2 + y ^ 2) :=
  lt_sqrt_of_sq_lt (lt_add_of_pos_right _ (sq_pos_of_ne_zero hy))

/-- `√(64 x - 64 y) = 8 √(x - y)` for all real `x` and `y`. -/
theorem sqrt_sixtyFour_mul_sub_sixtyFour_mul (x y : ℝ) :
    √(64 * x - 64 * y) = 8 * √(x - y) := by
  rw [← mul_sub, sqrt_mul (by norm_num)]
  norm_num

/-- If `a` and `b` are at least `c > 0`, then `|√a - √b| / (√a √b) ≤ |a - b| / (2 c √c)`. -/
theorem abs_sqrt_sub_sqrt_div_mul_le {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    |√a - √b| / (√a * √b) ≤ |a - b| / (2 * c * √c) := by
  have hc0 : 0 < √c := sqrt_pos.2 hc
  have hca : √c ≤ √a := sqrt_le_sqrt ha
  -- `√` is `(2 √c)⁻¹`-Lipschitz on `[c, ∞)`, and `√a √b ≥ c`.
  have hlip : |√a - √b| ≤ |a - b| / (2 * √c) := by
    have h := (lipschitzOnWith_sqrt_Ici hc).dist_le_mul a ha b hb
    rwa [dist_eq, dist_eq, coe_toNNReal _ (by positivity), inv_mul_eq_div] at h
  have hab : c ≤ √a * √b := by
    rw [← mul_self_sqrt hc.le]
    exact mul_le_mul hca (sqrt_le_sqrt hb) hc0.le (hc0.le.trans hca)
  calc |√a - √b| / (√a * √b) ≤ |a - b| / (2 * √c) / c :=
        div_le_div₀ (by positivity) hlip hc hab
    _ = |a - b| / (2 * c * √c) := by rw [div_div, mul_right_comm]

/-- For every natural number `k`, `(√k)⁻¹ ≤ 1`, also at `k = 0`, where `(√0)⁻¹ = 0`. -/
theorem inv_sqrt_natCast_le_one (k : ℕ) : (√(k : ℝ))⁻¹ ≤ 1 := by
  rw [← Real.sqrt_inv]
  exact Real.sqrt_le_one.mpr (Nat.cast_inv_le_one k)

end Real

end
