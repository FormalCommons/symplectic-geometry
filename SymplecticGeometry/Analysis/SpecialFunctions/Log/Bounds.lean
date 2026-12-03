/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Bounds on the logarithm for Struwe's shapes

For `0 < u`, the bound `log (u ^ 2) ≥ 1 - 1 / u ^ 2` (`Real.one_sub_inv_le_log_of_pos`) gives
`log u ≥ (u ^ 2 - 1) / (2 * u ^ 2)` (`Real.sq_sub_one_div_le_log`), and so, for `1 < u`,
`1 / √(log u) ≤ √2 * u / √(u ^ 2 - 1)` (`Real.one_div_sqrt_log_le`). The right side is the
derivative of `√2 * √(u ^ 2 - 1)`, which makes integrals of `1 / √(log u)` from `1` easy to
bound; such integrals define Struwe's shapes. At `u = r / δ`, for `0 < δ < r`, the bound reads
`1 / √(log (r / δ)) ≤ √2 * r / √(r ^ 2 - δ ^ 2)` (`Real.one_div_sqrt_log_div_le`).

Numerical bounds on `√(log (r / δ))`, for `0 < δ`, bound the slope `1 / √(log (r / δ))` of
Struwe's shapes away from the cylinder: `√(log (r / δ))` is at least `2 / 3` from `2 δ` on, as
`log 2 > 4 / 9` (`Real.two_div_three_le_sqrt_log_div`), so that the slope is at most `3 / 2`
there (`Real.one_div_sqrt_log_div_le_three_div_two`); it is at most `1` up to `2 δ`, as
`log 2 < 1` (`Real.sqrt_log_div_le_one`), and at most `13 / 10` up to `9 δ / 2`, as
`log (9 / 2) ≤ 169 / 100` (`Real.sqrt_log_div_le_thirteen_div_ten`). Up to `3 δ`,
`log (r / δ)` is at most `11 / 10`, as `log 3 < 11 / 10` (`Real.log_div_le_eleven_div_ten`), so
that the slope is at least `20 / 21` there
(`Real.twenty_div_twenty_one_le_one_div_sqrt_log_div`).

For `0 < d`, the ratio `K` of the radii `K δ` and `δ` of a Struwe shape satisfies `1 < K`,
`0 < log K` and `2 ≤ d * √(log K)` once `exp (4 / d ^ 2) ≤ K`
(`Real.one_lt_and_log_pos_and_two_le_mul_sqrt_log`). For `K = exp (4 / d ^ 2)` and
`0 < d ≤ c`, the exponent is at least `4 / c ^ 2`, and `K` is at least the quadratic Taylor
polynomial of `exp` at `4 / c ^ 2` (`Real.four_div_sq_le_and_quadratic_le_exp`).

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.6.
-/

public section

namespace Real

/-- For `0 < u`, `log u` is at least `(u ^ 2 - 1) / (2 * u ^ 2)`. -/
theorem sq_sub_one_div_le_log {u : ℝ} (hu : 0 < u) :
    (u ^ 2 - 1) / (2 * u ^ 2) ≤ log u := by
  have hu₂ : 0 < u ^ 2 := pow_pos hu 2
  have h := one_sub_inv_le_log_of_pos hu₂
  rw [log_pow, Nat.cast_ofNat, ← one_div, one_sub_div hu₂.ne', div_le_iff₀ hu₂] at h
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- For `1 < u`, `1 / √(log u) ≤ √2 * u / √(u ^ 2 - 1)`. -/
theorem one_div_sqrt_log_le {u : ℝ} (hu : 1 < u) :
    1 / √(log u) ≤ √2 * u / √(u ^ 2 - 1) := by
  have hu₀ : 0 < u := zero_lt_one.trans hu
  have hL : 0 < log u := log_pos hu
  have h : u ^ 2 - 1 ≤ 2 * u ^ 2 * log u :=
    (div_le_iff₀' (by positivity)).1 (sq_sub_one_div_le_log hu₀)
  have hw : √(u ^ 2 - 1) ≤ √2 * u * √(log u) := by
    calc √(u ^ 2 - 1) ≤ √(2 * u ^ 2 * log u) := sqrt_le_sqrt h
      _ = √2 * u * √(log u) := by
        rw [sqrt_mul (by positivity), sqrt_mul (by positivity), sqrt_sq hu₀.le]
  rw [div_le_div_iff₀ (sqrt_pos.2 hL) (sqrt_pos.2 (by nlinarith))]
  linarith

/-- For `0 < δ < r`, `1 / √(log (r / δ)) ≤ √2 * r / √(r ^ 2 - δ ^ 2)`. -/
theorem one_div_sqrt_log_div_le {δ r : ℝ} (hδ : 0 < δ) (hr : δ < r) :
    1 / √(log (r / δ)) ≤ √2 * r / √(r ^ 2 - δ ^ 2) := by
  refine (one_div_sqrt_log_le ((one_lt_div hδ).2 hr)).trans_eq ?_
  rw [show (r / δ) ^ 2 - 1 = (r ^ 2 - δ ^ 2) / δ ^ 2 by field_simp,
    sqrt_div' _ (sq_nonneg δ), sqrt_sq hδ.le]
  field_simp

/-- For `0 < δ` and `2 δ ≤ r`, `2 / 3 ≤ √(log (r / δ))`, since `log 2 > 4 / 9`. -/
theorem two_div_three_le_sqrt_log_div {δ r : ℝ} (hδ : 0 < δ) (hr : 2 * δ ≤ r) :
    2 / 3 ≤ √(log (r / δ)) := by
  refine le_sqrt_of_sq_le ?_
  have h2 : (2 : ℝ) ≤ r / δ := (le_div_iff₀ hδ).2 (by linarith)
  have := log_le_log two_pos h2
  linarith [log_two_gt_d9]

/-- For `0 < δ` and `2 δ ≤ r`, `1 / √(log (r / δ)) ≤ 3 / 2`, since `log 2 > 4 / 9`. -/
theorem one_div_sqrt_log_div_le_three_div_two {δ r : ℝ} (hδ : 0 < δ) (hr : 2 * δ ≤ r) :
    1 / √(log (r / δ)) ≤ 3 / 2 :=
  calc 1 / √(log (r / δ)) ≤ 1 / (2 / 3) :=
        one_div_le_one_div_of_le (by norm_num) (two_div_three_le_sqrt_log_div hδ hr)
    _ = 3 / 2 := by norm_num

/-- For `0 < δ` and `0 < r ≤ 2 δ`, `√(log (r / δ)) ≤ 1`, since `log 2 < 1`. -/
theorem sqrt_log_div_le_one {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) (hr₂ : r ≤ 2 * δ) :
    √(log (r / δ)) ≤ 1 :=
  sqrt_le_one.2 ((log_le_log (div_pos hr hδ) ((div_le_iff₀ hδ).2 hr₂)).trans
    (by linarith [log_two_lt_d9]))

/-- For `0 < δ` and `0 < r ≤ 9 δ / 2`, `√(log (r / δ)) ≤ 13 / 10`, since
`log (r / δ) ≤ 169 / 100`. -/
theorem sqrt_log_div_le_thirteen_div_ten {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (hr₉ : r ≤ 9 * δ / 2) : √(log (r / δ)) ≤ 13 / 10 := by
  have hl : log (r / δ) ≤ 169 / 100 := by
    rw [log_le_iff_le_exp (div_pos hr hδ), div_le_iff₀ hδ,
      show (169 / 100 : ℝ) = 169 / 200 + 169 / 200 by norm_num, exp_add]
    have hq := quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 169 / 200)
    have := mul_le_mul hq hq (by norm_num) (exp_pos _).le
    nlinarith
  rw [sqrt_le_left (by norm_num)]
  linarith

/-- For `0 < δ` and `0 < r ≤ 3 δ`, `log (r / δ) ≤ 11 / 10`, as `log 3 < 11 / 10`. -/
theorem log_div_le_eleven_div_ten {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) (hr₃ : r ≤ 3 * δ) :
    log (r / δ) ≤ 11 / 10 :=
  (log_le_log (div_pos hr hδ) ((div_le_iff₀ hδ).2 hr₃)).trans (by linarith [log_three_lt_d9])

/-- For `0 < δ < r ≤ 3 δ`, `20 / 21 ≤ 1 / √(log (r / δ))`, since `log (r / δ) ≤ 11 / 10`. -/
theorem twenty_div_twenty_one_le_one_div_sqrt_log_div {δ r : ℝ} (hδ : 0 < δ) (hr : δ < r)
    (hr₃ : r ≤ 3 * δ) : 20 / 21 ≤ 1 / √(log (r / δ)) := by
  have hL : 0 < log (r / δ) := log_pos ((one_lt_div hδ).2 hr)
  have hL' := log_div_le_eleven_div_ten hδ (hδ.trans hr) hr₃
  rw [le_div_iff₀ (sqrt_pos.2 hL)]
  nlinarith [sq_sqrt hL.le, sqrt_nonneg (log (r / δ))]

/-- For `0 < d` and `exp (4 / d ^ 2) ≤ K`, the number `K` exceeds `1`, its logarithm is
positive, and `d * √(log K)` is at least `2`. -/
theorem one_lt_and_log_pos_and_two_le_mul_sqrt_log {d K : ℝ} (hd : 0 < d)
    (hK : exp (4 / d ^ 2) ≤ K) : 1 < K ∧ 0 < log K ∧ 2 ≤ d * √(log K) := by
  have hlog : 4 / d ^ 2 ≤ log K := by simpa using log_le_log (exp_pos _) hK
  have hlog₀ : 0 < log K := (by positivity : (0 : ℝ) < 4 / d ^ 2).trans_le hlog
  refine ⟨(one_lt_exp_iff.2 (by positivity : (0 : ℝ) < 4 / d ^ 2)).trans_le hK, hlog₀, ?_⟩
  have h4 : √(4 / d ^ 2) = 2 / d := by
    rw [sqrt_div' _ (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num),
      sqrt_sq hd.le]
  have := sqrt_le_sqrt hlog
  rw [h4, div_le_iff₀ hd] at this
  linarith

/-- Lower bounds for the parameter `K = exp (4 / d²)` of Struwe's shape when `d` is small: for
`0 < d ≤ c`, the exponent `4 / d²` is at least `4 / c²`, and `exp (4 / d²)` is at least the
quadratic Taylor polynomial `1 + x + x² / 2` of `exp` at `x = 4 / c²`. -/
theorem four_div_sq_le_and_quadratic_le_exp {c d : ℝ} (hd : 0 < d) (hdc : d ≤ c) :
    4 / c ^ 2 ≤ 4 / d ^ 2 ∧ 1 + 4 / c ^ 2 + (4 / c ^ 2) ^ 2 / 2 ≤ exp (4 / d ^ 2) := by
  have h : 4 / c ^ 2 ≤ 4 / d ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hd.le hdc 2)
  refine ⟨h, le_trans ?_ (quadratic_le_exp_of_nonneg (by positivity))⟩
  gcongr

end Real

end
