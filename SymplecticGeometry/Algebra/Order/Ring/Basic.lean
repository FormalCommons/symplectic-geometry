/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Order.Interval.Set.Defs

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inequalities in linearly ordered rings

Supplements to `Mathlib.Algebra.Order.Ring.Defs`.

* `SymplecticGeometry.min_zero_mul_le_mul`: if `0 ≤ b ≤ c`, then `a * b` is bounded below
  by `min a 0 * c`, the negative part of `a` times the upper bound `c`. It bounds a term `a * b`
  whose coefficient `a` may have either sign, when only an upper bound for `b ≥ 0` is known.
* `SymplecticGeometry.abs_mul_pow_three_add_mul_pow_three_sub_pow_three_le`: for `0 ≤ w ≤ 1`,
  the cube of `w x + (1 - w) y` differs from `w x³ + (1 - w) y³` by at most
  `2 w (1 - w) (x - y)² (|x| + |y|)`.
* `SymplecticGeometry.mul_pow_three_add_mul_pow_three_sub_pow_three_le`: its case `x, y ≥ 0`,
  where the cube falls short by at most `2 w (1 - w) (x - y)² (x + y)`.
* `SymplecticGeometry.one_add_mul_pos_of_abs_le`: `0 < 1 + x y` when `|x| ≤ η`, `|y| ≤ M` and
  `η M < 1`.
* `SymplecticGeometry.one_add_mul_add_mul_add_mul_pos_of_abs_le`: `0 < 1 + H' p + H B + H D`
  when `|H| ≤ η`, `H' ∈ [-η, 1 + η]`, `|p| + |B| + |D| ≤ M`, `η M < m`, `m ≤ 1` and
  `m ≤ 1 + p`: a perturbation of `1 + H' p` with `H'` near `[0, 1]`, by terms of size `η`.
* `SymplecticGeometry.sq_le_sq_of_sq_le_mul`: `a ^ 2 ≤ b * a` implies `a ^ 2 ≤ b ^ 2`, for `a`
  and `b` of any sign. It turns a bound `‖v‖ ^ 2 ≤ C * ‖v‖` into `‖v‖ ^ 2 ≤ C ^ 2` with no case
  split on `‖v‖ = 0`.
-/

public section

namespace SymplecticGeometry

/-- If `0 ≤ b ≤ c`, then `min a 0 * c ≤ a * b`. -/
theorem min_zero_mul_le_mul {α : Type*} [Ring α] [LinearOrder α] [IsOrderedRing α] {a b c : α}
    (hb : 0 ≤ b) (hbc : b ≤ c) : min a 0 * c ≤ a * b := by
  rcases le_total 0 a with ha | ha
  · rw [min_eq_right ha, zero_mul]
    exact mul_nonneg ha hb
  · rw [min_eq_left ha]
    exact mul_le_mul_of_nonpos_left hbc ha

/-- The cube of a convex combination of two numbers of any sign differs from the combination of
their cubes by at most `2 w (1 - w) (x - y)² (|x| + |y|)`. -/
theorem abs_mul_pow_three_add_mul_pow_three_sub_pow_three_le {α : Type*} [CommRing α]
    [LinearOrder α] [IsStrictOrderedRing α] {w x y : α} (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) :
    |w * x ^ 3 + (1 - w) * y ^ 3 - (w * x + (1 - w) * y) ^ 3| ≤
      2 * (w * (1 - w)) * ((x - y) ^ 2 * (|x| + |y|)) := by
  have e : w * x ^ 3 + (1 - w) * y ^ 3 - (w * x + (1 - w) * y) ^ 3 =
      w * (1 - w) * (x - y) ^ 2 * ((1 + w) * x + (2 - w) * y) := by ring
  have h₀ : 0 ≤ w * (1 - w) * (x - y) ^ 2 := by
    have := sub_nonneg.2 hw₁
    positivity
  rw [e, abs_mul, abs_of_nonneg h₀]
  have h₃ : |(1 + w) * x + (2 - w) * y| ≤ 2 * (|x| + |y|) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : α) ≤ 1 + w),
      abs_of_nonneg (by linarith : (0 : α) ≤ 2 - w)]
    nlinarith [abs_nonneg x, abs_nonneg y]
  nlinarith [mul_le_mul_of_nonneg_left h₃ h₀]

/-- The cube of a convex combination of two nonnegative numbers falls short of the combination of
their cubes by at most `2 w (1 - w) (x - y)² (x + y)`. -/
theorem mul_pow_three_add_mul_pow_three_sub_pow_three_le {α : Type*} [CommRing α]
    [LinearOrder α] [IsStrictOrderedRing α] {w x y : α} (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    w * x ^ 3 + (1 - w) * y ^ 3 - (w * x + (1 - w) * y) ^ 3 ≤
      2 * (w * (1 - w)) * ((x - y) ^ 2 * (x + y)) := by
  simpa [abs_of_nonneg hx, abs_of_nonneg hy] using
    (le_abs_self _).trans
      (abs_mul_pow_three_add_mul_pow_three_sub_pow_three_le (x := x) (y := y) hw₀ hw₁)

/-- If `|x| ≤ η`, `|y| ≤ M` and `η * M < 1`, then `0 < 1 + x * y`. -/
theorem one_add_mul_pos_of_abs_le {α : Type*} [CommRing α] [LinearOrder α]
    [IsStrictOrderedRing α] {x y η M : α} (hx : |x| ≤ η) (hy : |y| ≤ M) (h : η * M < 1) :
    0 < 1 + x * y := by
  have h1 : |x * y| ≤ η * M := by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  linarith [neg_abs_le (x * y)]

/-- Let `m ≤ 1` and `m ≤ 1 + p`. If `|H| ≤ η`, `-η ≤ H' ≤ 1 + η`, `|p| + |B| + |D| ≤ M` and
`η * M < m`, then `0 < 1 + H' * p + H * B + H * D`. -/
theorem one_add_mul_add_mul_add_mul_pos_of_abs_le {α : Type*} [CommRing α] [LinearOrder α]
    [IsStrictOrderedRing α] {p B D H H' η M m : α} (hm1 : m ≤ 1) (hmp : m ≤ 1 + p)
    (hH : |H| ≤ η) (hH' : H' ∈ Set.Icc (-η) (1 + η)) (hM : |p| + |B| + |D| ≤ M)
    (hηM : η * M < m) : 0 < 1 + H' * p + H * B + H * D := by
  have hη : 0 ≤ η := (abs_nonneg _).trans hH
  -- The term `H' * p` is at least `-η * |p|` for `p ≥ 0`, and at least `(1 + η) * p` for `p ≤ 0`.
  have k1 : m - η * |p| ≤ 1 + H' * p := by
    rcases le_total 0 p with hp | hp
    · rw [abs_of_nonneg hp]
      nlinarith [hH'.1]
    · rw [abs_of_nonpos hp]
      nlinarith [hH'.2]
  have k2 : |H * B| ≤ η * |B| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hH (abs_nonneg _)
  have k3 : |H * D| ≤ η * |D| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hH (abs_nonneg _)
  have k4 : η * (|p| + |B| + |D|) ≤ η * M := mul_le_mul_of_nonneg_left hM hη
  linarith [neg_abs_le (H * B), neg_abs_le (H * D)]

/-- If `a ^ 2 ≤ b * a`, then `a ^ 2 ≤ b ^ 2`, for `a` and `b` of any sign. -/
theorem sq_le_sq_of_sq_le_mul {α : Type*} [Ring α] [LinearOrder α] [IsStrictOrderedRing α]
    {a b : α} (h : a ^ 2 ≤ b * a) : a ^ 2 ≤ b ^ 2 := by
  rw [sq] at h
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have : b ≤ a := (mul_le_mul_right_of_neg ha).1 h
    simpa [neg_sq] using pow_le_pow_left₀ (neg_nonneg.2 ha.le) (neg_le_neg this) 2
  · simp [sq_nonneg]
  · exact pow_le_pow_left₀ ha.le (le_of_mul_le_mul_right h ha) 2

end SymplecticGeometry

end
