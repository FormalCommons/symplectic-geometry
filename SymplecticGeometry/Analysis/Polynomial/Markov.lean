/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Order.Interval.Set.Infinite

/-!
# Markov's inequality on an interval

Let `p` be a real polynomial of degree at most `n` with `|p| ≤ M` on `[a, b]`, where `a < b`.
Markov's inequality bounds the derivative of `p` on `[a, b]` by a multiple of
`n ^ 2 * M / (b - a)`.

## Main results

* `Polynomial.abs_eval_derivative_left_le_of_forall_mem_Icc` and
  `Polynomial.abs_eval_derivative_right_le_of_forall_mem_Icc`: at an end of the interval,
  `|p'| ≤ 2 * n ^ 2 * M / (b - a)`. This is sharp, as the Chebyshev polynomials show.
* `Polynomial.abs_eval_derivative_le_of_forall_mem_Icc`: at every point of the interval,
  `|p'| ≤ 4 * n ^ 2 * M / (b - a)`. The sharp constant is `2`; the bound here, with `4`, is
  what the end-point bound gives on the longer of the two pieces into which the point cuts the
  interval.

The end-point bound is Mathlib's
`Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one` with `k = 1` at `x = 1`,
where `T_n'(1) = n ^ 2` (`Polynomial.Chebyshev.derivative_T_eval_one`), carried from `[-1, 1]`
to `[a, b]` by an affine change of variable.

## References

* [P. Borwein, T. Erdélyi, *Polynomials and Polynomial Inequalities*, Graduate Texts in
  Mathematics 161, Springer, 1995], §5.1
-/

public section

namespace Polynomial

open Set

/-- Markov's inequality at the end `1` of `[-1, 1]`, for the absolute value. -/
private theorem abs_eval_derivative_one_le {p : ℝ[X]} {n : ℕ} (hp : p.natDegree ≤ n) {M : ℝ}
    (hM : ∀ x ∈ Icc (-1 : ℝ) 1, |p.eval x| ≤ M) :
    |p.derivative.eval 1| ≤ n ^ 2 * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (by norm_num))
  rcases hM0.eq_or_lt with rfl | hMpos
  · have : p = 0 := by
      refine eq_zero_of_infinite_isRoot p ((Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono ?_)
      intro x hx
      exact abs_nonpos_iff.mp (hM x hx)
    simp [this]
  have key (q : ℝ[X]) (hq : q.natDegree ≤ n) (hqM : ∀ x ∈ Icc (-1 : ℝ) 1, |q.eval x| ≤ M) :
      q.derivative.eval 1 ≤ n ^ 2 * M := by
    have h := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := 1) (x := 1)
      (P := C M⁻¹ * q) (n := n) le_rfl
      (degree_le_of_natDegree_le ((natDegree_C_mul_le _ _).trans hq)) fun x hx ↦ by
        rw [eval_mul, eval_C, abs_mul, abs_inv, abs_of_pos hMpos, inv_mul_le_iff₀ hMpos,
          mul_one]
        exact hqM x hx
    simp only [Function.iterate_one, derivative_mul, derivative_C, zero_mul, zero_add,
      eval_mul, eval_C, Chebyshev.derivative_T_eval_one, Int.cast_natCast] at h
    rwa [inv_mul_le_iff₀ hMpos, mul_comm] at h
  rw [abs_le]
  refine ⟨?_, key p hp hM⟩
  have := key (-p) (by rwa [natDegree_neg]) (by simpa only [eval_neg, abs_neg] using hM)
  rw [derivative_neg, eval_neg] at this
  linarith

/-- Markov's inequality for `p` along an affine map `u ↦ c + h * u` that sends `[-1, 1]` into
`[a, b]`, at the image of `1`. -/
private theorem abs_mul_abs_eval_derivative_le {p : ℝ[X]} {n : ℕ} (hp : p.natDegree ≤ n)
    {a b M : ℝ} (hM : ∀ x ∈ Icc a b, |p.eval x| ≤ M) {c h : ℝ}
    (hch : ∀ u ∈ Icc (-1 : ℝ) 1, c + h * u ∈ Icc a b) :
    |h| * |p.derivative.eval (c + h)| ≤ n ^ 2 * M := by
  have hdeg : (p.comp (C c + C h * X)).natDegree ≤ n := by
    refine (natDegree_comp_le).trans ?_
    calc p.natDegree * (C c + C h * X).natDegree ≤ n * 1 := by
          gcongr
          simpa only [add_comm] using natDegree_linear_le (a := h) (b := c)
      _ = n := mul_one n
  have := abs_eval_derivative_one_le hdeg (M := M) fun u hu ↦ by
    simpa only [eval_comp, eval_add, eval_C, eval_mul, eval_X] using hM _ (hch u hu)
  simpa only [derivative_comp, derivative_add, derivative_C, derivative_mul, derivative_X,
    zero_add, zero_mul, mul_one, eval_mul, eval_comp, eval_add, eval_C, eval_X, abs_mul]
    using this

/-- **Markov's inequality** at the left end of an interval: if `p` has degree at most `n` and
`|p| ≤ M` on `[a, b]`, where `a < b`, then `|p'(a)| ≤ 2 * n ^ 2 * M / (b - a)`. -/
theorem abs_eval_derivative_left_le_of_forall_mem_Icc {p : ℝ[X]} {n : ℕ}
    (hp : p.natDegree ≤ n) {a b M : ℝ} (hab : a < b)
    (hM : ∀ x ∈ Icc a b, |p.eval x| ≤ M) :
    |p.derivative.eval a| ≤ 2 * n ^ 2 * M / (b - a) := by
  have h := abs_mul_abs_eval_derivative_le hp hM (c := (a + b) / 2) (h := -((b - a) / 2))
    fun u ⟨hu₁, hu₂⟩ ↦ ⟨by nlinarith, by nlinarith⟩
  rw [show (a + b) / 2 + -((b - a) / 2) = a by ring, abs_neg,
    abs_of_pos (by linarith : 0 < (b - a) / 2)] at h
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- **Markov's inequality** at the right end of an interval: if `p` has degree at most `n` and
`|p| ≤ M` on `[a, b]`, where `a < b`, then `|p'(b)| ≤ 2 * n ^ 2 * M / (b - a)`. -/
theorem abs_eval_derivative_right_le_of_forall_mem_Icc {p : ℝ[X]} {n : ℕ}
    (hp : p.natDegree ≤ n) {a b M : ℝ} (hab : a < b)
    (hM : ∀ x ∈ Icc a b, |p.eval x| ≤ M) :
    |p.derivative.eval b| ≤ 2 * n ^ 2 * M / (b - a) := by
  have h := abs_mul_abs_eval_derivative_le hp hM (c := (a + b) / 2) (h := (b - a) / 2)
    fun u ⟨hu₁, hu₂⟩ ↦ ⟨by nlinarith, by nlinarith⟩
  rw [show (a + b) / 2 + (b - a) / 2 = b by ring,
    abs_of_pos (by linarith : 0 < (b - a) / 2)] at h
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- **Markov's inequality** on an interval: if `p` has degree at most `n` and `|p| ≤ M` on
`[a, b]`, where `a < b`, then `|p'(x)| ≤ 4 * n ^ 2 * M / (b - a)` for every `x ∈ [a, b]`. -/
theorem abs_eval_derivative_le_of_forall_mem_Icc {p : ℝ[X]} {n : ℕ}
    (hp : p.natDegree ≤ n) {a b M : ℝ} (hab : a < b)
    (hM : ∀ x ∈ Icc a b, |p.eval x| ≤ M) {x : ℝ} (hx : x ∈ Icc a b) :
    |p.derivative.eval x| ≤ 4 * n ^ 2 * M / (b - a) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a ⟨le_rfl, hab.le⟩)
  rcases le_or_gt ((b - a) / 2) (x - a) with hxa | hxb
  · have hax : a < x := by linarith
    calc |p.derivative.eval x| ≤ 2 * n ^ 2 * M / (x - a) :=
          abs_eval_derivative_right_le_of_forall_mem_Icc hp hax fun y hy ↦
            hM y ⟨hy.1, hy.2.trans hx.2⟩
      _ ≤ 2 * n ^ 2 * M / ((b - a) / 2) := by gcongr
      _ = 4 * n ^ 2 * M / (b - a) := by field_simp; ring
  · have hxb' : x < b := by linarith
    calc |p.derivative.eval x| ≤ 2 * n ^ 2 * M / (b - x) :=
          abs_eval_derivative_left_le_of_forall_mem_Icc hp hxb' fun y hy ↦
            hM y ⟨hx.1.trans hy.1, hy.2⟩
      _ ≤ 2 * n ^ 2 * M / ((b - a) / 2) := by gcongr; linarith
      _ = 4 * n ^ 2 * M / (b - a) := by field_simp; ring

end Polynomial

end
