/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Analysis.Polynomial.DerivativeBound

/-!
# Markov's inequality on an interval

Let `p` be a real polynomial of degree at most `n` with `|p| ≤ M` on `[a, b]`, where `a < b`.
Markov's inequality bounds the derivative of `p` on `[a, b]` by a multiple of
`n ^ 2 * M / (b - a)`.

## Main results

* `Polynomial.abs_eval_derivative_le_of_forall_mem_Icc`: at every point of the interval,
  `|p'| ≤ 2 * n ^ 2 * M / (b - a)`. The constant `2` is sharp at the ends of the interval, as
  the Chebyshev polynomials show.
* `Polynomial.abs_eval_derivative_left_le_of_forall_mem_Icc` and
  `Polynomial.abs_eval_derivative_right_le_of_forall_mem_Icc`: the same bound at the two ends.

The bound is Tau Ceti's Markov inequality on `[-1, 1]` (`Polynomial.abs_eval_derivative_le_sq_mul`),
carried from `[-1, 1]` to `[a, b]` by an affine change of variable.

## References

* [P. Borwein, T. Erdélyi, *Polynomials and Polynomial Inequalities*, Graduate Texts in
  Mathematics 161, Springer, 1995], §5.1
-/

public section

namespace Polynomial

open Set

/-- Markov's inequality for `p` along an affine map `u ↦ c + h * u` that sends `[-1, 1]` into
`[a, b]`, at the image of a point `u` of `[-1, 1]`. -/
private theorem abs_mul_abs_eval_derivative_le {p : ℝ[X]} {n : ℕ} (hp : p.natDegree ≤ n)
    {a b M : ℝ} (hM : ∀ x ∈ Icc a b, |p.eval x| ≤ M) {c h : ℝ}
    (hch : ∀ u ∈ Icc (-1 : ℝ) 1, c + h * u ∈ Icc a b) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    |h| * |p.derivative.eval (c + h * u)| ≤ n ^ 2 * M := by
  have hdeg : (p.comp (C c + C h * X)).natDegree ≤ n :=
    (natDegree_comp_le_of_natDegree_le_one
      (by simpa only [add_comm] using natDegree_linear_le (a := h) (b := c))).trans hp
  have := abs_eval_derivative_le_sq_mul hdeg (M := M) (fun u hu ↦ by
    simpa only [eval_comp, eval_add, eval_C, eval_mul, eval_X] using hM _ (hch u hu)) hu
  simpa only [derivative_comp, derivative_add, derivative_C, derivative_mul, derivative_X,
    zero_add, zero_mul, mul_one, eval_mul, eval_comp, eval_add, eval_C, eval_X, abs_mul]
    using this

/-- **Markov's inequality** on an interval: if `p` has degree at most `n` and `|p| ≤ M` on
`[a, b]`, where `a < b`, then `|p'(x)| ≤ 2 * n ^ 2 * M / (b - a)` for every `x ∈ [a, b]`. -/
theorem abs_eval_derivative_le_of_forall_mem_Icc {p : ℝ[X]} {n : ℕ}
    (hp : p.natDegree ≤ n) {a b M : ℝ} (hab : a < b)
    (hM : ∀ x ∈ Icc a b, |p.eval x| ≤ M) {x : ℝ} (hx : x ∈ Icc a b) :
    |p.derivative.eval x| ≤ 2 * n ^ 2 * M / (b - a) := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hu : (2 * x - a - b) / (b - a) ∈ Icc (-1 : ℝ) 1 :=
    ⟨by rw [le_div_iff₀ hba]; linarith [hx.1], by rw [div_le_iff₀ hba]; linarith [hx.2]⟩
  have h := abs_mul_abs_eval_derivative_le hp hM (c := (a + b) / 2) (h := (b - a) / 2)
    (fun u ⟨hu₁, hu₂⟩ ↦ ⟨by nlinarith, by nlinarith⟩) hu
  rw [show (a + b) / 2 + (b - a) / 2 * ((2 * x - a - b) / (b - a)) = x by field_simp; ring,
    abs_of_pos (by linarith : 0 < (b - a) / 2)] at h
  rw [le_div_iff₀ hba]
  linarith

/-- **Markov's inequality** at the left end of an interval: if `p` has degree at most `n` and
`|p| ≤ M` on `[a, b]`, where `a < b`, then `|p'(a)| ≤ 2 * n ^ 2 * M / (b - a)`. -/
theorem abs_eval_derivative_left_le_of_forall_mem_Icc {p : ℝ[X]} {n : ℕ}
    (hp : p.natDegree ≤ n) {a b M : ℝ} (hab : a < b)
    (hM : ∀ x ∈ Icc a b, |p.eval x| ≤ M) :
    |p.derivative.eval a| ≤ 2 * n ^ 2 * M / (b - a) :=
  abs_eval_derivative_le_of_forall_mem_Icc hp hab hM (left_mem_Icc.2 hab.le)

/-- **Markov's inequality** at the right end of an interval: if `p` has degree at most `n` and
`|p| ≤ M` on `[a, b]`, where `a < b`, then `|p'(b)| ≤ 2 * n ^ 2 * M / (b - a)`. -/
theorem abs_eval_derivative_right_le_of_forall_mem_Icc {p : ℝ[X]} {n : ℕ}
    (hp : p.natDegree ≤ n) {a b M : ℝ} (hab : a < b)
    (hM : ∀ x ∈ Icc a b, |p.eval x| ≤ M) :
    |p.derivative.eval b| ≤ 2 * n ^ 2 * M / (b - a) :=
  abs_eval_derivative_le_of_forall_mem_Icc hp hab hM (right_mem_Icc.2 hab.le)

end Polynomial

end
