/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import SymplecticGeometry.Analysis.SpecialFunctions.ConcaveTruncation

/-!
# Convex profiles for the weights of an exhaustion

For a level `N`, a constant `K` and a shift `B`, this file constructs two smooth functions
`σ₀ χ₀ : ℝ → ℝ` that vanish on `(-∞, N]`, such that `σ₀` is nonnegative and nondecreasing and
eventually above the line `s ↦ 2 s + B`, `χ₀` is monotone, convex and at least `2 σ₀`, and
`K σ₀'² eˢ ≤ χ₀'` everywhere. Composed with an exhaustion function `s`, these profiles give
weights `σ₀ ∘ s` and `χ₀ ∘ s` of the kind used in Hörmander's `L²` estimates for `∂̄` on a
pseudoconvex domain: the Levi form of `χ₀ ∘ s` dominates the square of the gradient of `σ₀ ∘ s`.

## Main results

* `SymplecticGeometry.exists_contDiff_mul_deriv_sq_mul_exp_le_deriv`: the profiles `σ₀` and
  `χ₀`.

## Construction

`σ₀ = Real.concaveTruncationRamp N (N + 1) 3`, the primitive of `3 τ (· - N)` that vanishes on
`(-∞, N]`, for `τ = Real.smoothTransition`. Its slope lies in `[0, 3]` and is monotone, and
`σ₀ s ≥ 3 (s - N - 1)`, so also `σ₀ s ≥ s - (N + 1)` for every `s`. Then
`χ₀ = A (exp ∘ σ₀ - 1)` with `A = max 2 (3 max(K, 0) e^{N+1})`: `χ₀ ≥ A σ₀ ≥ 2 σ₀`, its slope
`A e^{σ₀} σ₀'` is monotone, and `K σ₀'² eˢ ≤ 3 max(K, 0) e^{N+1} e^{s - (N + 1)} σ₀' ≤ χ₀'`.

## References

* L. Hörmander, *An introduction to complex analysis in several variables*, 3rd ed.,
  North-Holland, 1990, §5.2, for the choice of weights as convex functions of an exhaustion.
-/

public section

open Set Real
open scoped ContDiff

namespace SymplecticGeometry

/-- For every level `N`, constant `K` and shift `B` there are smooth functions `σ₀ χ₀ : ℝ → ℝ`
and a point `R` such that both vanish on `(-∞, N]`, `σ₀` and its derivative are nonnegative,
`2 s + B ≤ σ₀ s` for `s ≥ R`, `χ₀` is monotone and convex with `2 σ₀ ≤ χ₀`, and
`K σ₀'(s)² eˢ ≤ χ₀'(s)` for every `s`. -/
theorem exists_contDiff_mul_deriv_sq_mul_exp_le_deriv (N K B : ℝ) :
    ∃ (σ₀ χ₀ : ℝ → ℝ) (R : ℝ), ContDiff ℝ ∞ σ₀ ∧ ContDiff ℝ ∞ χ₀ ∧
      (∀ s ≤ N, σ₀ s = 0) ∧ (∀ s ≤ N, χ₀ s = 0) ∧
      (∀ s, 0 ≤ σ₀ s) ∧ (∀ s, 0 ≤ deriv σ₀ s) ∧ (∀ s, R ≤ s → 2 * s + B ≤ σ₀ s) ∧
      Monotone χ₀ ∧ ConvexOn ℝ univ χ₀ ∧ (∀ s, 2 * σ₀ s ≤ χ₀ s) ∧
      ∀ s, K * deriv σ₀ s ^ 2 * exp s ≤ deriv χ₀ s := by
  have hab : N < N + 1 := lt_add_one N
  set σ : ℝ → ℝ := concaveTruncationRamp N (N + 1) 3
  set A : ℝ := max 2 (3 * max K 0 * exp (N + 1))
  have hA2 : 2 ≤ A := le_max_left _ _
  set χ : ℝ → ℝ := fun s ↦ A * (exp (σ s) - 1) with hχdef
  have hσs : ContDiff ℝ ∞ σ := contDiff_concaveTruncationRamp N (N + 1) 3
  have hσd : Differentiable ℝ σ := differentiable_concaveTruncationRamp N (N + 1) 3
  have hσ0 : ∀ s ≤ N, σ s = 0 := fun s hs ↦ concaveTruncationRamp_of_le_left hab.le hs
  have hσnn : ∀ s, 0 ≤ σ s := concaveTruncationRamp_nonneg hab.le zero_le_three
  have hσ' : ∀ s, deriv σ s ∈ Icc 0 3 := deriv_concaveTruncationRamp_mem_Icc zero_le_three N _
  -- `σ s ≥ s - (N + 1)` for every `s`.
  have hσlow : ∀ s, s - (N + 1) ≤ σ s := fun s ↦ by
    have := mul_sub_le_concaveTruncationRamp hab zero_le_three s
    linarith [hσnn s]
  have hχ' : ∀ s, HasDerivAt χ (A * (exp (σ s) * deriv σ s)) s := fun s ↦
    (((hσd s).hasDerivAt.exp).sub_const 1).const_mul A
  have hχd : deriv χ = fun s ↦ A * (exp (σ s) * deriv σ s) := funext fun s ↦ (hχ' s).deriv
  have hχ'nn : ∀ s, 0 ≤ deriv χ s := fun s ↦ by
    rw [hχd]
    exact mul_nonneg (by linarith) (mul_nonneg (exp_pos _).le (hσ' s).1)
  have hχdiff : Differentiable ℝ χ := fun s ↦ (hχ' s).differentiableAt
  refine ⟨σ, χ, 3 * (N + 1) + B, hσs, contDiff_const.mul ((hσs.exp).sub contDiff_const),
    hσ0, fun s hs ↦ by simp [hχdef, hσ0 s hs], hσnn, fun s ↦ (hσ' s).1, fun s hs ↦ ?_,
    monotone_of_deriv_nonneg hχdiff hχ'nn, ?_, fun s ↦ ?_, fun s ↦ ?_⟩
  · linarith [mul_sub_le_concaveTruncationRamp hab zero_le_three s]
  · -- The slope `A e^{σ} σ'` is a product of nonnegative monotone functions.
    refine Monotone.convexOn_univ_of_deriv hχdiff ?_
    rw [hχd]
    refine Monotone.const_mul ?_ (by linarith)
    exact Monotone.mul (exp_monotone.comp (monotone_concaveTruncationRamp zero_le_three _ _))
      (monotone_deriv_concaveTruncationRamp hab.le zero_le_three)
      (fun _ ↦ (exp_pos _).le) fun s ↦ (hσ' s).1
  · -- `χ ≥ A σ ≥ 2 σ`.
    have := add_one_le_exp (σ s)
    simp only [hχdef]
    nlinarith [hσnn s]
  · -- `K σ'² eˢ ≤ 3 max(K, 0) e^{N+1} e^{s - (N + 1)} σ' ≤ A e^{σ} σ'`.
    rw [hχd]
    obtain ⟨h0, h3⟩ := hσ' s
    set d := deriv σ s
    have hK : K * d ^ 2 * exp s ≤ max K 0 * (3 * d) * exp s := by
      have : K * d ^ 2 ≤ max K 0 * (3 * d) :=
        calc K * d ^ 2 ≤ max K 0 * d ^ 2 :=
              mul_le_mul_of_nonneg_right (le_max_left K 0) (sq_nonneg d)
          _ ≤ max K 0 * (3 * d) :=
              mul_le_mul_of_nonneg_left (by nlinarith) (le_max_right K 0)
      exact mul_le_mul_of_nonneg_right this (exp_pos _).le
    have hexp : exp s ≤ exp (N + 1) * exp (σ s) := by
      rw [← exp_add]
      exact exp_le_exp.2 (by linarith [hσlow s])
    have hA : 3 * max K 0 * exp (N + 1) ≤ A := le_max_right _ _
    have hM : 0 ≤ max K 0 * (3 * d) := mul_nonneg (le_max_right _ _) (by linarith)
    calc K * d ^ 2 * exp s ≤ max K 0 * (3 * d) * (exp (N + 1) * exp (σ s)) :=
          hK.trans (mul_le_mul_of_nonneg_left hexp hM)
      _ = (3 * max K 0 * exp (N + 1)) * (exp (σ s) * d) := by ring
      _ ≤ A * (exp (σ s) * d) :=
          mul_le_mul_of_nonneg_right hA (mul_nonneg (exp_pos _).le h0)

end SymplecticGeometry

end
