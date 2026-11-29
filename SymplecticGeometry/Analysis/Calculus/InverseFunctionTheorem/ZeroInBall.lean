/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.MeanValue.Quadratic
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Normed.Operator.QuadraticCorrection.Basic

/-!
# A unique zero in a ball

Let `f : E → F` be a map between real normed spaces, `E` complete, differentiable at every point
of the closed ball `closedBall a ρ`, and suppose that its derivative there stays close to the
derivative at the centre, `‖Df(x) - Df(a)‖ ≤ c ‖x - a‖`. Suppose that `Df(a)` is onto and
bounded below, `δ ‖v‖ ≤ ‖Df(a) v‖`. If `‖f a‖ ≤ δ ρ / 2` and `c ρ < δ`, then `f` has exactly one
zero in `closedBall a ρ`.

This is the case of Giroux's Lemma 16 [Giroux2017, Section B] in which the Newton map
`x ↦ x - Df(a)⁻¹ (f x)` is a strict contraction of the ball; the boundary case `c ρ = δ` is not
treated here. Mathlib's `ApproximatesLinearOn` API, which approximates `f` by `Df(a)` with the
uniform constant `c ρ` on the whole ball, only covers `2 c ρ ≤ δ`
(Tau Ceti's `ApproximatesLinearOn.exists_eq_zero_of_two_mul_norm_le`); the bound `c ‖x - a‖`,
which vanishes at the centre, gives the full range `c ρ < δ`.

## Main results

* `existsUnique_mem_closedBall_eq_zero_of_norm_fderiv_sub_le`: the statement above.
* `existsUnique_mem_closedBall_eq_zero_of_norm_fderiv_sub_le_of_finrank_eq`: the same, for `E`
  and `F` finite-dimensional of the same dimension, where `Df(a)` is onto as soon as it is
  bounded below.

## Implementation notes

Write `f (a + x) = f a + Df(a) x + N x`. Tau Ceti's quadratic mean value inequality
`Convex.norm_image_sub_sub_le_of_norm_fderiv_sub_le` bounds the nonlinear part by
`‖N x - N y‖ ≤ (c / 2) (‖x‖ + ‖y‖) ‖x - y‖` on the ball of radius `ρ`, and the inverse of `Df(a)`
has norm at most `δ⁻¹` (Tau Ceti's `ContinuousLinearMap.norm_inverse_apply_le_of_forall_norm_le`).
Tau Ceti's fixed-point theorem for such equations then gives the existence
(`TauCeti.exists_mem_range_norm_le_add_add_eq_zero`, with `2 δ⁻¹ ‖f a‖ ≤ ρ` and
`2 δ⁻² c ‖f a‖ ≤ c ρ / δ < 1`) and the uniqueness (`TauCeti.eq_of_add_add_eq_zero`, with
`δ⁻¹ c ρ < 1`).

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017]
-/

public section

open Metric Set Function Module
open scoped NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Let `E` be complete and `f : E → F` differentiable at every point of `closedBall a ρ`, with
`‖Df(x) - Df(a)‖ ≤ c ‖x - a‖` there. If `Df(a)` is onto with `δ ‖v‖ ≤ ‖Df(a) v‖` for all `v`,
where `δ > 0`, and `‖f a‖ ≤ δ ρ / 2` and `c ρ < δ`, then `f` has a unique zero in
`closedBall a ρ`. -/
theorem existsUnique_mem_closedBall_eq_zero_of_norm_fderiv_sub_le [CompleteSpace E] {f : E → F}
    {a : E} {ρ c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) (hsurj : Surjective (fderiv ℝ f a))
    (hbelow : ∀ v, δ * ‖v‖ ≤ ‖fderiv ℝ f a v‖)
    (hf : ∀ x ∈ closedBall a ρ, DifferentiableAt ℝ f x)
    (hf' : ∀ x ∈ closedBall a ρ, ‖fderiv ℝ f x - fderiv ℝ f a‖ ≤ c * ‖x - a‖)
    (hfa : ‖f a‖ ≤ δ * ρ / 2) (hcρ : c * ρ < δ) :
    ∃! x ∈ closedBall a ρ, f x = 0 := by
  set A := fderiv ℝ f a
  set C : ℝ≥0 := δ⁻¹.toNNReal
  set L : ℝ≥0 := c.toNNReal
  have hC : (C : ℝ) = δ⁻¹ := Real.coe_toNNReal _ (inv_nonneg.2 hδ.le)
  have hL : (L : ℝ) = c := Real.coe_toNNReal _ hc
  have hle (v : E) : ‖v‖ ≤ C * ‖A v‖ := by
    rw [hC, inv_mul_eq_div, le_div_iff₀ hδ, mul_comm]
    exact hbelow v
  -- `A` has an inverse `Q`, of norm at most `δ⁻¹`.
  have hA := ContinuousLinearMap.isInvertible_of_surjective_of_forall_norm_le hsurj hle
  set Q := A.inverse
  have hDQ := hA.self_apply_inverse
  have hQ := ContinuousLinearMap.norm_inverse_apply_le_of_forall_norm_le hsurj hle
  have hrange (x : E) : x ∈ range Q := ⟨A x, hA.inverse_apply_self x⟩
  -- The nonlinear part of `f` at `a`, in the coordinate `x ↦ a + x`.
  set N : E → F := fun x ↦ f (a + x) - f a - A x
  have hball (x : E) (hx : x ∈ closedBall (0 : E) ρ) : a + x ∈ closedBall a ρ := by
    simpa [dist_eq_norm] using hx
  have hN : ∀ x ∈ closedBall (0 : E) ρ, ∀ y ∈ closedBall (0 : E) ρ,
      ‖N x - N y‖ ≤ L / 2 * (‖x‖ + ‖y‖) * ‖x - y‖ := by
    intro x hx y hy
    have h := (convex_closedBall a ρ).norm_image_sub_sub_le_of_norm_fderiv_sub_le hf hf'
      (hball y hy) (hball x hx)
    simp only [add_sub_add_left_eq_sub, add_sub_cancel_left] at h
    rw [hL, add_comm ‖x‖]
    convert h using 2
    simp only [N, map_sub]
    abel
  have hf_eq (x : E) : f a + A x + N x = f (a + x) := by simp only [N]; abel
  have hCLρ : C * L * ρ < 1 := by
    rw [hC, hL, mul_assoc, inv_mul_lt_one₀ hδ]
    exact hcρ
  have h2C : 2 * C * ‖f a‖ ≤ ρ := by
    rw [hC]
    calc 2 * δ⁻¹ * ‖f a‖ ≤ 2 * δ⁻¹ * (δ * ρ / 2) := by gcongr
      _ = ρ := by field_simp
  obtain ⟨x, -, hxρ, hx⟩ := TauCeti.exists_mem_range_norm_le_add_add_eq_zero hDQ hQ hN
    (by simp [N]) h2C (by
      calc 2 * (C : ℝ) ^ 2 * L * ‖f a‖ = 2 * C * ‖f a‖ * (C * L) := by ring
        _ ≤ ρ * (C * L) := by gcongr
        _ < 1 := by linarith)
  refine ⟨a + x, ⟨hball x (mem_closedBall_zero_iff.2 (hxρ.trans h2C)), (hf_eq x) ▸ hx⟩, ?_⟩
  rintro y ⟨hy, hy0⟩
  have hyρ : ‖y - a‖ ≤ ρ := by simpa [dist_eq_norm] using hy
  have := TauCeti.eq_of_add_add_eq_zero hDQ hQ hN le_rfl hCLρ hyρ (hxρ.trans h2C)
    (hrange (y - a)) (by rwa [hf_eq, add_sub_cancel]) (hrange x) hx
  rw [← this, add_sub_cancel]

/-- Let `E` and `F` be finite-dimensional of the same dimension and `f : E → F` differentiable at
every point of `closedBall a ρ`, with `‖Df(x) - Df(a)‖ ≤ c ‖x - a‖` there. If
`δ ‖v‖ ≤ ‖Df(a) v‖` for all `v`, where `δ > 0`, and `‖f a‖ ≤ δ ρ / 2` and `c ρ < δ`, then `f` has a
unique zero in `closedBall a ρ`.

The hypothesis that `F` is finite-dimensional cannot be dropped: for `E = 0` the ball is `{a}`,
and `f a` need not vanish when `F` is infinite-dimensional, although `finrank ℝ F = 0` then. -/
theorem existsUnique_mem_closedBall_eq_zero_of_norm_fderiv_sub_le_of_finrank_eq
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (hEF : finrank ℝ E = finrank ℝ F) {f : E → F}
    {a : E} {ρ c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) (hbelow : ∀ v, δ * ‖v‖ ≤ ‖fderiv ℝ f a v‖)
    (hf : ∀ x ∈ closedBall a ρ, DifferentiableAt ℝ f x)
    (hf' : ∀ x ∈ closedBall a ρ, ‖fderiv ℝ f x - fderiv ℝ f a‖ ≤ c * ‖x - a‖)
    (hfa : ‖f a‖ ≤ δ * ρ / 2) (hcρ : c * ρ < δ) :
    ∃! x ∈ closedBall a ρ, f x = 0 := by
  have := FiniteDimensional.completeSpace ℝ E
  -- In equal finite dimension, the injective map `Df(a)` is onto.
  have hsurj : Surjective (fderiv ℝ f a) := by
    simpa only [ContinuousLinearMap.coe_coe] using
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hEF).1
        (LinearMap.ker_eq_bot.1 (ContinuousLinearMap.ker_eq_bot_of_forall_mul_norm_le hδ hbelow))
  exact existsUnique_mem_closedBall_eq_zero_of_norm_fderiv_sub_le hc hδ hsurj hbelow hf hf' hfa
    hcρ

end
