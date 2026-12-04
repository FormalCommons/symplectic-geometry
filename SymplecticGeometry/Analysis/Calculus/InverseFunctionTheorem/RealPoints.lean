/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Complex.OperatorNorm
import SymplecticGeometry.Analysis.Normed.Operator.Pi
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Basic

/-!
# Injectivity of maps close to the inclusion of the real points

A map `f : (ι → ℝ) → ι → ℂ` that is close in `C¹` to the inclusion `x ↦ (x i : ℂ)ᵢ` of the real
points is injective: on a set `K`, if its values are within `δ / 2` of the inclusion on `K` and
its derivative is within `1 / 2` of the inclusion on the `δ`-thickening of `K`.

Two points of `K` at distance at least `δ` have distinct images by the bound on the values. Two
points closer than `δ` lie in a ball inside the thickening, where Tau Ceti's
`Convex.injOn_and_injective_of_norm_hasFDerivWithin_sub_le`, with the coordinatewise real part
as left inverse of the inclusion, makes `f` injective.

## Main results

* `SymplecticGeometry.injOn_of_hasFDerivAt_of_norm_sub_ofReal_le`: the injectivity of such an
  `f` on `K`.
-/

public section

open Set Metric Function

namespace SymplecticGeometry

variable {ι : Type*} [Fintype ι]

/-- A map `f : (ι → ℝ) → ι → ℂ` is injective on `K` if its values on `K` are within `δ / 2` of
`(x i : ℂ)ᵢ`, and its derivative `f'` at every point of the `δ`-thickening of `K` is within
`1 / 2` in operator norm of the inclusion of the real points. -/
theorem injOn_of_hasFDerivAt_of_norm_sub_ofReal_le {f : (ι → ℝ) → ι → ℂ}
    {f' : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℂ} {K : Set (ι → ℝ)} {δ : ℝ}
    (hf : ∀ x ∈ thickening δ K, HasFDerivAt f (f' x) x)
    (hf' : ∀ x ∈ thickening δ K,
      ‖f' x - ContinuousLinearMap.piMap fun _ : ι ↦ Complex.ofRealCLM‖ ≤ 1 / 2)
    (hfK : ∀ x ∈ K, ‖f x - fun i ↦ (x i : ℂ)‖ < δ / 2) : InjOn f K := by
  set A : (ι → ℝ) →L[ℝ] ι → ℂ := ContinuousLinearMap.piMap fun _ : ι ↦ Complex.ofRealCLM
  let R : (ι → ℂ) →L[ℝ] ι → ℝ := ContinuousLinearMap.piMap fun _ : ι ↦ Complex.reCLM
  have hRA : LeftInverse R A := fun x ↦ by ext i; simp [R, A]
  have hR : ‖R‖ ≤ 1 := ContinuousLinearMap.norm_piMap_le zero_le_one fun _ ↦ Complex.reCLM_norm.le
  have hAx (z : ι → ℝ) : A z = fun i ↦ (z i : ℂ) := by ext i; simp [A]
  intro x hx y hy hxy
  by_cases hd : dist y x < δ
  · have hball : ball x δ ⊆ thickening δ K := ball_subset_thickening hx δ
    refine ((convex_ball x δ).injOn_and_injective_of_norm_hasFDerivWithin_sub_le hRA
      (fun u hu ↦ (hf u (hball hu)).hasFDerivWithinAt) (fun u hu ↦ ?_)).1
      (mem_ball_self (dist_nonneg.trans_lt hd)) hd hxy
    calc ‖R‖ * ‖f' u - A‖ ≤ 1 * (1 / 2) := by gcongr; exact hf' u (hball hu)
      _ = 1 / 2 := one_mul _
  · exfalso
    have : dist y x ≤ ‖A y - A x‖ := by
      rw [dist_eq_norm, ← hRA (y - x), map_sub]
      exact (R.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right hR (norm_nonneg _))
    have h2 : ‖A y - A x‖ < δ := by
      have : A y - A x = (f x - A x) - (f y - A y) := by rw [hxy]; abel
      rw [this, hAx, hAx]
      calc _ ≤ ‖f x - fun i ↦ (x i : ℂ)‖ + ‖f y - fun i ↦ (y i : ℂ)‖ := norm_sub_le _ _
        _ < δ / 2 + δ / 2 := add_lt_add (hfK x hx) (hfK y hy)
        _ = δ := add_halves δ
    linarith

end SymplecticGeometry

end
