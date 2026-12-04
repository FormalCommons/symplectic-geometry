/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.MetricSpace.Thickening
public import SymplecticGeometry.Analysis.Complex.Pi
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Basic

/-!
# Injectivity of maps close to the inclusion of the real points

A map `f : (ι → ℝ) → ι → ℂ` that is close in `C¹` to the inclusion `x ↦ (x i : ℂ)ᵢ` of the real
points is injective: on a set `K`, if its values are within `δ / 2` of the inclusion on `K` and
its derivative is within `1 / 2` of the inclusion on the `δ`-thickening of `K`.

Two points of `K` at distance at least `δ` have distinct images by the bound on the values. Two
points closer than `δ` lie in a ball inside the thickening, where Tau Ceti's
`Convex.injOn_and_injective_of_norm_hasFDerivWithin_sub_le`, with the coordinatewise real part
`Complex.piReCLM` as left inverse of the inclusion `Complex.piOfRealCLM`, makes `f` injective.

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
    (hf' : ∀ x ∈ thickening δ K, ‖f' x - Complex.piOfRealCLM ι‖ ≤ 1 / 2)
    (hfK : ∀ x ∈ K, ‖f x - fun i ↦ (x i : ℂ)‖ < δ / 2) : InjOn f K := by
  set A := Complex.piOfRealCLM ι
  set R := Complex.piReCLM ι
  have hRA : LeftInverse R A := fun x ↦ by
    rw [← ContinuousLinearMap.comp_apply, Complex.piReCLM_comp_piOfRealCLM,
      ContinuousLinearMap.id_apply]
  intro x hx y hy hxy
  by_cases hd : dist y x < δ
  · have hball : ball x δ ⊆ thickening δ K := ball_subset_thickening hx δ
    refine ((convex_ball x δ).injOn_and_injective_of_norm_hasFDerivWithin_sub_le hRA
      (fun u hu ↦ (hf u (hball hu)).hasFDerivWithinAt) (fun u hu ↦ ?_)).1
      (mem_ball_self (dist_nonneg.trans_lt hd)) hd hxy
    calc ‖R‖ * ‖f' u - A‖ ≤ 1 * (1 / 2) := by
          gcongr
          exacts [Complex.norm_piReCLM_le, hf' u (hball hu)]
      _ = 1 / 2 := one_mul _
  · exfalso
    have : dist y x = ‖A y - A x‖ := by
      rw [dist_eq_norm, ← map_sub, Complex.norm_piOfRealCLM_apply]
    have h2 : ‖A y - A x‖ < δ := by
      have : A y - A x = (f x - A x) - (f y - A y) := by rw [hxy]; abel
      rw [this, Complex.piOfRealCLM_apply, Complex.piOfRealCLM_apply]
      calc _ ≤ ‖f x - fun i ↦ (x i : ℂ)‖ + ‖f y - fun i ↦ (y i : ℂ)‖ := norm_sub_le _ _
        _ < δ / 2 + δ / 2 := add_lt_add (hfK x hx) (hfK y hy)
        _ = δ := add_halves δ
    linarith

end SymplecticGeometry

end
