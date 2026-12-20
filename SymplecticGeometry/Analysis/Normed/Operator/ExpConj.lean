/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv

/-!
# The exponential of a conjugated operator

A continuous linear equivalence `e : X ≃L[𝕜] Y` of Banach spaces conjugates operators on `X` to
operators on `Y` by `A ↦ e A e⁻¹` (`ContinuousLinearEquiv.conjContinuousAlgEquiv`). This map is a
continuous algebra isomorphism, so it commutes with the exponential series.

## Main results

* `ContinuousLinearEquiv.exp_conjContinuousAlgEquiv`: `exp (e A e⁻¹) = e (exp A) e⁻¹`.
* `ContinuousLinearEquiv.exp_conjContinuousAlgEquiv_apply`: `exp (e A e⁻¹) w = e (exp A (e⁻¹ w))`.
-/

public section

open NormedSpace

variable {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

namespace ContinuousLinearEquiv

/-- Conjugation by a continuous linear equivalence `e` commutes with the exponential:
`exp (e A e⁻¹) = e (exp A) e⁻¹`. -/
theorem exp_conjContinuousAlgEquiv (e : X ≃L[𝕜] Y) (A : X →L[𝕜] X) :
    exp (e.conjContinuousAlgEquiv A) = e.conjContinuousAlgEquiv (exp A) :=
  (map_exp_of_mem_ball (𝕂 := 𝕜) _ e.conjContinuousAlgEquiv.continuous _
    ((expSeries_radius_eq_top 𝕜 (X →L[𝕜] X)).symm ▸ edist_lt_top _ _)).symm

/-- Conjugation by a continuous linear equivalence `e` commutes with the exponential, applied to
a vector: `exp (e A e⁻¹) w = e (exp A (e⁻¹ w))`. -/
theorem exp_conjContinuousAlgEquiv_apply (e : X ≃L[𝕜] Y) (A : X →L[𝕜] X) (w : Y) :
    exp (e.conjContinuousAlgEquiv A) w = e (exp A (e.symm w)) := by
  rw [exp_conjContinuousAlgEquiv, conjContinuousAlgEquiv_apply_apply]

end ContinuousLinearEquiv

end
