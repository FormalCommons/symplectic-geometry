/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Topology.Path

public import TauCeti.Topology.Homotopy.AddCircle

import TauCeti.Analysis.SpecialFunctions.Complex.CircleMap

/-!
# Circles as loops, and the halves of a circle

The circle `circleMap z₀ r`, run once counterclockwise from a given angle, is a loop in `ℂ`:
Tau Ceti's `Function.Periodic.loop` of the `2π`-periodic curve `circleMap z₀ r`.

Between the angles `0` and `π`, the circle `circleMap z₀ r` of radius `r ≥ 0` runs in the
closed half-plane above its centre, and between `π` and `2π` in the closed half-plane below it.
Tau Ceti has the first: `TauCeti.circleMap_mem_upperHalfAnnulus` gives it for `r ≥ 0`, as one
conjunct of a statement about an annulus, and `TauCeti.im_le_circleMap_im_iff` gives it for
`r > 0` as an equivalence, for angles in `(-π, π]`. Here `im_le_circleMap_im` takes the first
conjunct of `TauCeti.circleMap_mem_upperHalfAnnulus` and states it as `circleMap_im_le_im` states
the second.

## Main definitions

* `circlePath z₀ r θ`: the circle `circleMap z₀ r`, run once counterclockwise from the
  angle `θ`.

## Main results

* `circlePath_def`: `circlePath z₀ r θ` is `Function.Periodic.loop` of `circleMap z₀ r` at `θ`.
* `circlePath_apply`: `circlePath z₀ r θ t = circleMap z₀ r (θ + 2πt)`.
* `im_le_circleMap_im`: for `θ ∈ [0, π]`, `z₀.im ≤ (circleMap z₀ r θ).im`.
* `circleMap_im_le_im`: for `θ ∈ [π, 2π]`, `(circleMap z₀ r θ).im ≤ z₀.im`.
-/

public section

open Real Set

/-- The circle `circleMap z₀ r` about `z₀` of radius `r`, run once counterclockwise from the
angle `θ`: the loop `t ↦ circleMap z₀ r (θ + 2πt)` based at `circleMap z₀ r θ`. -/
noncomputable def circlePath (z₀ : ℂ) (r θ : ℝ) :
    Path (circleMap z₀ r θ) (circleMap z₀ r θ) :=
  (periodic_circleMap z₀ r).loop
    ((TauCeti.continuous_circleMap_uncurry z₀).comp (f := fun θ : ℝ ↦ (r, θ)) (by fun_prop)) θ

/-- `circlePath z₀ r θ` is the loop that `Function.Periodic.loop` builds from the `2π`-periodic
curve `circleMap z₀ r` at the angle `θ`, for any proof `hγ` that `circleMap z₀ r` is
continuous. -/
theorem circlePath_def (z₀ : ℂ) (r θ : ℝ) (hγ : Continuous (circleMap z₀ r)) :
    circlePath z₀ r θ = (periodic_circleMap z₀ r).loop hγ θ :=
  (rfl)

@[simp]
theorem circlePath_apply (z₀ : ℂ) (r θ : ℝ) (t : unitInterval) :
    circlePath z₀ r θ t = circleMap z₀ r (θ + 2 * π * t) := by
  simp [circlePath_def z₀ r θ
    ((TauCeti.continuous_circleMap_uncurry z₀).comp (f := fun θ : ℝ ↦ (r, θ)) (by fun_prop)),
    mul_comm]

/-- Between the angles `0` and `π`, a circle of radius `r ≥ 0` lies on or above its centre. -/
theorem im_le_circleMap_im {z₀ : ℂ} {r θ : ℝ} (hr : 0 ≤ r) (hθ : θ ∈ Icc 0 π) :
    z₀.im ≤ (circleMap z₀ r θ).im :=
  (TauCeti.circleMap_mem_upperHalfAnnulus hr ⟨le_rfl, le_rfl⟩ hθ).1

/-- Between the angles `π` and `2π`, a circle of radius `r ≥ 0` lies on or below its centre. -/
theorem circleMap_im_le_im {z₀ : ℂ} {r θ : ℝ} (hr : 0 ≤ r) (hθ : θ ∈ Icc π (2 * π)) :
    (circleMap z₀ r θ).im ≤ z₀.im := by
  rw [TauCeti.circleMap_im, add_le_iff_nonpos_right, ← sin_sub_two_pi]
  exact mul_nonpos_of_nonneg_of_nonpos hr
    (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hθ.2]) (by linarith [hθ.1]))

end
