/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smoothness of the coercion `ℝ → ℂ`

The coercion `Complex.ofReal : ℝ → ℂ` is a continuous real-linear map, so it is `C^n` for every
`n`, and composing a `C^n` real function with it gives a `C^n` complex function. These lemmas are
tagged `@[fun_prop]`, so that `fun_prop` proves goals such as
`ContDiff ℝ n fun x ↦ (f x : ℂ)` from `ContDiff ℝ n f`.

They are the `ContDiff` counterparts of Mathlib's `Continuous.ofReal` and its variants, and
follow from `Complex.ofRealCLM` and `ContinuousLinearMap.contDiff`.

## Main results

* `Complex.contDiff_ofReal`: the coercion `ℝ → ℂ` is `C^n`.
* `ContDiff.ofReal`, `ContDiffAt.ofReal`, `ContDiffOn.ofReal`, `ContDiffWithinAt.ofReal`:
  the coercion of a `C^n` real function is `C^n`.
-/

public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞} {f : E → ℝ}
  {s : Set E} {x : E}

/-- The coercion `ℝ → ℂ` is `C^n` for every `n`. -/
@[fun_prop]
theorem Complex.contDiff_ofReal : ContDiff ℝ n ((↑) : ℝ → ℂ) :=
  Complex.ofRealCLM.contDiff

/-- The coercion to `ℂ` of a real function that is `C^n` within `s` at `x` is `C^n` within `s`
at `x`. -/
@[fun_prop]
theorem ContDiffWithinAt.ofReal (hf : ContDiffWithinAt ℝ n f s x) :
    ContDiffWithinAt ℝ n (fun y ↦ (f y : ℂ)) s x :=
  Complex.contDiff_ofReal.contDiffAt.comp_contDiffWithinAt x hf

/-- The coercion to `ℂ` of a real function that is `C^n` at `x` is `C^n` at `x`. -/
@[fun_prop]
theorem ContDiffAt.ofReal (hf : ContDiffAt ℝ n f x) : ContDiffAt ℝ n (fun y ↦ (f y : ℂ)) x :=
  Complex.contDiff_ofReal.contDiffAt.comp x hf

/-- The coercion to `ℂ` of a real function that is `C^n` on `s` is `C^n` on `s`. -/
@[fun_prop]
theorem ContDiffOn.ofReal (hf : ContDiffOn ℝ n f s) : ContDiffOn ℝ n (fun y ↦ (f y : ℂ)) s :=
  Complex.contDiff_ofReal.comp_contDiffOn hf

/-- The coercion to `ℂ` of a `C^n` real function is `C^n`. -/
@[fun_prop]
theorem ContDiff.ofReal (hf : ContDiff ℝ n f) : ContDiff ℝ n (fun y ↦ (f y : ℂ)) :=
  Complex.contDiff_ofReal.comp hf

end
