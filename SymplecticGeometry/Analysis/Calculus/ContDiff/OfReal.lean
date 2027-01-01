/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import SymplecticGeometry.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smoothness of the coercion `ℝ → K` for `RCLike K`

For an `RCLike` field `K`, such as `ℝ` or `ℂ`, the coercion `ℝ → K` is a continuous real-linear
map, so it is `C^n` for every `n`, and composing a `C^n` real function with it gives a `C^n`
function to `K`. These lemmas are tagged `@[fun_prop]`, so that `fun_prop` proves goals such as
`ContDiff ℝ n fun x ↦ (f x : ℂ)` from `ContDiff ℝ n f`.

They are the `ContDiff` counterparts of Mathlib's `Continuous.ofReal` and its variants, stated
in the same generality, and follow from `RCLike.ofRealCLM` and `ContinuousLinearMap.contDiff`.
The lemma `Complex.contDiff_ofReal` sits beside `RCLike.contDiff_ofReal`, as Mathlib's
`Complex.continuous_ofReal` sits beside `RCLike.continuous_ofReal`, so that `fun_prop` applies
to `Complex.ofReal` itself.

For `K = ℂ` the coercion elaborates as `Complex.ofReal`, which the `RCLike.ofReal` in the
statement of `ContDiffWithinAt.ofReal` does not match. For that goal `fun_prop` uses
`Complex.contDiff_ofReal` through the composition rule `ContDiffAt.comp_contDiffWithinAt`,
which `SymplecticGeometry.Analysis.Calculus.ContDiff.Comp` registers, and which this file
imports publicly so that every file importing it has the rule. The examples at the end of the
file test the four goals for `ℂ`.

## Main results

* `RCLike.contDiff_ofReal`, `Complex.contDiff_ofReal`: the coercion from `ℝ` is `C^n`.
* `ContDiff.ofReal`, `ContDiffAt.ofReal`, `ContDiffOn.ofReal`, `ContDiffWithinAt.ofReal`:
  the coercion to `K` of a `C^n` real function is `C^n`.
-/

public section

variable {K : Type*} [RCLike K] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : WithTop ℕ∞} {f : E → ℝ} {s : Set E} {x : E}

/-- For an `RCLike` field `K`, the coercion `ℝ → K` is `C^n` for every `n`. -/
@[fun_prop]
theorem RCLike.contDiff_ofReal : ContDiff ℝ n ((↑) : ℝ → K) :=
  RCLike.ofRealCLM_apply (K := K) ▸ (RCLike.ofRealCLM (K := K)).contDiff

/-- The coercion `ℝ → ℂ` is `C^n` for every `n`. -/
@[fun_prop]
theorem Complex.contDiff_ofReal : ContDiff ℝ n ((↑) : ℝ → ℂ) :=
  Complex.ofRealCLM.contDiff

/-- The coercion to `K` of a real function that is `C^n` within `s` at `x` is `C^n` within `s`
at `x`. -/
@[fun_prop]
theorem ContDiffWithinAt.ofReal (hf : ContDiffWithinAt ℝ n f s x) :
    ContDiffWithinAt ℝ n (fun y ↦ (f y : K)) s x :=
  RCLike.contDiff_ofReal.contDiffAt.comp_contDiffWithinAt x hf

/-- The coercion to `K` of a real function that is `C^n` at `x` is `C^n` at `x`. -/
@[fun_prop]
theorem ContDiffAt.ofReal (hf : ContDiffAt ℝ n f x) : ContDiffAt ℝ n (fun y ↦ (f y : K)) x :=
  RCLike.contDiff_ofReal.contDiffAt.comp x hf

/-- The coercion to `K` of a real function that is `C^n` on `s` is `C^n` on `s`. -/
@[fun_prop]
theorem ContDiffOn.ofReal (hf : ContDiffOn ℝ n f s) : ContDiffOn ℝ n (fun y ↦ (f y : K)) s :=
  RCLike.contDiff_ofReal.comp_contDiffOn hf

/-- The coercion to `K` of a `C^n` real function is `C^n`. -/
@[fun_prop]
theorem ContDiff.ofReal (hf : ContDiff ℝ n f) : ContDiff ℝ n (fun y ↦ (f y : K)) :=
  RCLike.contDiff_ofReal.comp hf

example (hf : ContDiffWithinAt ℝ n f s x) : ContDiffWithinAt ℝ n (fun y ↦ (f y : ℂ)) s x := by
  fun_prop

example (hf : ContDiffAt ℝ n f x) : ContDiffAt ℝ n (fun y ↦ (f y : ℂ)) x := by fun_prop

example (hf : ContDiffOn ℝ n f s) : ContDiffOn ℝ n (fun y ↦ (f y : ℂ)) s := by fun_prop

example (hf : ContDiff ℝ n f) : ContDiff ℝ n (fun y ↦ (f y : ℂ)) := by fun_prop

end
