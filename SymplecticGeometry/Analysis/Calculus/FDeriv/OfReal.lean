/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Differentiability of the coercion `ℝ → K` for `RCLike K`

For an `RCLike` field `K`, such as `ℝ` or `ℂ`, the coercion `ℝ → K` is a continuous real-linear
map, so it is real differentiable, and composing a real differentiable real function with it
gives a real differentiable function to `K`. These lemmas are tagged `@[fun_prop]`, so that
`fun_prop` proves goals such as `Differentiable ℝ fun x ↦ (f x : ℂ)` from `Differentiable ℝ f`.

They are the differentiability counterparts of Mathlib's `Continuous.ofReal` and its variants,
stated in the same generality, and follow from `RCLike.ofRealCLM` and
`ContinuousLinearMap.differentiable`. Mathlib has `Complex.differentiable_ofReal`, and
`RCLike.differentiable_ofReal` is its counterpart for every `RCLike` field. For `K = ℂ` the
coercion elaborates to `Complex.ofReal`, which `fun_prop` does not match against
`RCLike.differentiable_ofReal`; the file imports Mathlib's `@[fun_prop]` lemma
`Complex.differentiable_ofReal` so that `fun_prop` handles that case as well. Tau Ceti's
`DifferentiableAt.ofReal_comp` is the case `K = ℂ` of `DifferentiableAt.ofReal`, without the
`@[fun_prop]` tag.

## Main results

* `RCLike.differentiable_ofReal`: the coercion from `ℝ` is real differentiable.
* `Differentiable.ofReal`, `DifferentiableAt.ofReal`, `DifferentiableOn.ofReal`,
  `DifferentiableWithinAt.ofReal`: the coercion to `K` of a real differentiable real function
  is real differentiable.
-/

public section

variable {K : Type*} [RCLike K] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℝ} {s : Set E} {x : E}

/-- For an `RCLike` field `K`, the coercion `ℝ → K` is real differentiable. -/
@[fun_prop]
theorem RCLike.differentiable_ofReal : Differentiable ℝ ((↑) : ℝ → K) :=
  RCLike.ofRealCLM_apply (K := K) ▸ (RCLike.ofRealCLM (K := K)).differentiable

/-- The coercion to `K` of a real function that is differentiable within `s` at `x` is
differentiable within `s` at `x`. -/
@[fun_prop]
theorem DifferentiableWithinAt.ofReal (hf : DifferentiableWithinAt ℝ f s x) :
    DifferentiableWithinAt ℝ (fun y ↦ (f y : K)) s x :=
  RCLike.differentiable_ofReal.differentiableAt.comp_differentiableWithinAt x hf

/-- The coercion to `K` of a real function that is differentiable at `x` is differentiable
at `x`. -/
@[fun_prop]
theorem DifferentiableAt.ofReal (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y ↦ (f y : K)) x :=
  RCLike.differentiable_ofReal.differentiableAt.comp x hf

/-- The coercion to `K` of a real function that is differentiable on `s` is differentiable
on `s`. -/
@[fun_prop]
theorem DifferentiableOn.ofReal (hf : DifferentiableOn ℝ f s) :
    DifferentiableOn ℝ (fun y ↦ (f y : K)) s :=
  RCLike.differentiable_ofReal.comp_differentiableOn hf

/-- The coercion to `K` of a differentiable real function is differentiable. -/
@[fun_prop]
theorem Differentiable.ofReal (hf : Differentiable ℝ f) : Differentiable ℝ (fun y ↦ (f y : K)) :=
  RCLike.differentiable_ofReal.comp hf

example (hf : Differentiable ℝ f) : Differentiable ℝ fun y ↦ (f y : ℂ) := by fun_prop

example (hf : DifferentiableAt ℝ f x) : DifferentiableAt ℝ (fun y ↦ (f y : ℂ)) x := by fun_prop

example (hf : DifferentiableOn ℝ f s) : DifferentiableOn ℝ (fun y ↦ (f y : ℂ)) s := by fun_prop

example (hf : DifferentiableWithinAt ℝ f s x) :
    DifferentiableWithinAt ℝ (fun y ↦ (f y : ℂ)) s x := by
  fun_prop

end
