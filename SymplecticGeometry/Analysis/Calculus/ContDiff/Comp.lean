/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Composition and `C^n` maps

* `ContDiff.fderiv_apply_const`: if `f` is `C^n` and `m + 1 ≤ n`, then the derivative of `f`
  along a fixed vector `v`, `x ↦ fderiv 𝕜 f x v`, is `C^m`. Mathlib's `ContDiff.fderiv_apply`
  states this for a family of maps depending smoothly on a parameter.
* Mathlib's `ContDiffAt.comp_contDiffWithinAt` is made a composition rule of `fun_prop`, as
  Mathlib does for `ContinuousAt.comp_continuousWithinAt` and
  `DifferentiableAt.comp_differentiableWithinAt`. Then `fun_prop` proves that `g ∘ f` is `C^n`
  within `s` at `x` from a lemma that says that `g` is `C^n` everywhere, such as
  `Complex.contDiff_ofReal` for the coercion `ℝ → ℂ`.
-/

public section

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The derivative of a `C^n` map along a fixed vector `v` is `C^m` when `m + 1 ≤ n`. -/
theorem ContDiff.fderiv_apply_const {f : E → F} {m n : WithTop ℕ∞} (hf : ContDiff 𝕜 n f)
    (hmn : m + 1 ≤ n) (v : E) : ContDiff 𝕜 m fun x ↦ fderiv 𝕜 f x v :=
  (hf.fderiv_right hmn).clm_apply contDiff_const

attribute [fun_prop] ContDiffAt.comp_contDiffWithinAt

end
