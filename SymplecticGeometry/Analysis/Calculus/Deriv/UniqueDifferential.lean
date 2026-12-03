/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Functions that agree on a set of unique differentiability

Two functions `f g : 𝕜 → F` that are differentiable at a point `x` of a set `s` of unique
differentiability at `x`, and agree on `s`, have the same derivative at `x`
(`UniqueDiffWithinAt.deriv_eq_of_eqOn`). The typical use is with a closed half-line containing
`x`, such as `Set.Iic a` or `Set.Ici a` (Mathlib's `uniqueDiffOn_Iic`, `uniqueDiffOn_Ici`): two
differentiable functions of a real variable that agree on `[a, ∞)` have the same derivative at
every point of it, `a` included.

This is the form, for `deriv`, of Mathlib's `UniqueDiffWithinAt.eq_deriv`, which compares two
derivatives of one function within `s`, and the analogue of the library's
`UniqueMDiffWithinAt.mfderiv_eq_of_eqOn` for `mfderiv`.
-/

public section

open Set

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace 𝕜 F]

/-- Two functions that are differentiable at a point `x` of a set `s` of unique differentiability
at `x`, and agree on `s`, have the same derivative at `x`. -/
theorem UniqueDiffWithinAt.deriv_eq_of_eqOn {s : Set 𝕜} {x : 𝕜} {f g : 𝕜 → F}
    (hs : UniqueDiffWithinAt 𝕜 s x) (hx : x ∈ s) (hf : DifferentiableAt 𝕜 f x)
    (hg : DifferentiableAt 𝕜 g x) (h : EqOn f g s) : deriv f x = deriv g x := by
  rw [← hf.derivWithin hs, derivWithin_congr h (h hx), hg.derivWithin hs]

end
