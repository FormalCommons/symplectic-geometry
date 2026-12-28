/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
import TauCeti.Analysis.Calculus.FDeriv.Comp

/-!
# The derivative of an even function

For an even function `f : E → F` (`f (-x) = f x`), the derivative changes sign under `x ↦ -x`:
`fderiv 𝕜 f (-x) = -fderiv 𝕜 f x` (`Function.Even.fderiv_neg`). This is Tau Ceti's
`TauCeti.fderiv_comp_neg` applied to the even `f`, and needs no differentiability, since `fderiv`
is `0` where `f` is not differentiable. It is the `fderiv` counterpart of Tau Ceti's one-variable
`TauCeti.deriv_neg_eq_neg_of_eventually_even`.

At the origin, Tau Ceti's `Function.Even.fderiv_zero` gives `fderiv 𝕜 f 0 = 0` over a field where
`2 ≠ 0`.
-/

public section

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The derivative of an even function at `-x` is the negative of its derivative at `x`. -/
theorem Function.Even.fderiv_neg {f : E → F} (hf : f.Even) (x : E) :
    fderiv 𝕜 f (-x) = -fderiv 𝕜 f x := by
  simpa [hf _] using TauCeti.fderiv_comp_neg (𝕜 := 𝕜) f (-x)
