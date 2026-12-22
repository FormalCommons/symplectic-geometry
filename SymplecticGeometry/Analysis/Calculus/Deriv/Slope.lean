/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Derivatives of functions that vanish to first order

`hasDerivAt_sub_smul_of_continuousAt`: if `g : 𝕜 → E` is continuous at `a`, then the function
`x ↦ (x - a) • g x` has derivative `g a` at `a`, although `g` need not be differentiable there.
Its slope at `a` is `g` itself away from `a`, so the statement follows from Mathlib's
characterization of the derivative by slopes, `hasDerivAt_iff_tendsto_slope`.
-/

public section

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- If `g` is continuous at `a`, then `x ↦ (x - a) • g x` has derivative `g a` at `a`. -/
theorem hasDerivAt_sub_smul_of_continuousAt {g : 𝕜 → E} {a : 𝕜} (hg : ContinuousAt g a) :
    HasDerivAt (fun x ↦ (x - a) • g x) (g a) a := by
  refine hasDerivAt_iff_tendsto_slope.2 ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ a)
  rw [slope_def_module, sub_self, zero_smul, sub_zero, smul_smul,
    inv_mul_cancel₀ (sub_ne_zero.2 hx), one_smul]

end
