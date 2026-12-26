/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The real and imaginary parts of a complex inner product

On a complex inner product space, the real part of `⟪x, w⟫` is the imaginary part of
`⟪x, i w⟫` (`re_inner_eq_im_inner_I_smul_right`), so a vector is determined by the imaginary parts
of its inner products (`ext_inner_right_im`).
-/

public section

open Complex
open scoped InnerProductSpace

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The real part of `⟪x, w⟫` is the imaginary part of `⟪x, i w⟫`. -/
theorem re_inner_eq_im_inner_I_smul_right (x w : E) :
    (⟪x, w⟫_ℂ).re = (⟪x, I • w⟫_ℂ).im := by
  simp [inner_smul_right]

/-- Two vectors of a complex inner product space with the same imaginary parts of inner products
are equal. -/
theorem ext_inner_right_im {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {x y : E}
    (h : ∀ w, (⟪x, w⟫_ℂ).im = (⟪y, w⟫_ℂ).im) : x = y :=
  ext_inner_right ℂ fun w ↦ Complex.ext
    (by rw [re_inner_eq_im_inner_I_smul_right, re_inner_eq_im_inner_I_smul_right, h]) (h w)

end
